"""Hermetic exact certificates for Gaussian rounding of two-qubit projectors.

Standalone copy of the proof checks in `evidence/verify.py`: Bell-basis
identities, scalar enclosures, rank-three skew-matrix cases, the
2500-interval rank-one certificate and the rank-one separation witness.
Every exact check fails closed through the emitter, and each former stdout
summary is an emitter check. The only emitted values are the 7-decimal
midpoints of the certified rank-2 and rank-3 intervals.
"""

# Standard Library
from fractions import Fraction as F
from itertools import combinations, permutations

# First Party
from ouropen_emit import Emitter

SCALE = 10**18
ORDER = 160
INTERVALS = 2500
SKEW_CASES = 72  # 4! root orders times 3 skew data vectors


class Ledger:
    """Exact proof checks; a failure is recorded and raised by the emitter."""

    def __init__(self):
        self.emitter = Emitter()
        self.passed = 0

    def __call__(self, test, label):
        if not test:
            self.emitter.check(f'exact: {label}', False, repr(label))
        self.passed += 1

    def section(self, name, test, detail, start):
        count = self.passed - start
        self.emitter.check(
            name,
            bool(test) and count > 0,
            f'{detail}; {count} exact checks passed',
        )


check = Ledger()


def atan_bounds(q):
    terms = [F((-1) ** i, (2 * i + 1) * q ** (2 * i + 1)) for i in range(16)]
    return sum(terms), sum(terms[:-1])


def pi_bounds():
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    return 16 * a - 4 * d, 16 * b - 4 * c


def coefficients():
    # The nth moment of the product of two independent Beta(1/2,2)
    # variables, and the binomial coefficients of orders 5/2 and 9/2.
    mom = [F(1)]
    for n in range(ORDER + 2):
        mom.append(mom[-1] * F(2 * n + 1, 2 * n + 5) ** 2)
    c = 8 / (9 * pi_bounds()[1])
    iso, first, second = [], [], []
    u = v = F(1)
    for n in range(ORDER + 1):
        iso.append(int(SCALE * c * u * mom[n]))
        first.append(int(SCALE * c * v * mom[n + 1]))
        second.append(int(SCALE * c * v * mom[n + 2]))
        u *= F(2 * n + 5, 2 * n + 2)
        v *= F(2 * n + 9, 2 * n + 2)
    return iso, first, second


def lower_sum(coeff, x):
    num, den = x.numerator**2, x.denominator**2
    acc = 0
    for term in reversed(coeff):
        acc = term + acc * num // den
    return F(acc, SCALE)


def gap_at(t, iso, slope):
    x = 1 - 4 * t / 3
    g = (1 + 3 * x * lower_sum(iso, x)) / 4 - F(498, 1000) * (1 - t)
    return g, F(498, 1000) - lower_sum(slope, x)


def rank_one(iso, first, second):
    slope = [(2 * i + 1) * c for i, c in enumerate(iso)]
    step = F(1, 10000)
    least = F(1)
    intervals = 0
    for i in range(1, INTERVALS + 1):
        t = i * step
        g, dg = gap_at(t, iso, slope)
        g -= step * max(0, dg)
        check(g > F(6, 10000) * (1 - t + step), ('strict gap', i))
        w = 1 - 2 * t
        curvature = (
            9 * w * lower_sum(first, w) + 5 * w**3 * lower_sum(second, w)
        ) / 2
        small = F(1, 6) - F(216, 1000) * t
        # y = second largest Bell mass. Tangent majorizes the cubic.
        z = t * (1 - t)
        a = F(74, 1000)
        b = F(168, 1000) if t <= F(1, 10) else F(0)
        value = z * (a - b * z) ** 2
        deriv = (a - b * z) * (a - 3 * b * z)
        check(deriv > 0, i)
        quad = small * F(3, 2) * curvature
        linear = deriv * (1 - t + step)
        y = min(t, t / 3 + linear / (2 * quad))
        margin = (
            small * g
            + quad * (y - t / 3) ** 2
            - value
            + deriv * z
            - linear * y
        )
        least = min(least, margin)
        check(margin > 0 and g > 0, (i, margin, g))
        intervals += 1
    g, dg = gap_at(F(1, 4), iso, slope)
    check(g > F(25, 1000) and dg > F(len(iso), SCALE), 'large T')
    check(F(25, 1000) * F(58, 1000) > F(37, 1000) ** 2, 'area')
    return intervals, least


def rank_one_separation(iso):
    # Upper bounds for the pure Schmidt pair in Section 9.1.
    r, b = F(12, 37), F(35, 37)
    s, d = F(28, 197), F(195, 197)
    check(r * r + b * b == s * s + d * d == 1, 'Schmidt parameters')
    pi = pi_bounds()[0]
    hterm = 4 / (3 * pi)
    h = F(0)
    for n in range(17):
        h += hterm
        hterm *= r * r * F((2 * n + 1) ** 2, (2 * n + 5) * (2 * n + 2))
    h += r**34 / 2
    tail = F(1, 3) - F(sum(iso), SCALE)

    def integral_upper(a, j):
        # Coefficients of (1-b^2 z)^(-a) (1-z)^(-j).
        prev, curr, moment = F(0), F(1), F(1)
        total = F(0)
        for n in range(len(iso)):
            total += curr * moment
            nxt = (
                (n + j + (n + a) * b * b) * curr
                - b * b * (n - 1 + a + j) * prev
            ) / (n + 1)
            prev, curr = curr, nxt
            moment *= F(2 * n + 1, 2 * n + 5) ** 2
        return 8 * total / (9 * pi) + tail

    q1 = b * integral_upper(2, F(1, 2))
    q3 = integral_upper(1, F(3, 2))
    ratio = (1 + 2 * r * s * h + 2 * d * q1 + q3) / (2 + 2 * r * s + 2 * b * d)
    check(ratio < F(4983, 10000), 'general rank-one witness')
    return ratio


def skew_checks():
    # Upper triangle in lexicographic order. Use rational square-root
    # products to compute the unscaled and scaled expressions separately.
    pairs = list(combinations(range(4), 2))

    def dual(v):
        a, b, c, d, e, f = v
        return f, -e, d, c, -b, a

    def pf(v):
        a, b, c, d, e, f = v
        return a * f - b * e + c * d

    def triples(v):
        a, b, c, d, e, f = v
        return (
            ((a + f) / 2, (b - e) / 2, (c + d) / 2),
            ((a - f) / 2, (b + e) / 2, (c - d) / 2),
        )

    alpha, b0 = F(7, 19), F(13, 17)
    count = 0
    for roots in permutations((1, 2, 3, 7)):
        total = sum(t * t for t in roots)
        scale = [F(roots[i] * roots[j], total) for i, j in pairs]
        for data in [
            (7, -3, 5, 2, 4, 6),
            (3, 5, -2, 1, 6, -7),
            (1, 2, 3, 4, 5, -2),
        ]:
            k = [F(v, 32) for v in data]
            a = [t * v for t, v in zip(scale, k)]
            direct = [
                (alpha * v - b0 * pf(a) * w) / t
                for v, w, t in zip(a, dual(a), scale)
            ]
            dkd = [t * t * v for t, v in zip(scale, k)]
            u = pf(k)
            expected = [alpha * v - b0 * u * w for v, w in zip(k, dual(dkd))]
            check(direct == expected, 'complementary scaling')
            x, y = triples(k)
            xx, yy = triples(direct)
            for i in range(3):
                left, right = scale[i] ** 2, scale[5 - i] ** 2
                avg = b0 * u * (left + right) / 2
                diff = b0 * u * (left - right) / 2
                check(xx[i] == (alpha - avg) * x[i] - diff * y[i], 'X sign')
                check(yy[i] == diff * x[i] + (alpha + avg) * y[i], 'Y sign')
                if u >= 0:
                    cap = b0 * u / 8
                    check(abs(diff) <= avg <= cap, 'E and B bounds')
                    check(diff**2 <= avg**2 <= cap * avg, 'squares')
            count += 1
    return count


def bell_checks():
    # Columns are sqrt(2) times the phased Bell vectors. All operations
    # below use small Gaussian integers or exact binary halves.
    basis = [(1, 0, 0, 1), (1j, 0, 0, -1j), (0, 1j, 1j, 0), (0, 1, -1, 0)]
    eye = ((1, 0), (0, 1))
    pauli = [((0, 1), (1, 0)), ((0, -1j), (1j, 0)), ((1, 0), (0, -1))]
    indices = range(4)

    def entry(a, b, i, j):
        return (
            sum(
                basis[i][s].conjugate()
                * basis[j][t]
                * a[s // 2][t // 2]
                * b[s % 2][t % 2]
                for s in indices
                for t in indices
            )
            / 2
        )

    for i in indices:
        for j in indices:
            check(entry(eye, eye, i, j) == (i == j), 'orthogonality')
            for a in pauli:
                for b in pauli:
                    z = entry(a, b, i, j)
                    check(z.imag == 0, 'quadratic real')
                    if a == b and i != j:
                        check(z == 0, 'joint diagonal')
    for a in pauli:
        for left, right, sign in [(a, eye, -1), (eye, a, 1)]:
            vals = [
                entry(left, right, i, j)
                for i in indices
                for j in range(i + 1, 4)
            ]
            check(all(v.real == 0 for v in vals), 'local imaginary')
            check(
                all(entry(left, right, i, i) == 0 for i in indices),
                'local diagonal',
            )
            check(
                vals[:3] == [sign * vals[5], -sign * vals[4], sign * vals[3]],
                'dual',
            )
    rows = [tuple(int(entry(a, a, i, i).real) for a in pauli) for i in indices]
    check(
        set(rows) == {(1, 1, -1), (1, -1, 1), (-1, 1, 1), (-1, -1, -1)},
        'signs',
    )
    pair = [row for row in rows if row[0] == 1]
    check([sum(col) for col in zip(*pair)] == [2, 0, 0], 'rank two')
    for row in rows:
        others = [s for s in rows if s != row]
        check(tuple(-sum(col) for col in zip(*others)) == row, 'rank three')
        for s in rows:
            dot = sum(a * b for a, b in zip(row, s))
            check(dot == (3 if s == row else -1), 'rank one')


def scalar_checks(iso):
    """Run the scalar certificates; return the rank-2 and rank-3 intervals."""
    lo, hi = pi_bounds()
    check(hi - lo < F(1, 10**20), 'pi width')
    check(F(314159, 100000) < lo < hi < F(314160, 100000), 'pi')
    log = sum(F(2, (2 * n + 1) * 3 ** (2 * n + 1)) for n in range(10))
    check(
        F(69314, 100000) < log and log + F(9, 4 * 3**21) < F(69315, 100000),
        'log',
    )
    check(
        F(6534264097, 10**10)
        < 1 - (log + F(9, 4 * 21 * 3**21)) / 2
        < 1 - log / 2
        < F(6534264098, 10**10),
        'rank two constant',
    )
    rank_two = (1 - (log + F(9, 4 * 21 * 3**21)) / 2, 1 - log / 2)
    # Linear-term secant at distance 0.0064 from one.
    e = F(64, 10000)
    term = 4 / (3 * hi)
    coeff = []
    for j in range(1001):
        coeff.append(int(SCALE * term))
        term *= F((2 * j + 1) ** 2, (2 * j + 5) * (2 * j + 2))
    acc = 0
    for value in reversed(coeff):
        acc = value + acc * 9936 // 10000
    h = F(acc, SCALE)
    check(h > F(49858, 100000), 'h lower')
    check(8 * (F(1, 2) - h) / e < 16 * (h - F(3863, 10000)), 'rank two secant')
    cut = F(4, 1000)
    check(F(1, 2) - e / 2 - F(3863, 10000) > F(1, 10), 'rank two slack')
    check(2 * e / 32 <= cut / 10, 'large trace')
    check((1 - 2 * e) / 4 > F(24, 100), 'second mass')
    check(2 * cut / F(24, 100) < F(1, 25), 'small trace')
    for m, b in [(F(424, 1000), F(344, 1000)), (F(1, 2), F(2))]:
        check(F(432, 1000) * b / 8 < m - F(39, 100), 'rank three')
    check(F(1185, 1000) ** 2 < 4 * F(815, 1000) * F(432, 1000), 'skew norm')
    r = F(250, 321)
    check((1 + F(37, 100) * r) ** 2 * (2 - r) > 2, 'square root')
    # The exact isotropic coefficients sum to 1/3.
    x = F(1, 3)
    low = lower_sum(iso, x)
    high = low + F(2 * len(iso), SCALE) + x ** (2 * len(iso)) / 3
    check(
        F(82155109018, 10**11)
        < (3 + low) / 4
        <= (3 + high) / 4
        < F(82155109019, 10**11),
        'rank three constant',
    )
    rank_three = ((3 + low) / 4, (3 + high) / 4)
    deriv = [(2 * n + 1) * (c + 2) for n, c in enumerate(iso)]
    upper = (
        lower_sum(deriv, x)
        + F(len(iso), SCALE)
        + (2 * len(iso) + 1) * x ** (2 * len(iso)) / 3
    )
    check(upper < F(294, 1000), 'isotropic derivative')
    return rank_two, rank_three


def fmt_round(val, digits):
    """Round a nonnegative Fraction half-up to `digits` decimal places."""
    scale = 10**digits
    n = (2 * val.numerator * scale + val.denominator) // (2 * val.denominator)
    whole, frac = divmod(n, scale)
    return f'{whole}.{frac:0{digits}d}'


def emit_midpoint(key, interval, bracket, note):
    """Emit the 7-place midpoint once every endpoint rounds to it."""
    lo, hi = interval
    out = fmt_round((lo + hi) / 2, 7)
    ends = [fmt_round(v, 7) for v in (*bracket, lo, hi)]
    check.emitter.check(
        f'{key}_7dp_stable',
        bracket[0] < lo <= hi < bracket[1] and all(t == out for t in ends),
        f'exact interval and decimal bracket endpoints all round to {out}',
    )
    return check.emitter.emit(key, out, note=note)


def main():
    start = check.passed
    bell_checks()
    check.section(
        'bell_identities_and_equality_examples',
        True,
        'Bell identities and equality examples passed',
        start,
    )

    tables = coefficients()
    start = check.passed
    rank_two, rank_three = scalar_checks(tables[0])
    check.section(
        'scalar_bounds',
        rank_two[0] < rank_two[1] and rank_three[0] <= rank_three[1],
        'Scalar bounds passed',
        start,
    )

    start = check.passed
    count = skew_checks()
    check.section(
        'rank_three_skew_cases',
        count == SKEW_CASES,
        f'Rank-three matrix and triples passed on {count} exact cases',
        start,
    )

    start = check.passed
    intervals, least = rank_one(*tables)
    check.section(
        'rank_one_intervals',
        intervals == INTERVALS and least > 0,
        f'Rank one: {intervals} rational intervals, scaled margin floor '
        f'{int(least * SCALE)} in units of 1e-18',
        start,
    )

    start = check.passed
    ratio = rank_one_separation(tables[0])
    check.section(
        'rank_one_separation',
        ratio < F(4983, 10000),
        'Rank-one separation passed, upper bound below 0.4983',
        start,
    )

    emit_midpoint(
        'BtwoApprox',
        rank_two,
        (F(6534264097, 10**10), F(6534264098, 10**10)),
        'Midpoint of the certified rank-2 interval for B_2 = 1 - (1/2) log 2'
        ', rounded to 7 decimal places',
    )
    emit_midpoint(
        'BthreeApprox',
        rank_three,
        (F(82155109018, 10**11), F(82155109019, 10**11)),
        'Midpoint of the certified rank-3 interval for '
        'B_3 = (3 + 3 f(1/3)) / 4, rounded to 7 decimal places',
    )
    check.emitter.save()


if __name__ == '__main__':
    main()
