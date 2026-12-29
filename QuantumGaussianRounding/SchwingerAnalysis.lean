/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QuantumGaussianRounding.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Foundations for Schwinger Integrals, `f(x)`, `h(s)`, and Sharp Constants

Proves in pure-kernel Lean 4:
- Pochhammer ratios `(1/2)_j / (5/2)_j = 3 / ((2j+1)(2j+3))` and exact Beta(1/2, 2)
  moments of `betaDensity`.
- Machin's formula `π = 16 arctan(1/5) - 4 arctan(1/239)` with 13-digit exact rational
  bounds on `π`, and 11-term `atanh(1/3)` bounds giving `0.6534264097 < B_2 < 0.6534264098`.
- Exact closed-form evaluation of `hIntegral s` in terms of `arcsin(√s)` and `√(1 - s)`,
  giving `h(0) = 4/(3π)`, `h(1) = 1/2`, and the universal negative binomial series
  `∑ ((a)_j / j!) x^j = (1 - x)^{-a}` for all `a > 0, 0 ≤ x < 1`.
- Convergent positive power series `h(s) = (4/(3π)) ∑' j, isoCoeff j * s^j` for `0 ≤ s ≤ 1`,
  exact identity `fIso x = (2/3) x hIntegral (x^2)` for `0 ≤ x ≤ 1`, `f(1) = 1/3`,
  exact telescoping `∑' j, j * isoCoeff j = (1/2) ∑' j, isoCoeff j`,
  and exact 11-digit enclosure `0.82155109018 < B_3 < 0.82155109019`.
-/

@[expose] public section

namespace QuantumGaussianRounding

open scoped BigOperators Topology
open MeasureTheory Filter

/-! ## Pochhammer Symbols and Beta(1/2, 2) Moments -/

lemma pochhammer_zero (a : ℝ) : pochhammer a 0 = 1 := by
  simp [pochhammer]

lemma pochhammer_succ (a : ℝ) (j : ℕ) :
    pochhammer a (j + 1) = pochhammer a j * (a + (j : ℝ)) := by
  simp [pochhammer, Finset.prod_range_succ]

lemma pochhammer_pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < pochhammer a j := by
  induction j with
  | zero => rw [pochhammer_zero]; norm_num
  | succ j ih => rw [pochhammer_succ]; exact mul_pos ih (by positivity)

lemma pochhammer_half_div_five_halves (j : ℕ) :
    pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j =
      3 / (((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3))) := by
  induction j with
  | zero => simp [pochhammer]
  | succ j ih =>
    rw [pochhammer_succ, pochhammer_succ, mul_div_mul_comm, ih]
    have h1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
    have h5 : (2 * (j : ℝ) + 5) ≠ 0 := by positivity
    have h52 : (5 / 2 : ℝ) + (j : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h1, h3, h5, h52]
    ring

/-- Recursive isotropic series coefficient `c_j / c_0 = (1/2)_j^2 / ((5/2)_j j!)`. -/
noncomputable def isoCoeff (j : ℕ) : ℝ :=
  (pochhammer (1 / 2 : ℝ) j) ^ 2 / (pochhammer (5 / 2 : ℝ) j * (Nat.factorial j : ℝ))

/-- Computable rational counterpart of `isoCoeff` for pure-kernel rational certificates. -/
def isoCoeffRat : ℕ → ℚ
  | 0 => 1
  | j + 1 => isoCoeffRat j * ((2 * (j : ℚ) + 1) ^ 2 / ((2 * (j : ℚ) + 5) * (2 * (j : ℚ) + 2)))

lemma isoCoeff_zero : isoCoeff 0 = 1 := by
  simp [isoCoeff, pochhammer]

lemma isoCoeff_pos (j : ℕ) : 0 < isoCoeff j := by
  unfold isoCoeff
  have h1 := pochhammer_pos (by norm_num : (0 : ℝ) < 1 / 2) j
  have h5 := pochhammer_pos (by norm_num : (0 : ℝ) < 5 / 2) j
  have hf : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
  positivity

lemma isoCoeff_succ (j : ℕ) :
    isoCoeff (j + 1) =
      isoCoeff j * ((2 * (j : ℝ) + 1) ^ 2 / ((2 * (j : ℝ) + 5) * (2 * (j : ℝ) + 2))) := by
  unfold isoCoeff
  rw [pochhammer_succ, pochhammer_succ, Nat.factorial_succ, Nat.cast_mul]
  have h5 : pochhammer (5 / 2 : ℝ) j ≠ 0 := (pochhammer_pos (by norm_num) j).ne'
  have hf : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have h5j : (5 / 2 : ℝ) + (j : ℝ) ≠ 0 := by positivity
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h25 : 2 * (j : ℝ) + 5 ≠ 0 := by positivity
  have h22 : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp [h5, hf, h5j, hj1, h25, h22]
  ring

lemma isoCoeffRat_cast (j : ℕ) : (isoCoeffRat j : ℝ) = isoCoeff j := by
  induction j with
  | zero => simp [isoCoeffRat, isoCoeff_zero]
  | succ j ih =>
    simp only [isoCoeffRat, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, ih, isoCoeff_succ]

lemma fSeriesTerm_eq (x : ℝ) (j : ℕ) : fSeriesTerm x j = isoCoeff j * x ^ (2 * j) := rfl

/-- Elementary decay bound: `((j + 1/2)(j + 3/2) isoCoeff j)^2 ≤ (9/16) / (2 j + 1)`. -/
lemma isoCoeff_weighted_sq_le (j : ℕ) :
    (((j : ℝ) + 1 / 2) * ((j : ℝ) + 3 / 2) * isoCoeff j) ^ 2 ≤ (9 / 16 : ℝ) / (2 * (j : ℝ) + 1) := by
  induction j with
  | zero => rw [isoCoeff_zero]; norm_num
  | succ j ih =>
    rw [isoCoeff_succ]
    have hstep : (((j + 1 : ℕ) : ℝ) + 1 / 2) * (((j + 1 : ℕ) : ℝ) + 3 / 2) *
        (isoCoeff j * ((2 * (j : ℝ) + 1) ^ 2 / ((2 * (j : ℝ) + 5) * (2 * (j : ℝ) + 2)))) =
        ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) *
          (((j : ℝ) + 1 / 2) * ((j : ℝ) + 3 / 2) * isoCoeff j) := by
      have h25 : 2 * (j : ℝ) + 5 ≠ 0 := by positivity
      have h22 : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
      push_cast; field_simp [h25, h22]; ring
    rw [hstep, mul_pow]
    have hfac : ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) ^ 2 ≤
        (2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 3) := by
      have h1 : 0 < 2 * (j : ℝ) + 2 := by positivity
      have h3 : 0 < 2 * (j : ℝ) + 3 := by positivity
      rw [div_pow, div_le_div_iff₀ (pow_pos h1 2) h3]; nlinarith
    calc ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) ^ 2 *
          (((j : ℝ) + 1 / 2) * ((j : ℝ) + 3 / 2) * isoCoeff j) ^ 2
        ≤ ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 3)) * ((9 / 16 : ℝ) / (2 * (j : ℝ) + 1)) :=
          mul_le_mul hfac ih (sq_nonneg _) (by positivity)
      _ = (9 / 16 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) + 1) := by
          have h21 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
          have h23 : 2 * (j : ℝ) + 3 ≠ 0 := by positivity
          push_cast; field_simp [h21, h23]; ring

lemma isoCoeff_le_inv_sq (j : ℕ) : isoCoeff j ≤ 1 / ((j : ℝ) + 1 / 2) ^ 2 := by
  have hsq := isoCoeff_weighted_sq_le j
  have h1 : (9 / 16 : ℝ) / (2 * (j : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hle : (((j : ℝ) + 1 / 2) * ((j : ℝ) + 3 / 2) * isoCoeff j) ^ 2 ≤ 1 ^ 2 := by linarith
  have hnn : 0 ≤ ((j : ℝ) + 1 / 2) * ((j : ℝ) + 3 / 2) * isoCoeff j := by
    have := isoCoeff_pos j; positivity
  have hlin : ((j : ℝ) + 1 / 2) * ((j : ℝ) + 3 / 2) * isoCoeff j ≤ 1 := by nlinarith
  have hge : ((j : ℝ) + 1 / 2) ^ 2 ≤ ((j : ℝ) + 1 / 2) * ((j : ℝ) + 3 / 2) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have h2 : ((j : ℝ) + 1 / 2) ^ 2 * isoCoeff j ≤ 1 := by nlinarith [isoCoeff_pos j]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

lemma summable_isoCoeff : Summable isoCoeff := by
  have hdom : Summable (fun j : ℕ => (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
  have hdom' : Summable (fun j : ℕ => (4 : ℝ) * (1 / ((j : ℝ) + 1) ^ 2)) := by
    simpa [Nat.cast_add, Nat.cast_one] using hdom.mul_left 4
  refine Summable.of_nonneg_of_le (fun j => (isoCoeff_pos j).le) (fun j => ?_) hdom'
  have h1 := isoCoeff_le_inv_sq j
  have hcmp : ((j : ℝ) + 1) ^ 2 ≤ 4 * ((j : ℝ) + 1 / 2) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hdiv : 1 / ((j : ℝ) + 1 / 2) ^ 2 ≤ 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  exact le_trans h1 hdiv

lemma summable_fSeriesTerm {x : ℝ} (hx : |x| ≤ 1) : Summable (fSeriesTerm x) := by
  refine Summable.of_norm_bounded summable_isoCoeff (fun j => ?_)
  rw [fSeriesTerm_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (isoCoeff_pos j), abs_pow]
  have hpow : |x| ^ (2 * j) ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  nlinarith [isoCoeff_pos j]

/-- Helper splitting `u^{-1/2} (1 - u) u^j = u^{j - 1/2} - u^{j + 1/2}` on `u > 0`. -/
lemma rpow_beta_split (j : ℕ) {u : ℝ} (hu : 0 < u) :
    u ^ (-(1 / 2 : ℝ)) * (1 - u) * u ^ j = u ^ ((j : ℝ) - 1 / 2) - u ^ ((j : ℝ) + 1 / 2) := by
  have h1 : u ^ (-(1 / 2 : ℝ)) * u ^ (j : ℝ) = u ^ ((j : ℝ) - 1 / 2) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  have h2 : u ^ (-(1 / 2 : ℝ)) * u * u ^ (j : ℝ) = u ^ ((j : ℝ) + 1 / 2) := by
    calc u ^ (-(1 / 2 : ℝ)) * u * u ^ (j : ℝ)
        = u ^ (-(1 / 2 : ℝ)) * u ^ (1 : ℝ) * u ^ (j : ℝ) := by rw [Real.rpow_one]
      _ = u ^ (-(1 / 2 : ℝ) + 1) * u ^ (j : ℝ) := by rw [← Real.rpow_add hu]
      _ = u ^ (-(1 / 2 : ℝ) + 1 + (j : ℝ)) := by rw [← Real.rpow_add hu]
      _ = u ^ ((j : ℝ) + 1 / 2) := by congr 1; ring
  rw [show u ^ j = u ^ (j : ℝ) from (Real.rpow_natCast u j).symm]
  linear_combination h1 - h2

/-- Exact Beta(1/2, 2) moment: `∫_0^1 (3/4) u^{-1/2} (1 - u) u^j du = (1/2)_j / (5/2)_j`. -/
lemma betaDensity_moment (j : ℕ) :
    ∫ u in (0 : ℝ)..1, betaDensity u * u ^ j =
      pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j := by
  rw [pochhammer_half_div_five_halves]
  have hcongr : ∫ u in (0 : ℝ)..1, betaDensity u * u ^ j =
      ∫ u in (0 : ℝ)..1, (3 / 4 : ℝ) * (u ^ ((j : ℝ) - 1 / 2) - u ^ ((j : ℝ) + 1 / 2)) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu
    unfold betaDensity
    rw [mul_assoc, mul_assoc, ← mul_assoc (u ^ (-(1 / 2 : ℝ))), rpow_beta_split j hu.1]
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun u : ℝ => u ^ ((j : ℝ) - 1 / 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hint2 : IntervalIntegrable (fun u : ℝ => u ^ ((j : ℝ) + 1 / 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [intervalIntegral.integral_sub hint1 hint2,
    integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) j])),
    integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) j]))]
  have h01 : (0 : ℝ) ^ ((j : ℝ) - 1 / 2 + 1) = 0 :=
    Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h02 : (0 : ℝ) ^ ((j : ℝ) + 1 / 2 + 1) = 0 :=
    Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [Real.one_rpow, Real.one_rpow, h01, h02, sub_zero]
  have hd1 : (j : ℝ) - 1 / 2 + 1 = (2 * (j : ℝ) + 1) / 2 := by ring
  have hd2 : (j : ℝ) + 1 / 2 + 1 = (2 * (j : ℝ) + 3) / 2 := by ring
  have h21 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have h23 : 2 * (j : ℝ) + 3 ≠ 0 := by positivity
  rw [hd1, hd2]
  field_simp [h21, h23]
  ring

lemma betaDensity_integral_one : ∫ u in (0 : ℝ)..1, betaDensity u = 1 := by
  have h := betaDensity_moment 0
  simpa [pochhammer] using h

/-! ## Machin's Formula for `π` (13-Digit Enclosure) and Exact `B_2` Bracket -/

/-- Exact rational alternating bounds for `arctan(x)` on `x ≥ 0` via `∫_0^x 1/(1+t²) dt`. -/
lemma arctan_between_alternating {x : ℝ} (hx0 : 0 ≤ x) (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤
      Real.arctan x ∧
    Real.arctan x ≤
      (∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) := by
  have hgeo : ∀ (N : ℕ) (t : ℝ),
      (1 : ℝ) / (1 + t ^ 2) - ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * t ^ (2 * i) =
        (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) := by
    intro N t
    have hne : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    rw [sub_eq_iff_eq_add]
    have hsum : (∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * t ^ (2 * i)) * (1 + t ^ 2) =
        1 - (-1 : ℝ) ^ N * t ^ (2 * N) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ, pow_mul, pow_succ, pow_mul]; ring
    field_simp [hne]; linarith [hsum]
  have hint_term : ∀ N : ℕ,
      ∫ t in (0 : ℝ)..x, ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * t ^ (2 * i) =
        ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
    intro N
    have h1 : ∀ i : ℕ, IntervalIntegrable (fun t : ℝ => (-1 : ℝ) ^ i * t ^ (2 * i)) volume 0 x :=
      fun i => (continuous_const.mul (continuous_pow (2 * i))).intervalIntegrable 0 x
    rw [intervalIntegral.integral_finsetSum (fun i _ => h1 i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast; ring
  have hint_atan : ∫ t in (0 : ℝ)..x, (1 : ℝ) / (1 + t ^ 2) = Real.arctan x := by
    simp [one_div]
  have hint_lhs : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) volume 0 x :=
    (continuous_const.div (continuous_const.add (continuous_pow 2))
      (fun t => ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))).intervalIntegrable 0 x
  have hint_poly : ∀ N : ℕ,
      IntervalIntegrable (fun t : ℝ => ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * t ^ (2 * i)) volume 0 x :=
    fun N => (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow (2 * i))).intervalIntegrable 0 x
  constructor
  · have hdiff : Real.arctan x -
        (∑ i ∈ Finset.range (2 * m), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) =
        ∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ (2 * m) * t ^ (2 * (2 * m)) / (1 + t ^ 2) := by
      rw [← hint_atan, ← hint_term (2 * m), ← intervalIntegral.integral_sub hint_lhs (hint_poly (2 * m))]
      exact intervalIntegral.integral_congr fun t _ => hgeo (2 * m) t
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ (2 * m) * t ^ (2 * (2 * m)) / (1 + t ^ 2) := by
      refine intervalIntegral.integral_nonneg hx0 fun t _ => ?_
      have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      have hpow : 0 ≤ t ^ (2 * (2 * m)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) _
      rw [heven, one_mul]
      exact div_nonneg hpow (by positivity)
    linarith
  · have hdiff : (∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) -
        Real.arctan x =
        ∫ t in (0 : ℝ)..x, t ^ (2 * (2 * m + 1)) / (1 + t ^ 2) := by
      rw [← hint_atan, ← hint_term (2 * m + 1), ← intervalIntegral.integral_sub (hint_poly (2 * m + 1)) hint_lhs]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have h := hgeo (2 * m + 1) t
      have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd, neg_one_mul, neg_div] at h
      linarith
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, t ^ (2 * (2 * m + 1)) / (1 + t ^ 2) := by
      refine intervalIntegral.integral_nonneg hx0 fun t _ => ?_
      have hpow : 0 ≤ t ^ (2 * (2 * m + 1)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) _
      exact div_nonneg hpow (by positivity)
    linarith

/-- Machin's formula: `π = 16 arctan(1/5) - 4 arctan(1/239)`. -/
lemma machin_pi : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have h1 : Real.arctan (1 / 5 : ℝ) + Real.arctan (1 / 5 : ℝ) = Real.arctan (5 / 12 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h2 : Real.arctan (5 / 12 : ℝ) + Real.arctan (5 / 12 : ℝ) = Real.arctan (120 / 119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h3 : Real.arctan (120 / 119 : ℝ) + Real.arctan (-1 / 239 : ℝ) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h4 : Real.arctan (-1 / 239 : ℝ) = -Real.arctan (1 / 239 : ℝ) := by
    rw [show (-1 / 239 : ℝ) = -(1 / 239 : ℝ) by ring, Real.arctan_neg]
  rw [h4, Real.arctan_one] at h3
  linarith

/-- 13-digit certified rational enclosure of `π` via Machin's formula. -/
lemma pi_bounds_d13 :
    (31415926535897 : ℝ) / 10 ^ 13 < Real.pi ∧ Real.pi < (31415926535898 : ℝ) / 10 ^ 13 := by
  have ha := arctan_between_alternating (x := (1 / 5 : ℝ)) (by norm_num) 5
  have hb := arctan_between_alternating (x := (1 / 239 : ℝ)) (by norm_num) 2
  have ha_lo : (19739555984987 : ℝ) / 10 ^ 14 < Real.arctan (1 / 5 : ℝ) := by
    have h := ha.1; norm_num [Finset.sum_range_succ] at h; linarith
  have ha_hi : Real.arctan (1 / 5 : ℝ) < (19739555984989 : ℝ) / 10 ^ 14 := by
    have h := ha.2; norm_num [Finset.sum_range_succ] at h; linarith
  have hb_lo : (4184076002074 : ℝ) / 10 ^ 15 < Real.arctan (1 / 239 : ℝ) := by
    have h := hb.1; norm_num [Finset.sum_range_succ] at h; linarith
  have hb_hi : Real.arctan (1 / 239 : ℝ) < (4184076002075 : ℝ) / 10 ^ 15 := by
    have h := hb.2; norm_num [Finset.sum_range_succ] at h; linarith
  rw [machin_pi]
  constructor <;> linarith

lemma cConst_gt : (282 / 1000 : ℝ) < cConst := by
  unfold cConst
  have hpi := pi_bounds_d13.2
  rw [lt_div_iff₀ (by positivity : 0 < 9 * Real.pi)]
  linarith

/-- Exact 11-digit enclosure of `log 2` via `log 2 = ∫_0^{1/3} 2 / (1 - t²) dt`. -/
lemma log_two_bounds_d11 :
    (69314718055 : ℝ) / 10 ^ 11 < Real.log 2 ∧ Real.log 2 < (69314718057 : ℝ) / 10 ^ 11 := by
  have hint_log : ∫ t in (0 : ℝ)..(1 / 3 : ℝ), (2 : ℝ) / (1 - t ^ 2) = Real.log 2 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 3 : ℝ),
        HasDerivAt (fun s : ℝ => Real.log (1 + s) - Real.log (1 - s)) ((2 : ℝ) / (1 - t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
      have h1p : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
      have h1m : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        have h := ((hasDerivAt_id t).const_add (1 : ℝ)).log h1p
        simpa [one_div] using h
      have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        have h := ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1m
        simpa [neg_div] using h
      convert hd1.sub hd2 using 1
      have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [h1p, h1m, hsq]; ring
    have hcont : IntervalIntegrable (fun t : ℝ => (2 : ℝ) / (1 - t ^ 2)) volume 0 (1 / 3) := by
      refine ContinuousOn.intervalIntegrable (fun t ht => ?_)
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
      exact continuousAt_const.continuousWithinAt.div
        (continuousAt_const.sub ((continuous_pow 2).continuousAt)).continuousWithinAt
        (by nlinarith [ht.1, ht.2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
    have hval : Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    simp only [add_zero, sub_zero, Real.log_one, sub_self, sub_zero]
    exact hval
  have hgeo : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3 : ℝ),
      (2 : ℝ) * (∑ n ∈ Finset.range 11, t ^ (2 * n)) ≤ (2 : ℝ) / (1 - t ^ 2) ∧
      (2 : ℝ) / (1 - t ^ 2) ≤ (2 : ℝ) * (∑ n ∈ Finset.range 11, t ^ (2 * n)) +
        (9 / 4 : ℝ) * t ^ 22 := by
    intro t ht
    have h1m : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsum : (∑ n ∈ Finset.range 11, t ^ (2 * n)) * (1 - t ^ 2) = 1 - t ^ 22 := by
      have : ∀ N : ℕ, (∑ n ∈ Finset.range N, t ^ (2 * n)) * (1 - t ^ 2) = 1 - t ^ (2 * N) := by
        intro N; induction N with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_mul, pow_succ, pow_mul]; ring
      exact this 11
    have hrem : (2 : ℝ) / (1 - t ^ 2) - (2 : ℝ) * (∑ n ∈ Finset.range 11, t ^ (2 * n)) =
        2 * t ^ 22 / (1 - t ^ 2) := by
      field_simp [h1m.ne']; linarith [hsum]
    have ht22_nn : 0 ≤ t ^ 22 := pow_nonneg ht.1 22
    have h1m_ge : (8 / 9 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    constructor
    · have : 0 ≤ 2 * t ^ 22 / (1 - t ^ 2) := by positivity
      linarith
    · have : 2 * t ^ 22 / (1 - t ^ 2) ≤ (9 / 4 : ℝ) * t ^ 22 := by
        rw [div_le_iff₀ h1m]; nlinarith
      linarith
  have hint_poly : ∫ t in (0 : ℝ)..(1 / 3 : ℝ), (2 : ℝ) * (∑ n ∈ Finset.range 11, t ^ (2 * n)) =
      ∑ n ∈ Finset.range 11, (2 : ℝ) * (1 / 3 : ℝ) ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun n _ => (continuous_pow (2 * n)).intervalIntegrable _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]; push_cast; ring
  have hint_tail : ∫ t in (0 : ℝ)..(1 / 3 : ℝ), (9 / 4 : ℝ) * t ^ 22 =
      (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ 23 / 23) := by
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num), sub_zero]; norm_num
  have hcont_l : IntervalIntegrable (fun t : ℝ => (2 : ℝ) / (1 - t ^ 2)) volume 0 (1 / 3) := by
    refine ContinuousOn.intervalIntegrable (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
    exact continuousAt_const.continuousWithinAt.div
      (continuousAt_const.sub ((continuous_pow 2).continuousAt)).continuousWithinAt (by nlinarith [ht.1, ht.2])
  have hcont_p : IntervalIntegrable (fun t : ℝ => (2 : ℝ) * ∑ n ∈ Finset.range 11, t ^ (2 * n)) volume 0 (1 / 3) :=
    (continuous_const.mul (continuous_finsetSum _ fun n _ => continuous_pow (2 * n))).intervalIntegrable _ _
  have hcont_t : IntervalIntegrable (fun t : ℝ => (9 / 4 : ℝ) * t ^ 22) volume 0 (1 / 3) :=
    (continuous_const.mul (continuous_pow 22)).intervalIntegrable _ _
  have hlo : (∑ n ∈ Finset.range 11, (2 : ℝ) * (1 / 3 : ℝ) ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) ≤ Real.log 2 := by
    rw [← hint_poly, ← hint_log]
    exact intervalIntegral.integral_mono_on (by norm_num) hcont_p hcont_l fun t ht => (hgeo t ht).1
  have hhi : Real.log 2 ≤
      (∑ n ∈ Finset.range 11, (2 : ℝ) * (1 / 3 : ℝ) ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) +
        (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ 23 / 23) := by
    rw [← hint_log, ← hint_poly, ← hint_tail, ← intervalIntegral.integral_add hcont_p hcont_t]
    exact intervalIntegral.integral_mono_on (by norm_num) hcont_l (hcont_p.add hcont_t) fun t ht => (hgeo t ht).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor <;> linarith

/-- Exact 10-digit enclosure of `B_2 = 1 - (1/2) log 2` (and hence `0.653 < B_2 < 0.654`). -/
lemma B2_bounds_exact :
    (6534264097 : ℝ) / 10 ^ 10 < B2 ∧ B2 < (6534264098 : ℝ) / 10 ^ 10 := by
  unfold B2
  have ⟨hlo, hhi⟩ := log_two_bounds_d11
  constructor <;> linarith

/-! ## Closed Form and Power Series of `hIntegral` and `fIso` -/

lemma hIntegral_zero : hIntegral 0 = 4 / (3 * Real.pi) := by
  unfold hIntegral
  have hcongr : ∫ u in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - 0 * u) =
      ∫ u in (0 : ℝ)..1, (u ^ (-(1 / 2 : ℝ)) - u ^ (1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu
    have h := rpow_beta_split 0 hu.1
    simpa using h
  rw [hcongr, intervalIntegral.integral_sub
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)),
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num)),
    Real.one_rpow, Real.one_rpow, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
  ring

/-- Substitution `u = t^2` transforms `hIntegral s` into `(2 / π) ∫_0^1 (1 - t²) / √(1 - s t²) dt`. -/
lemma hIntegral_eq_sub_sq {s : ℝ} (_hs0 : 0 ≤ s) (_hs1 : s ≤ 1) :
    hIntegral s = (2 / Real.pi) * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) / Real.sqrt (1 - s * t ^ 2) := by
  unfold hIntegral
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have himg : (fun t : ℝ => t ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨pow_pos ht0 2, by nlinarith⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu0.le hu1
  have hinj : Set.InjOn (fun t : ℝ => t ^ 2) (Set.Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha.1.le
    have hb0 : 0 ≤ b := hb.1.le
    nlinarith [sq_nonneg (a - b)]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * t) (Set.Ioo 0 1) t := by
    intro t _
    have h := (hasDerivAt_pow 2 t).hasDerivWithinAt (s := Set.Ioo (0 : ℝ) 1)
    simpa using h
  conv_lhs => rw [← himg]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1,
      |2 * t| • ((t ^ 2) ^ (-(1 / 2 : ℝ)) * (1 - t ^ 2) / Real.sqrt (1 - s * t ^ 2)) =
      ∫ t in Set.Ioo (0 : ℝ) 1, 2 * ((1 - t ^ 2) / Real.sqrt (1 - s * t ^ 2)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    have ht_pos : 0 < t := ht.1
    rw [smul_eq_mul, abs_of_pos (by linarith : 0 < 2 * t)]
    have hrp : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
      rw [show (t ^ 2) = t ^ (2 : ℝ) from (Real.rpow_natCast t 2).symm,
        ← Real.rpow_mul ht_pos.le]
      norm_num
      exact Real.rpow_neg_one t
    rw [hrp]
    field_simp [ht_pos.ne']
  rw [hcongr, MeasureTheory.integral_const_mul]
  ring

/-- Exact closed-form evaluation of `hIntegral s` for `0 < s ≤ 1`:
    `h(s) = ((2s - 1) arcsin(√s) / √s + √(1 - s)) / (π s)`. -/
lemma hIntegral_closed_form {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    hIntegral s =
      ((2 * s - 1) * Real.arcsin (Real.sqrt s) / Real.sqrt s + Real.sqrt (1 - s)) /
        (Real.pi * s) := by
  rw [hIntegral_eq_sub_sq hs0.le hs1]
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hsq_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  let F : ℝ → ℝ := fun t =>
    ((2 * s - 1) / (2 * s * Real.sqrt s)) * Real.arcsin (Real.sqrt s * t) +
      (t / (2 * s)) * Real.sqrt (1 - s * t ^ 2)
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.mul
        (Real.continuous_arcsin.comp (continuous_const.mul continuous_id)).continuousOn
    · exact (continuousOn_id.div_const _).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).continuousOn
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F ((1 - t ^ 2) / Real.sqrt (1 - s * t ^ 2)) t := by
    intro t ht
    have h1m_pos : 0 < 1 - s * t ^ 2 := by
      have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt (1 - s * t ^ 2) := Real.sqrt_pos.mpr h1m_pos
    have harg_lt1 : Real.sqrt s * t < 1 := by
      have h1 : Real.sqrt s ≤ 1 := by
        calc Real.sqrt s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hs1
          _ = 1 := Real.sqrt_one
      nlinarith [ht.1, ht.2]
    have harg_gt : -1 < Real.sqrt s * t := by nlinarith [ht.1, hsq_pos]
    have h1_d : HasDerivAt (fun x : ℝ => Real.arcsin (Real.sqrt s * x))
        (Real.sqrt s / Real.sqrt (1 - s * t ^ 2)) t := by
      have hmul_d : HasDerivAt (fun x : ℝ => Real.sqrt s * x) (Real.sqrt s) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.sqrt s)
      have hd := (Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp t hmul_d
      change HasDerivAt (Real.arcsin ∘ fun x : ℝ => Real.sqrt s * x) _ t
      convert hd using 1
      have hmul : (Real.sqrt s * t) ^ 2 = s * t ^ 2 := by rw [mul_pow, hsq_sq]
      rw [hmul]; ring
    have h2_d : HasDerivAt (fun x : ℝ => Real.sqrt (1 - s * x ^ 2))
        (-s * t / Real.sqrt (1 - s * t ^ 2)) t := by
      have hinner : HasDerivAt (fun x : ℝ => 1 - s * x ^ 2) (-2 * s * t) t := by
        have h1 := ((hasDerivAt_pow 2 t).const_mul s).const_sub (1 : ℝ)
        convert h1 using 1; ring
      have hd_rpow := hinner.rpow_const (p := (1 / 2 : ℝ)) (Or.inl h1m_pos.ne')
      have heq_f : (fun x : ℝ => Real.sqrt (1 - s * x ^ 2)) =
          fun x : ℝ => (1 - s * x ^ 2) ^ (1 / 2 : ℝ) := by
        funext x; exact Real.sqrt_eq_rpow _
      rw [heq_f]
      convert hd_rpow using 1
      have hrp : (1 - s * t ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 - s * t ^ 2))⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1m_pos.le,
          ← Real.sqrt_eq_rpow]
      rw [hrp]; ring
    have hprod_d : HasDerivAt (fun x : ℝ => (x / (2 * s)) * Real.sqrt (1 - s * x ^ 2))
        ((1 / (2 * s)) * Real.sqrt (1 - s * t ^ 2) +
          (t / (2 * s)) * (-s * t / Real.sqrt (1 - s * t ^ 2))) t := by
      have hlin : HasDerivAt (fun x : ℝ => x / (2 * s)) (1 / (2 * s)) t :=
        (hasDerivAt_id t).div_const (2 * s)
      exact hlin.fun_mul h2_d
    have htot := (h1_d.const_mul ((2 * s - 1) / (2 * s * Real.sqrt s))).add hprod_d
    convert htot using 1
    have hsq_eq : Real.sqrt (1 - s * t ^ 2) ^ 2 = 1 - s * t ^ 2 := Real.sq_sqrt h1m_pos.le
    have hsq_eq' : Real.sqrt (1 - t ^ 2 * s) ^ 2 = 1 - t ^ 2 * s := by rw [mul_comm]; exact hsq_eq
    field_simp [hs0.ne', hsq_pos.ne', hsqrt_pos.ne']
    ring_nf
    rw [hsq_eq']
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) / Real.sqrt (1 - s * t ^ 2)) volume 0 1 := by
    have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ‖(1 - t ^ 2) / Real.sqrt (1 - s * t ^ 2)‖ ≤ 2 := by
      intro t ht
      have h1m_ge : 1 - t ^ 2 ≤ 1 - s * t ^ 2 := by nlinarith [ht.1, ht.2, hs1]
      have h1m_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hsq_ge : Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (1 - s * t ^ 2) := Real.sqrt_le_sqrt h1m_ge
      have hval_nn : 0 ≤ (1 - t ^ 2) / Real.sqrt (1 - s * t ^ 2) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hval_nn]
      calc (1 - t ^ 2) / Real.sqrt (1 - s * t ^ 2)
          ≤ (1 - t ^ 2) / Real.sqrt (1 - t ^ 2) :=
            div_le_div_of_nonneg_left h1m_pos.le (Real.sqrt_pos.mpr h1m_pos) hsq_ge
        _ = Real.sqrt (1 - t ^ 2) := by
            rw [div_eq_iff (Real.sqrt_pos.mpr h1m_pos).ne', Real.mul_self_sqrt h1m_pos.le]
        _ ≤ 1 := by
            calc Real.sqrt (1 - t ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
              _ = 1 := Real.sqrt_one
        _ ≤ 2 := by norm_num
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 2 ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      intro t ht
      exact (continuousAt_const.sub ((continuous_pow 2).continuousAt)).continuousWithinAt.div
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).continuousAt.continuousWithinAt
        (Real.sqrt_pos.mpr (by
          have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
          have hst : s * t ^ 2 ≤ t ^ 2 := mul_le_of_le_one_left (sq_nonneg t) hs1
          linarith)).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hbound t ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint
  rw [hftc]
  dsimp only [F]
  simp only [mul_one, mul_zero, Real.arcsin_zero, zero_div, zero_mul, add_zero, sub_zero, one_pow]
  field_simp [hs0.ne', hsq_pos.ne', Real.pi_ne_zero]

lemma hIntegral_one : hIntegral 1 = 1 / 2 := by
  rw [hIntegral_closed_form zero_lt_one le_rfl]
  simp [Real.arcsin_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- Universal negative binomial series for every `a > 0` and `0 ≤ x < 1`:
    `∑' j, ((a)_j / j!) x^j = (1 - x)^(-a)`. Proved directly via FTC on `(1 - x)^a S_N(x)`. -/
lemma hasSum_pochhammer_inv_rpow {a : ℝ} (ha : 0 < a) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun j : ℕ => (pochhammer a j / (Nat.factorial j : ℝ)) * x ^ j)
      ((1 - x) ^ (-a)) := by
  have hterm_nn : ∀ j : ℕ, 0 ≤ (pochhammer a j / (Nat.factorial j : ℝ)) * x ^ j := by
    intro j
    have hp := pochhammer_pos ha j
    have hf : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
    positivity
  have hrem_eq : ∀ (N : ℕ), 1 ≤ N →
      1 - (1 - x) ^ a * (∑ j ∈ Finset.range N, (pochhammer a j / (Nat.factorial j : ℝ)) * x ^ j) =
      (pochhammer a N / (Nat.factorial (N - 1) : ℝ)) *
        ∫ t in (0 : ℝ)..x, (1 - t) ^ (a - 1) * t ^ (N - 1) := by
    intro N hN
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
    let S : ℝ → ℝ := fun t => ∑ j ∈ Finset.range (M + 1), (pochhammer a j / (Nat.factorial j : ℝ)) * t ^ j
    let F : ℝ → ℝ := fun t => (1 - t) ^ a * S t
    have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt F (-(pochhammer a (M + 1) / (Nat.factorial M : ℝ)) * (1 - t) ^ (a - 1) * t ^ M) t := by
      intro t ht
      rw [Set.uIcc_of_le hx0] at ht
      have h1mt : 0 < 1 - t := by linarith [ht.2, hx1]
      have hd_pow : HasDerivAt (fun s : ℝ => (1 - s) ^ a) (-a * (1 - t) ^ (a - 1)) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        convert h1.rpow_const (p := a) (Or.inl h1mt.ne') using 1; ring
      have hd_S : HasDerivAt S
          (∑ j ∈ Finset.range (M + 1), (pochhammer a j / (Nat.factorial j : ℝ)) * ((j : ℝ) * t ^ (j - 1))) t := by
        refine HasDerivAt.fun_sum (fun j _ => ?_)
        exact (hasDerivAt_pow j t).const_mul _
      have hd_F := hd_pow.mul hd_S
      convert hd_F using 1
      have hpow_split : (1 - t) ^ a = (1 - t) ^ (a - 1) * (1 - t) := by
        calc (1 - t) ^ a = (1 - t) ^ ((a - 1) + 1) := by congr 1; ring
          _ = (1 - t) ^ (a - 1) * (1 - t) ^ (1 : ℝ) := Real.rpow_add h1mt _ _
          _ = (1 - t) ^ (a - 1) * (1 - t) := by rw [Real.rpow_one]
      rw [hpow_split]
      have halg_gen : ∀ K : ℕ, (1 - t) * (∑ j ∈ Finset.range (K + 1),
            (pochhammer a j / (Nat.factorial j : ℝ)) * ((j : ℝ) * t ^ (j - 1))) -
          a * (∑ j ∈ Finset.range (K + 1), (pochhammer a j / (Nat.factorial j : ℝ)) * t ^ j) =
          -(pochhammer a (K + 1) / (Nat.factorial K : ℝ)) * t ^ K := by
        intro K
        induction K with
        | zero => simp [pochhammer_zero, pochhammer_succ]
        | succ k ih =>
          rw [Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k + 1), mul_add, mul_add]
          have hsub : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
          rw [hsub]
          have hstep :
              (1 - t) * (pochhammer a (k + 1) / (Nat.factorial (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * t ^ k)) -
              a * (pochhammer a (k + 1) / (Nat.factorial (k + 1) : ℝ) * t ^ (k + 1)) -
              (pochhammer a (k + 1) / (Nat.factorial k : ℝ)) * t ^ k =
              -(pochhammer a (k + 1 + 1) / (Nat.factorial (k + 1) : ℝ)) * t ^ (k + 1) := by
            rw [pochhammer_succ a (k + 1), Nat.factorial_succ k]
            have hfk : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
            have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast; field_simp [hfk, hk1]; ring
          linarith
      have halg := halg_gen M
      dsimp only [S]
      calc -(pochhammer a (M + 1) / (Nat.factorial M : ℝ)) * (1 - t) ^ (a - 1) * t ^ M
          = (1 - t) ^ (a - 1) * (-(pochhammer a (M + 1) / (Nat.factorial M : ℝ)) * t ^ M) := by ring
        _ = (1 - t) ^ (a - 1) *
            ((1 - t) * (∑ j ∈ Finset.range (M + 1), (pochhammer a j / (Nat.factorial j : ℝ)) * ((j : ℝ) * t ^ (j - 1))) -
              a * (∑ j ∈ Finset.range (M + 1), (pochhammer a j / (Nat.factorial j : ℝ)) * t ^ j)) := by
            rw [← halg]
        _ = -a * (1 - t) ^ (a - 1) * (∑ j ∈ Finset.range (M + 1), (pochhammer a j / (Nat.factorial j : ℝ)) * t ^ j) +
            (1 - t) ^ (a - 1) * (1 - t) *
              (∑ j ∈ Finset.range (M + 1), (pochhammer a j / (Nat.factorial j : ℝ)) * ((j : ℝ) * t ^ (j - 1))) := by
            ring
    have hcont : IntervalIntegrable
        (fun t : ℝ => -(pochhammer a (M + 1) / (Nat.factorial M : ℝ)) * (1 - t) ^ (a - 1) * t ^ M)
        volume 0 x := by
      refine ContinuousOn.intervalIntegrable (fun t ht => ?_)
      rw [Set.uIcc_of_le hx0] at ht
      have h1mt : 0 < 1 - t := by linarith [ht.2, hx1]
      have h1 : ContinuousAt (fun s : ℝ => (1 - s) ^ (a - 1)) t :=
        (continuousAt_const.sub continuousAt_id).rpow continuousAt_const (Or.inl h1mt.ne')
      exact ((continuousAt_const.mul h1).mul ((continuous_pow M).continuousAt)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont
    have hF0 : F 0 = 1 := by simp [F, S, Finset.sum_range_succ', pochhammer_zero]
    rw [hF0] at hftc
    have hmul_int : ∫ t in (0 : ℝ)..x,
        -(pochhammer a (M + 1) / (Nat.factorial M : ℝ)) * (1 - t) ^ (a - 1) * t ^ M =
        -(pochhammer a (M + 1) / (Nat.factorial M : ℝ)) *
          ∫ t in (0 : ℝ)..x, (1 - t) ^ (a - 1) * t ^ M := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [hmul_int] at hftc
    simp only [Nat.add_sub_cancel]
    dsimp only [F, S] at hftc
    linarith
  have hterm_tendsto : Tendsto (fun N : ℕ => (pochhammer a N / (Nat.factorial N : ℝ)) * x ^ N)
      atTop (nhds 0) := by
    set r : ℝ := (1 + x) / 2 with hr_def
    have hr0 : 0 ≤ r := by rw [hr_def]; linarith
    have hr1 : r < 1 := by rw [hr_def]; linarith
    obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * a * x / (1 - x) + 1)
    have hratio : ∀ N : ℕ, N0 ≤ N →
        (pochhammer a (N + 1) / (Nat.factorial (N + 1) : ℝ)) * x ^ (N + 1) ≤
          r * ((pochhammer a N / (Nat.factorial N : ℝ)) * x ^ N) := by
      intro N hN
      have hstep : (pochhammer a (N + 1) / (Nat.factorial (N + 1) : ℝ)) * x ^ (N + 1) =
          ((a + (N : ℝ)) / ((N : ℝ) + 1) * x) *
            ((pochhammer a N / (Nat.factorial N : ℝ)) * x ^ N) := by
        rw [pochhammer_succ, Nat.factorial_succ, pow_succ, Nat.cast_mul]
        have hf : (Nat.factorial N : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
        have hn1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hf, hn1]
      rw [hstep]
      have hfac : (a + (N : ℝ)) / ((N : ℝ) + 1) * x ≤ r := by
        have h1mx : 0 < 1 - x := by linarith
        have hN_ge : 2 * a * x / (1 - x) + 1 < (N : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr hN)
        have hax : 2 * a * x < ((N : ℝ) - 1) * (1 - x) := (div_lt_iff₀ h1mx).mp (by linarith)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), hr_def]
        nlinarith
      exact mul_le_mul_of_nonneg_right hfac (hterm_nn N)
    have hgeom : ∀ k : ℕ,
        (pochhammer a (k + N0) / (Nat.factorial (k + N0) : ℝ)) * x ^ (k + N0) ≤
          ((pochhammer a N0 / (Nat.factorial N0 : ℝ)) * x ^ N0) * r ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show (k + 1) + N0 = (k + N0) + 1 by omega]
        calc (pochhammer a (k + N0 + 1) / (Nat.factorial (k + N0 + 1) : ℝ)) * x ^ (k + N0 + 1)
            ≤ r * ((pochhammer a (k + N0) / (Nat.factorial (k + N0) : ℝ)) * x ^ (k + N0)) :=
              hratio (k + N0) (Nat.le_add_left N0 k)
          _ ≤ r * (((pochhammer a N0 / (Nat.factorial N0 : ℝ)) * x ^ N0) * r ^ k) :=
              mul_le_mul_of_nonneg_left ih hr0
          _ = ((pochhammer a N0 / (Nat.factorial N0 : ℝ)) * x ^ N0) * r ^ (k + 1) := by
              rw [pow_succ]; ring
    have h0 : Tendsto (fun k : ℕ => ((pochhammer a N0 / (Nat.factorial N0 : ℝ)) * x ^ N0) * r ^ k)
        atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul _
    rw [← tendsto_add_atTop_iff_nat N0]
    exact squeeze_zero (fun k => hterm_nn (k + N0)) hgeom h0
  let C : ℝ := max 1 ((1 - x) ^ (a - 1))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hrem_bound : ∀ N : ℕ, 1 ≤ N →
      0 ≤ 1 - (1 - x) ^ a * (∑ j ∈ Finset.range N, (pochhammer a j / (Nat.factorial j : ℝ)) * x ^ j) ∧
      1 - (1 - x) ^ a * (∑ j ∈ Finset.range N, (pochhammer a j / (Nat.factorial j : ℝ)) * x ^ j) ≤
        C * ((pochhammer a N / (Nat.factorial N : ℝ)) * x ^ N) := by
    intro N hN
    rw [hrem_eq N hN]
    have hp := pochhammer_pos ha N
    have hf1 : (0 : ℝ) < (Nat.factorial (N - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (N - 1)
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..x, (1 - t) ^ (a - 1) * t ^ (N - 1) := by
      refine intervalIntegral.integral_nonneg hx0 fun t ht => ?_
      exact mul_nonneg (Real.rpow_nonneg (by linarith [ht.2, hx1]) _) (pow_nonneg ht.1 _)
    have hint_le : ∫ t in (0 : ℝ)..x, (1 - t) ^ (a - 1) * t ^ (N - 1) ≤ C * (x ^ N / (N : ℝ)) := by
      have hpow_int : ∫ t in (0 : ℝ)..x, C * t ^ (N - 1) = C * (x ^ N / (N : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
        have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
        have hN1_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN1
        rw [hN1, hN1_cast]
      rw [← hpow_int]
      refine intervalIntegral.integral_mono_on hx0 ?_ ?_ (fun t ht => ?_)
      · refine ContinuousOn.intervalIntegrable (fun t ht => ?_)
        rw [Set.uIcc_of_le hx0] at ht
        have h1mt : 0 < 1 - t := by linarith [ht.2, hx1]
        have h1 : ContinuousAt (fun s : ℝ => (1 - s) ^ (a - 1)) t :=
          (continuousAt_const.sub continuousAt_id).rpow continuousAt_const (Or.inl h1mt.ne')
        exact (h1.mul ((continuous_pow (N - 1)).continuousAt)).continuousWithinAt
      · exact (continuous_const.mul (continuous_pow (N - 1))).intervalIntegrable _ _
      · have h1mt_pos : 0 < 1 - t := by linarith [ht.2, hx1]
        have h1mx_pos : 0 < 1 - x := by linarith
        have h1mt_le : (1 - t) ^ (a - 1) ≤ C := by
          by_cases ha1 : 0 ≤ a - 1
          · exact le_trans (Real.rpow_le_one h1mt_pos.le (by linarith [ht.1]) ha1) (le_max_left _ _)
          · push Not at ha1
            exact le_trans (Real.rpow_le_rpow_of_nonpos h1mx_pos (by linarith [ht.2]) ha1.le)
              (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right h1mt_le (pow_nonneg ht.1 _)
    constructor
    · positivity
    · have hfac_eq : (pochhammer a N / (Nat.factorial (N - 1) : ℝ)) * (C * (x ^ N / (N : ℝ))) =
          C * ((pochhammer a N / (Nat.factorial N : ℝ)) * x ^ N) := by
        have hfacN : (Nat.factorial N : ℝ) = (N : ℝ) * (Nat.factorial (N - 1) : ℝ) := by
          cases N with
          | zero => omega
          | succ k => simp [Nat.factorial_succ]
        rw [hfacN]
        have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        field_simp [hf1.ne', hNne]
      rw [← hfac_eq]
      exact mul_le_mul_of_nonneg_left hint_le (by positivity)
  have h1mx_pos : 0 < 1 - x := by linarith
  have hpow_pos : 0 < (1 - x) ^ a := Real.rpow_pos_of_pos h1mx_pos a
  have hlim_rem : Tendsto
      (fun N : ℕ => 1 - (1 - x) ^ a * (∑ j ∈ Finset.range N, (pochhammer a j / (Nat.factorial j : ℝ)) * x ^ j))
      atTop (nhds 0) := by
    have hupper : Tendsto (fun N : ℕ => C * ((pochhammer a N / (Nat.factorial N : ℝ)) * x ^ N))
        atTop (nhds 0) := by simpa using hterm_tendsto.const_mul C
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop 1] with N hN using (hrem_bound N hN).1
    · filter_upwards [eventually_ge_atTop 1] with N hN using (hrem_bound N hN).2
  have hlim_sum : Tendsto
      (fun N : ℕ => ∑ j ∈ Finset.range N, (pochhammer a j / (Nat.factorial j : ℝ)) * x ^ j)
      atTop (nhds ((1 - x) ^ (-a))) := by
    have h1 : Tendsto (fun N : ℕ => (1 - (1 - (1 - x) ^ a *
        (∑ j ∈ Finset.range N, (pochhammer a j / (Nat.factorial j : ℝ)) * x ^ j))) / (1 - x) ^ a)
        atTop (nhds ((1 - 0) / (1 - x) ^ a)) :=
      (tendsto_const_nhds.sub hlim_rem).div_const ((1 - x) ^ a)
    convert h1 using 1
    · funext N; field_simp [hpow_pos.ne']; ring
    · rw [sub_zero, one_div, Real.rpow_neg h1mx_pos.le]
  exact (hasSum_iff_tendsto_nat_of_nonneg hterm_nn _).mpr hlim_sum

/-- `hIntegral s` equals the convergent positive power series
    `(4 / (3 π)) ∑' j, isoCoeff j * s^j` for all `0 ≤ s ≤ 1`. -/
lemma hIntegral_eq_tsum {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    hIntegral s = (4 / (3 * Real.pi)) * ∑' j : ℕ, isoCoeff j * s ^ j := by
  have hmeas_term : ∀ j : ℕ, Measurable (fun u : ℝ =>
      ENNReal.ofReal ((pochhammer (1 / 2 : ℝ) j / (Nat.factorial j : ℝ)) * s ^ j *
        (u ^ (-(1 / 2 : ℝ)) * (1 - u) * u ^ j))) := by
    intro j; fun_prop
  have hpointwise : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - s * u)) =
      ∑' j : ℕ, ENNReal.ofReal ((pochhammer (1 / 2 : ℝ) j / (Nat.factorial j : ℝ)) * s ^ j *
        (u ^ (-(1 / 2 : ℝ)) * (1 - u) * u ^ j)) := by
    intro u hu
    have hsu0 : 0 ≤ s * u := mul_nonneg hs0 hu.1.le
    have hsu1 : s * u < 1 := by nlinarith [hu.1, hu.2, hs1]
    have hhs := hasSum_pochhammer_inv_rpow (a := (1 / 2 : ℝ)) (by norm_num) hsu0 hsu1
    have hmul := hhs.mul_left (u ^ (-(1 / 2 : ℝ)) * (1 - u))
    have hlhs : u ^ (-(1 / 2 : ℝ)) * (1 - u) * (1 - s * u) ^ (-(1 / 2 : ℝ)) =
        u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - s * u) := by
      rw [Real.rpow_neg (by linarith : 0 ≤ 1 - s * u), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    rw [← hlhs]
    have hterm_eq : ∀ j : ℕ,
        u ^ (-(1 / 2 : ℝ)) * (1 - u) * ((pochhammer (1 / 2 : ℝ) j / (Nat.factorial j : ℝ)) * (s * u) ^ j) =
        (pochhammer (1 / 2 : ℝ) j / (Nat.factorial j : ℝ)) * s ^ j * (u ^ (-(1 / 2 : ℝ)) * (1 - u) * u ^ j) := by
      intro j; rw [mul_pow]; ring
    simp_rw [← hterm_eq]
    have hnn : ∀ j : ℕ, 0 ≤ u ^ (-(1 / 2 : ℝ)) * (1 - u) *
        ((pochhammer (1 / 2 : ℝ) j / (Nat.factorial j : ℝ)) * (s * u) ^ j) := by
      intro j
      have hp := pochhammer_pos (by norm_num : (0 : ℝ) < 1 / 2) j
      have hf : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
      have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
      have hur : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu.1.le _
      positivity
    rw [← hmul.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hmul.summable]
  have hlint_eq :
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - s * u)) =
      ∑' j : ℕ, ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((pochhammer (1 / 2 : ℝ) j / (Nat.factorial j : ℝ)) * s ^ j *
          (u ^ (-(1 / 2 : ℝ)) * (1 - u) * u ^ j)) := by
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hpointwise,
      MeasureTheory.lintegral_tsum (fun j => (hmeas_term j).aemeasurable)]
  have hterm_int : ∀ j : ℕ,
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((pochhammer (1 / 2 : ℝ) j / (Nat.factorial j : ℝ)) * s ^ j *
          (u ^ (-(1 / 2 : ℝ)) * (1 - u) * u ^ j)) =
      ENNReal.ofReal ((4 / 3 : ℝ) * (isoCoeff j * s ^ j)) := by
    intro j
    have hcoeff_nn : 0 ≤ (pochhammer (1 / 2 : ℝ) j / (Nat.factorial j : ℝ)) * s ^ j := by
      have hp := pochhammer_pos (by norm_num : (0 : ℝ) < 1 / 2) j
      have hf : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
      positivity
    have hint_r : ∫ u in Set.Ioo (0 : ℝ) 1,
        (pochhammer (1 / 2 : ℝ) j / (Nat.factorial j : ℝ)) * s ^ j *
          (u ^ (-(1 / 2 : ℝ)) * (1 - u) * u ^ j) =
        (4 / 3 : ℝ) * (isoCoeff j * s ^ j) := by
      rw [MeasureTheory.integral_const_mul]
      have hbm : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (-(1 / 2 : ℝ)) * (1 - u) * u ^ j =
          (4 / 3 : ℝ) * (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) := by
        have h1 := betaDensity_moment j
        rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo] at h1
        have h2 : ∫ u in Set.Ioo (0 : ℝ) 1, betaDensity u * u ^ j =
            (3 / 4 : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (-(1 / 2 : ℝ)) * (1 - u) * u ^ j := by
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
          unfold betaDensity; ring
        rw [h2] at h1; linarith
      rw [hbm]; unfold isoCoeff; ring
    have hint_able : IntegrableOn (fun u : ℝ =>
        (pochhammer (1 / 2 : ℝ) j / (Nat.factorial j : ℝ)) * s ^ j *
          (u ^ (-(1 / 2 : ℝ)) * (1 - u) * u ^ j)) (Set.Ioo (0 : ℝ) 1) volume := by
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ ((j : ℝ) - 1 / 2) - u ^ ((j : ℝ) + 1 / 2)) volume 0 1 :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) j])).sub
          (intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) j]))
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1
      have h2 := h1.const_mul ((pochhammer (1 / 2 : ℝ) j / (Nat.factorial j : ℝ)) * s ^ j)
      refine MeasureTheory.IntegrableOn.congr_fun h2 (fun u hu => ?_) measurableSet_Ioo
      rw [rpow_beta_split j hu.1]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_able]
    · rw [hint_r]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
      have hur : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu.1.le _
      have hup : 0 ≤ u ^ j := pow_nonneg hu.1.le j
      exact mul_nonneg hcoeff_nn (mul_nonneg (mul_nonneg hur hu1) hup)
  simp_rw [hterm_int] at hlint_eq
  have hsumm : Summable (fun j : ℕ => isoCoeff j * s ^ j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (isoCoeff_pos j).le (pow_nonneg hs0 j))
      (fun j => mul_le_of_le_one_right (isoCoeff_pos j).le (pow_le_one₀ hs0 hs1)) summable_isoCoeff
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j => by have := isoCoeff_pos j; positivity) (hsumm.mul_left (4 / 3 : ℝ)),
    tsum_mul_left] at hlint_eq
  have hlhs_int : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - s * u))
      (Set.Ioo (0 : ℝ) 1) volume := by
    refine ⟨?_, ?_⟩
    · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioo
      have h1su : 0 < 1 - s * u := by nlinarith [hu.1, hu.2, hs1]
      exact (((continuousAt_id.rpow continuousAt_const (Or.inl hu.1.ne')).mul
        (continuousAt_const.sub continuousAt_id)).div
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt
        (Real.sqrt_pos.mpr h1su).ne').continuousWithinAt
    · rw [HasFiniteIntegral]
      have heq : ∫⁻ u in Set.Ioo (0 : ℝ) 1,
          ‖u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - s * u)‖ₑ =
          ∫⁻ u in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - s * u)) := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
        have hnn : 0 ≤ u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - s * u) := by
          have : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu.1.le _
          have : 0 ≤ 1 - u := by linarith [hu.2]
          positivity
        rw [Real.enorm_eq_ofReal hnn]
      rw [heq, hlint_eq]
      exact ENNReal.ofReal_lt_top
  have hboch : ENNReal.ofReal (∫ u in Set.Ioo (0 : ℝ) 1,
      u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - s * u)) =
      ENNReal.ofReal ((4 / 3 : ℝ) * ∑' j : ℕ, isoCoeff j * s ^ j) := by
    rw [← hlint_eq, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hlhs_int]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu.1.le _
    have : 0 ≤ 1 - u := by linarith [hu.2]
    positivity
  have hreal_eq : ∫ u in Set.Ioo (0 : ℝ) 1,
      u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - s * u) =
      (4 / 3 : ℝ) * ∑' j : ℕ, isoCoeff j * s ^ j := by
    have hnn1 : 0 ≤ ∫ u in Set.Ioo (0 : ℝ) 1,
        u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - s * u) := by
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun u hu => ?_
      have : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu.1.le _
      have : 0 ≤ 1 - u := by linarith [hu.2]
      positivity
    have hnn2 : 0 ≤ (4 / 3 : ℝ) * ∑' j : ℕ, isoCoeff j * s ^ j :=
      mul_nonneg (by norm_num) (tsum_nonneg fun j => mul_nonneg (isoCoeff_pos j).le (pow_nonneg hs0 j))
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hboch
  unfold hIntegral
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo, hreal_eq]
  ring

/-- Fundamental identity linking the isotropic rounding series `f(x)` to `h(x²)`:
    `f(x) = (2 / 3) * x * h(x²)` for all `0 ≤ x ≤ 1`. -/
lemma fIso_eq_hIntegral {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    fIso x = (2 / 3 : ℝ) * x * hIntegral (x ^ 2) := by
  have hx20 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx21 : x ^ 2 ≤ 1 := by nlinarith
  rw [hIntegral_eq_tsum hx20 hx21]
  unfold fIso cConst
  have hser : (∑' j : ℕ, fSeriesTerm x j) = ∑' j : ℕ, isoCoeff j * (x ^ 2) ^ j := by
    congr 1; funext j; rw [fSeriesTerm_eq, pow_mul]
  rw [hser]; ring

lemma fIso_zero : fIso 0 = 0 := by
  simp [fIso]

lemma fIso_one : fIso 1 = 1 / 3 := by
  rw [fIso_eq_hIntegral zero_le_one le_rfl, one_pow, hIntegral_one]; norm_num

/-- Exact sum of isotropic coefficients: `∑' j, isoCoeff j = 3 π / 8`. -/
lemma tsum_isoCoeff : ∑' j : ℕ, isoCoeff j = 3 * Real.pi / 8 := by
  have h := hIntegral_eq_tsum zero_le_one le_rfl
  rw [hIntegral_one] at h
  simp only [one_pow, mul_one] at h
  field_simp [Real.pi_ne_zero] at h ⊢
  linarith

/-- Exact telescoping identity `∑' j, j * isoCoeff j = (1/2) * ∑' j, isoCoeff j`. -/
lemma tsum_nat_mul_isoCoeff :
    Summable (fun j : ℕ => (j : ℝ) * isoCoeff j) ∧
    ∑' j : ℕ, (j : ℝ) * isoCoeff j = (1 / 2 : ℝ) * ∑' j : ℕ, isoCoeff j := by
  have htele : ∀ j : ℕ,
      (j : ℝ) * ((j : ℝ) + 3 / 2) * isoCoeff j -
        ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 3 / 2) * isoCoeff (j + 1) =
      ((j : ℝ) / 2 - 1 / 4) * isoCoeff j := by
    intro j
    rw [isoCoeff_succ]
    have h25 : 2 * (j : ℝ) + 5 ≠ 0 := by positivity
    have h22 : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [h25, h22]; ring
  have hpartial : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, ((j : ℝ) / 2 - 1 / 4) * isoCoeff j =
        -((N : ℝ) * ((N : ℝ) + 3 / 2) * isoCoeff N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, ← htele N]; ring
  have hbound_tail : Tendsto (fun N : ℕ => (N : ℝ) * ((N : ℝ) + 3 / 2) * isoCoeff N) atTop (nhds 0) := by
    have hupper : ∀ N : ℕ, (N : ℝ) * ((N : ℝ) + 3 / 2) * isoCoeff N ≤
        (3 / 4 : ℝ) / Real.sqrt (2 * (N : ℝ) + 1) := by
      intro N
      have hsq := isoCoeff_weighted_sq_le N
      have hle : (N : ℝ) * ((N : ℝ) + 3 / 2) * isoCoeff N ≤
          ((N : ℝ) + 1 / 2) * ((N : ℝ) + 3 / 2) * isoCoeff N := by
        have := isoCoeff_pos N; nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hsqrt_le : ((N : ℝ) + 1 / 2) * ((N : ℝ) + 3 / 2) * isoCoeff N ≤
          (3 / 4 : ℝ) / Real.sqrt (2 * (N : ℝ) + 1) := by
        have hrhs_sq : ((3 / 4 : ℝ) / Real.sqrt (2 * (N : ℝ) + 1)) ^ 2 = (9 / 16 : ℝ) / (2 * (N : ℝ) + 1) := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
        have hnn1 : 0 ≤ ((N : ℝ) + 1 / 2) * ((N : ℝ) + 3 / 2) * isoCoeff N := by
          have := isoCoeff_pos N; positivity
        have hnn2 : 0 ≤ (3 / 4 : ℝ) / Real.sqrt (2 * (N : ℝ) + 1) := by positivity
        nlinarith [hsq, hrhs_sq]
      exact le_trans hle hsqrt_le
    have h0 : Tendsto (fun N : ℕ => (3 / 4 : ℝ) / Real.sqrt (2 * (N : ℝ) + 1)) atTop (nhds 0) := by
      have hinf : Tendsto (fun N : ℕ => Real.sqrt (2 * (N : ℝ) + 1)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          ((Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop hinf
    exact squeeze_zero (fun N => by have := isoCoeff_pos N; positivity) hupper h0
  have hsum_j : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (j : ℝ) * isoCoeff j =
        (1 / 2 : ℝ) * (∑ j ∈ Finset.range N, isoCoeff j) -
          2 * ((N : ℝ) * ((N : ℝ) + 3 / 2) * isoCoeff N) := by
    intro N
    have hp := hpartial N
    have hsplit : ∑ j ∈ Finset.range N, ((j : ℝ) / 2 - 1 / 4) * isoCoeff j =
        (1 / 2 : ℝ) * (∑ j ∈ Finset.range N, (j : ℝ) * isoCoeff j) -
          (1 / 4 : ℝ) * (∑ j ∈ Finset.range N, isoCoeff j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hlim : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (j : ℝ) * isoCoeff j)
      atTop (nhds ((1 / 2 : ℝ) * ∑' j : ℕ, isoCoeff j)) := by
    have h1 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) * (∑ j ∈ Finset.range N, isoCoeff j) -
        2 * ((N : ℝ) * ((N : ℝ) + 3 / 2) * isoCoeff N))
        atTop (nhds ((1 / 2 : ℝ) * (∑' j : ℕ, isoCoeff j) - 2 * 0)) :=
      ((summable_isoCoeff.hasSum.tendsto_sum_nat).const_mul (1 / 2 : ℝ)).sub
        (hbound_tail.const_mul 2)
    simpa [hsum_j] using h1
  have hhs := (hasSum_iff_tendsto_nat_of_nonneg
    (fun j => mul_nonneg (Nat.cast_nonneg j) (isoCoeff_pos j).le) _).mpr hlim
  exact ⟨hhs.summable, hhs.tsum_eq⟩

/-- Computable partial sum of `∑_{j < N} isoCoeff j * q^j` over `ℚ` (structural recursion for fast kernel reduction). -/
def isoPartSumRat (q : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => isoPartSumRat q n + isoCoeffRat n * q ^ n

lemma isoPartSumRat_cast (q : ℚ) (N : ℕ) :
    (isoPartSumRat q N : ℝ) = ∑ j ∈ Finset.range N, isoCoeff j * (q : ℝ) ^ j := by
  induction N with
  | zero => simp [isoPartSumRat]
  | succ n ih =>
    rw [isoPartSumRat, Finset.sum_range_succ, Rat.cast_add, ih, Rat.cast_mul, Rat.cast_pow,
      isoCoeffRat_cast]

/-- Exact 11-digit enclosure `0.82155109018 < B_3 < 0.82155109019` (and hence `0.821 < B_3 < 0.822`). -/
lemma B3_bounds_exact :
    (82155109018 : ℝ) / 10 ^ 11 < B3 ∧ B3 < (82155109019 : ℝ) / 10 ^ 11 := by
  have hpi := pi_bounds_d13
  have hf3 : 3 * fIso (1 / 3 : ℝ) = cConst * ∑' j : ℕ, isoCoeff j * (1 / 9 : ℝ) ^ j := by
    unfold fIso
    have hser : (∑' j : ℕ, fSeriesTerm (1 / 3 : ℝ) j) = ∑' j : ℕ, isoCoeff j * (1 / 9 : ℝ) ^ j := by
      congr 1; funext j; rw [fSeriesTerm_eq, pow_mul]; norm_num
    rw [hser]; ring
  have hsumm : Summable (fun j : ℕ => isoCoeff j * (1 / 9 : ℝ) ^ j) := by
    have h := summable_fSeriesTerm (x := (1 / 3 : ℝ)) (by norm_num)
    convert h using 1; funext j; rw [fSeriesTerm_eq, pow_mul]; norm_num
  have hsplit := hsumm.sum_add_tsum_nat_add 14
  have htail_nn : 0 ≤ ∑' j : ℕ, isoCoeff (j + 14) * (1 / 9 : ℝ) ^ (j + 14) :=
    tsum_nonneg fun j => by have := isoCoeff_pos (j + 14); positivity
  have htail_le : ∑' j : ℕ, isoCoeff (j + 14) * (1 / 9 : ℝ) ^ (j + 14) ≤
      (1 / 9 : ℝ) ^ 14 * ∑' j : ℕ, isoCoeff j := by
    have h1 : ∀ j : ℕ, isoCoeff (j + 14) * (1 / 9 : ℝ) ^ (j + 14) ≤
        (1 / 9 : ℝ) ^ 14 * isoCoeff (j + 14) := by
      intro j
      rw [pow_add]
      have hle : (1 / 9 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have := isoCoeff_pos (j + 14)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9) 14]
    have hsumm_shift : Summable (fun j : ℕ => isoCoeff (j + 14)) :=
      (summable_nat_add_iff 14).mpr summable_isoCoeff
    have hstep1 : ∑' j : ℕ, isoCoeff (j + 14) * (1 / 9 : ℝ) ^ (j + 14) ≤
        (1 / 9 : ℝ) ^ 14 * ∑' j : ℕ, isoCoeff (j + 14) := by
      rw [← tsum_mul_left]
      exact ((summable_nat_add_iff 14).mpr hsumm).tsum_le_tsum h1 (hsumm_shift.mul_left _)
    have hstep2 : ∑' j : ℕ, isoCoeff (j + 14) ≤ ∑' j : ℕ, isoCoeff j := by
      have hs := summable_isoCoeff.sum_add_tsum_nat_add 14
      have hsnn : 0 ≤ ∑ j ∈ Finset.range 14, isoCoeff j :=
        Finset.sum_nonneg fun j _ => (isoCoeff_pos j).le
      linarith
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity))
  have hc_tail : cConst * ((1 / 9 : ℝ) ^ 14 * ∑' j : ℕ, isoCoeff j) = (1 / 3 : ℝ) * (1 / 9 : ℝ) ^ 14 := by
    rw [tsum_isoCoeff]; unfold cConst; field_simp [Real.pi_ne_zero]; ring
  have hc_pos : 0 < cConst := by unfold cConst; have := Real.pi_pos; positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc_lo : (8 : ℝ) / (9 * ((31415926535898 : ℝ) / 10 ^ 13)) < cConst := by
    unfold cConst
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith [hpi.2])
  have hc_hi : cConst < (8 : ℝ) / (9 * ((31415926535897 : ℝ) / 10 ^ 13)) := by
    unfold cConst
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith [hpi.1])
  -- Pure-kernel rational check on isoPartSumRat (1/9) 14 (0 native_decide!)
  have hrat_lo : (101152970677 : ℚ) / 100000000000 < isoPartSumRat (1 / 9) 14 := by
    norm_num [isoPartSumRat, isoCoeffRat]
  have hrat_hi : isoPartSumRat (1 / 9) 14 < (101152970678 : ℚ) / 100000000000 := by
    norm_num [isoPartSumRat, isoCoeffRat]
  have hS_lo : (101152970677 : ℝ) / 10 ^ 11 < ∑ j ∈ Finset.range 14, isoCoeff j * (1 / 9 : ℝ) ^ j := by
    have h := isoPartSumRat_cast (1 / 9) 14
    have hq : ((1 / 9 : ℚ) : ℝ) = (1 / 9 : ℝ) := by norm_num
    rw [hq] at h; rw [← h]
    have hcast : ((101152970677 : ℚ) / 100000000000 : ℝ) < (isoPartSumRat (1 / 9) 14 : ℝ) := by
      exact_mod_cast hrat_lo
    norm_num at hcast ⊢; exact hcast
  have hS_hi : ∑ j ∈ Finset.range 14, isoCoeff j * (1 / 9 : ℝ) ^ j < (101152970678 : ℝ) / 10 ^ 11 := by
    have h := isoPartSumRat_cast (1 / 9) 14
    have hq : ((1 / 9 : ℚ) : ℝ) = (1 / 9 : ℝ) := by norm_num
    rw [hq] at h; rw [← h]
    have hcast : (isoPartSumRat (1 / 9) 14 : ℝ) < ((101152970678 : ℚ) / 100000000000 : ℝ) := by
      exact_mod_cast hrat_hi
    norm_num at hcast ⊢; exact hcast
  unfold B3
  rw [hf3, ← hsplit, mul_add]
  have htail_c : cConst * (∑' j : ℕ, isoCoeff (j + 14) * (1 / 9 : ℝ) ^ (j + 14)) ≤ (1 / 3 : ℝ) * (1 / 9 : ℝ) ^ 14 := by
    rw [← hc_tail]; exact mul_le_mul_of_nonneg_left htail_le hc_pos.le
  have h1 : (8 : ℝ) / (9 * ((31415926535898 : ℝ) / 10 ^ 13)) * ((101152970677 : ℝ) / 10 ^ 11) <
      cConst * (∑ j ∈ Finset.range 14, isoCoeff j * (1 / 9 : ℝ) ^ j) := by
    exact mul_lt_mul'' hc_lo hS_lo (by positivity) (by positivity)
  have h2 : cConst * (∑ j ∈ Finset.range 14, isoCoeff j * (1 / 9 : ℝ) ^ j) <
      (8 : ℝ) / (9 * ((31415926535897 : ℝ) / 10 ^ 13)) * ((101152970678 : ℝ) / 10 ^ 11) := by
    exact mul_lt_mul'' hc_hi hS_hi hc_pos.le (by linarith)
  have htail_nn' : 0 ≤ cConst * (∑' j : ℕ, isoCoeff (j + 14) * (1 / 9 : ℝ) ^ (j + 14)) :=
    mul_nonneg hc_pos.le htail_nn
  constructor <;> linarith

/-! ## Derivative Series `hDeriv`, Secant Bounds, `h(1 - e)`, and the `0.294` Upper Slope Bound for `f` on `[0, 1/3]`

Draft 4 gives the secant bounds in Section 5, equation (5), and the correlation slopes
in Section 4, equation (3). Sections 7 and 8 apply these estimates to ranks two and three.
Section and equation references below follow the proof notes
*Proof of the Gaussian rounding bounds* (`proof.md`), where the secant bounds are (4)
and the correlation slopes are (2).
-/

/-- Exact derivative series of `hIntegral s`:
    `hDeriv s = (4 / (3 π)) ∑' j, (j + 1) isoCoeff (j + 1) s^j` for `0 ≤ s ≤ 1`. -/
noncomputable def hDeriv (s : ℝ) : ℝ :=
  (4 / (3 * Real.pi)) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * s ^ j

/-- Ratio `(j + 1) isoCoeff (j + 1) / isoCoeff j = (j + 1/2)^2 / (j + 5/2)`. -/
noncomputable def ratioH (j : ℕ) : ℝ :=
  ((j : ℝ) + 1 / 2) ^ 2 / ((j : ℝ) + 5 / 2)

lemma ratioH_mul_isoCoeff (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) = ratioH j * isoCoeff j := by
  rw [isoCoeff_succ, ratioH]
  have h25 : 2 * (j : ℝ) + 5 ≠ 0 := by positivity
  have h22 : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
  have hj52 : (j : ℝ) + 5 / 2 ≠ 0 := by positivity
  push_cast; field_simp [h25, h22, hj52]

lemma ratioH_strictMono : StrictMono ratioH := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  unfold ratioH
  have h1 : (0 : ℝ) < (j : ℝ) + 5 / 2 := by positivity
  have h2 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + 5 / 2 := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

lemma summable_hDeriv_term {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * s ^ j) := by
  have h1 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1)) :=
    (summable_nat_add_iff 1).mpr tsum_nat_mul_isoCoeff.1
  refine Summable.of_nonneg_of_le (fun j => by have := isoCoeff_pos (j + 1); positivity)
    (fun j => mul_le_of_le_one_right (by have := isoCoeff_pos (j + 1); positivity) (pow_le_one₀ hs0 hs1)) h1

lemma hDeriv_zero : hDeriv 0 = hIntegral 0 / 10 := by
  unfold hDeriv
  rw [hIntegral_zero]
  have hsum : ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * (0 : ℝ) ^ j = isoCoeff 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro j hj; simp [zero_pow hj]
  have hiso1 : isoCoeff 1 = 1 / 10 := by
    rw [isoCoeff_succ 0, isoCoeff_zero]; norm_num
  rw [hsum, hiso1]; ring

lemma hDeriv_one : hDeriv 1 = 1 / 4 := by
  unfold hDeriv
  simp only [one_pow, mul_one]
  have hshift : ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) =
      ∑' j : ℕ, (j : ℝ) * isoCoeff j := by
    have h := tsum_nat_mul_isoCoeff.1.tsum_eq_zero_add
    simpa using h.symm
  rw [hshift, tsum_nat_mul_isoCoeff.2, tsum_isoCoeff]
  field_simp [Real.pi_ne_zero]; ring

lemma hDeriv_nonneg {s : ℝ} (hs0 : 0 ≤ s) : 0 ≤ hDeriv s := by
  unfold hDeriv
  have hpi : 0 < Real.pi := Real.pi_pos
  exact mul_nonneg (by positivity) (tsum_nonneg fun j => by have := isoCoeff_pos (j + 1); positivity)

lemma hDeriv_mono {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ 1) :
    hDeriv s₁ ≤ hDeriv s₂ := by
  unfold hDeriv
  have hpi : 0 < Real.pi := Real.pi_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (summable_hDeriv_term h0 (le_trans h12 h2)).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h12 j)
      (by have := isoCoeff_pos (j + 1); positivity))
    (summable_hDeriv_term (le_trans h0 h12) h2)

/-- Elementary Hermite-Hadamard inequality for powers `t^j` on `[r, s]` (`0 ≤ r ≤ s`). -/
lemma integral_pow_le_trapezoid {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (j : ℕ) :
    ∫ t in r..s, t ^ j ≤ (s - r) * (r ^ j + s ^ j) / 2 := by
  rw [integral_pow]
  have hfac : s ^ (j + 1) - r ^ (j + 1) = (s - r) * ∑ k ∈ Finset.range (j + 1), s ^ k * r ^ (j - k) := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      have hterm : ∑ m ∈ Finset.range (k + 1), s ^ m * r ^ (k + 1 - m) =
          r * ∑ m ∈ Finset.range (k + 1), s ^ m * r ^ (k - m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [show k + 1 - m = (k - m) + 1 by omega, pow_succ]; ring
      rw [hterm, mul_add, ← mul_assoc, mul_comm (s - r) r, mul_assoc, ← ih]
      ring
  have hsum_le : 2 * (∑ k ∈ Finset.range (j + 1), s ^ k * r ^ (j - k)) ≤
      ((j + 1 : ℕ) : ℝ) * (r ^ j + s ^ j) := by
    have hrev : ∑ k ∈ Finset.range (j + 1), s ^ k * r ^ (j - k) =
        ∑ k ∈ Finset.range (j + 1), s ^ (j - k) * r ^ k := by
      rw [← Finset.sum_range_reflect (fun k => s ^ k * r ^ (j - k)) (j + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show j + 1 - 1 - k = j - k by omega, show j - (j - k) = k by omega]
    have h2 : 2 * (∑ k ∈ Finset.range (j + 1), s ^ k * r ^ (j - k)) =
        ∑ k ∈ Finset.range (j + 1), (s ^ k * r ^ (j - k) + s ^ (j - k) * r ^ k) := by
      rw [Finset.sum_add_distrib, ← hrev]; ring
    rw [h2]
    have hterm_le : ∀ k ∈ Finset.range (j + 1),
        s ^ k * r ^ (j - k) + s ^ (j - k) * r ^ k ≤ r ^ j + s ^ j := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow_s : s ^ k * s ^ (j - k) = s ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
      have hpow_r : r ^ k * r ^ (j - k) = r ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
      have h1 : 0 ≤ (s ^ k - r ^ k) * (s ^ (j - k) - r ^ (j - k)) :=
        mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr0 hrs k))
          (sub_nonneg.mpr (pow_le_pow_left₀ hr0 hrs (j - k)))
      nlinarith [hpow_s, hpow_r]
    calc ∑ k ∈ Finset.range (j + 1), (s ^ k * r ^ (j - k) + s ^ (j - k) * r ^ k)
        ≤ ∑ _k ∈ Finset.range (j + 1), (r ^ j + s ^ j) := Finset.sum_le_sum hterm_le
      _ = ((j + 1 : ℕ) : ℝ) * (r ^ j + s ^ j) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hfac, div_le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1) (by norm_num)]
  push_cast at hsum_le
  nlinarith [sub_nonneg.mpr hrs]

/-- Exact fundamental theorem of calculus for `hIntegral` on `[r, s] ⊆ [0, 1]`:
    `hIntegral s - hIntegral r = ∫ t in r..s, hDeriv t`. -/
lemma hIntegral_sub_eq_integral_hDeriv {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs1 : s ≤ 1) :
    hIntegral s - hIntegral r = ∫ t in r..s, hDeriv t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs0 : 0 ≤ s := le_trans hr0 hrs
  have hr1 : r ≤ 1 := le_trans hrs hs1
  have hsub_ser : hIntegral s - hIntegral r =
      (4 / (3 * Real.pi)) * ∑' j : ℕ, isoCoeff (j + 1) * (s ^ (j + 1) - r ^ (j + 1)) := by
    rw [hIntegral_eq_tsum hs0 hs1, hIntegral_eq_tsum hr0 hr1, ← mul_sub]
    congr 1
    have hs_sum : Summable (fun j : ℕ => isoCoeff j * s ^ j) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (isoCoeff_pos j).le (pow_nonneg hs0 j))
        (fun j => mul_le_of_le_one_right (isoCoeff_pos j).le (pow_le_one₀ hs0 hs1))
        summable_isoCoeff
    have hr_sum : Summable (fun j : ℕ => isoCoeff j * r ^ j) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (isoCoeff_pos j).le (pow_nonneg hr0 j))
        (fun j => mul_le_of_le_one_right (isoCoeff_pos j).le (pow_le_one₀ hr0 hr1))
        summable_isoCoeff
    rw [hs_sum.tsum_eq_zero_add, hr_sum.tsum_eq_zero_add]
    simp only [pow_zero, mul_one, add_sub_add_left_eq_sub]
    rw [← ((summable_nat_add_iff 1).mpr hs_sum).tsum_sub ((summable_nat_add_iff 1).mpr hr_sum)]
    congr 1; funext j; ring
  have hterm_int : ∀ j : ℕ,
      isoCoeff (j + 1) * (s ^ (j + 1) - r ^ (j + 1)) =
        ∫ t in r..s, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j := by
    intro j
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne ⊢; field_simp [hne]
  have hlint :
      ∫⁻ t in Set.Ioc r s, ENNReal.ofReal (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j) =
      ENNReal.ofReal (∑' j : ℕ, isoCoeff (j + 1) * (s ^ (j + 1) - r ^ (j + 1))) := by
    have hpt : ∀ t ∈ Set.Ioc r s,
        ENNReal.ofReal (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j) =
        ∑' j : ℕ, ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j) := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans hr0 ht.1.le
      have ht1 : t ≤ 1 := le_trans ht.2 hs1
      exact ENNReal.ofReal_tsum_of_nonneg
        (fun j => by have := isoCoeff_pos (j + 1); positivity)
        (summable_hDeriv_term ht0 ht1)
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc hpt,
      MeasureTheory.lintegral_tsum (fun j => by fun_prop)]
    have hterm_l : ∀ j : ℕ,
        ∫⁻ t in Set.Ioc r s, ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j) =
          ENNReal.ofReal (isoCoeff (j + 1) * (s ^ (j + 1) - r ^ (j + 1))) := by
      intro j
      have hint : IntegrableOn (fun t : ℝ => ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j)
          (Set.Ioc r s) volume :=
        (continuous_const.mul (continuous_pow j)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint,
        ← intervalIntegral.integral_of_le hrs, ← hterm_int j]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := le_trans hr0 ht.1.le
      have := isoCoeff_pos (j + 1); positivity
    simp_rw [hterm_l]
    have hsumm_diff : Summable (fun j : ℕ => isoCoeff (j + 1) * (s ^ (j + 1) - r ^ (j + 1))) := by
      refine Summable.of_nonneg_of_le
        (fun j => mul_nonneg (isoCoeff_pos _).le (sub_nonneg.mpr (pow_le_pow_left₀ hr0 hrs _)))
        (fun j => by
          have h1 : s ^ (j + 1) - r ^ (j + 1) ≤ 1 := by
            have := pow_le_one₀ (le_trans hr0 hrs) hs1 (n := j + 1)
            have := pow_nonneg hr0 (j + 1); linarith
          exact mul_le_of_le_one_right (isoCoeff_pos _).le h1)
        ((summable_nat_add_iff 1).mpr summable_isoCoeff)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (isoCoeff_pos _).le (sub_nonneg.mpr (pow_le_pow_left₀ hr0 hrs _)))
      hsumm_diff]
  have hint_deriv : IntegrableOn (fun t : ℝ => ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j)
      (Set.Ioc r s) volume := by
    refine ⟨?_, ?_⟩
    · refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N t => ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j)
        (fun N => (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_pow j)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (summable_hDeriv_term (le_trans hr0 ht.1.le) (le_trans ht.2 hs1)).hasSum.tendsto_sum_nat
    · rw [HasFiniteIntegral]
      have heq : ∫⁻ t in Set.Ioc r s, ‖∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j‖ₑ =
          ∫⁻ t in Set.Ioc r s, ENNReal.ofReal (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j) := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have ht0 : 0 ≤ t := le_trans hr0 ht.1.le
        exact Real.enorm_eq_ofReal (tsum_nonneg fun j => by have := isoCoeff_pos (j + 1); positivity)
      rw [heq, hlint]
      exact ENNReal.ofReal_lt_top
  rw [hsub_ser]
  unfold hDeriv
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hrs]
  congr 1
  have hboch : ENNReal.ofReal (∫ t in Set.Ioc r s, ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j) =
      ENNReal.ofReal (∑' j : ℕ, isoCoeff (j + 1) * (s ^ (j + 1) - r ^ (j + 1))) := by
    rw [← hlint, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_deriv]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := le_trans hr0 ht.1.le
    exact tsum_nonneg fun j => by have := isoCoeff_pos (j + 1); positivity
  have hnn1 : 0 ≤ ∫ t in Set.Ioc r s, ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t ht =>
      tsum_nonneg fun j => by have ht0 : 0 ≤ t := le_trans hr0 ht.1.le; have := isoCoeff_pos (j + 1); positivity
  have hnn2 : 0 ≤ ∑' j : ℕ, isoCoeff (j + 1) * (s ^ (j + 1) - r ^ (j + 1)) :=
    tsum_nonneg fun j => mul_nonneg (isoCoeff_pos _).le (sub_nonneg.mpr (pow_le_pow_left₀ hr0 hrs _))
  exact ((ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hboch).symm

lemma hIntegral_mono {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs1 : s ≤ 1) :
    hIntegral r ≤ hIntegral s := by
  have hsub := hIntegral_sub_eq_integral_hDeriv hr0 hrs hs1
  have hnn : 0 ≤ ∫ t in r..s, hDeriv t :=
    intervalIntegral.integral_nonneg hrs fun t ht => hDeriv_nonneg (le_trans hr0 ht.1)
  linarith

lemma hIntegral_zero_bounds :
    (424413 / 1000000 : ℝ) < hIntegral 0 ∧ hIntegral 0 < (424414 / 1000000 : ℝ) := by
  rw [hIntegral_zero]
  have ⟨hlo, hhi⟩ := pi_bounds_d13
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

lemma hIntegral_bounds_01 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (424 / 1000 : ℝ) < hIntegral s ∧ hIntegral s ≤ 1 / 2 := by
  have h0 := hIntegral_zero_bounds.1
  have hge := hIntegral_mono le_rfl hs0 hs1
  have hle := hIntegral_mono hs0 hs1 le_rfl
  rw [hIntegral_one] at hle
  exact ⟨by linarith, hle⟩

lemma hDeriv_intervalIntegrable {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs1 : s ≤ 1) :
    IntervalIntegrable hDeriv volume r s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrs]
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ (1 / 4 : ℝ) ?_
  · unfold hDeriv
    refine AEStronglyMeasurable.const_mul ?_ _
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N t => ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * t ^ j)
      (fun N => (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_pow j)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (summable_hDeriv_term (le_trans hr0 ht.1.le) (le_trans ht.2 hs1)).hasSum.tendsto_sum_nat
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := le_trans hr0 ht.1.le
    have ht1 : t ≤ 1 := le_trans ht.2 hs1
    rw [Real.norm_eq_abs, abs_of_nonneg (hDeriv_nonneg ht0)]
    rw [← hDeriv_one]
    exact hDeriv_mono ht0 ht1 le_rfl

lemma hIntegral_intervalIntegrable {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs1 : s ≤ 1) :
    IntervalIntegrable hIntegral volume r s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrs]
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ (1 / 2 : ℝ) ?_
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N t => (4 / (3 * Real.pi)) * ∑ j ∈ Finset.range N, isoCoeff j * t ^ j)
      (fun N => (continuous_const.mul (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_pow j))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := le_trans hr0 ht.1.le
    have ht1 : t ≤ 1 := le_trans ht.2 hs1
    rw [hIntegral_eq_tsum ht0 ht1]
    have hsumm : Summable (fun j : ℕ => isoCoeff j * t ^ j) :=
      Summable.of_nonneg_of_le (fun j => by have := isoCoeff_pos j; positivity)
        (fun j => mul_le_of_le_one_right (isoCoeff_pos j).le (pow_le_one₀ ht0 ht1)) summable_isoCoeff
    exact hsumm.hasSum.tendsto_sum_nat.const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hbd := hIntegral_bounds_01 (le_trans hr0 ht.1.le) (le_trans ht.2 hs1)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hbd.1])]
    exact hbd.2

lemma hIntegral_sub_le_quarter {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs1 : s ≤ 1) :
    hIntegral s - hIntegral r ≤ (1 / 4 : ℝ) * (s - r) := by
  rw [hIntegral_sub_eq_integral_hDeriv hr0 hrs hs1]
  have hconst : ∫ _t in r..s, (1 / 4 : ℝ) = (1 / 4 : ℝ) * (s - r) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← hconst]
  refine intervalIntegral.integral_mono_on hrs (hDeriv_intervalIntegrable hr0 hrs hs1)
    intervalIntegrable_const fun t ht => ?_
  rw [← hDeriv_one]
  exact hDeriv_mono (le_trans hr0 ht.1) (le_trans ht.2 hs1) le_rfl

lemma hIntegral_ge_tangent_zero {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    hIntegral 0 + s * (hIntegral 0 / 10) ≤ hIntegral s := by
  have hsub := hIntegral_sub_eq_integral_hDeriv le_rfl hs0 hs1
  have hconst : ∫ _t in (0 : ℝ)..s, hDeriv 0 = s * (hIntegral 0 / 10) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hDeriv_zero]
  have hle : ∫ _t in (0 : ℝ)..s, hDeriv 0 ≤ ∫ t in (0 : ℝ)..s, hDeriv t :=
    intervalIntegral.integral_mono_on hs0 intervalIntegrable_const
      (hDeriv_intervalIntegrable le_rfl hs0 hs1) fun t ht => hDeriv_mono le_rfl ht.1 (le_trans ht.2 hs1)
  linarith

lemma hIntegral_ge_tangent_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 / 2 : ℝ) - (1 - s) / 4 ≤ hIntegral s := by
  have h := hIntegral_sub_le_quarter hs0 hs1 le_rfl
  rw [hIntegral_one] at h
  linarith

/-- Hermite-Hadamard trapezoid upper bound for `hIntegral` on `[r, s] ⊆ [0, 1]`. -/
lemma hIntegral_integral_le_trapezoid {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs1 : s ≤ 1) :
    ∫ t in r..s, hIntegral t ≤ (s - r) * ((hIntegral r + hIntegral s) / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs0 : 0 ≤ s := le_trans hr0 hrs
  have hr1 : r ≤ 1 := le_trans hrs hs1
  have hsumm_r : Summable (fun j : ℕ => isoCoeff j * r ^ j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (isoCoeff_pos j).le (pow_nonneg hr0 j))
      (fun j => mul_le_of_le_one_right (isoCoeff_pos j).le (pow_le_one₀ hr0 hr1)) summable_isoCoeff
  have hsumm_s : Summable (fun j : ℕ => isoCoeff j * s ^ j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (isoCoeff_pos j).le (pow_nonneg hs0 j))
      (fun j => mul_le_of_le_one_right (isoCoeff_pos j).le (pow_le_one₀ hs0 hs1)) summable_isoCoeff
  have hpart_le : ∀ N : ℕ,
      ∫ t in r..s, (4 / (3 * Real.pi)) * (∑ j ∈ Finset.range N, isoCoeff j * t ^ j) ≤
      (s - r) * ((hIntegral r + hIntegral s) / 2) := by
    intro N
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (f := fun j t => isoCoeff j * t ^ j)
        (fun j _ => (continuous_const.mul (continuous_pow j)).intervalIntegrable _ _)]
    have hsum_le : ∑ j ∈ Finset.range N, ∫ t in r..s, isoCoeff j * t ^ j ≤
        (s - r) / 2 * ((∑ j ∈ Finset.range N, isoCoeff j * r ^ j) +
          (∑ j ∈ Finset.range N, isoCoeff j * s ^ j)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      have htr := integral_pow_le_trapezoid hr0 hrs j
      have hc := isoCoeff_pos j
      nlinarith
    have hr_le : ∑ j ∈ Finset.range N, isoCoeff j * r ^ j ≤ ∑' j : ℕ, isoCoeff j * r ^ j :=
      hsumm_r.sum_le_tsum (Finset.range N) (fun j _ => mul_nonneg (isoCoeff_pos j).le (pow_nonneg hr0 j))
    have hs_le : ∑ j ∈ Finset.range N, isoCoeff j * s ^ j ≤ ∑' j : ℕ, isoCoeff j * s ^ j :=
      hsumm_s.sum_le_tsum (Finset.range N) (fun j _ => mul_nonneg (isoCoeff_pos j).le (pow_nonneg hs0 j))
    rw [hIntegral_eq_tsum hr0 hr1, hIntegral_eq_tsum hs0 hs1]
    have hsr : 0 ≤ s - r := sub_nonneg.mpr hrs
    have h43 : 0 ≤ 4 / (3 * Real.pi) := by positivity
    calc (4 / (3 * Real.pi)) * ∑ j ∈ Finset.range N, ∫ t in r..s, isoCoeff j * t ^ j
        ≤ (4 / (3 * Real.pi)) *
            ((s - r) / 2 * ((∑ j ∈ Finset.range N, isoCoeff j * r ^ j) +
              (∑ j ∈ Finset.range N, isoCoeff j * s ^ j))) :=
          mul_le_mul_of_nonneg_left hsum_le h43
      _ ≤ (4 / (3 * Real.pi)) *
            ((s - r) / 2 * ((∑' j : ℕ, isoCoeff j * r ^ j) + (∑' j : ℕ, isoCoeff j * s ^ j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hr_le hs_le) (by linarith)) h43
      _ = (s - r) * (((4 / (3 * Real.pi)) * ∑' j : ℕ, isoCoeff j * r ^ j +
            (4 / (3 * Real.pi)) * ∑' j : ℕ, isoCoeff j * s ^ j) / 2) := by ring
  have htend : Tendsto
      (fun N : ℕ => ∫ t in r..s, (4 / (3 * Real.pi)) * (∑ j ∈ Finset.range N, isoCoeff j * t ^ j))
      atTop (nhds (∫ t in r..s, hIntegral t)) := by
    simp_rw [intervalIntegral.integral_of_le hrs]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 / 2 : ℝ)) ?_ ?_ ?_ ?_
    · intro N
      exact (continuous_const.mul (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_pow j))).aestronglyMeasurable
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := le_trans hr0 ht.1.le
      have ht1 : t ≤ 1 := le_trans ht.2 hs1
      have hsumm_t : Summable (fun j : ℕ => isoCoeff j * t ^ j) :=
        Summable.of_nonneg_of_le (fun j => by have := isoCoeff_pos j; positivity)
          (fun j => mul_le_of_le_one_right (isoCoeff_pos j).le (pow_le_one₀ ht0 ht1)) summable_isoCoeff
      have hnn : 0 ≤ (4 / (3 * Real.pi)) * ∑ j ∈ Finset.range N, isoCoeff j * t ^ j :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by have := isoCoeff_pos j; positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hle := hsumm_t.sum_le_tsum (Finset.range N) (fun j _ => by have := isoCoeff_pos j; positivity)
      have hbd := (hIntegral_bounds_01 ht0 ht1).2
      rw [hIntegral_eq_tsum ht0 ht1] at hbd
      nlinarith [show (0 : ℝ) ≤ 4 / (3 * Real.pi) by positivity]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := le_trans hr0 ht.1.le
      have ht1 : t ≤ 1 := le_trans ht.2 hs1
      rw [hIntegral_eq_tsum ht0 ht1]
      have hsumm_t : Summable (fun j : ℕ => isoCoeff j * t ^ j) :=
        Summable.of_nonneg_of_le (fun j => by have := isoCoeff_pos j; positivity)
          (fun j => mul_le_of_le_one_right (isoCoeff_pos j).le (pow_le_one₀ ht0 ht1)) summable_isoCoeff
      exact hsumm_t.hasSum.tendsto_sum_nat.const_mul _
  exact le_of_tendsto htend (Filter.Eventually.of_forall hpart_le)

/-- Pointwise affine upper bound on `8 h'(s)` in terms of `h(s)` (Section 2). -/
lemma hDeriv_le_affine_h {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    8 * hDeriv s ≤
      (344 / 1000 : ℝ) + (2 - 344 / 1000) * (hIntegral s - 424 / 1000) / (76 / 1000) := by
  have h0b := hIntegral_zero_bounds
  have hpi : 0 < Real.pi := Real.pi_pos
  set h0 := hIntegral 0
  set K : ℝ := (1 / 4 - h0 / 10) / (1 / 2 - h0)
  have hden_pos : 0 < 1 / 2 - h0 := by linarith [h0b.2]
  have hK_gt : (223 / 100 : ℝ) < K := by
    dsimp only [K]; rw [lt_div_iff₀ hden_pos]; linarith [h0b.1, h0b.2]
  have hK_lt : K < (311 / 100 : ℝ) := by
    dsimp only [K]; rw [div_lt_iff₀ hden_pos]; linarith [h0b.1, h0b.2]
  have hsign : ∀ j : ℕ, 1 ≤ j →
      (ratioH j - K) * isoCoeff j * s ^ j ≤ (ratioH j - K) * isoCoeff j * s ^ 3 := by
    intro j hj
    have hc : 0 < isoCoeff j := isoCoeff_pos j
    by_cases hj3 : j ≤ 3
    · have hr3 : ratioH j ≤ ratioH 3 := ratioH_strictMono.monotone hj3
      have hr3_val : ratioH 3 = 49 / 22 := by unfold ratioH; norm_num
      have hneg : ratioH j - K ≤ 0 := by linarith
      have hpow : s ^ 3 ≤ s ^ j := pow_le_pow_of_le_one hs0 hs1 hj3
      nlinarith [mul_nonneg (neg_nonneg.mpr hneg) hc.le, sub_nonneg.mpr hpow]
    · have hj4 : 4 ≤ j := by omega
      have hr4 : ratioH 4 ≤ ratioH j := ratioH_strictMono.monotone hj4
      have hr4_val : ratioH 4 = 81 / 26 := by unfold ratioH; norm_num
      have hpos : 0 ≤ ratioH j - K := by linarith
      have hpow : s ^ j ≤ s ^ 3 := pow_le_pow_of_le_one hs0 hs1 (by omega)
      nlinarith [mul_nonneg hpos hc.le, sub_nonneg.mpr hpow]
  have hsum_K : hDeriv s - hDeriv 0 ≤ K * (hIntegral s - h0) := by
    have hD_sub : hDeriv s - hDeriv 0 =
        (4 / (3 * Real.pi)) * ∑' j : ℕ, ratioH (j + 1) * isoCoeff (j + 1) * s ^ (j + 1) := by
      rw [hDeriv_zero, hIntegral_zero]
      unfold hDeriv
      have h1 := (summable_hDeriv_term hs0 hs1).tsum_eq_zero_add
      have h0eq : ((0 + 1 : ℕ) : ℝ) * isoCoeff 1 * s ^ 0 = 1 / 10 := by
        rw [isoCoeff_succ 0, isoCoeff_zero]; norm_num
      rw [h1, h0eq]
      have htail : ∑' j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) * isoCoeff (j + 1 + 1) * s ^ (j + 1) =
          ∑' j : ℕ, ratioH (j + 1) * isoCoeff (j + 1) * s ^ (j + 1) := by
        congr 1; funext j; rw [ratioH_mul_isoCoeff (j + 1)]
      rw [htail]; ring
    have hH_sub : hIntegral s - h0 =
        (4 / (3 * Real.pi)) * ∑' j : ℕ, isoCoeff (j + 1) * s ^ (j + 1) := by
      dsimp only [h0]
      rw [hIntegral_eq_tsum hs0 hs1, hIntegral_zero]
      have hsumm : Summable (fun j : ℕ => isoCoeff j * s ^ j) :=
        Summable.of_nonneg_of_le (fun j => mul_nonneg (isoCoeff_pos j).le (pow_nonneg hs0 j))
          (fun j => mul_le_of_le_one_right (isoCoeff_pos j).le (pow_le_one₀ hs0 hs1)) summable_isoCoeff
      rw [hsumm.tsum_eq_zero_add, pow_zero, isoCoeff_zero, mul_one]; ring
    have hD_1 : hDeriv 1 - hDeriv 0 =
        (4 / (3 * Real.pi)) * ∑' j : ℕ, ratioH (j + 1) * isoCoeff (j + 1) := by
      rw [hDeriv_zero, hIntegral_zero]
      unfold hDeriv
      have h1 := (summable_hDeriv_term zero_le_one le_rfl).tsum_eq_zero_add
      have h0eq : ((0 + 1 : ℕ) : ℝ) * isoCoeff 1 * (1 : ℝ) ^ 0 = 1 / 10 := by
        rw [isoCoeff_succ 0, isoCoeff_zero]; norm_num
      rw [h1, h0eq]
      have htail : ∑' j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) * isoCoeff (j + 1 + 1) * (1 : ℝ) ^ (j + 1) =
          ∑' j : ℕ, ratioH (j + 1) * isoCoeff (j + 1) := by
        congr 1; funext j; rw [one_pow, mul_one, ratioH_mul_isoCoeff (j + 1)]
      rw [htail]; ring
    have hH_1 : hIntegral 1 - h0 =
        (4 / (3 * Real.pi)) * ∑' j : ℕ, isoCoeff (j + 1) := by
      dsimp only [h0]
      rw [hIntegral_eq_tsum zero_le_one le_rfl, hIntegral_zero]
      simp only [one_pow, mul_one]
      rw [summable_isoCoeff.tsum_eq_zero_add, isoCoeff_zero]; ring
    have hsum1 : Summable (fun j : ℕ => ratioH (j + 1) * isoCoeff (j + 1) * s ^ (j + 1)) := by
      have h := (summable_nat_add_iff 1).mpr (summable_hDeriv_term hs0 hs1)
      convert h using 1; funext j; rw [ratioH_mul_isoCoeff (j + 1)]
    have hsum2 : Summable (fun j : ℕ => K * (isoCoeff (j + 1) * s ^ (j + 1))) := by
      have h : Summable (fun j : ℕ => isoCoeff (j + 1) * s ^ (j + 1)) :=
        Summable.of_nonneg_of_le (fun j => mul_nonneg (isoCoeff_pos (j + 1)).le (pow_nonneg hs0 (j + 1)))
          (fun j => mul_le_of_le_one_right (isoCoeff_pos (j + 1)).le (pow_le_one₀ hs0 hs1))
          ((summable_nat_add_iff 1).mpr summable_isoCoeff)
      exact h.mul_left K
    have hsum1_one : Summable (fun j : ℕ => ratioH (j + 1) * isoCoeff (j + 1)) := by
      have h := (summable_nat_add_iff 1).mpr (summable_hDeriv_term zero_le_one le_rfl)
      convert h using 1; funext j; rw [one_pow, mul_one, ratioH_mul_isoCoeff (j + 1)]
    have hsum2_one : Summable (fun j : ℕ => K * isoCoeff (j + 1)) :=
      ((summable_nat_add_iff 1).mpr summable_isoCoeff).mul_left K
    have hdiff_le :
        (∑' j : ℕ, (ratioH (j + 1) - K) * isoCoeff (j + 1) * s ^ (j + 1)) ≤
        s ^ 3 * ∑' j : ℕ, (ratioH (j + 1) - K) * isoCoeff (j + 1) := by
      rw [← tsum_mul_left]
      have hsL : Summable (fun j : ℕ => (ratioH (j + 1) - K) * isoCoeff (j + 1) * s ^ (j + 1)) := by
        have h := hsum1.sub hsum2
        convert h using 1; funext j; ring
      have hsR : Summable (fun j : ℕ => s ^ 3 * ((ratioH (j + 1) - K) * isoCoeff (j + 1))) := by
        have h := (hsum1_one.sub hsum2_one).mul_left (s ^ 3)
        convert h using 1; funext j; ring
      refine hsL.tsum_le_tsum (fun j => ?_) hsR
      have h := hsign (j + 1) (Nat.succ_pos j)
      linarith
    have hzero_rhs : ∑' j : ℕ, (ratioH (j + 1) - K) * isoCoeff (j + 1) = 0 := by
      have hsplit : ∑' j : ℕ, (ratioH (j + 1) - K) * isoCoeff (j + 1) =
          (∑' j : ℕ, ratioH (j + 1) * isoCoeff (j + 1)) - K * ∑' j : ℕ, isoCoeff (j + 1) := by
        rw [← tsum_mul_left, ← hsum1_one.tsum_sub hsum2_one]
        congr 1; funext j; ring
      rw [hsplit]
      have hK_eq : hDeriv 1 - hDeriv 0 = K * (hIntegral 1 - h0) := by
        rw [hDeriv_one, hDeriv_zero, hIntegral_one]
        change 1 / 4 - h0 / 10 = (1 / 4 - h0 / 10) / (1 / 2 - h0) * (1 / 2 - h0)
        exact (div_mul_cancel₀ _ hden_pos.ne').symm
      rw [hD_1, hH_1] at hK_eq
      have h43 : (4 / (3 * Real.pi) : ℝ) ≠ 0 := by positivity
      have hmul : (4 / (3 * Real.pi)) *
          ((∑' j : ℕ, ratioH (j + 1) * isoCoeff (j + 1)) - K * ∑' j : ℕ, isoCoeff (j + 1)) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left h43
    rw [hzero_rhs, mul_zero] at hdiff_le
    have hsplit_s : ∑' j : ℕ, (ratioH (j + 1) - K) * isoCoeff (j + 1) * s ^ (j + 1) =
        (∑' j : ℕ, ratioH (j + 1) * isoCoeff (j + 1) * s ^ (j + 1)) -
          K * ∑' j : ℕ, isoCoeff (j + 1) * s ^ (j + 1) := by
      rw [← tsum_mul_left, ← hsum1.tsum_sub hsum2]
      congr 1; funext j; ring
    rw [hsplit_s] at hdiff_le
    rw [hD_sub, hH_sub]
    have h43 : 0 ≤ 4 / (3 * Real.pi) := by positivity
    have hle43 := mul_le_mul_of_nonneg_left hdiff_le h43
    linarith
  -- Compare affine line `8 * (h0/10 + K * (y - h0))` against `(344/1000) + (2 - 344/1000) * (y - 424/1000)/(76/1000)`:
  -- both equal `2` at `y = 1/2`, and at `y = h0` the RHS is strictly larger!
  have hy_ge : h0 ≤ hIntegral s := hIntegral_mono le_rfl hs0 hs1
  have hy_le : hIntegral s ≤ 1 / 2 := by rw [← hIntegral_one]; exact hIntegral_mono hs0 hs1 le_rfl
  rw [hDeriv_zero] at hsum_K
  have h8 : 8 * hDeriv s ≤ 8 * (h0 / 10 + K * (hIntegral s - h0)) := by linarith
  have hlin_cmp : 8 * (h0 / 10 + K * (hIntegral s - h0)) ≤
      (344 / 1000 : ℝ) + (2 - 344 / 1000) * (hIntegral s - 424 / 1000) / (76 / 1000) := by
    have hrew1 : 8 * (h0 / 10 + K * (hIntegral s - h0)) =
        2 - (2 - 8 * (h0 / 10)) * ((1 / 2 - hIntegral s) / (1 / 2 - h0)) := by
      dsimp only [K]
      have hden2 : 1 - 2 * h0 ≠ 0 := by linarith [hden_pos]
      have hden2' : 1 - h0 * 2 ≠ 0 := by linarith [hden_pos]
      field_simp [hden_pos.ne', hden2, hden2']; ring
    have hrew2 : (344 / 1000 : ℝ) + (2 - 344 / 1000) * (hIntegral s - 424 / 1000) / (76 / 1000) =
        2 - (2 - 344 / 1000) * ((1 / 2 - hIntegral s) / (76 / 1000)) := by ring
    rw [hrew1, hrew2]
    have hslope : (2 - 344 / 1000 : ℝ) / (76 / 1000) ≤ (2 - 8 * (h0 / 10)) / (1 / 2 - h0) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith [h0b.1, h0b.2]
    have hdiff_nn : 0 ≤ 1 / 2 - hIntegral s := by linarith
    have h1 : (2 - 344 / 1000 : ℝ) * ((1 / 2 - hIntegral s) / (76 / 1000)) =
        ((2 - 344 / 1000 : ℝ) / (76 / 1000)) * (1 / 2 - hIntegral s) := by ring
    have h2 : (2 - 8 * (h0 / 10)) * ((1 / 2 - hIntegral s) / (1 / 2 - h0)) =
        ((2 - 8 * (h0 / 10)) / (1 / 2 - h0)) * (1 / 2 - hIntegral s) := by ring
    rw [h1, h2]
    nlinarith
  exact le_trans h8 hlin_cmp

/-- Equation `(4)` secant bound for `hIntegral`: for `0 ≤ r ≤ s ≤ 1` with midpoint average
    `m = (h(r) + h(s)) / 2`, `8 (h(s) - h(r)) ≤ (s - r) * b_max(m)` and `8 (h(s) - h(r)) ≤ 2 (s - r)`. -/
lemma hIntegral_secant_bound {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs1 : s ≤ 1) :
    let m := (hIntegral r + hIntegral s) / 2
    8 * (hIntegral s - hIntegral r) ≤
      (s - r) * ((344 / 1000 : ℝ) + (2 - 344 / 1000) * (m - 424 / 1000) / (76 / 1000)) ∧
    8 * (hIntegral s - hIntegral r) ≤ 2 * (s - r) := by
  dsimp only
  refine ⟨?_, by linarith [hIntegral_sub_le_quarter hr0 hrs hs1]⟩
  rw [hIntegral_sub_eq_integral_hDeriv hr0 hrs hs1, ← intervalIntegral.integral_const_mul]
  have hint_l : IntervalIntegrable (fun t => 8 * hDeriv t) volume r s :=
    (hDeriv_intervalIntegrable hr0 hrs hs1).const_mul 8
  let a : ℝ := (2 - 344 / 1000) / (76 / 1000)
  let c0 : ℝ := 344 / 1000 - a * (424 / 1000)
  have hint_r : IntervalIntegrable (fun t => c0 + a * hIntegral t) volume r s :=
    intervalIntegrable_const.add ((hIntegral_intervalIntegrable hr0 hrs hs1).const_mul a)
  have hmono : ∫ t in r..s, 8 * hDeriv t ≤ ∫ t in r..s, (c0 + a * hIntegral t) := by
    refine intervalIntegral.integral_mono_on hrs hint_l hint_r fun t ht => ?_
    have hpt := hDeriv_le_affine_h (le_trans hr0 ht.1) (le_trans ht.2 hs1)
    dsimp only [a, c0]; linarith
  have hlin_int : ∫ t in r..s, (c0 + a * hIntegral t) =
      c0 * (s - r) + a * ∫ t in r..s, hIntegral t := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hIntegral_intervalIntegrable hr0 hrs hs1).const_mul a),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    ring
  have htrap := hIntegral_integral_le_trapezoid hr0 hrs hs1
  have ha_nn : 0 ≤ a := by dsimp only [a]; norm_num
  have hstep : c0 * (s - r) + a * ∫ t in r..s, hIntegral t ≤
      c0 * (s - r) + a * ((s - r) * ((hIntegral r + hIntegral s) / 2)) := by
    have := mul_le_mul_of_nonneg_left htrap ha_nn; linarith
  have heq : c0 * (s - r) + a * ((s - r) * ((hIntegral r + hIntegral s) / 2)) =
      (s - r) * ((344 / 1000 : ℝ) + (2 - 344 / 1000) * ((hIntegral r + hIntegral s) / 2 - 424 / 1000) / (76 / 1000)) := by
    dsimp only [a, c0]; ring
  calc ∫ t in r..s, 8 * hDeriv t
      ≤ ∫ t in r..s, (c0 + a * hIntegral t) := hmono
    _ = c0 * (s - r) + a * ∫ t in r..s, hIntegral t := hlin_int
    _ ≤ c0 * (s - r) + a * ((s - r) * ((hIntegral r + hIntegral s) / 2)) := hstep
    _ = (s - r) * ((344 / 1000 : ℝ) + (2 - 344 / 1000) * ((hIntegral r + hIntegral s) / 2 - 424 / 1000) / (76 / 1000)) := heq

/-- Certified lower bound `h(1 - 0.0064) > 0.49858` (used in Section 4 localization),
    proved in closed form via `hIntegral_closed_form` without summing 1,000 terms! -/
lemma hIntegral_one_sub_e_gt :
    (49858 / 100000 : ℝ) < hIntegral (1 - 64 / 10000 : ℝ) := by
  have hs_eq : (1 - 64 / 10000 : ℝ) = 621 / 625 := by norm_num
  rw [hs_eq, hIntegral_closed_form (by norm_num) (by norm_num)]
  have h1ms : (1 - 621 / 625 : ℝ) = (2 / 25 : ℝ) ^ 2 := by norm_num
  have hsq1ms : Real.sqrt (1 - 621 / 625 : ℝ) = 2 / 25 := by
    rw [h1ms, Real.sqrt_sq (by norm_num)]
  -- `arcsin(√(621/625)) = π/2 - arcsin(2/25)` via `sin(π/2 - arcsin(2/25)) = cos(arcsin(2/25)) = √(621/625)`
  have hasin_rel : Real.arcsin (Real.sqrt (621 / 625 : ℝ)) = Real.pi / 2 - Real.arcsin (2 / 25 : ℝ) := by
    have hcos : Real.cos (Real.arcsin (2 / 25 : ℝ)) = Real.sqrt (621 / 625 : ℝ) := by
      rw [Real.cos_arcsin]; norm_num
    have hsin : Real.sin (Real.pi / 2 - Real.arcsin (2 / 25 : ℝ)) = Real.sqrt (621 / 625 : ℝ) := by
      rw [Real.sin_pi_div_two_sub, hcos]
    have hlo : -(Real.pi / 2) ≤ Real.pi / 2 - Real.arcsin (2 / 25 : ℝ) := by
      have := Real.arcsin_le_pi_div_two (2 / 25 : ℝ); linarith [Real.pi_pos]
    have hhi : Real.pi / 2 - Real.arcsin (2 / 25 : ℝ) ≤ Real.pi / 2 := by
      have : 0 ≤ Real.arcsin (2 / 25 : ℝ) := Real.arcsin_nonneg.mpr (by norm_num)
      linarith
    rw [← hsin, Real.arcsin_sin hlo hhi]
  -- Upper bound `arcsin(2/25) ≤ 2/25 + (51/100) * (2/25)^3 / 3` via `∫_0^{2/25} 1/√(1-t²) dt`
  have hasin_hi : Real.arcsin (2 / 25 : ℝ) ≤ (2 / 25 : ℝ) + (51 / 100 : ℝ) * (2 / 25 : ℝ) ^ 3 / 3 := by
    have hftc : ∫ t in (0 : ℝ)..(2 / 25 : ℝ), (1 : ℝ) / Real.sqrt (1 - t ^ 2) = Real.arcsin (2 / 25 : ℝ) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 / 25 : ℝ),
          HasDerivAt Real.arcsin ((1 : ℝ) / Real.sqrt (1 - t ^ 2)) t := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2 / 25)] at ht
        simpa [one_div] using Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
      have hcont : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / Real.sqrt (1 - t ^ 2)) volume 0 (2 / 25) := by
        refine ContinuousOn.intervalIntegrable (fun t ht => ?_)
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2 / 25)] at ht
        have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        exact continuousAt_const.continuousWithinAt.div
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousAt.continuousWithinAt
          (Real.sqrt_pos.mpr hpos).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont, Real.arcsin_zero, sub_zero]
    have hpoly_int : ∫ t in (0 : ℝ)..(2 / 25 : ℝ), ((1 : ℝ) + (51 / 100 : ℝ) * t ^ 2) =
        (2 / 25 : ℝ) + (51 / 100 : ℝ) * (2 / 25 : ℝ) ^ 3 / 3 := by
      have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 / 25) := intervalIntegrable_const
      have h2 : IntervalIntegrable (fun t : ℝ => (51 / 100 : ℝ) * t ^ 2) volume 0 (2 / 25) :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
        integral_pow]
      norm_num
    rw [← hftc, ← hpoly_int]
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht => ?_
    · refine ContinuousOn.intervalIntegrable (fun t ht => ?_)
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2 / 25)] at ht
      have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact continuousAt_const.continuousWithinAt.div
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousAt.continuousWithinAt
        (Real.sqrt_pos.mpr hpos).ne'
    · exact (continuous_const.add (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _
    · have h1m : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hsq_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1m
      rw [div_le_iff₀ hsq_pos]
      have ht2 : t ^ 2 ≤ (2 / 25 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
      have hsq_ineq : 1 ≤ ((1 + (51 / 100 : ℝ) * t ^ 2) * Real.sqrt (1 - t ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1m.le]
        have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
        nlinarith [sq_nonneg (t ^ 2)]
      nlinarith [show 0 ≤ (1 + (51 / 100 : ℝ) * t ^ 2) * Real.sqrt (1 - t ^ 2) by positivity]
  have hsq_hi : Real.sqrt (621 / 625 : ℝ) < 249199 / 250000 := by
    have h1 : (621 / 625 : ℝ) < (249199 / 250000 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt (621 / 625 : ℝ)
        < Real.sqrt ((249199 / 250000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h1
      _ = 249199 / 250000 := Real.sqrt_sq (by norm_num)
  have hsq_pos : 0 < Real.sqrt (621 / 625 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have ⟨hpi_lo, hpi_hi⟩ := pi_bounds_d13
  have hasin_lo : (31415926535897 : ℝ) / (2 * 10 ^ 13) -
      ((2 / 25 : ℝ) + (51 / 100 : ℝ) * (2 / 25 : ℝ) ^ 3 / 3) <
      Real.arcsin (Real.sqrt (621 / 625 : ℝ)) := by
    rw [hasin_rel]; linarith
  have hnum_gt :
      (2 * (621 / 625 : ℝ) - 1) *
        ((31415926535897 : ℝ) / (2 * 10 ^ 13) -
          ((2 / 25 : ℝ) + (51 / 100 : ℝ) * (2 / 25 : ℝ) ^ 3 / 3)) / (249199 / 250000 : ℝ) + 2 / 25 <
      (2 * (621 / 625 : ℝ) - 1) * Real.arcsin (Real.sqrt (621 / 625 : ℝ)) /
        Real.sqrt (621 / 625 : ℝ) + Real.sqrt (1 - 621 / 625 : ℝ) := by
    rw [hsq1ms]
    have h1 : (2 * (621 / 625 : ℝ) - 1) *
        ((31415926535897 : ℝ) / (2 * 10 ^ 13) -
          ((2 / 25 : ℝ) + (51 / 100 : ℝ) * (2 / 25 : ℝ) ^ 3 / 3)) <
        (2 * (621 / 625 : ℝ) - 1) * Real.arcsin (Real.sqrt (621 / 625 : ℝ)) := by
      nlinarith
    have h2 : (2 * (621 / 625 : ℝ) - 1) *
        ((31415926535897 : ℝ) / (2 * 10 ^ 13) -
          ((2 / 25 : ℝ) + (51 / 100 : ℝ) * (2 / 25 : ℝ) ^ 3 / 3)) / (249199 / 250000 : ℝ) <
        (2 * (621 / 625 : ℝ) - 1) * Real.arcsin (Real.sqrt (621 / 625 : ℝ)) /
          Real.sqrt (621 / 625 : ℝ) := by
      calc _ < (2 * (621 / 625 : ℝ) - 1) *
              ((31415926535897 : ℝ) / (2 * 10 ^ 13) -
                ((2 / 25 : ℝ) + (51 / 100 : ℝ) * (2 / 25 : ℝ) ^ 3 / 3)) / Real.sqrt (621 / 625 : ℝ) :=
            div_lt_div_of_pos_left (by norm_num) hsq_pos hsq_hi
        _ < _ := div_lt_div_of_pos_right h1 hsq_pos
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [lt_div_iff₀ (by positivity : 0 < Real.pi * (621 / 625 : ℝ))]
  nlinarith

/-- Computable partial sum of `∑_{j < N} (2j + 1) isoCoeff j * q^j` over `ℚ`. -/
def isoDerivPartSumRat (q : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => isoDerivPartSumRat q n + (2 * (n : ℚ) + 1) * isoCoeffRat n * q ^ n

lemma isoDerivPartSumRat_cast (q : ℚ) (N : ℕ) :
    (isoDerivPartSumRat q N : ℝ) = ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * isoCoeff j * (q : ℝ) ^ j := by
  induction N with
  | zero => simp [isoDerivPartSumRat]
  | succ n ih =>
    rw [isoDerivPartSumRat, Finset.sum_range_succ, Rat.cast_add, ih, Rat.cast_mul, Rat.cast_mul,
      Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow,
      isoCoeffRat_cast]

/-- Upper slope bound `f(x₂) - f(x₁) ≤ 0.294 (x₂ - x₁)` for `0 ≤ x₁ ≤ x₂ ≤ 1/3`, used in Section 5. -/
lemma fIso_lip_third {x₁ x₂ : ℝ} (h0 : 0 ≤ x₁) (h12 : x₁ ≤ x₂) (h2 : x₂ ≤ 1 / 3) :
    fIso x₂ - fIso x₁ ≤ (294 / 1000 : ℝ) * (x₂ - x₁) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < cConst := by unfold cConst; positivity
  have hsub_eq : fIso x₂ - fIso x₁ =
      cConst * ∑' j : ℕ, isoCoeff j * (x₂ ^ (2 * j + 1) - x₁ ^ (2 * j + 1)) := by
    unfold fIso
    have hs1 : Summable (fun j : ℕ => isoCoeff j * x₁ ^ (2 * j + 1)) := by
      have h := (summable_fSeriesTerm (x := x₁) (by rw [abs_of_nonneg h0]; linarith)).mul_left x₁
      convert h using 1; funext j; rw [fSeriesTerm_eq, pow_succ]; ring
    have hs2 : Summable (fun j : ℕ => isoCoeff j * x₂ ^ (2 * j + 1)) := by
      have h := (summable_fSeriesTerm (x := x₂) (by rw [abs_of_nonneg (le_trans h0 h12)]; linarith)).mul_left x₂
      convert h using 1; funext j; rw [fSeriesTerm_eq, pow_succ]; ring
    have he1 : x₁ * ∑' j : ℕ, fSeriesTerm x₁ j = ∑' j : ℕ, isoCoeff j * x₁ ^ (2 * j + 1) := by
      rw [← tsum_mul_left]; congr 1; funext j; rw [fSeriesTerm_eq, pow_succ]; ring
    have he2 : x₂ * ∑' j : ℕ, fSeriesTerm x₂ j = ∑' j : ℕ, isoCoeff j * x₂ ^ (2 * j + 1) := by
      rw [← tsum_mul_left]; congr 1; funext j; rw [fSeriesTerm_eq, pow_succ]; ring
    rw [mul_assoc, mul_assoc, he1, he2, ← mul_sub, ← hs2.tsum_sub hs1]
    congr 1; apply tsum_congr; intro j; ring
  have hpow_lip : ∀ j : ℕ, x₂ ^ (2 * j + 1) - x₁ ^ (2 * j + 1) ≤
      (x₂ - x₁) * ((2 * (j : ℝ) + 1) * (1 / 9 : ℝ) ^ j) := by
    intro j
    have hint : x₂ ^ (2 * j + 1) - x₁ ^ (2 * j + 1) =
        ∫ t in x₁..x₂, (2 * (j : ℝ) + 1) * t ^ (2 * j) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hne]
    rw [hint]
    have hconst : ∫ _t in x₁..x₂, (2 * (j : ℝ) + 1) * (1 / 9 : ℝ) ^ j =
        (x₂ - x₁) * ((2 * (j : ℝ) + 1) * (1 / 9 : ℝ) ^ j) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on h12
      ((continuous_const.mul (continuous_pow (2 * j))).intervalIntegrable _ _)
      intervalIntegrable_const fun t ht => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [pow_mul]
    have ht2 : t ^ 2 ≤ 1 / 9 := by nlinarith [ht.1, ht.2, h0, h2]
    exact pow_le_pow_left₀ (sq_nonneg t) ht2 j
  have hsumm_d : Summable (fun j : ℕ => (2 * (j : ℝ) + 1) * isoCoeff j * (1 / 9 : ℝ) ^ j) := by
    have h1 : Summable (fun j : ℕ => (2 * (j : ℝ) + 1) * isoCoeff j) := by
      have h := (tsum_nat_mul_isoCoeff.1.mul_left 2).add summable_isoCoeff
      convert h using 1; funext j; ring
    refine Summable.of_nonneg_of_le (fun j => by have := isoCoeff_pos j; positivity)
      (fun j => mul_le_of_le_one_right (by have := isoCoeff_pos j; positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))) h1
  have htsum_bound : ∑' j : ℕ, isoCoeff j * (x₂ ^ (2 * j + 1) - x₁ ^ (2 * j + 1)) ≤
      (x₂ - x₁) * ∑' j : ℕ, (2 * (j : ℝ) + 1) * isoCoeff j * (1 / 9 : ℝ) ^ j := by
    rw [← tsum_mul_left]
    have hs_lhs : Summable (fun j : ℕ => isoCoeff j * (x₂ ^ (2 * j + 1) - x₁ ^ (2 * j + 1))) := by
      refine Summable.of_nonneg_of_le
        (fun j => mul_nonneg (isoCoeff_pos j).le (sub_nonneg.mpr (pow_le_pow_left₀ h0 h12 _)))
        (fun j => by
          have := hpow_lip j; have hc := isoCoeff_pos j
          nlinarith)
        (hsumm_d.mul_left (x₂ - x₁))
    refine hs_lhs.tsum_le_tsum (fun j => ?_) (hsumm_d.mul_left (x₂ - x₁))
    have := hpow_lip j; have hc := isoCoeff_pos j; nlinarith
  -- Numeric bound: `cConst * ∑' j, (2j + 1) isoCoeff j * (1/9)^j < 294 / 1000`
  have hnum_lt : cConst * ∑' j : ℕ, (2 * (j : ℝ) + 1) * isoCoeff j * (1 / 9 : ℝ) ^ j < 294 / 1000 := by
    have hsplit := hsumm_d.sum_add_tsum_nat_add 10
    have hrat : isoDerivPartSumRat (1 / 9) 10 < 1039 / 1000 := by
      norm_num [isoDerivPartSumRat, isoCoeffRat]
    have hS_lt : ∑ j ∈ Finset.range 10, (2 * (j : ℝ) + 1) * isoCoeff j * (1 / 9 : ℝ) ^ j < 1039 / 1000 := by
      have h := isoDerivPartSumRat_cast (1 / 9) 10
      have hq : ((1 / 9 : ℚ) : ℝ) = (1 / 9 : ℝ) := by norm_num
      rw [hq] at h; rw [← h]
      have hcast : (isoDerivPartSumRat (1 / 9) 10 : ℝ) < ((1039 / 1000 : ℚ) : ℝ) := by
        exact_mod_cast hrat
      norm_num at hcast ⊢; exact hcast
    have h1 : Summable (fun j : ℕ => (2 * (j : ℝ) + 1) * isoCoeff j) := by
      have h := (tsum_nat_mul_isoCoeff.1.mul_left 2).add summable_isoCoeff
      convert h using 1; funext j; ring
    have htot_sum : ∑' j : ℕ, (2 * (j : ℝ) + 1) * isoCoeff j = 3 * Real.pi / 4 := by
      have h := (tsum_nat_mul_isoCoeff.1.mul_left 2).tsum_add summable_isoCoeff
      have heq : ∑' j : ℕ, (2 * (j : ℝ) + 1) * isoCoeff j =
          (∑' j : ℕ, 2 * ((j : ℝ) * isoCoeff j)) + ∑' j : ℕ, isoCoeff j := by
        rw [← h]; congr 1; funext j; ring
      rw [heq, tsum_mul_left, tsum_nat_mul_isoCoeff.2, tsum_isoCoeff]; ring
    have htail_le : ∑' j : ℕ, (2 * ((j + 10 : ℕ) : ℝ) + 1) * isoCoeff (j + 10) * (1 / 9 : ℝ) ^ (j + 10) ≤
        (1 / 9 : ℝ) ^ 10 * (3 * Real.pi / 4) := by
      have hstep1 : ∑' j : ℕ, (2 * ((j + 10 : ℕ) : ℝ) + 1) * isoCoeff (j + 10) * (1 / 9 : ℝ) ^ (j + 10) ≤
          (1 / 9 : ℝ) ^ 10 * ∑' j : ℕ, (2 * ((j + 10 : ℕ) : ℝ) + 1) * isoCoeff (j + 10) := by
        rw [← tsum_mul_left]
        refine ((summable_nat_add_iff 10).mpr hsumm_d).tsum_le_tsum (fun j => ?_)
          (((summable_nat_add_iff 10).mpr h1).mul_left _)
        rw [pow_add]
        have hle : (1 / 9 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hc := isoCoeff_pos (j + 10)
        have hnn : 0 ≤ (2 * ((j + 10 : ℕ) : ℝ) + 1) * isoCoeff (j + 10) := by positivity
        calc (2 * ((j + 10 : ℕ) : ℝ) + 1) * isoCoeff (j + 10) * ((1 / 9 : ℝ) ^ j * (1 / 9 : ℝ) ^ 10)
            = (1 / 9 : ℝ) ^ 10 * (((2 * ((j + 10 : ℕ) : ℝ) + 1) * isoCoeff (j + 10)) * (1 / 9 : ℝ) ^ j) := by ring
          _ ≤ (1 / 9 : ℝ) ^ 10 * ((2 * ((j + 10 : ℕ) : ℝ) + 1) * isoCoeff (j + 10)) :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hnn hle) (by positivity)
      have hstep2 : ∑' j : ℕ, (2 * ((j + 10 : ℕ) : ℝ) + 1) * isoCoeff (j + 10) ≤ 3 * Real.pi / 4 := by
        rw [← htot_sum]
        have hs := h1.sum_add_tsum_nat_add 10
        have hsnn : 0 ≤ ∑ j ∈ Finset.range 10, (2 * (j : ℝ) + 1) * isoCoeff j :=
          Finset.sum_nonneg fun j _ => by have := isoCoeff_pos j; positivity
        linarith
      exact le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    have hc_hi : cConst < (8 : ℝ) / (9 * ((31415926535897 : ℝ) / 10 ^ 13)) := by
      unfold cConst
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith [pi_bounds_d13.1])
    have hc_tail : cConst * ((1 / 9 : ℝ) ^ 10 * (3 * Real.pi / 4)) = (2 / 3 : ℝ) * (1 / 9 : ℝ) ^ 10 := by
      unfold cConst; field_simp [Real.pi_ne_zero]; ring
    rw [← hsplit, mul_add]
    have h1_lt : cConst * ∑ j ∈ Finset.range 10, (2 * (j : ℝ) + 1) * isoCoeff j * (1 / 9 : ℝ) ^ j <
        (8 : ℝ) / (9 * ((31415926535897 : ℝ) / 10 ^ 13)) * (1039 / 1000 : ℝ) :=
      mul_lt_mul'' hc_hi hS_lt hc_pos.le
        (Finset.sum_nonneg fun j _ => by have := isoCoeff_pos j; positivity)
    have h2_le : cConst * ∑' j : ℕ, (2 * ((j + 10 : ℕ) : ℝ) + 1) * isoCoeff (j + 10) * (1 / 9 : ℝ) ^ (j + 10) ≤
        (2 / 3 : ℝ) * (1 / 9 : ℝ) ^ 10 := by
      rw [← hc_tail]; exact mul_le_mul_of_nonneg_left htail_le hc_pos.le
    have hnum_check : (8 : ℝ) / (9 * ((31415926535897 : ℝ) / 10 ^ 13)) * (1039 / 1000 : ℝ) +
        (2 / 3 : ℝ) * (1 / 9 : ℝ) ^ 10 < 294 / 1000 := by norm_num
    linarith [h1_lt, h2_le, hnum_check]
  rw [hsub_eq]
  have hsr : 0 ≤ x₂ - x₁ := sub_nonneg.mpr h12
  calc cConst * ∑' j : ℕ, isoCoeff j * (x₂ ^ (2 * j + 1) - x₁ ^ (2 * j + 1))
      ≤ cConst * ((x₂ - x₁) * ∑' j : ℕ, (2 * (j : ℝ) + 1) * isoCoeff j * (1 / 9 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left htsum_bound hc_pos.le
    _ = (cConst * ∑' j : ℕ, (2 * (j : ℝ) + 1) * isoCoeff j * (1 / 9 : ℝ) ^ j) * (x₂ - x₁) := by ring
    _ ≤ (294 / 1000 : ℝ) * (x₂ - x₁) := mul_le_mul_of_nonneg_right hnum_lt.le hsr

/-! ## Schwinger Double Integral `qIntegral` and Equation `(2)` -/

lemma betaDensity_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ betaDensity u := by
  unfold betaDensity
  have hr : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu0 _
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  positivity

lemma betaDensity_measurable : Measurable betaDensity := by
  unfold betaDensity; fun_prop

lemma betaDensity_mul_pow_integrableOn (j : ℕ) :
    IntegrableOn (fun u : ℝ => betaDensity u * u ^ j) (Set.Ioo (0 : ℝ) 1) volume := by
  have h1 : IntervalIntegrable (fun u : ℝ => (3 / 4 : ℝ) * (u ^ ((j : ℝ) - 1 / 2) - u ^ ((j : ℝ) + 1 / 2)))
      volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) j])).sub
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) j]))).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1
  refine MeasureTheory.IntegrableOn.congr_fun h1 (fun u hu => ?_) measurableSet_Ioo
  unfold betaDensity
  rw [mul_assoc, mul_assoc, ← mul_assoc (u ^ (-(1 / 2 : ℝ))), rpow_beta_split j hu.1]

lemma betaDensity_intervalIntegrable : IntervalIntegrable betaDensity volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  simpa using betaDensity_mul_pow_integrableOn 0

/-- Continuity (hence `AEStronglyMeasurable`) of `u ↦ ∫ v in 0..1, betaDensity v * g u v` on `(0, 1)`
    when each weighted section in `v` is a.e. strongly measurable on `(0, 1)`, `g` is continuous in `u`
    on `(0, 1)` for each `v ∈ (0, 1)`, and the local bounds around each `u₀ ∈ (0, 1)` are uniform over
    `v ∈ (0, 1)`. -/
lemma double_beta_inner_continuousOn {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      AEStronglyMeasurable (fun v => betaDensity v * g u v) (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hg_cont : ∀ u₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt (fun u => g u v) u₀)
    (hg_bd : ∀ u₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u, |u - u₀| < δ → ∀ v ∈ Set.Ioo (0 : ℝ) 1, |g u v| ≤ M) :
    ContinuousOn (fun u => ∫ v in (0 : ℝ)..1, betaDensity v * g u v) (Set.Ioo (0 : ℝ) 1) := by
  intro u₀ hu₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_seq_tendsto]
  intro un hun
  obtain ⟨δ, hδ, M, hM, hbd⟩ := hg_bd u₀ hu₀
  have hev_ioo : ∀ᶠ k in atTop, un k ∈ Set.Ioo (0 : ℝ) 1 :=
    hun.eventually (isOpen_Ioo.mem_nhds hu₀)
  have hev_ball : ∀ᶠ k in atTop, |un k - u₀| < δ := by
    have hmem : {u : ℝ | |u - u₀| < δ} ∈ nhds u₀ := by
      simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds u₀ hδ
    exact hun.eventually hmem
  have hseq_eq : ∀ᶠ k in atTop,
      (∫ v in (0 : ℝ)..1, betaDensity v * g (un k) v) =
      ∫ v in Set.Ioo (0 : ℝ) 1, betaDensity v * g (un k) v :=
    Filter.Eventually.of_forall fun k => by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have htail : Tendsto (fun k => ∫ v in Set.Ioo (0 : ℝ) 1,
      betaDensity v * (if un k ∈ Set.Ioo (0 : ℝ) 1 ∧ |un k - u₀| < δ then g (un k) v else g u₀ v))
      atTop (nhds (∫ v in Set.Ioo (0 : ℝ) 1, betaDensity v * g u₀ v)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun v => M * betaDensity v) ?_ ?_ ?_ ?_
    · intro k
      by_cases hk : un k ∈ Set.Ioo (0 : ℝ) 1 ∧ |un k - u₀| < δ
      · have hfun : (fun v => betaDensity v *
            (if un k ∈ Set.Ioo (0 : ℝ) 1 ∧ |un k - u₀| < δ then g (un k) v else g u₀ v)) =
            fun v => betaDensity v * g (un k) v := by
          funext v; rw [ite_eq_left_iff.mpr (fun h => absurd hk h)]
        rw [hfun]; exact hg_meas (un k) hk.1
      · have hfun : (fun v => betaDensity v *
            (if un k ∈ Set.Ioo (0 : ℝ) 1 ∧ |un k - u₀| < δ then g (un k) v else g u₀ v)) =
            fun v => betaDensity v * g u₀ v := by
          funext v; rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
        rw [hfun]; exact hg_meas u₀ hu₀
    · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        betaDensity_intervalIntegrable).const_mul M
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hbv := betaDensity_nonneg hv.1.le hv.2.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbv]
      by_cases hk : un k ∈ Set.Ioo (0 : ℝ) 1 ∧ |un k - u₀| < δ
      · rw [ite_eq_left_iff.mpr (fun h => absurd hk h)]; have hle := hbd (un k) hk.2 v hv; nlinarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]; have hle := hbd u₀ (by simp [hδ]) v hv; nlinarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hlim : Tendsto (fun k => betaDensity v * g (un k) v) atTop
          (nhds (betaDensity v * g u₀ v)) :=
        ((hg_cont u₀ hu₀ v hv).tendsto.comp hun).const_mul (betaDensity v)
      refine hlim.congr' ?_
      filter_upwards [hev_ioo, hev_ball] with k hk1 hk2
      simp [hk1, hk2]
  refine htail.congr' ?_
  filter_upwards [hev_ioo, hev_ball, hseq_eq] with k hk1 hk2 hEq
  dsimp only [Function.comp_apply]
  rw [hEq]; congr 1; funext v; simp [hk1, hk2]

/-- Exact double Beta(1/2, 2) integral of `z^j = (u v)^j`:
    `∫_0^1 ∫_0^1 β(u) β(v) (u v)^j dv du = ((1/2)_j / (5/2)_j)^2`. -/
lemma double_beta_moment (j : ℕ) :
    ∫ u in (0 : ℝ)..1, betaDensity u * (∫ v in (0 : ℝ)..1, betaDensity v * (u * v) ^ j) =
      (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 := by
  have hinner : ∀ u : ℝ, ∫ v in (0 : ℝ)..1, betaDensity v * (u * v) ^ j =
      u ^ j * (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) := by
    intro u
    have h1 : ∀ v : ℝ, betaDensity v * (u * v) ^ j = u ^ j * (betaDensity v * v ^ j) := by
      intro v; rw [mul_pow]; ring
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul, betaDensity_moment j]
  simp_rw [hinner]
  have h2 : ∀ u : ℝ, betaDensity u * (u ^ j * (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j)) =
      (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * (betaDensity u * u ^ j) := by
    intro u; ring
  simp_rw [h2]
  rw [intervalIntegral.integral_const_mul, betaDensity_moment j, sq]

/-- Exact Schwinger expectation of `(1 - u v x^2)^{-a}` for `a > 0`, `0 ≤ x ≤ 1` when convergent:
    `∫_0^1 β(u) ∫_0^1 β(v) (1 - u v x^2)^{-a} dv du = ∑' j, ((a)_j / j!) ((1/2)_j / (5/2)_j)^2 x^{2j}`. -/
lemma double_beta_inv_rpow_eq_tsum {a x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hsumm : Summable (fun j : ℕ =>
      (pochhammer a j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 * x ^ (2 * j))) :
    ∫ u in (0 : ℝ)..1, betaDensity u *
      (∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v * x ^ 2) ^ (-a)) =
    ∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
      (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 * x ^ (2 * j) := by
  have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
  have hrat_nn : ∀ j : ℕ, 0 ≤ pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j := fun j =>
    div_nonneg (pochhammer_pos (by norm_num) j).le (pochhammer_pos (by norm_num) j).le
  have hrat_le1 : ∀ j : ℕ, pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j ≤ 1 := fun j => by
    rw [pochhammer_half_div_five_halves, div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hp_nn : ∀ j : ℕ, 0 ≤ pochhammer a j / (Nat.factorial j : ℝ) := fun j =>
    div_nonneg (pochhammer_pos ha j).le (by exact_mod_cast (Nat.factorial_pos j).le)
  have hinner : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v * x ^ 2) ^ (-a) =
      ∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * (u * x ^ 2) ^ j := by
    intro u hu
    have hux_lt1 : u * x ^ 2 < 1 := by nlinarith [hu.1, hu.2, sq_nonneg x]
    have hux_nn : 0 ≤ u * x ^ 2 := mul_nonneg hu.1.le (sq_nonneg x)
    have hhs_ux := hasSum_pochhammer_inv_rpow ha hux_nn hux_lt1
    have hpt : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (betaDensity v * (1 - u * v * x ^ 2) ^ (-a)) =
        ∑' j : ℕ, ENNReal.ofReal ((pochhammer a j / (Nat.factorial j : ℝ)) * (u * x ^ 2) ^ j *
          (betaDensity v * v ^ j)) := by
      intro v hv
      have harg_nn : 0 ≤ u * v * x ^ 2 := by nlinarith [hu.1, hv.1, sq_nonneg x]
      have harg_lt : u * v * x ^ 2 < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2, sq_nonneg x]
      have hhs := (hasSum_pochhammer_inv_rpow ha harg_nn harg_lt).mul_left (betaDensity v)
      have hbv := betaDensity_nonneg hv.1.le hv.2.le
      have heq_t : ∀ j : ℕ,
          betaDensity v * ((pochhammer a j / (Nat.factorial j : ℝ)) * (u * v * x ^ 2) ^ j) =
          (pochhammer a j / (Nat.factorial j : ℝ)) * (u * x ^ 2) ^ j * (betaDensity v * v ^ j) := by
        intro j; rw [show u * v * x ^ 2 = (u * x ^ 2) * v by ring, mul_pow]; ring
      simp_rw [← heq_t]
      rw [← hhs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg hbv (mul_nonneg (hp_nn j) (pow_nonneg harg_nn j))) hhs.summable]
    have hlint : ∫⁻ v in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (betaDensity v * (1 - u * v * x ^ 2) ^ (-a)) =
        ENNReal.ofReal (∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
          (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * (u * x ^ 2) ^ j) := by
      have hmeas_v : ∀ j : ℕ, AEMeasurable
          (fun v : ℝ => ENNReal.ofReal ((pochhammer a j / (Nat.factorial j : ℝ)) * (u * x ^ 2) ^ j *
            (betaDensity v * v ^ j))) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun j =>
        (Measurable.ennreal_ofReal
          (measurable_const.mul (betaDensity_measurable.mul (measurable_id.pow_const j)))).aemeasurable
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hpt,
        MeasureTheory.lintegral_tsum hmeas_v]
      have ht_int : ∀ j : ℕ,
          ∫⁻ v in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((pochhammer a j / (Nat.factorial j : ℝ)) * (u * x ^ 2) ^ j *
              (betaDensity v * v ^ j)) =
          ENNReal.ofReal ((pochhammer a j / (Nat.factorial j : ℝ)) *
            (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * (u * x ^ 2) ^ j) := by
        intro j
        have hint : IntegrableOn (fun v : ℝ => (pochhammer a j / (Nat.factorial j : ℝ)) *
            (u * x ^ 2) ^ j * (betaDensity v * v ^ j)) (Set.Ioo (0 : ℝ) 1) volume :=
          (betaDensity_mul_pow_integrableOn j).const_mul _
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint]
        · rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le zero_le_one, betaDensity_moment j]; ring_nf
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          exact mul_nonneg (mul_nonneg (hp_nn j) (pow_nonneg hux_nn j))
            (mul_nonneg (betaDensity_nonneg hv.1.le hv.2.le) (pow_nonneg hv.1.le j))
      simp_rw [ht_int]
      have hsumm_u : Summable (fun j : ℕ => (pochhammer a j / (Nat.factorial j : ℝ)) *
          (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * (u * x ^ 2) ^ j) := by
        refine Summable.of_nonneg_of_le
          (fun j => mul_nonneg (mul_nonneg (hp_nn j) (hrat_nn j)) (pow_nonneg hux_nn j))
          (fun j => ?_) hhs_ux.summable
        have hnn : 0 ≤ (pochhammer a j / (Nat.factorial j : ℝ)) * (u * x ^ 2) ^ j :=
          mul_nonneg (hp_nn j) (pow_nonneg hux_nn j)
        nlinarith [hrat_le1 j]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (mul_nonneg (hp_nn j) (hrat_nn j)) (pow_nonneg hux_nn j)) hsumm_u]
    have hint_v : IntegrableOn (fun v : ℝ => betaDensity v * (1 - u * v * x ^ 2) ^ (-a))
        (Set.Ioo (0 : ℝ) 1) volume := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp ?_
      refine betaDensity_intervalIntegrable.mul_continuousOn fun v hv => ?_
      rw [Set.uIcc_of_le zero_le_one] at hv
      have h1m : 0 < 1 - u * v * x ^ 2 := by nlinarith [hu.1, hu.2, hv.1, hv.2, sq_nonneg x]
      exact ((continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)).rpow
        continuousAt_const (Or.inl h1m.ne')).continuousWithinAt
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hboch := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_v (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      exact mul_nonneg (betaDensity_nonneg hv.1.le hv.2.le)
        (Real.rpow_nonneg (by nlinarith [hu.1, hu.2, hv.1, hv.2, sq_nonneg x]) _))
    rw [hlint] at hboch
    have hnn1 : 0 ≤ ∫ v in Set.Ioo (0 : ℝ) 1, betaDensity v * (1 - u * v * x ^ 2) ^ (-a) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun v hv =>
        mul_nonneg (betaDensity_nonneg hv.1.le hv.2.le)
          (Real.rpow_nonneg (by nlinarith [hu.1, hu.2, hv.1, hv.2, sq_nonneg x]) _)
    have hnn2 : 0 ≤ ∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * (u * x ^ 2) ^ j :=
      tsum_nonneg fun j => mul_nonneg (mul_nonneg (hp_nn j) (hrat_nn j)) (pow_nonneg hux_nn j)
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hboch
  -- Outer integral via Tonelli on `u ∈ (0, 1)`
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, betaDensity u *
      (∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v * x ^ 2) ^ (-a)) =
      ∫ u in Set.Ioo (0 : ℝ) 1, ∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    rw [hinner u hu, ← tsum_mul_left]
    apply tsum_congr; intro j; rw [mul_pow, ← pow_mul]; ring
  rw [hcongr]
  have hsumm_u_all : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Summable (fun j : ℕ => (pochhammer a j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j)) := by
    intro u hu
    have hux_lt1 : u * x ^ 2 < 1 := by nlinarith [hu.1, hu.2, sq_nonneg x]
    have hhs_ux := hasSum_pochhammer_inv_rpow ha (mul_nonneg hu.1.le (sq_nonneg x)) hux_lt1
    have hbu := betaDensity_nonneg hu.1.le hu.2.le
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (mul_nonneg (mul_nonneg (hp_nn j) (hrat_nn j)) (pow_nonneg hx0 _))
        (mul_nonneg hbu (pow_nonneg hu.1.le j)))
      (fun j => ?_) (hhs_ux.summable.mul_left (betaDensity u))
    have hpow : x ^ (2 * j) * u ^ j = (u * x ^ 2) ^ j := by rw [mul_pow, pow_mul]; ring
    have hnn : 0 ≤ betaDensity u * ((pochhammer a j / (Nat.factorial j : ℝ)) * (u * x ^ 2) ^ j) :=
      mul_nonneg hbu (mul_nonneg (hp_nn j) (pow_nonneg (mul_nonneg hu.1.le (sq_nonneg x)) j))
    calc (pochhammer a j / (Nat.factorial j : ℝ)) *
          (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j)
        = (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) *
          (betaDensity u * ((pochhammer a j / (Nat.factorial j : ℝ)) * (x ^ (2 * j) * u ^ j))) := by ring
      _ = (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) *
          (betaDensity u * ((pochhammer a j / (Nat.factorial j : ℝ)) * (u * x ^ 2) ^ j)) := by rw [hpow]
      _ ≤ 1 * (betaDensity u * ((pochhammer a j / (Nat.factorial j : ℝ)) * (u * x ^ 2) ^ j)) :=
          mul_le_mul_of_nonneg_right (hrat_le1 j) hnn
      _ = _ := one_mul _
  have hpt_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j)) =
      ∑' j : ℕ, ENNReal.ofReal ((pochhammer a j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j)) :=
    fun u hu => ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (mul_nonneg (mul_nonneg (hp_nn j) (hrat_nn j)) (pow_nonneg hx0 _))
        (mul_nonneg (betaDensity_nonneg hu.1.le hu.2.le) (pow_nonneg hu.1.le j)))
      (hsumm_u_all u hu)
  have hlint_u : ∫⁻ u in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j)) =
      ENNReal.ofReal (∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 * x ^ (2 * j)) := by
    have hmeas_u : ∀ j : ℕ, AEMeasurable
        (fun u : ℝ => ENNReal.ofReal ((pochhammer a j / (Nat.factorial j : ℝ)) *
          (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j)))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun j =>
      (Measurable.ennreal_ofReal
        (measurable_const.mul (betaDensity_measurable.mul (measurable_id.pow_const j)))).aemeasurable
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hpt_u,
      MeasureTheory.lintegral_tsum hmeas_u]
    have hterm_u : ∀ j : ℕ,
        ∫⁻ u in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((pochhammer a j / (Nat.factorial j : ℝ)) *
            (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j)) =
        ENNReal.ofReal ((pochhammer a j / (Nat.factorial j : ℝ)) *
          (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 * x ^ (2 * j)) := by
      intro j
      have hint : IntegrableOn (fun u : ℝ => (pochhammer a j / (Nat.factorial j : ℝ)) *
          (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j))
          (Set.Ioo (0 : ℝ) 1) volume :=
        (betaDensity_mul_pow_integrableOn j).const_mul _
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint]
      · rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one, betaDensity_moment j]; ring_nf
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact mul_nonneg (mul_nonneg (mul_nonneg (hp_nn j) (hrat_nn j)) (pow_nonneg hx0 _))
          (mul_nonneg (betaDensity_nonneg hu.1.le hu.2.le) (pow_nonneg hu.1.le j))
    simp_rw [hterm_u]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (mul_nonneg (hp_nn j) (sq_nonneg _)) (pow_nonneg hx0 _)) hsumm]
  have hint_u : IntegrableOn (fun u : ℝ => ∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
      (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j))
      (Set.Ioo (0 : ℝ) 1) volume := by
    refine ⟨?_, ?_⟩
    · refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N u => ∑ j ∈ Finset.range N, (pochhammer a j / (Nat.factorial j : ℝ)) *
          (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j))
        (fun N => (Finset.measurable_sum (Finset.range N) fun j _ =>
          measurable_const.mul (betaDensity_measurable.mul (measurable_id.pow_const j))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (hsumm_u_all u hu).hasSum.tendsto_sum_nat
    · rw [HasFiniteIntegral]
      have heq : ∫⁻ u in Set.Ioo (0 : ℝ) 1,
          ‖∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
            (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j)‖ₑ =
          ∫⁻ u in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
              (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j)) := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        exact Real.enorm_eq_ofReal (tsum_nonneg fun j =>
          mul_nonneg (mul_nonneg (mul_nonneg (hp_nn j) (hrat_nn j)) (pow_nonneg hx0 _))
            (mul_nonneg (betaDensity_nonneg hu.1.le hu.2.le) (pow_nonneg hu.1.le j)))
      rw [heq, hlint_u]; exact ENNReal.ofReal_lt_top
  have hboch := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_u (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact tsum_nonneg fun j =>
      mul_nonneg (mul_nonneg (mul_nonneg (hp_nn j) (hrat_nn j)) (pow_nonneg hx0 _))
        (mul_nonneg (betaDensity_nonneg hu.1.le hu.2.le) (pow_nonneg hu.1.le j)))
  rw [hlint_u] at hboch
  have hnn1 : 0 ≤ ∫ u in Set.Ioo (0 : ℝ) 1,
      ∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) * x ^ (2 * j) * (betaDensity u * u ^ j) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun u hu => tsum_nonneg fun j =>
      mul_nonneg (mul_nonneg (mul_nonneg (hp_nn j) (hrat_nn j)) (pow_nonneg hx0 _))
        (mul_nonneg (betaDensity_nonneg hu.1.le hu.2.le) (pow_nonneg hu.1.le j))
  have hnn2 : 0 ≤ ∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
      (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 * x ^ (2 * j) :=
    tsum_nonneg fun j => mul_nonneg (mul_nonneg (hp_nn j) (sq_nonneg _)) (pow_nonneg hx0 _)
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hboch

/-- Helper: continuity of `v ↦ (1 - c * v) ^ p` whenever `1 - c * v ≠ 0`. -/
lemma continuousAt_one_sub_mul_rpow {c v p : ℝ} (h : 1 - c * v ≠ 0) :
    ContinuousAt (fun y : ℝ => (1 - c * y) ^ p) v :=
  (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow continuousAt_const (Or.inl h)

/-- Helper: continuity of `u ↦ (1 - u * c) ^ p` whenever `1 - u * c ≠ 0`. -/
lemma continuousAt_one_sub_var_mul_rpow {u c p : ℝ} (h : 1 - u * c ≠ 0) :
    ContinuousAt (fun y : ℝ => (1 - y * c) ^ p) u :=
  (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow continuousAt_const (Or.inl h)

lemma mul_mul_sq_le_one {u v t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht2 : t ^ 2 ≤ 1) : u * v * t ^ 2 ≤ 1 := by
  have huv : u * v ≤ 1 := by nlinarith
  have h1 : u * v * t ^ 2 ≤ u * v * 1 := mul_le_mul_of_nonneg_left ht2 (mul_nonneg hu0 hv0)
  linarith

lemma one_sub_mul_mul_sq_pos {u v t : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht2 : t ^ 2 ≤ 1) : 0 < 1 - u * v * t ^ 2 := by
  have huv : u * v < 1 := by nlinarith
  have h1 : u * v * t ^ 2 ≤ u * v := mul_le_of_le_one_right (by positivity) ht2
  linarith

lemma one_sub_mul_le_one_sub_mul_sq {u v t : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (ht2 : t ^ 2 ≤ 1) : 1 - u * v ≤ 1 - u * v * t ^ 2 := by
  have h1 : u * v * t ^ 2 ≤ u * v := mul_le_of_le_one_right (mul_nonneg hu0 hv0) ht2
  linarith

/-- For `a > 0`, summability of the series weighted by the squared beta moments justifies
    integration of the outer Schwinger integrand over `[0, 1]`. -/
lemma double_beta_inv_rpow_integrable {a : ℝ} (ha : 0 < a)
    (hsumm : Summable (fun j : ℕ =>
      (pochhammer a j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2)) :
    IntervalIntegrable (fun u => betaDensity u *
      ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-a)) volume 0 1 := by
  have hcont_inner : ContinuousOn (fun u => ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-a))
      (Set.Ioo (0 : ℝ) 1) := by
    refine double_beta_inner_continuousOn ?_ ?_ ?_
    · intro u hu
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (betaDensity_intervalIntegrable.mul_continuousOn fun v hv => by
          rw [Set.uIcc_of_le zero_le_one] at hv
          exact (continuousAt_one_sub_mul_rpow (by nlinarith [hu.1, hu.2, hv.1, hv.2])).continuousWithinAt)).aestronglyMeasurable
    · intro u₀ hu₀ v hv
      exact continuousAt_one_sub_var_mul_rpow (by nlinarith [hu₀.1, hu₀.2, hv.1, hv.2])
    · intro u₀ hu₀
      refine ⟨(1 - u₀) / 2, by linarith [hu₀.2], ((1 - u₀) / 2) ^ (-a),
        Real.rpow_nonneg (by linarith [hu₀.2]) _, fun u hu v hv => ?_⟩
      have hu_lt : u < (1 + u₀) / 2 := by linarith [(abs_lt.mp hu).2]
      have h1muv : (1 - u₀) / 2 ≤ 1 - u * v := by nlinarith [hv.1, hv.2, hu₀.1, hu₀.2, hu_lt]
      have hpos : 0 < (1 - u₀) / 2 := by linarith [hu₀.2]
      rw [abs_of_nonneg (Real.rpow_nonneg (le_trans hpos.le h1muv) _)]
      exact Real.rpow_le_rpow_of_nonpos hpos h1muv (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine ⟨betaDensity_measurable.aestronglyMeasurable.mul
    (hcont_inner.aestronglyMeasurable measurableSet_Ioo), ?_⟩
  by_contra hnotfin
  have h0 : ∫ u in (0 : ℝ)..1, betaDensity u *
      ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-a) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_undef (fun hi => hnotfin hi.2)
  have hdb := double_beta_inv_rpow_eq_tsum ha zero_le_one le_rfl (by simpa using hsumm)
  simp only [one_pow, mul_one] at hdb
  rw [h0] at hdb
  have hpos : 0 < ∑' j : ℕ, (pochhammer a j / (Nat.factorial j : ℝ)) *
      (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 := by
    have h0_pos : (0 : ℝ) < (pochhammer a 0 / (Nat.factorial 0 : ℝ)) *
        (pochhammer (1 / 2 : ℝ) 0 / pochhammer (5 / 2 : ℝ) 0) ^ 2 := by simp [pochhammer]
    have hle := hsumm.le_tsum 0 (fun j _ =>
      mul_nonneg (div_nonneg (pochhammer_pos ha j).le (by exact_mod_cast (Nat.factorial_pos j).le))
        (sq_nonneg _))
    linarith
  linarith

lemma summable_seven_halves_beta :
    Summable (fun j : ℕ =>
      (pochhammer (7 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2) := by
  have h7_eq : ∀ j : ℕ,
      (pochhammer (7 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 =
      ((2 / 5 : ℝ) * (j : ℝ) + 1) * isoCoeff j := by
    intro j
    have hp75 : pochhammer (7 / 2 : ℝ) j = ((2 * (j : ℝ) + 5) / 5) * pochhammer (5 / 2 : ℝ) j := by
      induction j with
      | zero => simp [pochhammer]
      | succ k ih => rw [pochhammer_succ, pochhammer_succ, ih]; push_cast; ring
    rw [hp75]; unfold isoCoeff
    have h5 : pochhammer (5 / 2 : ℝ) j ≠ 0 := (pochhammer_pos (by norm_num) j).ne'
    have hf : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    field_simp [h5, hf]
  have h := (tsum_nat_mul_isoCoeff.1.mul_left (2 / 5 : ℝ)).add summable_isoCoeff
  convert h using 1; funext j; rw [h7_eq j]; ring

lemma summable_five_halves_beta :
    Summable (fun j : ℕ =>
      (pochhammer (5 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2) := by
  convert summable_isoCoeff using 1; funext j; unfold isoCoeff
  have h5 : pochhammer (5 / 2 : ℝ) j ≠ 0 := (pochhammer_pos (by norm_num) j).ne'
  field_simp [h5]

/-- Outer integrability on `(0, 1)` under `|g u v| ≤ C (1 - u v)^{-7/2}` for `u, v ∈ (0, 1)`, assuming
    integrable beta-weighted inner sections and continuity in `u` for each `v ∈ (0, 1)`. -/
lemma double_beta_integrable_of_bound {g : ℝ → ℝ → ℝ}
    (hmeas : ∀ u ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable (fun v => betaDensity v * g u v) volume 0 1)
    (hcont : ∀ u₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt (fun u => g u v) u₀)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      |g u v| ≤ C * (1 - u * v) ^ (-(7 / 2 : ℝ))) :
    IntervalIntegrable (fun u => betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v * g u v) volume 0 1 := by
  obtain ⟨C, hC0, hC⟩ := hbound
  have hcont_inner : ContinuousOn (fun u => ∫ v in (0 : ℝ)..1, betaDensity v * g u v) (Set.Ioo (0 : ℝ) 1) := by
    refine double_beta_inner_continuousOn
      (fun u hu => ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hmeas u hu)).aestronglyMeasurable)
      hcont ?_
    intro u₀ hu₀
    refine ⟨min (u₀ / 2) ((1 - u₀) / 2), lt_min (by linarith [hu₀.1]) (by linarith [hu₀.2]),
      C * ((1 - u₀) / 2) ^ (-(7 / 2 : ℝ)), mul_nonneg hC0 (Real.rpow_nonneg (by linarith [hu₀.2]) _),
      fun u hu v hv => ?_⟩
    have hu_gt : 0 < u := by linarith [(abs_lt.mp hu).1, min_le_left (u₀ / 2) ((1 - u₀) / 2), hu₀.1]
    have hu_lt : u < (1 + u₀) / 2 := by linarith [(abs_lt.mp hu).2, min_le_right (u₀ / 2) ((1 - u₀) / 2)]
    have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu_gt, by linarith [hu₀.2]⟩
    have h1 : (1 - u₀) / 2 ≤ 1 - u * v := by nlinarith [hv.1, hv.2, hu₀.1, hu₀.2, hu_lt]
    have hpos : 0 < (1 - u₀) / 2 := by linarith [hu₀.2]
    calc |g u v| ≤ C * (1 - u * v) ^ (-(7 / 2 : ℝ)) := hC u hu_ioo v hv
      _ ≤ C * ((1 - u₀) / 2) ^ (-(7 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos h1 (by norm_num)) hC0
  have hdom : IntegrableOn (fun u => C * (betaDensity u *
      ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(7 / 2 : ℝ)))) (Set.Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (double_beta_inv_rpow_integrable (by norm_num) summable_seven_halves_beta)).const_mul C
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine hdom.mono' (betaDensity_measurable.aestronglyMeasurable.mul
    (hcont_inner.aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hbu := betaDensity_nonneg hu.1.le hu.2.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbu]
  have hint_rpow : IntervalIntegrable (fun v : ℝ => betaDensity v * (1 - u * v) ^ (-(7 / 2 : ℝ))) volume 0 1 :=
    betaDensity_intervalIntegrable.mul_continuousOn fun v hv => by
      rw [Set.uIcc_of_le zero_le_one] at hv
      exact (continuousAt_one_sub_mul_rpow (by nlinarith [hu.1, hu.2, hv.1, hv.2])).continuousWithinAt
  have hinner_le : |∫ v in (0 : ℝ)..1, betaDensity v * g u v| ≤
      C * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(7 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    have hnorm := MeasureTheory.norm_integral_le_integral_norm
      (f := fun v => betaDensity v * g u v) (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    rw [Real.norm_eq_abs] at hnorm
    refine le_trans hnorm ?_
    refine MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hmeas u hu)).norm
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_rpow).const_mul C)
      measurableSet_Ioo fun v hv => ?_
    have hbv := betaDensity_nonneg hv.1.le hv.2.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbv]
    have hcg := hC u hu v hv
    nlinarith
  nlinarith

/-- At equal coordinates `t = (x, x, x)` (`0 ≤ x ≤ 1`), `qIntegral (fun _ => x) a = fIso x`. -/
lemma qIntegral_iso {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (a : Fin 3) :
    qIntegral (fun _ : Fin 3 => x) a = fIso x := by
  unfold qIntegral fIso
  have hsumm : Summable (fun j : ℕ =>
      (pochhammer (5 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 * x ^ (2 * j)) := by
    have h := summable_fSeriesTerm (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
    convert h using 1; funext j; rw [fSeriesTerm_eq]; unfold isoCoeff
    have h5 : pochhammer (5 / 2 : ℝ) j ≠ 0 := (pochhammer_pos (by norm_num) j).ne'
    field_simp [h5]
  have hdb := double_beta_inv_rpow_eq_tsum (a := (5 / 2 : ℝ)) (by norm_num) hx0 hx1 hsumm
  have heq_int : ∫ u in (0 : ℝ)..1, betaDensity u *
      (∫ v in (0 : ℝ)..1, betaDensity v *
        (∏ _k : Fin 3, (1 - u * v * x ^ 2) ^ (-(1 / 2 : ℝ))) * (x / (1 - u * v * x ^ 2))) =
      x * ∫ u in (0 : ℝ)..1, betaDensity u *
        (∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v * x ^ 2) ^ (-(5 / 2 : ℝ))) := by
    rw [← intervalIntegral.integral_const_mul x]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul x]
    congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hv
    by_cases h1 : u * v * x ^ 2 < 1
    · have hpos : 0 < 1 - u * v * x ^ 2 := by linarith
      have hprod : (∏ _k : Fin 3, (1 - u * v * x ^ 2) ^ (-(1 / 2 : ℝ))) / (1 - u * v * x ^ 2) =
          (1 - u * v * x ^ 2) ^ (-(5 / 2 : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul hpos.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos]
        congr 1; norm_num
      calc betaDensity v * (∏ _k : Fin 3, (1 - u * v * x ^ 2) ^ (-(1 / 2 : ℝ))) *
            (x / (1 - u * v * x ^ 2))
          = x * (betaDensity v * ((∏ _k : Fin 3, (1 - u * v * x ^ 2) ^ (-(1 / 2 : ℝ))) /
              (1 - u * v * x ^ 2))) := by ring
        _ = x * (betaDensity v * (1 - u * v * x ^ 2) ^ (-(5 / 2 : ℝ))) := by rw [hprod]
    · have heq1 : u * v * x ^ 2 = 1 := by
        have hle : u * v * x ^ 2 ≤ 1 := mul_mul_sq_le_one hu.1.le hu.2 hv.1.le hv.2 (by nlinarith)
        linarith
      have hz : 1 - u * v * x ^ 2 = 0 := by linarith
      rw [hz, div_zero, mul_zero, Real.zero_rpow (by norm_num), mul_zero, mul_zero]
  rw [heq_int, hdb, ← mul_assoc]
  congr 1; apply tsum_congr; intro j
  rw [fSeriesTerm_eq]; unfold isoCoeff
  have h5 : pochhammer (5 / 2 : ℝ) j ≠ 0 := (pochhammer_pos (by norm_num) j).ne'
  field_simp [h5]

/-- Exact value of the divided-difference upper integral `c * 𝔼[(1 + z)(1 - z)^{-7/2}] = 7 / 15`. -/
lemma double_beta_divdiff_upper :
    cConst * ∫ u in (0 : ℝ)..1, betaDensity u *
      (∫ v in (0 : ℝ)..1, betaDensity v * ((1 + u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ)))) = 7 / 15 := by
  have h7_eq : ∀ j : ℕ,
      (pochhammer (7 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 =
      ((2 / 5 : ℝ) * (j : ℝ) + 1) * isoCoeff j := by
    intro j
    have hp75 : pochhammer (7 / 2 : ℝ) j = ((2 * (j : ℝ) + 5) / 5) * pochhammer (5 / 2 : ℝ) j := by
      induction j with
      | zero => simp [pochhammer]
      | succ k ih => rw [pochhammer_succ, pochhammer_succ, ih]; push_cast; ring
    rw [hp75]; unfold isoCoeff
    have h5 : pochhammer (5 / 2 : ℝ) j ≠ 0 := (pochhammer_pos (by norm_num) j).ne'
    have hf : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    field_simp [h5, hf]
  have hI5 := double_beta_inv_rpow_eq_tsum (a := (5 / 2 : ℝ)) (by norm_num) zero_le_one le_rfl
    (by simpa using summable_five_halves_beta)
  have hI7 := double_beta_inv_rpow_eq_tsum (a := (7 / 2 : ℝ)) (by norm_num) zero_le_one le_rfl
    (by simpa using summable_seven_halves_beta)
  simp only [one_pow, mul_one] at hI5 hI7
  have hI5_val : ∫ u in (0 : ℝ)..1, betaDensity u *
      (∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) = 3 * Real.pi / 8 := by
    rw [hI5, ← tsum_isoCoeff]; apply tsum_congr; intro j; unfold isoCoeff
    have h5 : pochhammer (5 / 2 : ℝ) j ≠ 0 := (pochhammer_pos (by norm_num) j).ne'
    field_simp [h5]
  have hI7_val : ∫ u in (0 : ℝ)..1, betaDensity u *
      (∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(7 / 2 : ℝ))) = 9 * Real.pi / 20 := by
    rw [hI7]
    have heq : ∑' j : ℕ, (pochhammer (7 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 =
        (2 / 5 : ℝ) * (∑' j : ℕ, (j : ℝ) * isoCoeff j) + ∑' j : ℕ, isoCoeff j := by
      rw [← tsum_mul_left, ← (tsum_nat_mul_isoCoeff.1.mul_left (2 / 5 : ℝ)).tsum_add summable_isoCoeff]
      apply tsum_congr; intro j; rw [h7_eq j]; ring
    rw [heq, tsum_nat_mul_isoCoeff.2, tsum_isoCoeff]; ring
  have hint7 := double_beta_inv_rpow_integrable (a := (7 / 2 : ℝ)) (by norm_num) summable_seven_halves_beta
  have hint5 := double_beta_inv_rpow_integrable (a := (5 / 2 : ℝ)) (by norm_num) summable_five_halves_beta
  have hint_split :
      ∫ u in (0 : ℝ)..1, betaDensity u *
        (∫ v in (0 : ℝ)..1, betaDensity v * ((1 + u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ)))) =
      2 * (∫ u in (0 : ℝ)..1, betaDensity u *
            (∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(7 / 2 : ℝ)))) -
      (∫ u in (0 : ℝ)..1, betaDensity u *
            (∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ)))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hint7.const_mul 2) hint5,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hint_rpow : ∀ p : ℝ, IntervalIntegrable
        (fun v : ℝ => betaDensity v * (1 - u * v) ^ (-p)) volume 0 1 := fun p =>
      betaDensity_intervalIntegrable.mul_continuousOn fun v hv => by
        rw [Set.uIcc_of_le zero_le_one] at hv
        exact (continuousAt_one_sub_mul_rpow (by nlinarith [hu.1, hu.2, hv.1, hv.2])).continuousWithinAt
    have hinner_eq : ∫ v in (0 : ℝ)..1, betaDensity v * ((1 + u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ))) =
        2 * (∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(7 / 2 : ℝ))) -
        (∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hint_rpow (7 / 2)).const_mul 2) (hint_rpow (5 / 2))]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv => ?_)
      rw [Set.uIoc_of_le zero_le_one] at hv
      have hpos : 0 < 1 - u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2]
      have hpow : (1 - u * v) ^ (-(5 / 2 : ℝ)) = (1 - u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ)) := by
        calc (1 - u * v) ^ (-(5 / 2 : ℝ))
            = (1 - u * v) ^ ((1 : ℝ) + -(7 / 2 : ℝ)) := by congr 1; norm_num
          _ = (1 - u * v) ^ (1 : ℝ) * (1 - u * v) ^ (-(7 / 2 : ℝ)) := Real.rpow_add hpos _ _
          _ = (1 - u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ)) := by rw [Real.rpow_one]
      rw [hpow]; ring
    rw [hinner_eq]; ring
  rw [hint_split, hI7_val, hI5_val]
  unfold cConst
  field_simp [Real.pi_ne_zero]; ring

/-- Sign-flip equivariance of `qIntegral`: flipping coordinate `b` negates `qIntegral` at `b`
    and leaves other coordinates unchanged. -/
lemma qIntegral_sign_flip (t : Fin 3 → ℝ) (s : Fin 3 → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1) (a : Fin 3) :
    qIntegral (fun k => s k * t k) a = s a * qIntegral t a := by
  unfold qIntegral
  have hsq : ∀ k : Fin 3, (s k * t k) ^ 2 = (t k) ^ 2 := fun k => by
    rcases hs k with h | h <;> simp [h]
  simp_rw [hsq]
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul (s a)]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul (s a)]
  congr 1
  refine intervalIntegral.integral_congr fun v _ => by ring

/-- Permutation equivariance of `qIntegral`. -/
lemma qIntegral_perm (t : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (a : Fin 3) :
    qIntegral (t ∘ σ) a = qIntegral t (σ a) := by
  unfold qIntegral
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  congr 1
  refine intervalIntegral.integral_congr fun v _ => ?_
  have hprod : ∏ k : Fin 3, (1 - u * v * (t (σ k)) ^ 2) ^ (-(1 / 2 : ℝ)) =
      ∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) :=
    Equiv.prod_comp σ (fun k => (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)))
  simp only [Function.comp_apply, hprod]

/-- Helper: outer integrability of the `a`-th Schwinger coordinate integral for `|t_k| ≤ 1`. -/
lemma qIntegral_outer_integrable {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1) (a : Fin 3) :
    IntervalIntegrable (fun u => betaDensity u *
      ∫ v in (0 : ℝ)..1, betaDensity v * (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
        (t a / (1 - u * v * (t a) ^ 2))) volume 0 1 := by
  have ht2 : ∀ k : Fin 3, (t k) ^ 2 ≤ 1 := fun k => by have := abs_le.mp (ht k); nlinarith
  have hrew : (fun u => betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v *
      (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) * (t a / (1 - u * v * (t a) ^ 2))) =
      fun u => betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v *
        ((∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) * (t a / (1 - u * v * (t a) ^ 2))) := by
    funext u; congr 1; refine intervalIntegral.integral_congr fun v _ => by ring
  rw [hrew]
  refine double_beta_integrable_of_bound ?_ ?_ ⟨|t a|, abs_nonneg _, fun u hu v hv => ?_⟩
  · intro u hu
    refine betaDensity_intervalIntegrable.mul_continuousOn fun v hv => ?_
    rw [Set.uIcc_of_le zero_le_one] at hv
    have hpos : ∀ k : Fin 3, 0 < 1 - u * v * (t k) ^ 2 := fun k =>
      one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1 hv.2 (ht2 k)
    have hfac : ∀ k : Fin 3, ContinuousAt (fun y : ℝ => (1 - u * y * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) v := fun k => by
      have heq : (fun y : ℝ => (1 - u * y * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) =
          fun y : ℝ => (1 - (u * (t k) ^ 2) * y) ^ (-(1 / 2 : ℝ)) := by funext y; ring_nf
      rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith [hpos k])
    have hprod_c : ContinuousAt (fun y : ℝ => ∏ k : Fin 3, (1 - u * y * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) v := by
      simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
    have hdiv_c : ContinuousAt (fun y : ℝ => t a / (1 - u * y * (t a) ^ 2)) v :=
      continuousAt_const.div
        (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
        (hpos a).ne'
    exact (hprod_c.mul hdiv_c).continuousWithinAt
  · intro u₀ hu₀ v hv
    have hpos : ∀ k : Fin 3, 0 < 1 - u₀ * v * (t k) ^ 2 := fun k =>
      one_sub_mul_mul_sq_pos hu₀.1 hu₀.2 hv.1.le hv.2.le (ht2 k)
    have hfac : ∀ k : Fin 3, ContinuousAt (fun y : ℝ => (1 - y * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) u₀ := fun k => by
      have heq : (fun y : ℝ => (1 - y * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) =
          fun y : ℝ => (1 - y * (v * (t k) ^ 2)) ^ (-(1 / 2 : ℝ)) := by funext y; ring_nf
      rw [heq]; exact continuousAt_one_sub_var_mul_rpow (by linarith [hpos k])
    have hprod_c : ContinuousAt (fun y : ℝ => ∏ k : Fin 3, (1 - y * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) u₀ := by
      simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
    have hdiv_c : ContinuousAt (fun y : ℝ => t a / (1 - y * v * (t a) ^ 2)) u₀ :=
      continuousAt_const.div
        (continuousAt_const.sub ((continuousAt_id.mul continuousAt_const).mul continuousAt_const))
        (hpos a).ne'
    exact hprod_c.mul hdiv_c
  · have h1muv : 0 < 1 - u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2]
    have hpos : ∀ k : Fin 3, 0 < 1 - u * v * (t k) ^ 2 := fun k =>
      one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1.le hv.2.le (ht2 k)
    have hp_nn : 0 ≤ ∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hpos k).le _
    rw [abs_mul, abs_of_nonneg hp_nn, abs_div, abs_of_pos (hpos a)]
    have hfac_le : ∀ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - u * v) ^ (-(1 / 2 : ℝ)) := fun k =>
      Real.rpow_le_rpow_of_nonpos h1muv (one_sub_mul_le_one_sub_mul_sq hu.1.le hv.1.le (ht2 k)) (by norm_num)
    have hle_prod : ∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - u * v) ^ (-(3 / 2 : ℝ)) := by
      have h32 : (1 - u * v) ^ (-(1 / 2 : ℝ)) * (1 - u * v) ^ (-(1 / 2 : ℝ)) * (1 - u * v) ^ (-(1 / 2 : ℝ)) =
          (1 - u * v) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add h1muv, ← Real.rpow_add h1muv]; congr 1; norm_num
      rw [Fin.prod_univ_three, ← h32]
      exact mul_le_mul
        (mul_le_mul (hfac_le 0) (hfac_le 1) (Real.rpow_nonneg (hpos 1).le _) (Real.rpow_nonneg h1muv.le _))
        (hfac_le 2) (Real.rpow_nonneg (hpos 2).le _)
        (mul_nonneg (Real.rpow_nonneg h1muv.le _) (Real.rpow_nonneg h1muv.le _))
    have hle_div : |t a| / (1 - u * v * (t a) ^ 2) ≤ |t a| * (1 - u * v) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (abs_nonneg _) h1muv (one_sub_mul_le_one_sub_mul_sq hu.1.le hv.1.le (ht2 a))
    have h52 : (1 - u * v) ^ (-(3 / 2 : ℝ)) * (1 - u * v) ^ (-(1 : ℝ)) = (1 - u * v) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_add h1muv]; congr 1; norm_num
    calc (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) * (|t a| / (1 - u * v * (t a) ^ 2))
        ≤ (1 - u * v) ^ (-(3 / 2 : ℝ)) * (|t a| * (1 - u * v) ^ (-(1 : ℝ))) :=
          mul_le_mul hle_prod hle_div (div_nonneg (abs_nonneg _) (hpos a).le) (Real.rpow_nonneg h1muv.le _)
      _ = |t a| * (1 - u * v) ^ (-(5 / 2 : ℝ)) := by rw [← h52]; ring
      _ ≤ |t a| * (1 - u * v) ^ (-(7 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge h1muv (by nlinarith [hu.1, hv.1]) (by norm_num))
            (abs_nonneg _)

/-- Equation `(2)` first half: for `|t_k| ≤ 1` and `0 ≤ t_a`, `c * t_a ≤ q_a(t) ≤ (1/3) * t_a`. -/
lemma qIntegral_ratio_bounds {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1)
    {a : Fin 3} (ha : 0 ≤ t a) :
    cConst * t a ≤ qIntegral t a ∧ qIntegral t a ≤ (1 / 3 : ℝ) * t a := by
  have hc_pos : 0 < cConst := by unfold cConst; have := Real.pi_pos; positivity
  have ht2 : ∀ k : Fin 3, (t k) ^ 2 ≤ 1 := fun k => by have := abs_le.mp (ht k); nlinarith
  have hinner_int : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun v => betaDensity v *
        ((∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (t a / (1 - u * v * (t a) ^ 2)))) volume 0 1 := by
    intro u hu
    refine betaDensity_intervalIntegrable.mul_continuousOn fun v hv => ?_
    rw [Set.uIcc_of_le zero_le_one] at hv
    have hpos : ∀ k : Fin 3, 0 < 1 - u * v * (t k) ^ 2 := fun k =>
      one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1 hv.2 (ht2 k)
    have hfac : ∀ k : Fin 3, ContinuousAt (fun y : ℝ => (1 - u * y * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) v := fun k => by
      have heq : (fun y : ℝ => (1 - u * y * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) =
          fun y : ℝ => (1 - (u * (t k) ^ 2) * y) ^ (-(1 / 2 : ℝ)) := by funext y; ring_nf
      rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith [hpos k])
    have hprod_c : ContinuousAt (fun y : ℝ => ∏ k : Fin 3, (1 - u * y * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) v := by
      simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
    have hdiv_c : ContinuousAt (fun y : ℝ => t a / (1 - u * y * (t a) ^ 2)) v :=
      continuousAt_const.div
        (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
        (hpos a).ne'
    exact (hprod_c.mul hdiv_c).continuousWithinAt
  have hinner_mono : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      t a ≤ ∫ v in (0 : ℝ)..1, betaDensity v *
          (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) * (t a / (1 - u * v * (t a) ^ 2)) ∧
      ∫ v in (0 : ℝ)..1, betaDensity v *
          (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) * (t a / (1 - u * v * (t a) ^ 2)) ≤
        t a * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ)) := by
    intro u hu
    have hint5 : IntervalIntegrable (fun v : ℝ => betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) volume 0 1 :=
      betaDensity_intervalIntegrable.mul_continuousOn fun v hv => by
        rw [Set.uIcc_of_le zero_le_one] at hv
        exact (continuousAt_one_sub_mul_rpow (by nlinarith [hu.1, hu.2, hv.1, hv.2])).continuousWithinAt
    have hrew : (fun v => betaDensity v * (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
        (t a / (1 - u * v * (t a) ^ 2))) =
        (fun v => betaDensity v * ((∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (t a / (1 - u * v * (t a) ^ 2)))) := by funext v; ring
    rw [hrew]
    constructor
    · have h1 : t a = ∫ v in (0 : ℝ)..1, betaDensity v * t a := by
        rw [intervalIntegral.integral_mul_const, betaDensity_integral_one, one_mul]
      conv_lhs => rw [h1]
      refine intervalIntegral.integral_mono_on zero_le_one (betaDensity_intervalIntegrable.mul_const _)
        (hinner_int u hu) fun v hv => ?_
      refine mul_le_mul_of_nonneg_left ?_ (betaDensity_nonneg hv.1 hv.2)
      have hpos : ∀ k : Fin 3, 0 < 1 - u * v * (t k) ^ 2 := fun k =>
        one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1 hv.2 (ht2 k)
      have hfac1 : ∀ k : Fin 3, 1 ≤ (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) := fun k => by
        have hnn : 0 ≤ u * v * (t k) ^ 2 := mul_nonneg (mul_nonneg hu.1.le hv.1) (sq_nonneg _)
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hpos k) (by linarith) (by norm_num)
      have hge1 : 1 ≤ ∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) := by
        rw [Fin.prod_univ_three]
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hfac1 0) (hfac1 1)) (hfac1 2)
      have hdiv : t a ≤ t a / (1 - u * v * (t a) ^ 2) := by
        rw [le_div_iff₀ (hpos a)]
        have hnn : 0 ≤ u * v * (t a) ^ 2 := mul_nonneg (mul_nonneg hu.1.le hv.1) (sq_nonneg _)
        nlinarith
      nlinarith
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one (hinner_int u hu) (hint5.const_mul _) fun v hv => ?_
      have hbv := betaDensity_nonneg hv.1 hv.2
      have h1muv : 0 < 1 - u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2]
      have hpos : ∀ k : Fin 3, 0 < 1 - u * v * (t k) ^ 2 := fun k =>
        one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1 hv.2 (ht2 k)
      have hfac_le : ∀ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - u * v) ^ (-(1 / 2 : ℝ)) := fun k =>
        Real.rpow_le_rpow_of_nonpos h1muv (one_sub_mul_le_one_sub_mul_sq hu.1.le hv.1 (ht2 k)) (by norm_num)
      have hle_prod : ∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - u * v) ^ (-(3 / 2 : ℝ)) := by
        have h32 : (1 - u * v) ^ (-(1 / 2 : ℝ)) * (1 - u * v) ^ (-(1 / 2 : ℝ)) * (1 - u * v) ^ (-(1 / 2 : ℝ)) =
            (1 - u * v) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1muv, ← Real.rpow_add h1muv]; congr 1; norm_num
        rw [Fin.prod_univ_three, ← h32]
        exact mul_le_mul
          (mul_le_mul (hfac_le 0) (hfac_le 1) (Real.rpow_nonneg (hpos 1).le _) (Real.rpow_nonneg h1muv.le _))
          (hfac_le 2) (Real.rpow_nonneg (hpos 2).le _)
          (mul_nonneg (Real.rpow_nonneg h1muv.le _) (Real.rpow_nonneg h1muv.le _))
      have hle_div : t a / (1 - u * v * (t a) ^ 2) ≤ t a * (1 - u * v) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left ha h1muv (one_sub_mul_le_one_sub_mul_sq hu.1.le hv.1 (ht2 a))
      have h52 : (1 - u * v) ^ (-(3 / 2 : ℝ)) * (1 - u * v) ^ (-(1 : ℝ)) = (1 - u * v) ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_add h1muv]; congr 1; norm_num
      have hprod_le : (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (t a / (1 - u * v * (t a) ^ 2)) ≤ t a * (1 - u * v) ^ (-(5 / 2 : ℝ)) := by
        calc _ ≤ (1 - u * v) ^ (-(3 / 2 : ℝ)) * (t a * (1 - u * v) ^ (-(1 : ℝ))) :=
              mul_le_mul hle_prod hle_div (div_nonneg ha (hpos a).le) (Real.rpow_nonneg h1muv.le _)
          _ = t a * (1 - u * v) ^ (-(5 / 2 : ℝ)) := by rw [← h52]; ring
      nlinarith
  have houter_int := qIntegral_outer_integrable ht a
  have h5_int : IntervalIntegrable (fun u => betaDensity u *
      (t a * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ)))) volume 0 1 := by
    have heq : (fun u => betaDensity u * (t a * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ)))) =
        fun u => t a * (betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) := by
      funext u; ring
    rw [heq]
    exact (double_beta_inv_rpow_integrable (by norm_num) summable_five_halves_beta).const_mul _
  unfold qIntegral
  constructor
  · have hlo : t a ≤ ∫ u in (0 : ℝ)..1, betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v * (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (t a / (1 - u * v * (t a) ^ 2)) := by
      have h1 : t a = ∫ u in (0 : ℝ)..1, betaDensity u * t a := by
        rw [intervalIntegral.integral_mul_const, betaDensity_integral_one, one_mul]
      conv_lhs => rw [h1]
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (betaDensity_intervalIntegrable.mul_const _))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp houter_int)
        measurableSet_Ioo fun u hu => mul_le_mul_of_nonneg_left (hinner_mono u hu).1 (betaDensity_nonneg hu.1.le hu.2.le)
    exact mul_le_mul_of_nonneg_left hlo hc_pos.le
  · have hhi : ∫ u in (0 : ℝ)..1, betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v * (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (t a / (1 - u * v * (t a) ^ 2)) ≤
        t a * (3 * Real.pi / 8) := by
      have hdb := double_beta_inv_rpow_eq_tsum (a := (5 / 2 : ℝ)) (by norm_num) zero_le_one le_rfl
        (by simpa using summable_five_halves_beta)
      simp only [one_pow, mul_one] at hdb
      have hval : ∫ u in (0 : ℝ)..1, betaDensity u *
          (t a * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) =
          t a * (3 * Real.pi / 8) := by
        have heq : (fun u => betaDensity u * (t a * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ)))) =
            fun u => t a * (betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) := by
          funext u; ring
        rw [heq, intervalIntegral.integral_const_mul, hdb, ← tsum_isoCoeff]
        congr 1; apply tsum_congr; intro j; unfold isoCoeff
        have h5 : pochhammer (5 / 2 : ℝ) j ≠ 0 := (pochhammer_pos (by norm_num) j).ne'
        field_simp [h5]
      rw [← hval, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp houter_int)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h5_int)
        measurableSet_Ioo fun u hu => mul_le_mul_of_nonneg_left (hinner_mono u hu).2 (betaDensity_nonneg hu.1.le hu.2.le)
    have hcalc : cConst * (t a * (3 * Real.pi / 8)) = (1 / 3 : ℝ) * t a := by
      unfold cConst; field_simp [Real.pi_ne_zero]; ring
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left hhi hc_pos.le

/-- Equation `(2)` second half: for `|t_k| ≤ 1` and `t j ≤ t i`,
    `c * (t i - t j) ≤ q_i(t) - q_j(t) ≤ (7 / 15) * (t i - t j)`. -/
lemma qIntegral_divdiff_bounds {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1)
    {i j : Fin 3} (hij : t j ≤ t i) :
    cConst * (t i - t j) ≤ qIntegral t i - qIntegral t j ∧
    qIntegral t i - qIntegral t j ≤ (7 / 15 : ℝ) * (t i - t j) := by
  have hc_pos : 0 < cConst := by unfold cConst; have := Real.pi_pos; positivity
  have ht2 : ∀ k : Fin 3, (t k) ^ 2 ≤ 1 := fun k => by have := abs_le.mp (ht k); nlinarith
  have hdt : 0 ≤ t i - t j := sub_nonneg.mpr hij
  have hinner_single : ∀ (a : Fin 3) (u : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 →
      IntervalIntegrable (fun v => betaDensity v *
        (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (t a / (1 - u * v * (t a) ^ 2))) volume 0 1 := by
    intro a u hu
    have hrew : (fun v => betaDensity v * (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
        (t a / (1 - u * v * (t a) ^ 2))) =
        (fun v => betaDensity v * ((∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (t a / (1 - u * v * (t a) ^ 2)))) := by funext v; ring
    rw [hrew]
    refine betaDensity_intervalIntegrable.mul_continuousOn fun v hv => ?_
    rw [Set.uIcc_of_le zero_le_one] at hv
    have hpos : ∀ k : Fin 3, 0 < 1 - u * v * (t k) ^ 2 := fun k =>
      one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1 hv.2 (ht2 k)
    have hfac : ∀ k : Fin 3, ContinuousAt (fun y : ℝ => (1 - u * y * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) v := fun k => by
      have heq : (fun y : ℝ => (1 - u * y * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) =
          fun y : ℝ => (1 - (u * (t k) ^ 2) * y) ^ (-(1 / 2 : ℝ)) := by funext y; ring_nf
      rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith [hpos k])
    have hprod_c : ContinuousAt (fun y : ℝ => ∏ k : Fin 3, (1 - u * y * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) v := by
      simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
    have hdiv_c : ContinuousAt (fun y : ℝ => t a / (1 - u * y * (t a) ^ 2)) v :=
      continuousAt_const.div
        (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
        (hpos a).ne'
    exact (hprod_c.mul hdiv_c).continuousWithinAt
  have houter_single := qIntegral_outer_integrable ht
  have hsub_int : qIntegral t i - qIntegral t j =
      cConst * ∫ u in (0 : ℝ)..1, betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v *
          ((∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
            (t i / (1 - u * v * (t i) ^ 2) - t j / (1 - u * v * (t j) ^ 2))) := by
    unfold qIntegral
    rw [← mul_sub, ← intervalIntegral.integral_sub (houter_single i) (houter_single j)]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    rw [← mul_sub, ← intervalIntegral.integral_sub (hinner_single i u hu) (hinner_single j u hu)]
    congr 1; refine intervalIntegral.integral_congr fun v _ => by ring
  have hpt_bounds : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      (t i - t j) ≤
        (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (t i / (1 - u * v * (t i) ^ 2) - t j / (1 - u * v * (t j) ^ 2)) ∧
      (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (t i / (1 - u * v * (t i) ^ 2) - t j / (1 - u * v * (t j) ^ 2)) ≤
        (t i - t j) * ((1 + u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ))) := by
    intro u hu v hv
    set z := u * v
    have hz0 : 0 < z := mul_pos hu.1 hv.1
    have hz1 : z < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
    have h1mz : 0 < 1 - z := by linarith
    have hpos : ∀ k : Fin 3, 0 < 1 - z * (t k) ^ 2 := fun k => by
      have := ht2 k; nlinarith [sq_nonneg (t k)]
    have hdd_eq : t i / (1 - z * (t i) ^ 2) - t j / (1 - z * (t j) ^ 2) =
        (t i - t j) * (1 + z * t i * t j) / ((1 - z * (t i) ^ 2) * (1 - z * (t j) ^ 2)) := by
      have hi : 1 - z * (t i) ^ 2 ≠ 0 := (hpos i).ne'
      have hj : 1 - z * (t j) ^ 2 ≠ 0 := (hpos j).ne'
      rw [div_sub_div _ _ hi hj]; ring
    rw [hdd_eq]
    have htitj_le : |t i * t j| ≤ 1 := by
      rw [abs_mul]; nlinarith [ht i, ht j, abs_nonneg (t i), abs_nonneg (t j)]
    have htitj_ub : t i * t j ≤ 1 := (abs_le.mp htitj_le).2
    have hnum_ge : (1 - z * (t i) ^ 2) * (1 - z * (t j) ^ 2) ≤ 1 + z * t i * t j := by
      have h1 : (t i) ^ 2 + (t j) ^ 2 + t i * t j - z * (t i) ^ 2 * (t j) ^ 2 ≥ 0 := by
        have hsq := sq_nonneg (t i + t j)
        have hsq2 : (t i) ^ 2 * (t j) ^ 2 ≤ ((t i) ^ 2 + (t j) ^ 2) / 2 := by
          have := ht2 i; have := ht2 j; nlinarith [sq_nonneg (t i), sq_nonneg (t j)]
        nlinarith [sq_nonneg (t i - t j), sq_nonneg (t i), sq_nonneg (t j)]
      nlinarith
    have hfrac_ge : 1 ≤ (1 + z * t i * t j) / ((1 - z * (t i) ^ 2) * (1 - z * (t j) ^ 2)) :=
      (one_le_div (mul_pos (hpos i) (hpos j))).mpr hnum_ge
    have hfac1 : ∀ k : Fin 3, 1 ≤ (1 - z * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) := fun k =>
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hpos k) (by nlinarith [sq_nonneg (t k)]) (by norm_num)
    have hprod_ge : 1 ≤ ∏ k : Fin 3, (1 - z * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Fin.prod_univ_three]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hfac1 0) (hfac1 1)) (hfac1 2)
    constructor
    · have h1 : t i - t j ≤ (t i - t j) * (1 + z * t i * t j) / ((1 - z * (t i) ^ 2) * (1 - z * (t j) ^ 2)) := by
        rw [mul_div_assoc]; nlinarith
      nlinarith
    · have hfac_le : ∀ k : Fin 3, (1 - z * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - z) ^ (-(1 / 2 : ℝ)) := fun k => by
        have := ht2 k; exact Real.rpow_le_rpow_of_nonpos h1mz (by nlinarith) (by norm_num)
      have hprod_le : ∏ k : Fin 3, (1 - z * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - z) ^ (-(3 / 2 : ℝ)) := by
        have h32 : (1 - z) ^ (-(1 / 2 : ℝ)) * (1 - z) ^ (-(1 / 2 : ℝ)) * (1 - z) ^ (-(1 / 2 : ℝ)) =
            (1 - z) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1mz, ← Real.rpow_add h1mz]; congr 1; norm_num
        rw [Fin.prod_univ_three, ← h32]
        exact mul_le_mul
          (mul_le_mul (hfac_le 0) (hfac_le 1) (Real.rpow_nonneg (hpos 1).le _) (Real.rpow_nonneg h1mz.le _))
          (hfac_le 2) (Real.rpow_nonneg (hpos 2).le _)
          (mul_nonneg (Real.rpow_nonneg h1mz.le _) (Real.rpow_nonneg h1mz.le _))
      have hfrac_le : (1 + z * t i * t j) / ((1 - z * (t i) ^ 2) * (1 - z * (t j) ^ 2)) ≤
          (1 + z) * (1 - z) ^ (-(2 : ℝ)) := by
        have hden_ge : (1 - z) ^ 2 ≤ (1 - z * (t i) ^ 2) * (1 - z * (t j) ^ 2) := by
          have := ht2 i; have := ht2 j
          rw [sq]; exact mul_le_mul (by nlinarith) (by nlinarith) h1mz.le (hpos i).le
        have hpow2 : (1 - z) ^ (-(2 : ℝ)) = ((1 - z) ^ 2)⁻¹ := by
          rw [Real.rpow_neg h1mz.le]; norm_cast
        rw [hpow2, ← div_eq_mul_inv]
        exact div_le_div₀ (by linarith) (by nlinarith) (pow_pos h1mz 2) hden_ge
      have h72 : (1 - z) ^ (-(3 / 2 : ℝ)) * (1 - z) ^ (-(2 : ℝ)) = (1 - z) ^ (-(7 / 2 : ℝ)) := by
        rw [← Real.rpow_add h1mz]; congr 1; norm_num
      have hdd_nn : 0 ≤ (t i - t j) * (1 + z * t i * t j) / ((1 - z * (t i) ^ 2) * (1 - z * (t j) ^ 2)) := by
        rw [mul_div_assoc]; exact mul_nonneg hdt (by linarith)
      calc (∏ k : Fin 3, (1 - z * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
            ((t i - t j) * (1 + z * t i * t j) / ((1 - z * (t i) ^ 2) * (1 - z * (t j) ^ 2)))
          ≤ (1 - z) ^ (-(3 / 2 : ℝ)) * ((t i - t j) * ((1 + z) * (1 - z) ^ (-(2 : ℝ)))) := by
            refine mul_le_mul hprod_le ?_ hdd_nn (Real.rpow_nonneg h1mz.le _)
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hfrac_le hdt
        _ = (t i - t j) * ((1 + z) * ((1 - z) ^ (-(3 / 2 : ℝ)) * (1 - z) ^ (-(2 : ℝ)))) := by ring
        _ = (t i - t j) * ((1 + z) * (1 - z) ^ (-(7 / 2 : ℝ))) := by rw [h72]
  have houter_diff : IntervalIntegrable (fun u => betaDensity u *
      ∫ v in (0 : ℝ)..1, betaDensity v *
        ((∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (t i / (1 - u * v * (t i) ^ 2) - t j / (1 - u * v * (t j) ^ 2)))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hsub := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (houter_single i)).sub
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (houter_single j))
    refine MeasureTheory.IntegrableOn.congr_fun hsub (fun u hu => ?_) measurableSet_Ioo
    rw [Pi.sub_apply, ← mul_sub, ← intervalIntegral.integral_sub (hinner_single i u hu) (hinner_single j u hu)]
    congr 1; refine intervalIntegral.integral_congr fun v _ => by ring
  have houter_up : IntervalIntegrable (fun u => betaDensity u *
      ∫ v in (0 : ℝ)..1, betaDensity v * ((t i - t j) * ((1 + u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ))))) volume 0 1 := by
    refine double_beta_integrable_of_bound
      (fun u hu => betaDensity_intervalIntegrable.mul_continuousOn fun v hv => by
        rw [Set.uIcc_of_le zero_le_one] at hv
        exact (continuousAt_const.mul ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul
          (continuousAt_one_sub_mul_rpow (by nlinarith [hu.1, hu.2, hv.1, hv.2])))).continuousWithinAt)
      (fun u₀ hu₀ v hv =>
        continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).mul
          (continuousAt_one_sub_var_mul_rpow (by nlinarith [hu₀.1, hu₀.2, hv.1, hv.2]))))
      ⟨2 * (t i - t j), by linarith, fun u hu v hv => by
        have hpos : 0 < 1 - u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2]
        have hnn : 0 ≤ (t i - t j) * ((1 + u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ))) :=
          mul_nonneg hdt (mul_nonneg (by nlinarith [hu.1, hv.1]) (Real.rpow_nonneg hpos.le _))
        rw [abs_of_nonneg hnn]
        have h1 : (1 + u * v) ≤ 2 := by nlinarith [hu.2, hv.2]
        have h2 := Real.rpow_nonneg hpos.le (-(7 / 2 : ℝ))
        nlinarith [mul_nonneg hdt h2]⟩
  rw [hsub_int]
  constructor
  · have hlo : t i - t j ≤ ∫ u in (0 : ℝ)..1, betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v *
          ((∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
            (t i / (1 - u * v * (t i) ^ 2) - t j / (1 - u * v * (t j) ^ 2))) := by
      have h1 : t i - t j = ∫ u in (0 : ℝ)..1, betaDensity u * (t i - t j) := by
        rw [intervalIntegral.integral_mul_const, betaDensity_integral_one, one_mul]
      rw [h1, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (betaDensity_intervalIntegrable.mul_const _))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp houter_diff)
        measurableSet_Ioo fun u hu => ?_
      refine mul_le_mul_of_nonneg_left ?_ (betaDensity_nonneg hu.1.le hu.2.le)
      have h2 : t i - t j = ∫ v in (0 : ℝ)..1, betaDensity v * (t i - t j) := by
        rw [intervalIntegral.integral_mul_const, betaDensity_integral_one, one_mul]
      rw [h2, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hint_d : IntervalIntegrable (fun v => betaDensity v *
          ((∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
            (t i / (1 - u * v * (t i) ^ 2) - t j / (1 - u * v * (t j) ^ 2)))) volume 0 1 := by
        have hs := (hinner_single i u hu).sub (hinner_single j u hu)
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hs ⊢
        exact MeasureTheory.IntegrableOn.congr_fun hs (fun v _ => by ring) measurableSet_Ioo
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (betaDensity_intervalIntegrable.mul_const _))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_d)
        measurableSet_Ioo fun v hv => mul_le_mul_of_nonneg_left (hpt_bounds u hu v hv).1 (betaDensity_nonneg hv.1.le hv.2.le)
    exact mul_le_mul_of_nonneg_left hlo hc_pos.le
  · have hhi : ∫ u in (0 : ℝ)..1, betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v *
          ((∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
            (t i / (1 - u * v * (t i) ^ 2) - t j / (1 - u * v * (t j) ^ 2))) ≤
        ∫ u in (0 : ℝ)..1, betaDensity u *
          ∫ v in (0 : ℝ)..1, betaDensity v * ((t i - t j) * ((1 + u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ)))) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp houter_diff)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp houter_up)
        measurableSet_Ioo fun u hu => ?_
      refine mul_le_mul_of_nonneg_left ?_ (betaDensity_nonneg hu.1.le hu.2.le)
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hint_d : IntervalIntegrable (fun v => betaDensity v *
          ((∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
            (t i / (1 - u * v * (t i) ^ 2) - t j / (1 - u * v * (t j) ^ 2)))) volume 0 1 := by
        have hs := (hinner_single i u hu).sub (hinner_single j u hu)
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hs ⊢
        exact MeasureTheory.IntegrableOn.congr_fun hs (fun v _ => by ring) measurableSet_Ioo
      have hint_u : IntervalIntegrable (fun v => betaDensity v *
          ((t i - t j) * ((1 + u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ))))) volume 0 1 :=
        betaDensity_intervalIntegrable.mul_continuousOn fun v hv => by
          rw [Set.uIcc_of_le zero_le_one] at hv
          exact (continuousAt_const.mul ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul
            (continuousAt_one_sub_mul_rpow (by nlinarith [hu.1, hu.2, hv.1, hv.2])))).continuousWithinAt
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_d)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_u)
        measurableSet_Ioo fun v hv => mul_le_mul_of_nonneg_left (hpt_bounds u hu v hv).2 (betaDensity_nonneg hv.1.le hv.2.le)
    have hup_val : cConst * ∫ u in (0 : ℝ)..1, betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v * ((t i - t j) * ((1 + u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ)))) =
        (7 / 15 : ℝ) * (t i - t j) := by
      have heq : ∫ u in (0 : ℝ)..1, betaDensity u *
          ∫ v in (0 : ℝ)..1, betaDensity v * ((t i - t j) * ((1 + u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ)))) =
          (t i - t j) * ∫ u in (0 : ℝ)..1, betaDensity u *
            ∫ v in (0 : ℝ)..1, betaDensity v * ((1 + u * v) * (1 - u * v) ^ (-(7 / 2 : ℝ))) := by
        rw [← intervalIntegral.integral_const_mul (t i - t j)]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [mul_left_comm (t i - t j), ← intervalIntegral.integral_const_mul (t i - t j)]
        congr 1; refine intervalIntegral.integral_congr fun v _ => by ring
      rw [heq, mul_left_comm, double_beta_divdiff_upper]; ring
    rw [← hup_val]
    exact mul_le_mul_of_nonneg_left hhi hc_pos.le

end QuantumGaussianRounding
