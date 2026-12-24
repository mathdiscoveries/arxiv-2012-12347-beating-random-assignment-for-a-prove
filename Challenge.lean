/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Formal Specification: Gaussian Rounding for Weighted Two-Qubit Projectors

Frozen Palomar specification (`Challenge.lean`) defining the 40 public domain
objects and stating all 17 compared theorems (`C1`–`C17`), after Ojas Parekh and
Kevin Thompson (*Beating Random Assignment for Approximating Quantum 2-Local
Hamiltonian Problems*, `arXiv:2012.12347v1`, pp. 9 and 16; ESA 2021,
`doi:10.4230/LIPIcs.ESA.2021.74`). Edges have two distinct sites, nonnegative
weights and two-qubit projectors, `V` is the Problem 7 optimum, and `L` is any
Gram factor `L * Lᵀ = M` of the SDP point `(M, ρ)`.

- `C1`, `C2`: numerical brackets for `B_1, C_1, B_2, B_3`, and attainment of the
  infimum `C_1` on `[0, 1]`.
- `C3`, `C4`: for every feasible `(M, ρ)`, every `L`, every edge `e` and every
  `k ≥ 1` with `k ≤ rank P_e`, the expected value of `e` is at least
  `B_k Re Tr(P_e ρ_e)`, and at least `C_k Re Tr(P_e ρ_e)` if `P_e` is strictly
  quadratic (`B_k = C_k = 1` for `k ≥ 4`).
- `C5`–`C7`: for every `n`, every real PSD `M` indexed by `SDPIdx n` has a Gram factor,
  and for every finite edge list the optimum `V` is attained and `λ_max(H) ≤ V`.
- `C8`–`C11`: if `k ≥ 1` and every edge has rank at least `k`, then for every `L`
  the expected value of `H` is at least `B_k` times the objective at every
  feasible point, hence at least `B_k V ≥ B_k λ_max(H)` at every optimal
  solution; the same with `C_k` if every edge is strictly quadratic.
- `C12`: Conjectures 3 and 12, with ratios `0.498, 0.653, 0.821` for
  `k = 1, 2, 3` when every edge has rank at least `k`, at every optimal solution
  and every `L`.
- `C13`, `C14`: on a single strictly quadratic unit-weight edge on `n = 2` qubits
  with a feasible input and `Re Tr(P_e ρ) > 0`, the rank-1 constant `C_1` is
  attained, and for `k ∈ {1, 2, 3}` no `γ > C_k` holds for all rank-`k` edges.
- `C15`, `C16`: on `n = 2` qubits, the single unit-weight strictly quadratic
  edges `P_2` (rank 2) and `P_3` (rank 3) attain `B_2` and `B_3` at one selected
  optimal solution, `ρ = P_2 / 2` and `ρ = P_3 / 3`, with `V = λ_max(H) = 1`.
- `C17`: on `n = 2` qubits, the single unit-weight rank-1 edge `L(28/197)` with
  the suboptimal feasible input `ρ = L(12/37)` has expected value below
  `0.4983 Re Tr(P_e ρ)`, where `0.4983 < 0.4986 < C_1`.
-/

@[expose] public section

namespace QuantumGaussianRounding

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory

/-! ## Single-Qubit and Two-Qubit Operators -/

/-- The three Pauli matrices `σ_1, σ_2, σ_3` on `ℂ^2`, indexed by `Fin 3`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![0, 1; 1, 0]
  | ⟨1, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨2, _⟩ => !![1, 0; 0, -1]

/-- Single-qubit Bloch operator `(I + v · σ) / 2` for `v : Fin 3 → ℝ`. -/
noncomputable def blochMat (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 : ℂ) / 2) • (1 + ∑ a : Fin 3, (v a : ℂ) • pauli a)

/-- Kronecker tensor product `A ⊗ B` on two qubits `Fin 2 × Fin 2`. -/
def twoQubitKron (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- A two-qubit quantum state: positive semidefinite Hermitian matrix of trace `1`. -/
def IsTwoQubitState (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A two-qubit orthogonal projector: Hermitian and idempotent (`P = P* = P^2`). -/
def IsTwoQubitProjector (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- A two-qubit projector is strictly quadratic if all coefficients of `σ_a ⊗ I`
    and `I ⊗ σ_a` in its Pauli expansion vanish. -/
def IsStrictlyQuadratic (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∀ a : Fin 3,
    (P * twoQubitKron (pauli a) 1).trace = 0 ∧
    (P * twoQubitKron 1 (pauli a)).trace = 0

/-! ## Multi-Qubit Embedding, Hamiltonian, and Product States -/

/-- Embed a two-qubit operator `P` on distinct sites `(i, j)` of `(ℂ^2)^{⊗ n}`,
    acting as the identity on all remaining qubits `k ∉ {i, j}`. -/
def embedTwoQubit {n : ℕ} (i j : Fin n)
    (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y =>
    if ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k then
      P (x i, x j) (y i, y j)
    else 0

/-- Multi-qubit product operator `⨂_{k=1}^n (I + θ_k · σ) / 2`, a state when every `‖θ_k‖₂ ≤ 1`. -/
noncomputable def productState {n : ℕ} (θ : Fin n → Fin 3 → ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => ∏ k : Fin n, blochMat (θ k) (x k) (y k)

/-- A weighted two-qubit projector edge `e = (site1, site2)` on `n` qubits: two distinct sites,
    a nonnegative real weight, and a two-qubit orthogonal projector. -/
structure WeightedEdge (n : ℕ) where
  site1 : Fin n
  site2 : Fin n
  distinct : site1 ≠ site2
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  proj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  isProjector : IsTwoQubitProjector proj

/-- Weighted two-qubit projector Hamiltonian `H = ∑_e w_e P_e^{(i, j)}`. -/
noncomputable def hamiltonian {n : ℕ} (edges : List (WeightedEdge n)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  (edges.map (fun e => (e.weight : ℂ) • embedTwoQubit e.site1 e.site2 e.proj)).sum

/-- An `n`-qubit quantum state: positive semidefinite Hermitian matrix of trace `1`. -/
def IsMultiQubitState {n : ℕ} (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Maximum eigenvalue `λ_max(H)` of an `n`-qubit Hermitian Hamiltonian `H`,
    characterized variationally as the supremum of `Re Tr(H ρ)` over `n`-qubit states. -/
noncomputable def lambdaMax {n : ℕ}
    (H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : ℝ :=
  sSup {v : ℝ | ∃ ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
    IsMultiQubitState ρ ∧ v = (H * ρ).trace.re}

/-! ## Semidefinite Relaxation (Problem 7) and Gaussian Rounding (Algorithm 9) -/

/-- Index type for the `(1 + 3n) × (1 + 3n)` real SDP moment matrix `M`:
    `none` denotes index `0`, and `some (i, a)` denotes site `i` Pauli coordinate `a`. -/
abbrev SDPIdx (n : ℕ) := Option (Fin n × Fin 3)

/-- Feasibility predicate for the semidefinite relaxation of Problem 7:
    real PSD matrix `M` with `M_{00} = 1`, `M_{ia,ib} = δ_{ab}`, and two-qubit
    local states `ρ_e` matching all single-site and two-site Pauli moments on every edge. -/
def IsSDPFeasible {n : ℕ} (edges : List (WeightedEdge n))
    (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
    (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  M.PosSemidef ∧
  M none none = 1 ∧
  (∀ (i : Fin n) (a b : Fin 3),
    M (some (i, a)) (some (i, b)) = if a = b then 1 else 0) ∧
  (∀ idx : Fin edges.length,
    let e := edges[idx]'idx.isLt
    IsTwoQubitState (ρ idx) ∧
    (∀ a : Fin 3,
      M none (some (e.site1, a)) = (ρ idx * twoQubitKron (pauli a) 1).trace.re) ∧
    (∀ b : Fin 3,
      M none (some (e.site2, b)) = (ρ idx * twoQubitKron 1 (pauli b)).trace.re) ∧
    (∀ a b : Fin 3,
      M (some (e.site1, a)) (some (e.site2, b)) =
        (ρ idx * twoQubitKron (pauli a) (pauli b)).trace.re))

/-- SDP objective value `∑_e w_e Re Tr(P_e ρ_e)`. -/
noncomputable def sdpObjective {n : ℕ} (edges : List (WeightedEdge n))
    (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  ∑ idx : Fin edges.length, (edges[idx]'idx.isLt).weight * ((edges[idx]'idx.isLt).proj * ρ idx).trace.re

/-- Optimal SDP value `V` of Problem 7. -/
noncomputable def sdpOptimum {n : ℕ} (edges : List (WeightedEdge n)) : ℝ :=
  sSup {v : ℝ | ∃ (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
    (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
    IsSDPFeasible edges M ρ ∧ v = sdpObjective edges ρ}

/-- Standard `m`-dimensional real Gaussian measure `N(0, I_m)`. -/
noncomputable def stdGauss (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => gaussianReal 0 1)

/-- Scalar Gaussian coordinate `W = (L g)_0` from a Gram factorization `L * Lᵀ = M`. -/
def gaussW {n m : ℕ} (L : Matrix (SDPIdx n) (Fin m) ℝ) (g : Fin m → ℝ) : ℝ :=
  ∑ r : Fin m, L none r * g r

/-- Three-vector Gaussian coordinate `X_i = (L g)_i ∈ ℝ^3` at site `i`. -/
def gaussX {n m : ℕ} (L : Matrix (SDPIdx n) (Fin m) ℝ) (i : Fin n)
    (g : Fin m → ℝ) : Fin 3 → ℝ :=
  fun a => ∑ r : Fin m, L (some (i, a)) r * g r

/-- Sign convention `sign(w) ∈ {-1, 1}` (assigning `+1` on the null event `w = 0`). -/
noncomputable def roundedSign (w : ℝ) : ℝ :=
  if w < 0 then -1 else 1

/-- Unit-vector normalization `v / ‖v‖` in `ℝ^3` (assigning `(1, 0, 0)` on the null event `v = 0`). -/
noncomputable def unitNormalize (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let r := Real.sqrt (∑ a : Fin 3, (v a) ^ 2)
  if r = 0 then (fun a => if a = 0 then 1 else 0)
  else (fun a => v a / r)

/-- Rounded Bloch unit vector `θ_i = sign(W) X_i / ‖X_i‖` for site `i`. -/
noncomputable def roundedDir {n m : ℕ} (L : Matrix (SDPIdx n) (Fin m) ℝ)
    (i : Fin n) (g : Fin m → ℝ) : Fin 3 → ℝ :=
  fun a => roundedSign (gaussW L g) * unitNormalize (gaussX L i g) a

/-- Rounded product state `R(g) = ⨂_i (I + θ_i(g) · σ) / 2`. -/
noncomputable def roundedState {n m : ℕ} (L : Matrix (SDPIdx n) (Fin m) ℝ)
    (g : Fin m → ℝ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  productState (fun i => roundedDir L i g)

/-- Expected rounded edge value `𝔼 Re Tr(P_e^{(i,j)} R)` under `g ~ N(0, I_m)`. -/
noncomputable def expectedEdgeValue {n m : ℕ} (L : Matrix (SDPIdx n) (Fin m) ℝ)
    (e : WeightedEdge n) : ℝ :=
  ∫ g, (embedTwoQubit e.site1 e.site2 e.proj * roundedState L g).trace.re ∂(stdGauss m)

/-- Expected rounded Hamiltonian value `𝔼 Re Tr(H R)` under `g ~ N(0, I_m)`. -/
noncomputable def expectedHamiltonianValue {n m : ℕ} (L : Matrix (SDPIdx n) (Fin m) ℝ)
    (edges : List (WeightedEdge n)) : ℝ :=
  ∫ g, (hamiltonian edges * roundedState L g).trace.re ∂(stdGauss m)

/-! ## Special Functions and Rounding Threshold Constants -/

/-- Prefactor `c = 8 / (9 π)`. -/
noncomputable def cConst : ℝ := 8 / (9 * Real.pi)

/-- Rising factorial (Pochhammer symbol) `(a)_j = ∏_{ℓ=0}^{j-1} (a + ℓ)`. -/
def pochhammer (a : ℝ) (j : ℕ) : ℝ :=
  ∏ l ∈ Finset.range j, (a + (l : ℝ))

/-- `j`-th power-series term `((1/2)_j^2 / ((5/2)_j j!)) x^{2j}` in the definition of `f(x)`. -/
noncomputable def fSeriesTerm (x : ℝ) (j : ℕ) : ℝ :=
  (pochhammer (1 / 2) j) ^ 2 / (pochhammer (5 / 2) j * (Nat.factorial j : ℝ)) * x ^ (2 * j)

/-- Isotropic Gaussian rounding correlation function `f(x)` for `0 ≤ x ≤ 1`. -/
noncomputable def fIso (x : ℝ) : ℝ :=
  cConst * x * ∑' j : ℕ, fSeriesTerm x j

/-- General rank-1 lower-bound constant `B_1 = 0.498`. -/
noncomputable def B1 : ℝ := 498 / 1000

/-- Rank-2 rounding constant `B_2 = 1 - (1/2) log 2` (natural logarithm). -/
noncomputable def B2 : ℝ := 1 - Real.log 2 / 2

/-- Rank-3 rounding constant `B_3 = (3 + 3 f(1/3)) / 4`. -/
noncomputable def B3 : ℝ := (3 + 3 * fIso (1 / 3)) / 4

/-- Strictly quadratic rank-1 feasible-edge constant
    `C_1 = inf_{0 ≤ x ≤ 1} (1 + 3 f(x)) / (1 + 3 x)`. -/
noncomputable def C1 : ℝ :=
  sInf {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, r = (1 + 3 * fIso x) / (1 + 3 * x)}

/-- Rank-indexed general rounding bound `B_k` (`B_1, B_2, B_3` for `k = 1, 2, 3`, and `1` otherwise). -/
noncomputable def boundB : ℕ → ℝ
  | 1 => B1
  | 2 => B2
  | 3 => B3
  | _ => 1

/-- Rank-indexed strictly quadratic rounding bound `C_k` (`C_1, B_2, B_3` for `k = 1, 2, 3`, and `1` otherwise). -/
noncomputable def boundC : ℕ → ℝ
  | 1 => C1
  | 2 => B2
  | 3 => B3
  | _ => 1

/-! ## Explicit Sharpness and Separation Projectors -/

/-- Rank-2 sharpness projector `P_2 = (I + σ_1 ⊗ σ_1) / 2`. -/
noncomputable def P2_proj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 : ℂ) / 2) • (1 + twoQubitKron (pauli 0) (pauli 0))

/-- Singlet state vector `|Ψ_−⟩ = (|01⟩ - |10⟩) / √2`. -/
noncomputable def singletVec : Fin 2 × Fin 2 → ℂ
  | (⟨0, _⟩, ⟨1, _⟩) => (1 : ℂ) / (Real.sqrt 2 : ℝ)
  | (⟨1, _⟩, ⟨0, _⟩) => -((1 : ℂ) / (Real.sqrt 2 : ℝ))
  | _ => 0

/-- Rank-3 sharpness projector `P_3 = I - |Ψ_−⟩⟨Ψ_−|`. -/
noncomputable def P3_proj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  1 - Matrix.of (fun p q => singletVec p * star (singletVec q))

/-- Pure Schmidt state vector `|ψ(v)⟩ = √((1+v)/2) |00⟩ + √((1-v)/2) |11⟩` for `0 ≤ v ≤ 1`. -/
noncomputable def schmidtVec (v : ℝ) : Fin 2 × Fin 2 → ℂ
  | (⟨0, _⟩, ⟨0, _⟩) => (Real.sqrt ((1 + v) / 2) : ℝ)
  | (⟨1, _⟩, ⟨1, _⟩) => (Real.sqrt ((1 - v) / 2) : ℝ)
  | _ => 0

/-- Rank-1 Schmidt projector `L(v) = |ψ(v)⟩⟨ψ(v)|` for `0 ≤ v ≤ 1`. -/
noncomputable def schmidtProj (v : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of (fun p q => schmidtVec v p * star (schmidtVec v q))

/-! ## Compared Theorems (`C1`–`C17`) -/

/-- `C1`: Exact numerical brackets and ordering of `B_1, C_1, B_2, B_3`:
    `0.498 = B_1 < 0.4983 < 0.4986 < C_1 ≤ 1/2`,
    `0.653 < 0.6534264097 < B_2 < 0.6534264098 < 0.654`, and
    `0.821 < 0.82155109018 < B_3 < 0.82155109019 < 0.822`. -/
theorem constants_strict_brackets :
    B1 = 498 / 1000 ∧
    B1 < 4983 / 10000 ∧
    (4983 / 10000 : ℝ) < 4986 / 10000 ∧
    (4986 / 10000 : ℝ) < C1 ∧
    C1 ≤ 1 / 2 ∧
    (653 / 1000 : ℝ) < 6534264097 / 10 ^ 10 ∧
    (6534264097 : ℝ) / 10 ^ 10 < B2 ∧
    B2 < (6534264098 : ℝ) / 10 ^ 10 ∧
    B2 < 654 / 1000 ∧
    (821 / 1000 : ℝ) < 82155109018 / 10 ^ 11 ∧
    (82155109018 : ℝ) / 10 ^ 11 < B3 ∧
    B3 < (82155109019 : ℝ) / 10 ^ 11 ∧
    B3 < 822 / 1000 := by
  sorry

/-- `C2`: Attainment and bounds for `C_1`: the infimum `C_1` is attained on `[0, 1]`
    by `(1 + 3 f(x)) / (1 + 3 x)` and satisfies `0.4986 < C_1 ≤ 1/2`. -/
theorem C1_attained_and_bounds :
    (∃ x ∈ Set.Icc (0 : ℝ) 1,
      (1 + 3 * fIso x) / (1 + 3 * x) = C1 ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, C1 ≤ (1 + 3 * fIso y) / (1 + 3 * y)) ∧
    (4986 / 10000 : ℝ) < C1 ∧ C1 ≤ 1 / 2 := by
  sorry

/-- `C3`: Edgewise general rounding lower bound for every `n`, every finite edge list `edges`,
    every feasible SDP solution `(M, ρ)`, every Gram factor `L` (`m` arbitrary) with `L * Lᵀ = M`,
    every edge index `idx`, and every rank threshold `k ≥ 1` with `k ≤ (edges[idx]).proj.rank`:
    `boundB k * Re Tr(P_e ρ_e) ≤ expectedEdgeValue L e` for `e = edges[idx]`
    (covering `k ∈ {1, 2, 3}` and `k = 4`, where `boundB 4 = 1` and rank-4 projectors equal `I_4`;
    vacuous for `k ≥ 5`). -/
theorem edge_guarantee_general {n m : ℕ} {edges : List (WeightedEdge n)}
    {M : Matrix (SDPIdx n) (SDPIdx n) ℝ}
    {ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hfeas : IsSDPFeasible edges M ρ) {L : Matrix (SDPIdx n) (Fin m) ℝ} (hL : L * Lᵀ = M)
    (idx : Fin edges.length) {k : ℕ} (hk : 1 ≤ k) (hrank : k ≤ (edges[idx]'idx.isLt).proj.rank) :
    boundB k * ((edges[idx]'idx.isLt).proj * ρ idx).trace.re ≤
      expectedEdgeValue L (edges[idx]'idx.isLt) := by
  sorry

/-- `C4`: Edgewise strictly quadratic rounding lower bound for every `n`, every finite edge list
    `edges`, every feasible SDP solution `(M, ρ)`, every Gram factor `L` (`m` arbitrary) with
    `L * Lᵀ = M`, every strictly quadratic edge `edges.get idx`, and every rank threshold `k ≥ 1`
    with `k ≤ (edges.get idx).proj.rank`: `boundC k * Re Tr(P_e ρ_e) ≤ expectedEdgeValue L e` for
    `e = edges.get idx` (covering `k ∈ {1, 2, 3}` and `k = 4`, where `boundC 4 = 1`; vacuous for
    `k ≥ 5`). The other edges need not be strictly quadratic. -/
theorem edge_guarantee_strict {n m : ℕ} {edges : List (WeightedEdge n)}
    {M : Matrix (SDPIdx n) (SDPIdx n) ℝ}
    {ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hfeas : IsSDPFeasible edges M ρ) {L : Matrix (SDPIdx n) (Fin m) ℝ} (hL : L * Lᵀ = M)
    (idx : Fin edges.length) (hsq : IsStrictlyQuadratic (edges.get idx).proj)
    {k : ℕ} (hk : 1 ≤ k) (hrank : k ≤ (edges.get idx).proj.rank) :
    boundC k * ((edges.get idx).proj * ρ idx).trace.re ≤ expectedEdgeValue L (edges.get idx) := by
  sorry

/-- `C5`: Gram factorization existence: for every `n`, every real PSD matrix `M` indexed by
    `SDPIdx n` admits a real matrix `L : Matrix (SDPIdx n) (Fin (1 + 3 * n)) ℝ` with
    `L * Lᵀ = M`. -/
theorem exists_gram_factor {n : ℕ} {M : Matrix (SDPIdx n) (SDPIdx n) ℝ} (hM : M.PosSemidef) :
    ∃ L : Matrix (SDPIdx n) (Fin (1 + 3 * n)) ℝ, L * Lᵀ = M := by
  sorry

/-- `C6`: Problem 7 SDP nonemptiness and attainment: for every `n` and every finite edge list
    `edges`, the SDP optimum `sdpOptimum edges` is attained by a feasible solution `(M, ρ)` and
    upper bounds `sdpObjective edges ρ'` for all feasible `(M', ρ')`. -/
theorem exists_sdp_optimum {n : ℕ} (edges : List (WeightedEdge n)) :
    ∃ (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsSDPFeasible edges M ρ ∧
      sdpObjective edges ρ = sdpOptimum edges ∧
      (∀ M' ρ', IsSDPFeasible edges M' ρ' → sdpObjective edges ρ' ≤ sdpOptimum edges) := by
  sorry

/-- `C7`: Quantum relaxation bound: `lambdaMax (hamiltonian edges) ≤ sdpOptimum edges` for every
    `n` and every finite edge list `edges`. -/
theorem lambdaMax_le_sdpOptimum {n : ℕ} (edges : List (WeightedEdge n)) :
    lambdaMax (hamiltonian edges) ≤ sdpOptimum edges := by
  sorry

/-- `C8`: Global general expected Hamiltonian lower bound for every `n`, every finite edge list
    `edges`, every feasible SDP point `(M, ρ)`, every Gram factor `L * Lᵀ = M`, and every threshold
    `k ≥ 1` with `∀ e ∈ edges, k ≤ e.proj.rank`:
    `boundB k * sdpObjective edges ρ ≤ 𝔼 Re Tr(H R)`. -/
theorem hamiltonian_guarantee_general_feasible {n m : ℕ} {edges : List (WeightedEdge n)}
    {M : Matrix (SDPIdx n) (SDPIdx n) ℝ}
    {ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hfeas : IsSDPFeasible edges M ρ) {L : Matrix (SDPIdx n) (Fin m) ℝ} (hL : L * Lᵀ = M)
    {k : ℕ} (hk : 1 ≤ k) (hrank : ∀ e ∈ edges, k ≤ e.proj.rank) :
    boundB k * sdpObjective edges ρ ≤ expectedHamiltonianValue L edges := by
  sorry

/-- `C9`: Global general expected Hamiltonian lower bound for every `n`, every finite edge list
    `edges`, every optimal SDP solution `(M, ρ)` (feasible with
    `sdpObjective edges ρ = sdpOptimum edges`), every Gram factor `L * Lᵀ = M`, and every
    threshold `k ≥ 1` with `∀ e ∈ edges, k ≤ e.proj.rank`:
    `boundB k * λ_max(H) ≤ boundB k * V ≤ 𝔼 Re Tr(H R)`. -/
theorem hamiltonian_guarantee_general_optimal {n m : ℕ} {edges : List (WeightedEdge n)}
    {M : Matrix (SDPIdx n) (SDPIdx n) ℝ}
    {ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hfeas : IsSDPFeasible edges M ρ) (hopt : sdpObjective edges ρ = sdpOptimum edges)
    {L : Matrix (SDPIdx n) (Fin m) ℝ} (hL : L * Lᵀ = M)
    {k : ℕ} (hk : 1 ≤ k) (hrank : ∀ e ∈ edges, k ≤ e.proj.rank) :
    boundB k * lambdaMax (hamiltonian edges) ≤ boundB k * sdpOptimum edges ∧
    boundB k * sdpOptimum edges ≤ expectedHamiltonianValue L edges := by
  sorry

/-- `C10`: Global strictly quadratic expected Hamiltonian lower bound for every `n`, every finite
    edge list `edges`, every feasible SDP point `(M, ρ)`, every Gram factor `L * Lᵀ = M`, and every
    threshold `k ≥ 1` with `∀ e ∈ edges, k ≤ e.proj.rank` and
    `∀ e ∈ edges, IsStrictlyQuadratic e.proj`:
    `boundC k * sdpObjective edges ρ ≤ 𝔼 Re Tr(H R)`. -/
theorem hamiltonian_guarantee_strict_feasible {n m : ℕ} {edges : List (WeightedEdge n)}
    {M : Matrix (SDPIdx n) (SDPIdx n) ℝ}
    {ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hfeas : IsSDPFeasible edges M ρ) {L : Matrix (SDPIdx n) (Fin m) ℝ} (hL : L * Lᵀ = M)
    {k : ℕ} (hk : 1 ≤ k) (hrank : ∀ e ∈ edges, k ≤ e.proj.rank)
    (hsq : ∀ e ∈ edges, IsStrictlyQuadratic e.proj) :
    boundC k * sdpObjective edges ρ ≤ expectedHamiltonianValue L edges := by
  sorry

/-- `C11`: Global strictly quadratic expected Hamiltonian lower bound for every `n`, every finite
    edge list `edges`, every optimal SDP solution `(M, ρ)` (feasible with
    `sdpObjective edges ρ = sdpOptimum edges`), every Gram factor `L * Lᵀ = M`,
    and every threshold `k ≥ 1` with `∀ e ∈ edges, k ≤ e.proj.rank` and
    `∀ e ∈ edges, IsStrictlyQuadratic e.proj`:
    `boundC k * λ_max(H) ≤ boundC k * V ≤ 𝔼 Re Tr(H R)`. -/
theorem hamiltonian_guarantee_strict_optimal {n m : ℕ} {edges : List (WeightedEdge n)}
    {M : Matrix (SDPIdx n) (SDPIdx n) ℝ}
    {ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hfeas : IsSDPFeasible edges M ρ) (hopt : sdpObjective edges ρ = sdpOptimum edges)
    {L : Matrix (SDPIdx n) (Fin m) ℝ} (hL : L * Lᵀ = M)
    {k : ℕ} (hk : 1 ≤ k) (hrank : ∀ e ∈ edges, k ≤ e.proj.rank)
    (hsq : ∀ e ∈ edges, IsStrictlyQuadratic e.proj) :
    boundC k * lambdaMax (hamiltonian edges) ≤ boundC k * sdpOptimum edges ∧
    boundC k * sdpOptimum edges ≤ expectedHamiltonianValue L edges := by
  sorry

/-- `C12`: Parekh and Thompson Conjectures 3 and 12 (`arXiv:2012.12347v1`, pp. 9 and 16):
    for every `n`, every weighted two-qubit projector Hamiltonian `H` given by a finite edge list,
    every `k ∈ {1, 2, 3}` such that every edge projector has rank at least `k`, every optimal SDP
    solution `(M, ρ)` of Problem 7 (feasible with `sdpObjective edges ρ = sdpOptimum edges`), and
    every Gram factor `L * Lᵀ = M`, Algorithm 9 achieves expected value at least
    `0.498 V ≥ 0.498 λ_max(H)` (`k = 1`), `0.653 V ≥ 0.653 λ_max(H)` (`k = 2`), and
    `0.821 V ≥ 0.821 λ_max(H)` (`k = 3`). -/
theorem parekh_thompson_conjectures_3_and_12 {n m : ℕ} (edges : List (WeightedEdge n))
    {M : Matrix (SDPIdx n) (SDPIdx n) ℝ}
    {ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hfeas : IsSDPFeasible edges M ρ) (hopt : sdpObjective edges ρ = sdpOptimum edges)
    {L : Matrix (SDPIdx n) (Fin m) ℝ} (hL : L * Lᵀ = M)
    {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) (hrank : ∀ e ∈ edges, k ≤ e.proj.rank) :
    let conjRatio : ℕ → ℝ := fun j =>
      if j = 1 then 498 / 1000
      else if j = 2 then 653 / 1000
      else if j = 3 then 821 / 1000
      else 1
    conjRatio k * lambdaMax (hamiltonian edges) ≤ conjRatio k * sdpOptimum edges ∧
    conjRatio k * sdpOptimum edges ≤ expectedHamiltonianValue L edges := by
  sorry

/-- `C13`: Attained sharpness of `C_1` for strictly quadratic feasible-solution edge rounding:
    there exist a strictly quadratic rank-1 unit-weight edge `e` on `n = 2` qubits, a feasible
    SDP solution `(M, ρ)` for the single-edge list `[e]`, and a Gram factor `L * Lᵀ = M` with
    `0 < d_e` and `expectedEdgeValue L e = C_1 * d_e`, where `d_e = Re Tr(P_e ρ)`. -/
theorem strict_rankOne_sharp :
    ∃ (e : WeightedEdge 2) (M : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (L : Matrix (SDPIdx 2) (Fin 7) ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      e.weight = 1 ∧ e.proj.rank = 1 ∧ IsStrictlyQuadratic e.proj ∧
      IsSDPFeasible [e] M (fun _ => ρ) ∧ L * Lᵀ = M ∧
      0 < (e.proj * ρ).trace.re ∧
      expectedEdgeValue L e = C1 * (e.proj * ρ).trace.re := by
  sorry

/-- `C14`: Maximality of `C_1, C_2 = B_2, C_3 = B_3` for the strictly quadratic feasible-solution
    edge inequality: for each `k ∈ {1, 2, 3}` and every real `γ > boundC k`, there exist a
    strictly quadratic rank-`k` unit-weight edge `e` on `n = 2` qubits, a feasible SDP solution
    `(M, ρ)` for the single-edge list `[e]`, and a Gram factor `L * Lᵀ = M` with `0 < d_e` and
    `expectedEdgeValue L e < γ * d_e`, where `d_e = Re Tr(P_e ρ)`. -/
theorem strict_constants_largest {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3)
    {γ : ℝ} (hγ : boundC k < γ) :
    ∃ (e : WeightedEdge 2) (M : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (L : Matrix (SDPIdx 2) (Fin 7) ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      e.weight = 1 ∧ e.proj.rank = k ∧ IsStrictlyQuadratic e.proj ∧
      IsSDPFeasible [e] M (fun _ => ρ) ∧ L * Lᵀ = M ∧
      0 < (e.proj * ρ).trace.re ∧
      expectedEdgeValue L e < γ * (e.proj * ρ).trace.re := by
  sorry

/-- `C15`: Optimal-input sharpness of `B_2 = 1 - (1/2) log 2` for rank 2 in both classes:
    on `n = 2` qubits with a single unit-weight strictly quadratic edge `e.proj = P2_proj`
    (`rank = 2`), there is an optimal SDP solution `(M, ρ)` with `ρ = (1/2) • P2_proj`, Gram factor
    `L * Lᵀ = M`, `sdpObjective = sdpOptimum = lambdaMax = 1`, and
    `expectedHamiltonianValue L [e] = B2`. -/
theorem optimal_sharpness_rankTwo :
    ∃ (e : WeightedEdge 2) (M : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (L : Matrix (SDPIdx 2) (Fin 7) ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      e.weight = 1 ∧ e.proj = P2_proj ∧ e.proj.rank = 2 ∧ IsStrictlyQuadratic e.proj ∧
      ρ = ((1 : ℂ) / 2) • P2_proj ∧
      IsSDPFeasible [e] M (fun _ => ρ) ∧ L * Lᵀ = M ∧
      sdpObjective [e] (fun _ => ρ) = 1 ∧
      sdpOptimum [e] = 1 ∧
      lambdaMax (hamiltonian [e]) = 1 ∧
      expectedHamiltonianValue L [e] = B2 := by
  sorry

/-- `C16`: Optimal-input sharpness of `B_3 = (3 + 3 f(1/3)) / 4` for rank 3 in both classes:
    on `n = 2` qubits with a single unit-weight strictly quadratic edge `e.proj = P3_proj`
    (`rank = 3`), there is an optimal SDP solution `(M, ρ)` with `ρ = (1/3) • P3_proj`, Gram factor
    `L * Lᵀ = M`, `sdpObjective = sdpOptimum = lambdaMax = 1`, and
    `expectedHamiltonianValue L [e] = B3`. -/
theorem optimal_sharpness_rankThree :
    ∃ (e : WeightedEdge 2) (M : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (L : Matrix (SDPIdx 2) (Fin 7) ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      e.weight = 1 ∧ e.proj = P3_proj ∧ e.proj.rank = 3 ∧ IsStrictlyQuadratic e.proj ∧
      ρ = ((1 : ℂ) / 3) • P3_proj ∧
      IsSDPFeasible [e] M (fun _ => ρ) ∧ L * Lᵀ = M ∧
      sdpObjective [e] (fun _ => ρ) = 1 ∧
      sdpOptimum [e] = 1 ∧
      lambdaMax (hamiltonian [e]) = 1 ∧
      expectedHamiltonianValue L [e] = B3 := by
  sorry

/-- `C17`: Rank-1 feasible-solution edge separation: on `n = 2` qubits with a single unit-weight
    rank-1 edge `e.proj = schmidtProj (28/197)`, suboptimal feasible SDP input
    `ρ = schmidtProj (12/37)`, and a Gram factor `L * Lᵀ = M`,
    `(e.proj * ρ).trace.re = 7225 / 7289` and
    `expectedEdgeValue L e < (4983 / 10000) * (e.proj * ρ).trace.re` (strictly below `C_1 > 0.4986`,
    making no sharpness claim for rank 1 at an SDP optimum). -/
theorem rankOne_strict_separation :
    ∃ (e : WeightedEdge 2) (M : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (L : Matrix (SDPIdx 2) (Fin 7) ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      e.weight = 1 ∧ e.proj = schmidtProj (28 / 197) ∧ e.proj.rank = 1 ∧
      ρ = schmidtProj (12 / 37) ∧
      IsSDPFeasible [e] M (fun _ => ρ) ∧ L * Lᵀ = M ∧
      (e.proj * ρ).trace.re = 7225 / 7289 ∧
      expectedEdgeValue L e < (4983 / 10000 : ℝ) * (e.proj * ρ).trace.re := by
  sorry

end QuantumGaussianRounding
