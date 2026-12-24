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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Core Definitions for Gaussian Rounding of Weighted Two-Qubit Projectors

Defines the exact quantum Hamiltonian, semidefinite relaxation (Problem 7 of
Parekh and Thompson, `arXiv:2012.12347v1`), centered real Gaussian product-state
rounding (Algorithm 9), isotropic rounding function `f(x)`, Schwinger integrals,
threshold constants `B_1, B_2, B_3, C_1, C_2, C_3`, and sharpness/separation
projectors `P_2, P_3, L(v)`.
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

/-! ## Schwinger Integrals -/

/-- Schwinger Beta(1/2, 2) marginal density `(3/4) u^{-1/2} (1 - u)` on `(0, 1)`. -/
noncomputable def betaDensity (u : ℝ) : ℝ :=
  (3 / 4 : ℝ) * u ^ (-(1 / 2 : ℝ)) * (1 - u)

/-- Schwinger integral representation of the `a`-th rounded correlation `q_a(t)`
    for diagonal correlations `t : Fin 3 → ℝ`. -/
noncomputable def qIntegral (t : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  cConst * ∫ u in (0 : ℝ)..1, betaDensity u *
    ∫ v in (0 : ℝ)..1, betaDensity v *
      (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
      (t a / (1 - u * v * (t a) ^ 2))

/-- Single-axis rounded correlation `q_0(t) = qIntegral (t, 0, 0) 0`. -/
noncomputable def q0Func (t : ℝ) : ℝ :=
  qIntegral ![t, 0, 0] 0

/-- Linear-term Schwinger scaling factor `h(s) = (1/π) ∫_0^1 u^{-1/2} (1 - u) / √(1 - s u) du`. -/
noncomputable def hIntegral (s : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ u in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - s * u)

end QuantumGaussianRounding
