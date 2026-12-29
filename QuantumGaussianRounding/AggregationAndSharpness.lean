/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Compactness.Compact
public import QuantumGaussianRounding.GaussianSchwinger
public import QuantumGaussianRounding.RankOne
public import QuantumGaussianRounding.RankTwo
public import QuantumGaussianRounding.RankThree

/-!
# Global Aggregation, SDP Relaxation, Sharpness, and Rank-1 Separation (Draft 4, Section 9)

Section 9 of draft 4 corresponds to Section 6 of the proof notes
*Proof of the Gaussian rounding bounds* (`proof.md`). This module combines results from
Sections 1–5 of those notes (`GaussianSchwinger`, `RankOne`, `RankTwo`, `RankThree`)
to prove the following results.

1. Exact constant brackets and strict monotonicity
   `B_1 < 0.4983 < 0.4986 < C_1 ≤ 1/2 < B_2 < B_3 < 1`.
2. Spectral characterization of two-qubit orthogonal projectors (`P.PosSemidef`, `P.trace = P.rank`,
   `rank = 4 → P = 1`).
3. Edgewise rounding guarantees for every feasible SDP point `(M, ρ)`, every Gram factorization
   `L * Lᵀ = M`, every edge `e` and every `k ≥ 1` with `k ≤ rank P_e`: `a_e ≥ B_k d_e`, and
   `a_e ≥ C_k d_e` if `P_e` is strictly quadratic. Here `d_e = Re Tr(P_e ρ_e)` and `a_e` is the
   expected rounded value of `e`.
4. For every `n` and finite edge list, nonemptiness, compactness and attainment of the SDP with
   optimum `V = sdpOptimum edges`, and the quantum relaxation `λ_max(H) ≤ V`. Every real PSD matrix
   `M` indexed by `SDPIdx n` has a Gram factor `L * Lᵀ = M`.
5. Global guarantees when `k ≥ 1` and every edge has rank at least `k`, for every Gram factor
   `L * Lᵀ = M`: `𝔼 Re Tr(H R) ≥ B_k * sdpObjective edges ρ` at every feasible point, hence
   `𝔼 Re Tr(H R) ≥ B_k V ≥ B_k λ_max(H)` at every optimal solution, and the same with `C_k` if every
   edge is strictly quadratic. For `k = 1, 2, 3` the optimal case gives Parekh–Thompson
   Conjectures 3 and 12 (`0.498, 0.653, 0.821`).
6. Witnesses with a single unit-weight edge on `n = 2` qubits. For strictly quadratic edges and
   feasible inputs with `d_e > 0`, `C_1` is attained at rank 1 and none of
   `C_1, C_2 = B_2, C_3 = B_3` can be increased at rank `k = 1, 2, 3`. The strictly quadratic edges
   `P_2` and `P_3` attain `B_2` and `B_3` at the selected optimal solutions `ρ = P_2/2` and
   `ρ = P_3/3` (`V = λ_max(H) = 1`). The rank-1 edge `L(28/197)` with the suboptimal feasible input
   `ρ = L(12/37)` has `a_e < 0.4983 d_e`, where `0.4983 < 0.4986 < C_1`.
-/

@[expose] public section

namespace QuantumGaussianRounding

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory

/-! ## 1. Constant Brackets and Monotonicity -/

/-- `C1`: Exact numerical brackets and ordering of `B_1, C_1, B_2, B_3`:
    `0.498 = B_1 < 0.4983 < 0.4986 < C_1 ≤ 1/2`,
    `0.653 < 0.6534264097 < B_2 < 0.6534264098 < 0.654`, and
    `0.821 < 0.82155109018 < B_3 < 0.82155109019 < 0.822`. -/
lemma constants_strict_brackets :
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
  have hC1 := C1_attained_and_bounds.2
  have hB2 := B2_bounds_exact
  have hB3 := B3_bounds_exact
  unfold B1
  refine ⟨rfl, by norm_num, by norm_num, hC1.1, hC1.2, by norm_num, hB2.1, hB2.2,
    by linarith [hB2.2], by norm_num, hB3.1, hB3.2, by linarith [hB3.2]⟩

lemma constants_mono : B1 < C1 ∧ C1 < B2 ∧ B2 < B3 ∧ B3 < 1 := by
  have h := constants_strict_brackets
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma boundB_mono {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) : boundB k ≤ boundB r := by
  have hm := constants_mono
  have hB1_lt1 : B1 < 1 := by linarith
  have hB2_lt1 : B2 < 1 := by linarith
  match k, r with
  | 1, 1 => exact le_rfl
  | 1, 2 => simp [boundB]; linarith
  | 1, 3 => simp [boundB]; linarith
  | 1, r + 4 => simp [boundB]; linarith
  | 2, 2 => exact le_rfl
  | 2, 3 => simp [boundB]; linarith
  | 2, r + 4 => simp [boundB]; linarith
  | 3, 3 => exact le_rfl
  | 3, r + 4 => simp [boundB]; linarith
  | k + 4, r + 4 => simp [boundB]

lemma boundC_mono {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) : boundC k ≤ boundC r := by
  have hm := constants_mono
  match k, r with
  | 1, 1 => exact le_rfl
  | 1, 2 => simp [boundC]; linarith
  | 1, 3 => simp [boundC]; linarith
  | 1, r + 4 => simp [boundC]; linarith
  | 2, 2 => exact le_rfl
  | 2, 3 => simp [boundC]; linarith
  | 2, r + 4 => simp [boundC]; linarith
  | 3, 3 => exact le_rfl
  | 3, r + 4 => simp [boundC]; linarith
  | k + 4, r + 4 => simp [boundC]

lemma boundB_nonneg (k : ℕ) : 0 ≤ boundB k := by
  have h := constants_strict_brackets
  match k with
  | 0 => simp [boundB]
  | 1 => simp [boundB]; linarith
  | 2 => simp [boundB]; linarith
  | 3 => simp [boundB]; linarith
  | k + 4 => simp [boundB]

lemma boundC_nonneg (k : ℕ) : 0 ≤ boundC k := by
  have h := constants_strict_brackets
  match k with
  | 0 => simp [boundC]
  | 1 => simp [boundC]; linarith
  | 2 => simp [boundC]; linarith
  | 3 => simp [boundC]; linarith
  | k + 4 => simp [boundC]

/-! ## 2. PSD Trace Pairing and Spectral Properties of Two-Qubit Projectors -/

/-- Real part of `Tr(A * B)` is nonnegative whenever `A, B` are complex PSD matrices. -/
lemma posSemidef_trace_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let bA := hA.isHermitian.eigenvectorBasis
  let evA := hA.isHermitian.eigenvalues
  let U : Matrix ι ι ℂ := Matrix.of fun i k => bA k i
  have hU_unit : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    have h1 : Uᴴ * U = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
      have horth := orthonormal_iff_ite.mp bA.orthonormal i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      simpa [dotProduct, eq_comm, mul_comm] using horth
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hAdiag : Uᴴ * A * U = Matrix.diagonal (fun k => (evA k : ℂ)) := by
    ext i j
    have hmul : A.mulVec (fun r => bA j r) = (evA j : ℂ) • (fun r => bA j r) := by
      simpa using hA.isHermitian.mulVec_eigenvectorBasis j
    calc (Uᴴ * A * U) i j
        = ∑ r : ι, star (bA i r) * (A.mulVec (fun s => bA j s)) r := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
              U, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      _ = (evA j : ℂ) * (Uᴴ * U) i j := by
            rw [hmul]
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
              Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = Matrix.diagonal (fun k => (evA k : ℂ)) i j := by
            rw [hU_unit.1, Matrix.one_apply, Matrix.diagonal_apply]
            split_ifs with h
            · subst h; simp
            · simp
  have hB'_psd : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  have htr : (A * B).trace = ∑ k : ι, (evA k : ℂ) * (Uᴴ * B * U) k k := by
    calc (A * B).trace
        = (U * (Uᴴ * A * U) * (Uᴴ * B * U) * Uᴴ).trace := by
            have hA_eq : U * (Uᴴ * A * U) * Uᴴ = A := by
              calc U * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by simp [Matrix.mul_assoc]
                _ = A := by rw [hU_unit.2, Matrix.one_mul, Matrix.mul_one]
            calc (A * B).trace = ((U * (Uᴴ * A * U) * Uᴴ) * B).trace := by rw [hA_eq]
              _ = (U * (Uᴴ * A * U) * (Uᴴ * B) * (U * Uᴴ)).trace := by rw [hU_unit.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
              _ = _ := by simp [Matrix.mul_assoc]
      _ = ((Uᴴ * A * U) * (Uᴴ * B * U)).trace := by
            rw [Matrix.trace_mul_cycle]
            have hrew : Uᴴ * (U * (Uᴴ * A * U)) * (Uᴴ * B * U) =
                (Uᴴ * U) * (Uᴴ * A * U * (Uᴴ * B * U)) := by simp [Matrix.mul_assoc]
            rw [hrew, hU_unit.1, Matrix.one_mul]
      _ = ∑ k : ι, (evA k : ℂ) * (Uᴴ * B * U) k k := by
            rw [hAdiag, Matrix.trace]
            simp [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  have hev_nn : 0 ≤ evA k := hA.eigenvalues_nonneg k
  have hBkk : 0 ≤ ((Uᴴ * B * U) k k).re := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB'_psd).2 (Pi.single k 1)
    have hval : star (Pi.single k (1 : ℂ)) ⬝ᵥ (Uᴴ * B * U).mulVec (Pi.single k 1) = (Uᴴ * B * U) k k := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at hq
    exact (Complex.le_def.mp hq).1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hev_nn hBkk

/-- Every two-qubit orthogonal projector is positive semidefinite, has trace equal to its rank,
    has rank ≤ 4, and satisfies `rank = 4 → P = 1`. -/
lemma projector_spectral_props {P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hP : IsTwoQubitProjector P) :
    P.PosSemidef ∧
    (1 - P).PosSemidef ∧
    P.trace = ((P.rank : ℕ) : ℂ) ∧
    P.rank ≤ 4 ∧
    (P.rank = 4 → P = 1) := by
  have hP_psd : P.PosSemidef := by
    have heq : P = Pᴴ * P := by rw [hP.1.eq, hP.2]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self P
  have h1mP_proj : IsTwoQubitProjector (1 - P) := by
    refine ⟨?_, ?_⟩
    · change (1 - P)ᴴ = 1 - P
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1.eq]
    · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP.2]; abel
  have h1mP_psd : (1 - P).PosSemidef := by
    have heq : 1 - P = (1 - P)ᴴ * (1 - P) := by rw [h1mP_proj.1.eq, h1mP_proj.2]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  -- Diagonalize `P` via `hP.1.eigenvectorBasis`
  let b := hP.1.eigenvectorBasis
  let ev := hP.1.eigenvalues
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun i k => b k i
  have hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    have h1 : Uᴴ * U = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
      have horth := orthonormal_iff_ite.mp b.orthonormal i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      simpa [dotProduct, eq_comm, mul_comm] using horth
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hPdiag : Uᴴ * P * U = Matrix.diagonal (fun k => (ev k : ℂ)) := by
    ext i j
    have hmul : P.mulVec (fun r => b j r) = (ev j : ℂ) • (fun r => b j r) := by
      simpa using hP.1.mulVec_eigenvectorBasis j
    calc (Uᴴ * P * U) i j
        = ∑ r, star (b i r) * (P.mulVec (fun s => b j s)) r := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
              U, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      _ = (ev j : ℂ) * (Uᴴ * U) i j := by
            rw [hmul]
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
              Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = Matrix.diagonal (fun k => (ev k : ℂ)) i j := by
            rw [hU.1, Matrix.one_apply, Matrix.diagonal_apply]
            split_ifs with h
            · subst h; simp
            · simp
  have hev_01 : ∀ k, ev k = 0 ∨ ev k = 1 := by
    intro k
    have hsq : Matrix.diagonal (fun j => (ev j : ℂ)) * Matrix.diagonal (fun j => (ev j : ℂ)) =
        Matrix.diagonal (fun j => (ev j : ℂ)) := by
      rw [← hPdiag]
      calc (Uᴴ * P * U) * (Uᴴ * P * U)
          = Uᴴ * P * (U * Uᴴ) * P * U := by simp [Matrix.mul_assoc]
        _ = Uᴴ * (P * P) * U := by rw [hU.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = Uᴴ * P * U := by rw [hP.2]
    have hk := congrFun (congrFun hsq k) k
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hk
    have hre : ev k * ev k = ev k := by exact_mod_cast hk
    have h0 : ev k * (ev k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hrank_diag : P.rank = (Matrix.diagonal (fun k => (ev k : ℂ))).rank := by
    rw [← hPdiag, unitary_conj_preserves_rank hU]
  have hdiag_rank : (Matrix.diagonal (fun k => (ev k : ℂ))).rank =
      (Finset.univ.filter fun k : Fin 2 × Fin 2 => ev k = 1).card := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Complex.ofReal_eq_zero]
    rcases hev_01 k with h | h <;> simp [h]
  have htr_eq : P.trace = ((P.rank : ℕ) : ℂ) := by
    rw [hrank_diag, hdiag_rank]
    calc P.trace = (Uᴴ * P * U).trace := by
          rw [Matrix.trace_mul_cycle, hU.2, Matrix.one_mul]
      _ = ∑ k : Fin 2 × Fin 2, (ev k : ℂ) := by
          rw [hPdiag, Matrix.trace_diagonal]
      _ = ∑ k ∈ Finset.univ.filter (fun k : Fin 2 × Fin 2 => ev k = 1), (1 : ℂ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          rcases hev_01 k with h | h <;> simp [h]
      _ = ((Finset.univ.filter fun k : Fin 2 × Fin 2 => ev k = 1).card : ℂ) := by simp
  have hrank_le4 : P.rank ≤ 4 := by
    rw [hrank_diag, hdiag_rank]
    exact le_trans (Finset.card_filter_le _ _) (by decide)
  have hrank4 : P.rank = 4 → P = 1 := by
    intro h4
    rw [hrank_diag, hdiag_rank] at h4
    have hall : Finset.univ.filter (fun k : Fin 2 × Fin 2 => ev k = 1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using h4)
    have hev1 : ∀ k, ev k = 1 := fun k => by
      have hk : k ∈ Finset.univ.filter (fun j : Fin 2 × Fin 2 => ev j = 1) := by rw [hall]; exact Finset.mem_univ k
      exact (Finset.mem_filter.mp hk).2
    have hD1 : Uᴴ * P * U = 1 := by
      rw [hPdiag]; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hev1]
    calc P = (U * Uᴴ) * P * (U * Uᴴ) := by rw [hU.2, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * P * U) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hD1, Matrix.mul_one, hU.2]
  exact ⟨hP_psd, h1mP_psd, htr_eq, hrank_le4, hrank4⟩

/-! ## 3. Edgewise Rounding Guarantees (General and Strictly Quadratic) -/

/-- Strictly quadratic trace pairing in diagonal Pauli coordinates vanishes on the skew block,
    hence `C_1 * Tr(P ρ) ≤ Tr(P R_*)` for EVERY strictly quadratic orthogonal projector `P`. -/
lemma rankOne_strict_pauliState_ge {a b t : Fin 3 → ℝ}
    (hpsd : (pauliState a b (Matrix.diagonal t)).PosSemidef)
    {P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hP : IsTwoQubitProjector P) (hsq : IsStrictlyQuadratic P) :
    C1 * (P * pauliState a b (Matrix.diagonal t)).trace.re ≤
      (P * pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
        (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b) (Matrix.diagonal (qIntegral t))).trace.re := by
  let Rstar := pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
    (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b) (Matrix.diagonal (qIntegral t))
  let ρ := pauliState a b (Matrix.diagonal t)
  have hdiff_tr : (P * (Rstar - (C1 : ℂ) • ρ)).trace =
      (P * (pauliState 0 0 (Matrix.diagonal (qIntegral t)) -
        (C1 : ℂ) • pauliState 0 0 (Matrix.diagonal t))).trace := by
    have h1 := twoQubit_trace_pauli_expansion P Rstar
    have h2 := twoQubit_trace_pauli_expansion P ρ
    have h3 := twoQubit_trace_pauli_expansion P (pauliState 0 0 (Matrix.diagonal (qIntegral t)))
    have h4 := twoQubit_trace_pauli_expansion P (pauliState 0 0 (Matrix.diagonal t))
    have hm1 := pauliState_moments (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
      (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b) (Matrix.diagonal (qIntegral t))
    have hm2 := pauliState_moments a b (Matrix.diagonal t)
    have hm3 := pauliState_moments 0 0 (Matrix.diagonal (qIntegral t))
    have hm4 := pauliState_moments 0 0 (Matrix.diagonal t)
    have hsqL : ∀ k : Fin 3, (P * twoQubitKron (pauli k) 1).trace = 0 := fun k => (hsq k).1
    have hsqR : ∀ k : Fin 3, (P * twoQubitKron 1 (pauli k)).trace = 0 := fun k => (hsq k).2
    dsimp only [Rstar, ρ] at h1 h2
    rw [hm1.1] at h1; rw [hm2.1] at h2; rw [hm3.1] at h3; rw [hm4.1] at h4
    simp only [hsqL, hsqR, zero_mul, Finset.sum_const_zero, add_zero,
      hm1.2.2.2, hm2.2.2.2, hm3.2.2.2, hm4.2.2.2] at h1 h2 h3 h4
    have heq1 : (P * Rstar).trace = (P * pauliState 0 0 (Matrix.diagonal (qIntegral t))).trace := by
      have : (4 : ℂ) * (P * Rstar).trace = (4 : ℂ) * (P * pauliState 0 0 (Matrix.diagonal (qIntegral t))).trace := by
        dsimp only [Rstar]; rw [h1, h3]
      exact mul_left_cancel₀ (by norm_num) this
    have heq2 : (P * ρ).trace = (P * pauliState 0 0 (Matrix.diagonal t)).trace := by
      have : (4 : ℂ) * (P * ρ).trace = (4 : ℂ) * (P * pauliState 0 0 (Matrix.diagonal t)).trace := by
        dsimp only [ρ]; rw [h2, h4]
      exact mul_left_cancel₀ (by norm_num) this
    simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, heq1, heq2]
  have hbell_psd : (bellUᴴ * ρ * bellU).PosSemidef := (bellU_posSemidef_iff _).mp hpsd
  rw [bellU_conj_pauliState_diag] at hbell_psd
  have hp_nn : ∀ s : Fin 4, 0 ≤ (1 + ∑ k : Fin 3, bellSign s k * t k) / 4 :=
    bell_psd_diag_nonneg (hA := by ext i j; fin_cases i <;> fin_cases j <;> simp [skewFromXY]) hbell_psd
  have hdiag_psd : (pauliState 0 0 (Matrix.diagonal (qIntegral t)) -
      (C1 : ℂ) • pauliState 0 0 (Matrix.diagonal t)).PosSemidef := by
    rw [bellU_posSemidef_iff, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      bellU_conj_pauliState_diag, bellU_conj_pauliState_diag]
    have hsk0 : (skewFromXY (![(0 : ℝ) / 4, 0 / 4, -0 / 4]) ![0 / 4, 0 / 4, 0 / 4]).map Complex.ofReal = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [skewFromXY]
    simp only [Pi.zero_apply, hsk0, smul_zero, add_zero]
    have heq : Matrix.diagonal (fun s : Fin 4 => (((1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4 : ℝ) : ℂ)) -
        (C1 : ℂ) • Matrix.diagonal (fun s : Fin 4 => (((1 + ∑ k : Fin 3, bellSign s k * t k) / 4 : ℝ) : ℂ)) =
        Matrix.diagonal (fun s : Fin 4 =>
          ((((1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4 -
            C1 * ((1 + ∑ k : Fin 3, bellSign s k * t k) / 4)) : ℝ) : ℂ)) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> (push_cast; ring)
    rw [heq, Matrix.posSemidef_diagonal_iff]
    intro s
    rw [Complex.le_def]
    exact ⟨by simpa using sub_nonneg.mpr (rankOne_strict_bell_diag_ge hp_nn s), by simp⟩
  have hnonneg : 0 ≤ (P * (Rstar - (C1 : ℂ) • ρ)).trace.re := by
    rw [hdiff_tr]
    exact posSemidef_trace_mul_nonneg (projector_spectral_props hP).1 hdiag_psd
  simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnonneg
  linarith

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
  obtain ⟨W, a', b', t, hW, _ht, hρ'_st, hP'_proj, hP'_rank, _hP'_sq, hρ'_eq, htr_eq, hexp_eq⟩ :=
    expectedEdgeValue_eq_rotated_schwinger hfeas hL idx
  set P' := Wᴴ * (edges[idx]).proj * W
  set ρ' := pauliState a' b' (Matrix.diagonal t)
  set R' := pauliState (hIntegral (∑ j : Fin 3, (a' j) ^ 2) • a')
    (hIntegral (∑ j : Fin 3, (b' j) ^ 2) • b') (Matrix.diagonal (qIntegral t))
  rw [hexp_eq, ← htr_eq, hρ'_eq]
  have hρ'_psd : ρ'.PosSemidef := hρ'_eq ▸ hρ'_st.1
  have hspec := projector_spectral_props hP'_proj
  have hd_nn : 0 ≤ (P' * ρ').trace.re := posSemidef_trace_mul_nonneg hspec.1 hρ'_psd
  have hP'_rank_ge : k ≤ P'.rank := hP'_rank.symm ▸ hrank
  have hP'_rank_le4 : P'.rank ≤ 4 := hspec.2.2.2.1
  -- Prove the sharper bound for `r = P'.rank`, then weaken via `boundB_mono`!
  have hsharp : boundB P'.rank * (P' * ρ').trace.re ≤ (P' * R').trace.re := by
    have hcases : P'.rank = 1 ∨ P'.rank = 2 ∨ P'.rank = 3 ∨ P'.rank = 4 := by omega
    rcases hcases with hr1 | hr2 | hr3 | hr4
    · rw [hr1]; simp only [boundB]
      have hpsd := rankOne_general_bell_psd hρ'_psd
      have hnn := posSemidef_trace_mul_nonneg hspec.1 hpsd
      simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnn
      linarith
    · rw [hr2]; simp only [boundB]
      have htr2 : P'.trace = 2 := by rw [hspec.2.2.1, hr2]; norm_num
      have hnn := rankTwo_general_bell_trace_ge hρ'_psd hP'_proj.1 hP'_proj.2 htr2
      simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnn
      linarith
    · rw [hr3]; simp only [boundB]
      have htr3 : P'.trace = 3 := by rw [hspec.2.2.1, hr3]; norm_num
      have hpsd := rankThree_general_upper_psd hρ'_psd
      have hnn := posSemidef_trace_mul_nonneg hspec.2.1 hpsd
      have h1mP_tr : (1 - P').trace = 1 := by
        rw [Matrix.trace_sub, Matrix.trace_one, htr3]; norm_num
      have hR_tr : R'.trace = 1 := (pauliState_moments _ _ _).1
      have hρ_tr : ρ'.trace = 1 := (pauliState_moments _ _ _).1
      have hE_tr : (R' - (B3 : ℂ) • ρ').trace = ((1 - B3 : ℝ) : ℂ) := by
        rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hR_tr, hρ_tr]; push_cast; ring
      have hid : ((1 - P') * (((1 - B3 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          (R' - (B3 : ℂ) • ρ'))).trace = (P' * (R' - (B3 : ℂ) • ρ')).trace := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
          smul_eq_mul, h1mP_tr, mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hE_tr]
        ring
      rw [hid] at hnn
      simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnn
      linarith
    · rw [hr4]; simp only [boundB, one_mul]
      have hP1 : P' = 1 := hspec.2.2.2.2 hr4
      rw [hP1, Matrix.one_mul, Matrix.one_mul, (pauliState_moments _ _ _).1, (pauliState_moments _ _ _).1]
  exact le_trans (mul_le_mul_of_nonneg_right (boundB_mono hk hP'_rank_ge) hd_nn) hsharp

private lemma edge_guarantee_strict_core {n m : ℕ} {edges : List (WeightedEdge n)}
    {M : Matrix (SDPIdx n) (SDPIdx n) ℝ}
    {ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hfeas : IsSDPFeasible edges M ρ) {L : Matrix (SDPIdx n) (Fin m) ℝ} (hL : L * Lᵀ = M)
    (idx : Fin edges.length) (hsq : IsStrictlyQuadratic (edges.get idx).proj)
    {k : ℕ} (hk : 1 ≤ k) (hrank : k ≤ (edges.get idx).proj.rank) :
    boundC k * ((edges.get idx).proj * ρ idx).trace.re ≤ expectedEdgeValue L (edges.get idx) := by
  simp only [List.get_eq_getElem, ← Fin.getElem_fin] at hsq hrank ⊢
  by_cases hk1 : k = 1
  · subst hk1
    simp only [boundC]
    obtain ⟨W, a', b', t, _hW, _ht, hρ'_st, hP'_proj, _hP'_rank, hP'_sq, hρ'_eq, htr_eq, hexp_eq⟩ :=
      expectedEdgeValue_eq_rotated_schwinger hfeas hL idx
    rw [hexp_eq, ← htr_eq, hρ'_eq]
    exact rankOne_strict_pauliState_ge (hρ'_eq ▸ hρ'_st.1) hP'_proj (hP'_sq hsq)
  · have hBC : boundC k = boundB k := by
      rcases k with _ | _ | _ | _ | k
      · omega
      · exact absurd rfl hk1
      · rfl
      · rfl
      · rfl
    rw [hBC]
    exact edge_guarantee_general hfeas hL idx hk hrank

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
    boundC k * ((edges.get idx).proj * ρ idx).trace.re ≤ expectedEdgeValue L (edges.get idx) :=
  edge_guarantee_strict_core hfeas hL idx hsq hk hrank

/-! ## 4. SDP Nonemptiness, Attainment, Gram Factorization, and Quantum Relaxation `λ_max(H) ≤ V` -/

/-- Canonical maximally mixed SDP feasible point (`M = 1`, `ρ_e = I / 4`). -/
lemma sdp_feasible_nonempty {n : ℕ} (edges : List (WeightedEdge n)) :
    IsSDPFeasible edges (1 : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (fun _ => ((1 : ℂ) / 4) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := by
  have hI4 : ((1 : ℂ) / 4) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = pauliState 0 0 0 := by
    unfold pauliState; simp [twoQubitKron_one_one]
  have hstate : IsTwoQubitState (((1 : ℂ) / 4) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := by
    refine ⟨?_, ?_⟩
    · have h1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).PosSemidef := Matrix.PosSemidef.one
      exact h1.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩)
    · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]; norm_num
  refine ⟨Matrix.PosSemidef.one, by simp, fun i a b => by by_cases hab : a = b <;> simp [Matrix.one_apply, hab], fun idx => ?_⟩
  refine ⟨hstate, ?_, ?_, ?_⟩
  · intro a
    rw [hI4, (pauliState_moments 0 0 0).2.1 a]; simp [Matrix.one_apply]
  · intro b
    rw [hI4, (pauliState_moments 0 0 0).2.2.1 b]; simp [Matrix.one_apply]
  · intro a b
    rw [hI4, (pauliState_moments 0 0 0).2.2.2 a b]
    have hne : some ((edges[idx]).site1, a) ≠ some ((edges[idx]).site2, b) := fun h =>
      (edges[idx]).distinct (Prod.mk.inj (Option.some.inj h)).1
    simp [Matrix.one_apply, hne]
    intro hs; exact absurd hs (edges[idx]).distinct

/-- `C5`: Gram factorization existence: for every `n`, every real PSD matrix `M` indexed by
    `SDPIdx n` admits a real matrix `L : Matrix (SDPIdx n) (Fin (1 + 3 * n)) ℝ` with
    `L * Lᵀ = M`. -/
lemma exists_gram_factor {n : ℕ} {M : Matrix (SDPIdx n) (SDPIdx n) ℝ} (hM : M.PosSemidef) :
    ∃ L : Matrix (SDPIdx n) (Fin (1 + 3 * n)) ℝ, L * Lᵀ = M := by
  let b := hM.isHermitian.eigenvectorBasis
  let ev := hM.isHermitian.eigenvalues
  let U : Matrix (SDPIdx n) (SDPIdx n) ℝ := Matrix.of fun i k => b k i
  have hU1 : Uᵀ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have horth := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa [dotProduct, eq_comm, mul_comm] using horth
  have hU2 : U * Uᵀ = 1 := mul_eq_one_comm.mp hU1
  have hMdiag : Uᵀ * M * U = Matrix.diagonal ev := by
    ext i j
    have hmul : M.mulVec (fun r => b j r) = ev j • (fun r => b j r) := by
      simpa using hM.isHermitian.mulVec_eigenvectorBasis j
    calc (Uᵀ * M * U) i j
        = ∑ r : SDPIdx n, b i r * (M.mulVec (fun s => b j s)) r := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
              U, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      _ = ev j * (Uᵀ * U) i j := by
            rw [hmul]
            simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply,
              Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = Matrix.diagonal ev i j := by
            rw [hU1, Matrix.one_apply, Matrix.diagonal_apply]
            split_ifs with h
            · subst h; simp
            · simp
  have hM_eq : M = U * Matrix.diagonal ev * Uᵀ := by
    calc M = (U * Uᵀ) * M * (U * Uᵀ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * M * U) * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ev * Uᵀ := by rw [hMdiag]
  have hcard : Fintype.card (SDPIdx n) = 1 + 3 * n := by
    simp [SDPIdx, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; ring
  let e : SDPIdx n ≃ Fin (1 + 3 * n) := Fintype.equivFinOfCardEq hcard
  let L : Matrix (SDPIdx n) (Fin (1 + 3 * n)) ℝ :=
    Matrix.of fun u r => U u (e.symm r) * Real.sqrt (ev (e.symm r))
  refine ⟨L, ?_⟩
  ext u v
  calc (L * Lᵀ) u v
      = ∑ r : Fin (1 + 3 * n), (U u (e.symm r) * Real.sqrt (ev (e.symm r))) *
          (U v (e.symm r) * Real.sqrt (ev (e.symm r))) := by
          simp [L, Matrix.mul_apply, Matrix.transpose_apply]
    _ = ∑ k : SDPIdx n, (U u k * Real.sqrt (ev k)) * (U v k * Real.sqrt (ev k)) :=
          Fintype.sum_equiv e.symm _ _ fun _ => rfl
    _ = ∑ k : SDPIdx n, U u k * ev k * U v k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hsq : Real.sqrt (ev k) * Real.sqrt (ev k) = ev k :=
            Real.mul_self_sqrt (hM.eigenvalues_nonneg k)
          calc (U u k * Real.sqrt (ev k)) * (U v k * Real.sqrt (ev k))
              = U u k * (Real.sqrt (ev k) * Real.sqrt (ev k)) * U v k := by ring
            _ = U u k * ev k * U v k := by rw [hsq]
    _ = (U * Matrix.diagonal ev * Uᵀ) u v := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    _ = M u v := by rw [← hM_eq]

private lemma isClosed_posSemidef_real {n : ℕ} :
    IsClosed {M : Matrix (SDPIdx n) (SDPIdx n) ℝ | M.PosSemidef} := by
  have heq : {M : Matrix (SDPIdx n) (SDPIdx n) ℝ | M.PosSemidef} =
      {M | Mᵀ = M} ∩ ⋂ v : SDPIdx n → ℝ, {M | 0 ≤ v ⬝ᵥ M.mulVec v} := by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial]
  rw [heq]
  refine IsClosed.inter (isClosed_eq continuous_id.matrix_transpose continuous_id) ?_
  have hentry : ∀ i j : SDPIdx n, Continuous (fun M : Matrix (SDPIdx n) (SDPIdx n) ℝ => M i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_id)
  refine isClosed_iInter fun v => isClosed_le continuous_const ?_
  have hc : Continuous (fun M : Matrix (SDPIdx n) (SDPIdx n) ℝ => ∑ i, ∑ j, v i * M i j * v j) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by
      have h1 : Continuous (fun M : Matrix (SDPIdx n) (SDPIdx n) ℝ => v i * M i j) :=
        continuous_const.mul (hentry i j)
      exact h1.mul continuous_const
  exact hc.congr fun M => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma isClosed_posSemidef_complex :
    IsClosed {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ | ρ.PosSemidef} := by
  have heq : {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ | ρ.PosSemidef} =
      {ρ | ρᴴ = ρ} ∩ ⋂ v : Fin 2 × Fin 2 → ℂ,
        ({ρ | 0 ≤ (star v ⬝ᵥ ρ.mulVec v).re} ∩ {ρ | (star v ⬝ᵥ ρ.mulVec v).im = 0}) := by
    ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Complex.le_def,
      Complex.zero_re, Complex.zero_im, eq_comm]
  rw [heq]
  refine IsClosed.inter (isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id) ?_
  have hentry : ∀ i j : Fin 2 × Fin 2,
      Continuous (fun ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => ρ i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_id)
  refine isClosed_iInter fun v => ?_
  have hquad : Continuous (fun ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => star v ⬝ᵥ ρ.mulVec v) := by
    have hc : Continuous (fun ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ =>
        ∑ i, ∑ j, star (v i) * ρ i j * v j) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by
        have h1 : Continuous (fun ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => star (v i) * ρ i j) :=
          continuous_const.mul (hentry i j)
        exact h1.mul continuous_const
    exact hc.congr fun ρ => by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  exact IsClosed.inter
    (isClosed_le continuous_const (Complex.continuous_re.comp hquad))
    (isClosed_eq (Complex.continuous_im.comp hquad) continuous_const)

private lemma sdp_feasible_isClosed {n : ℕ} (edges : List (WeightedEdge n)) :
    IsClosed {p : Matrix (SDPIdx n) (SDPIdx n) ℝ ×
      (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) |
      IsSDPFeasible edges p.1 p.2} := by
  let S : Set (Matrix (SDPIdx n) (SDPIdx n) ℝ ×
      (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :=
    {p | IsSDPFeasible edges p.1 p.2}
  change IsClosed S
  have hS_eq : S =
      (Prod.fst ⁻¹' {M : Matrix (SDPIdx n) (SDPIdx n) ℝ | M.PosSemidef}) ∩
      {p : Matrix (SDPIdx n) (SDPIdx n) ℝ × (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) |
        p.1 none none = 1} ∩
      (⋂ i : Fin n, ⋂ a : Fin 3, ⋂ b : Fin 3,
        {p : Matrix (SDPIdx n) (SDPIdx n) ℝ × (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) |
          p.1 (some (i, a)) (some (i, b)) = if a = b then 1 else 0}) ∩
      (⋂ idx : Fin edges.length,
        ((fun p : Matrix (SDPIdx n) (SDPIdx n) ℝ × (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) => p.2 idx) ⁻¹'
          {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ | ρ.PosSemidef}) ∩
        {p : Matrix (SDPIdx n) (SDPIdx n) ℝ × (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) |
          (p.2 idx).trace = 1} ∩
        (⋂ a : Fin 3, {p : Matrix (SDPIdx n) (SDPIdx n) ℝ × (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) |
          p.1 none (some ((edges[idx]).site1, a)) = (p.2 idx * twoQubitKron (pauli a) 1).trace.re}) ∩
        (⋂ b : Fin 3, {p : Matrix (SDPIdx n) (SDPIdx n) ℝ × (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) |
          p.1 none (some ((edges[idx]).site2, b)) = (p.2 idx * twoQubitKron 1 (pauli b)).trace.re}) ∩
        (⋂ a : Fin 3, ⋂ b : Fin 3,
          {p : Matrix (SDPIdx n) (SDPIdx n) ℝ × (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) |
            p.1 (some ((edges[idx]).site1, a)) (some ((edges[idx]).site2, b)) =
              (p.2 idx * twoQubitKron (pauli a) (pauli b)).trace.re})) := by
    ext ⟨M, ρ⟩
    simp only [S, IsSDPFeasible, IsTwoQubitState, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter, forall_and, and_assoc]
  rw [hS_eq]
  have hcM : ∀ u v : SDPIdx n, Continuous (fun p : Matrix (SDPIdx n) (SDPIdx n) ℝ ×
      (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) => p.1 u v) :=
    fun u v => (continuous_apply v).comp ((continuous_apply u).comp continuous_fst)
  have hcρ : ∀ idx : Fin edges.length, Continuous (fun p : Matrix (SDPIdx n) (SDPIdx n) ℝ ×
      (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) => p.2 idx) :=
    fun idx => (continuous_apply idx).comp continuous_snd
  have hcTr : ∀ (idx : Fin edges.length) (Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      Continuous (fun p : Matrix (SDPIdx n) (SDPIdx n) ℝ ×
        (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) => (p.2 idx * Q).trace.re) :=
    fun idx Q => Complex.continuous_re.comp (((hcρ idx).matrix_mul continuous_const).matrix_trace)
  refine (((isClosed_posSemidef_real.preimage continuous_fst).inter
    (isClosed_eq (hcM none none) continuous_const)).inter
    (isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (hcM (some (i, a)) (some (i, b))) continuous_const)).inter
    (isClosed_iInter fun idx =>
      ((((isClosed_posSemidef_complex.preimage (hcρ idx)).inter
        (isClosed_eq ((hcρ idx).matrix_trace) continuous_const)).inter
        (isClosed_iInter fun a => isClosed_eq (hcM none (some ((edges[idx]).site1, a)))
          (hcTr idx (twoQubitKron (pauli a) 1)))).inter
        (isClosed_iInter fun b => isClosed_eq (hcM none (some ((edges[idx]).site2, b)))
          (hcTr idx (twoQubitKron 1 (pauli b))))).inter
        (isClosed_iInter fun a => isClosed_iInter fun b =>
          isClosed_eq (hcM (some ((edges[idx]).site1, a)) (some ((edges[idx]).site2, b)))
            (hcTr idx (twoQubitKron (pauli a) (pauli b)))))

private lemma sdp_feasible_bounded {n : ℕ} (edges : List (WeightedEdge n)) :
    {p : Matrix (SDPIdx n) (SDPIdx n) ℝ ×
      (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) |
      IsSDPFeasible edges p.1 p.2} ⊆
    ({M : Matrix (SDPIdx n) (SDPIdx n) ℝ | ∀ u v, M u v ∈ Set.Icc (-1 : ℝ) 1}) ×ˢ
    ({ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ |
      ∀ idx p q, ‖ρ idx p q‖ ≤ 1}) := by
  rintro ⟨M, ρ⟩ ⟨hM_psd, hM00, hM_site, hM_edges⟩
  dsimp only at hM_psd hM00 hM_site hM_edges ⊢
  refine ⟨fun u v => ?_, fun idx p q => ?_⟩
  · have hdiag1 : ∀ w : SDPIdx n, M w w = 1 := fun w => by
      cases w with
      | none => exact hM00
      | some ia => simpa using hM_site ia.1 ia.2 ia.2
    have hsym : M v u = M u v := by
      have h := congrFun (congrFun hM_psd.isHermitian.eq u) v; simpa using h
    have hq1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_psd).2 (Pi.single u 1 + Pi.single v 1)
    have hq2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_psd).2 (Pi.single u 1 - Pi.single v 1)
    have heval : ∀ s : ℝ, (Pi.single u 1 + s • Pi.single v 1) ⬝ᵥ M.mulVec (Pi.single u 1 + s • Pi.single v 1) =
        1 + 2 * s * M u v + s ^ 2 := fun s => by
      simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_mul, mul_add, Finset.sum_add_distrib,
        Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hdiag1, hsym]
      ring
    have hpos1 : 0 ≤ 1 + 2 * 1 * M u v + 1 ^ 2 := by
      have := heval 1; simp only [one_smul] at this; rw [← this]; simpa using hq1
    have hpos2 : 0 ≤ 1 + 2 * (-1) * M u v + (-1) ^ 2 := by
      have := heval (-1); simp only [neg_smul, one_smul, ← sub_eq_add_neg] at this
      rw [← this]; simpa using hq2
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨⟨hρ_psd, hρ_tr⟩, _, _, _⟩ := hM_edges idx
    have hdiag_nn : ∀ r : Fin 2 × Fin 2, 0 ≤ (ρ idx r r).re ∧ (ρ idx r r).im = 0 := fun r => by
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ_psd).2 (Pi.single r 1)
      have hval : star (Pi.single r (1 : ℂ)) ⬝ᵥ (ρ idx).mulVec (Pi.single r 1) = ρ idx r r := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hval] at hq
      exact ⟨(Complex.le_def.mp hq).1, (Complex.le_def.mp hq).2.symm⟩
    have hdiag_le1 : ∀ r : Fin 2 × Fin 2, (ρ idx r r).re ≤ 1 := fun r => by
      have htr_re : ∑ j : Fin 2 × Fin 2, (ρ idx j j).re = 1 := by
        have := congrArg Complex.re hρ_tr
        simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
      have hle := Finset.single_le_sum (fun j _ => (hdiag_nn j).1) (Finset.mem_univ r)
      linarith
    by_cases hpq : p = q
    · subst hpq
      rw [Complex.norm_eq_sqrt_sq_add_sq, (hdiag_nn p).2, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (hdiag_nn p).1]
      exact hdiag_le1 p
    · set z := ρ idx p q
      have hqp : ρ idx q p = star z := by
        have h := congrFun (congrFun hρ_psd.isHermitian.eq q) p
        simpa [Matrix.conjTranspose_apply, z] using h.symm
      by_cases hz : z = 0
      · change ‖z‖ ≤ 1; rw [hz, norm_zero]; exact zero_le_one
      · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
        set c : ℂ := -((‖z‖ : ℝ) : ℂ)⁻¹ * star z
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ_psd).2 (Pi.single p 1 + c • Pi.single q 1)
        have hval : star (Pi.single p 1 + c • Pi.single q 1) ⬝ᵥ
            (ρ idx).mulVec (Pi.single p 1 + c • Pi.single q 1) =
            ρ idx p p + star c * star z + c * z + star c * c * ρ idx q q := by
          have hsp : ∀ r s : Fin 2 × Fin 2,
              star (Pi.single r (1 : ℂ)) ⬝ᵥ (ρ idx).mulVec (Pi.single s 1) = ρ idx r s := fun r s => by
            simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          rw [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
            add_dotProduct, dotProduct_add, dotProduct_add,
            smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            hsp p p, hsp p q, hsp q p, hsp q q, hqp]
          dsimp only [z]; ring
        rw [hval] at hq
        have hre := (Complex.le_def.mp hq).1
        have hzz1 : star z * z = ((‖z‖ : ℝ) : ℂ) * ((‖z‖ : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', sq]
        have hcz : c * z = -((‖z‖ : ℝ) : ℂ) := by
          dsimp only [c]
          calc (-((‖z‖ : ℝ) : ℂ)⁻¹ * star z) * z = -((‖z‖ : ℝ) : ℂ)⁻¹ * (star z * z) := by ring
            _ = -((‖z‖ : ℝ) : ℂ)⁻¹ * (((‖z‖ : ℝ) : ℂ) * ((‖z‖ : ℝ) : ℂ)) := by rw [hzz1]
            _ = -((‖z‖ : ℝ) : ℂ) := by field_simp [Complex.ofReal_ne_zero.mpr hnz.ne']
        have hscsz : star c * star z = -((‖z‖ : ℝ) : ℂ) := by
          rw [← star_mul, mul_comm, hcz, star_neg, Complex.star_def, Complex.conj_ofReal]
        have hscc : star c * c = 1 := by
          have hsc : star c = -((‖z‖ : ℝ) : ℂ)⁻¹ * z := by
            dsimp only [c]
            simp only [star_mul, star_neg, star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
            ring
          calc star c * c = (-((‖z‖ : ℝ) : ℂ)⁻¹ * z) * (-((‖z‖ : ℝ) : ℂ)⁻¹ * star z) := by rw [hsc]
            _ = (((‖z‖ : ℝ) : ℂ)⁻¹ * ((‖z‖ : ℝ) : ℂ)⁻¹) * (star z * z) := by ring
            _ = (((‖z‖ : ℝ) : ℂ)⁻¹ * ((‖z‖ : ℝ) : ℂ)⁻¹) * (((‖z‖ : ℝ) : ℂ) * ((‖z‖ : ℝ) : ℂ)) := by rw [hzz1]
            _ = 1 := by field_simp [Complex.ofReal_ne_zero.mpr hnz.ne']
        rw [hcz, hscsz, hscc, one_mul] at hre
        simp only [Complex.zero_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
        have hp_le := hdiag_le1 p
        have hq_le := hdiag_le1 q
        change ‖z‖ ≤ 1
        linarith

private lemma sdp_box_compact {n : ℕ} (k : ℕ) :
    IsCompact
      (({M : Matrix (SDPIdx n) (SDPIdx n) ℝ | ∀ u v, M u v ∈ Set.Icc (-1 : ℝ) 1}) ×ˢ
       ({ρ : Fin k → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ |
         ∀ idx p q, ‖ρ idx p q‖ ≤ 1})) := by
  refine IsCompact.prod ?_ ?_
  · have heq : {M : Matrix (SDPIdx n) (SDPIdx n) ℝ | ∀ u v, M u v ∈ Set.Icc (-1 : ℝ) 1} =
        Set.univ.pi fun _ : SDPIdx n => Set.univ.pi fun _ : SDPIdx n => Set.Icc (-1 : ℝ) 1 := by
      ext M
      exact ⟨fun h u _ v _ => h u v, fun h u v => h u (Set.mem_univ _) v (Set.mem_univ _)⟩
    rw [heq]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  · have heq : {ρ : Fin k → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ |
        ∀ idx p q, ‖ρ idx p q‖ ≤ 1} =
        Set.univ.pi fun _ : Fin k => Set.univ.pi fun _ : Fin 2 × Fin 2 =>
          Set.univ.pi fun _ : Fin 2 × Fin 2 => Metric.closedBall (0 : ℂ) 1 := by
      ext ρ
      refine ⟨fun h idx _ p _ q _ => ?_, fun h idx p q => ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using h idx p q
      · simpa [Metric.mem_closedBall, dist_zero_right] using h idx (Set.mem_univ _) p (Set.mem_univ _) q (Set.mem_univ _)
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall 0 1

private lemma sdp_feasible_compact {n : ℕ} (edges : List (WeightedEdge n)) :
    IsCompact {p : Matrix (SDPIdx n) (SDPIdx n) ℝ ×
      (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) |
      IsSDPFeasible edges p.1 p.2} :=
  (sdp_box_compact edges.length).of_isClosed_subset
    (sdp_feasible_isClosed edges) (sdp_feasible_bounded edges)

private lemma sdpObjective_continuous {n : ℕ} (edges : List (WeightedEdge n)) :
    Continuous (fun ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ =>
      sdpObjective edges ρ) := by
  unfold sdpObjective
  refine continuous_finsetSum _ fun idx _ => continuous_const.mul (Complex.continuous_re.comp ?_)
  have hentry : ∀ i j : Fin 2 × Fin 2,
      Continuous (fun ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => ρ idx i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply idx))
  have hc : Continuous (fun ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ =>
      ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, (edges[idx]).proj i j * ρ idx j i) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hentry j i)
  exact hc.congr fun ρ => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

private lemma sdp_image_compact {n : ℕ} (edges : List (WeightedEdge n)) :
    IsCompact ((fun p : Matrix (SDPIdx n) (SDPIdx n) ℝ ×
      (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =>
      sdpObjective edges p.2) ''
      {p | IsSDPFeasible edges p.1 p.2}) :=
  (sdp_feasible_compact edges).image ((sdpObjective_continuous edges).comp continuous_snd)

private lemma sdp_image_eq {n : ℕ} (edges : List (WeightedEdge n)) :
    {v : ℝ | ∃ (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsSDPFeasible edges M ρ ∧ v = sdpObjective edges ρ} =
    (fun p : Matrix (SDPIdx n) (SDPIdx n) ℝ ×
      (Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =>
      sdpObjective edges p.2) ''
    {p | IsSDPFeasible edges p.1 p.2} := by
  ext v
  constructor
  · rintro ⟨M, ρ, hf, rfl⟩; exact ⟨⟨M, ρ⟩, hf, rfl⟩
  · rintro ⟨⟨M, ρ⟩, hf, rfl⟩; exact ⟨M, ρ, hf, rfl⟩

private lemma sdp_values_compact {n : ℕ} (edges : List (WeightedEdge n)) :
    IsCompact {v : ℝ | ∃ (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsSDPFeasible edges M ρ ∧ v = sdpObjective edges ρ} :=
  (sdp_image_eq edges).symm ▸ sdp_image_compact edges

/-- `C6`: Problem 7 SDP nonemptiness and attainment: for every `n` and every finite edge list
    `edges`, the SDP optimum `sdpOptimum edges` is attained by a feasible solution `(M, ρ)` and
    upper bounds `sdpObjective edges ρ'` for all feasible `(M', ρ')`. -/
theorem exists_sdp_optimum {n : ℕ} (edges : List (WeightedEdge n)) :
    ∃ (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsSDPFeasible edges M ρ ∧
      sdpObjective edges ρ = sdpOptimum edges ∧
      (∀ M' ρ', IsSDPFeasible edges M' ρ' → sdpObjective edges ρ' ≤ sdpOptimum edges) := by
  let V : Set ℝ := {v : ℝ | ∃ (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
    (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
    IsSDPFeasible edges M ρ ∧ v = sdpObjective edges ρ}
  have hcomp : IsCompact V := sdp_values_compact edges
  have hne : V.Nonempty :=
    ⟨sdpObjective edges (fun _ => ((1 : ℂ) / 4) • 1),
      1, fun _ => ((1 : ℂ) / 4) • 1, sdp_feasible_nonempty edges, rfl⟩
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := hcomp.exists_isMaxOn hne continuous_id.continuousOn
  have hopt_eq : v₀ = sdpOptimum edges := by
    change v₀ = sSup V
    exact le_antisymm
      (le_csSup ⟨v₀, fun v hv => hv₀_max hv⟩ hv₀_mem)
      (csSup_le hne fun v hv => hv₀_max hv)
  obtain ⟨M, ρ, hfeas, hval⟩ := hv₀_mem
  exact ⟨M, ρ, hfeas, hval.symm.trans hopt_eq, fun M' ρ' h' => hopt_eq ▸ hv₀_max ⟨M', ρ', h', rfl⟩⟩

/-- Single-qubit operator embedding `A^{(i)}` on `(ℂ^2)^{⊗ n}`. -/
def embedOneQubit {n : ℕ} (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => if ∀ k : Fin n, k ≠ i → x k = y k then A (x i) (y i) else 0

lemma embedOneQubit_isHermitian {n : ℕ} (i : Fin n) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) : (embedOneQubit i A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embedOneQubit]
  have hiff : (∀ k : Fin n, k ≠ i → y k = x k) ↔ (∀ k : Fin n, k ≠ i → x k = y k) :=
    ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  by_cases h : ∀ k : Fin n, k ≠ i → x k = y k
  · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
    have hA' := congrFun (congrFun hA.eq (x i)) (y i)
    simpa [Matrix.conjTranspose_apply] using hA'
  · simp only [eq_false h, eq_false (show ¬(∀ k : Fin n, k ≠ i → y k = x k) from fun h' => h (hiff.mp h')),
      ↓reduceIte, star_zero]

lemma embedOneQubit_mul {n : ℕ} (i : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedOneQubit i A * embedOneQubit i B = embedOneQubit i (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, embedOneQubit]
  by_cases hxy : ∀ k : Fin n, k ≠ i → x k = y k
  · simp only [eq_true hxy, ↓reduceIte]
    let f : Fin 2 → (Fin n → Fin 2) := fun b k => if k = i then b else x k
    have hsum : ∑ z : Fin n → Fin 2,
        (if ∀ k : Fin n, k ≠ i → x k = z k then A (x i) (z i) else 0) *
        (if ∀ k : Fin n, k ≠ i → z k = y k then B (z i) (y i) else 0) =
        ∑ b : Fin 2, A (x i) b * B b (y i) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun b _ => ?_
          have h1 : ∀ k : Fin n, k ≠ i → x k = f b k := fun k hk => by simp [f, hk]
          have h2 : ∀ k : Fin n, k ≠ i → f b k = y k := fun k hk => by simp [f, hk, hxy k hk]
          simp only [eq_true h1, eq_true h2, ↓reduceIte, f, ite_true]
        · intro b₁ _ b₂ _ hb
          have := congrFun hb i; simpa [f] using this
      · intro z _ hz
        by_cases hxz : ∀ k : Fin n, k ≠ i → x k = z k
        · exfalso; apply hz
          refine Finset.mem_image.mpr ⟨z i, Finset.mem_univ _, ?_⟩
          funext k; by_cases hk : k = i
          · subst hk; simp [f]
          · simp [f, hk, hxz k hk]
        · simp [hxz]
    exact hsum
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ k : Fin n, k ≠ i → x k = z k
    · have h2 : ¬(∀ k : Fin n, k ≠ i → z k = y k) := fun h2 =>
        hxy fun k hk => (h1 k hk).trans (h2 k hk)
      simp [h1, h2]
    · simp [h1]

lemma embedOneQubit_one {n : ℕ} (i : Fin n) :
    embedOneQubit i (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  simp only [embedOneQubit, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · by_cases hrest : ∀ k : Fin n, k ≠ i → x k = y k
    · have hne : x i ≠ y i := fun hi => h (funext fun k => if hk : k = i then hk ▸ hi else hrest k hk)
      simp [h, hrest, hne]
    · simp [h, hrest]

lemma embedOneQubit_mul_disjoint {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedOneQubit i A * embedOneQubit j B = embedTwoQubit i j (twoQubitKron A B) := by
  ext x y
  simp only [Matrix.mul_apply, embedOneQubit, embedTwoQubit, twoQubitKron]
  by_cases hxy : ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k
  · simp only [eq_true hxy, ↓reduceIte]
    let z0 : Fin n → Fin 2 := fun k => if k = i then y i else x k
    have huniq : ∀ z : Fin n → Fin 2,
        ((∀ k : Fin n, k ≠ i → x k = z k) ∧ (∀ k : Fin n, k ≠ j → z k = y k)) ↔ z = z0 := by
      intro z; constructor
      · rintro ⟨h1, h2⟩; funext k
        by_cases hki : k = i
        · rw [hki]; simp [z0, h2 i hij]
        · simp [z0, hki, (h1 k hki).symm]
      · rintro rfl; refine ⟨fun k hk => by simp [z0, hk], fun k hk => ?_⟩
        by_cases hki : k = i
        · rw [hki]; simp [z0]
        · simp [z0, hki, hxy k hki hk]
    have hterm : ∀ z : Fin n → Fin 2,
        (if ∀ k : Fin n, k ≠ i → x k = z k then A (x i) (z i) else 0) *
        (if ∀ k : Fin n, k ≠ j → z k = y k then B (z j) (y j) else 0) =
        if z = z0 then A (x i) (y i) * B (x j) (y j) else 0 := by
      intro z
      by_cases hz : z = z0
      · subst hz
        have h12 := (huniq z0).mpr rfl
        simp only [eq_true h12.1, eq_true h12.2, ↓reduceIte]
        simp [z0, hij.symm]
      · have hnot : ¬((∀ k : Fin n, k ≠ i → x k = z k) ∧ (∀ k : Fin n, k ≠ j → z k = y k)) :=
          fun h => hz ((huniq z).mp h)
        simp only [hz, ↓reduceIte]
        by_cases h1 : ∀ k : Fin n, k ≠ i → x k = z k
        · have h2 : ¬∀ k : Fin n, k ≠ j → z k = y k := fun h2 => hnot ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ k : Fin n, k ≠ i → x k = z k
    · have h2 : ¬∀ k : Fin n, k ≠ j → z k = y k := fun h2 =>
        hxy fun k hki hkj => (h1 k hki).trans (h2 k hkj)
      simp [h1, h2]
    · simp [h1]

/-- Reduced two-qubit state `Tr_{≠ i, j}(σ)` of an `n`-qubit quantum state `σ` on sites `(i, j)`. -/
def partialTraceTwoQubit {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (σ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun a b =>
    ∑ r : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
      σ ((splitTwoSitesEquiv hij).symm (a, r)) ((splitTwoSitesEquiv hij).symm (b, r))

lemma partialTraceTwoQubit_props {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {σ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hσ : IsMultiQubitState σ) :
    IsTwoQubitState (partialTraceTwoQubit hij σ) ∧
    ∀ Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (Q * partialTraceTwoQubit hij σ).trace = (embedTwoQubit i j Q * σ).trace := by
  let e := splitTwoSitesEquiv hij
  have htr_mul : ∀ Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (Q * partialTraceTwoQubit hij σ).trace = (embedTwoQubit i j Q * σ).trace := by
    intro Q
    rw [Matrix.trace, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, partialTraceTwoQubit]
    symm
    rw [Fintype.sum_equiv e _ (fun p => ∑ q : (Fin 2 × Fin 2) × ({k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2),
        embedTwoQubit i j Q (e.symm p) (e.symm q) * σ (e.symm q) (e.symm p))]
    · rw [Fintype.sum_prod_type]
      have hsplit2 : ∀ (a : Fin 2 × Fin 2) (r : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2),
          (∑ q : (Fin 2 × Fin 2) × ({k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2),
            embedTwoQubit i j Q (e.symm (a, r)) (e.symm q) * σ (e.symm q) (e.symm (a, r))) =
          ∑ b : Fin 2 × Fin 2, ∑ r' : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
            embedTwoQubit i j Q (e.symm (a, r)) (e.symm (b, r')) * σ (e.symm (b, r')) (e.symm (a, r)) :=
        fun _ _ => Fintype.sum_prod_type _
      simp_rw [hsplit2]
      have hinner : ∀ (a : Fin 2 × Fin 2) (r : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2)
          (b : Fin 2 × Fin 2),
          (∑ r' : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
            embedTwoQubit i j Q (e.symm (a, r)) (e.symm (b, r')) * σ (e.symm (b, r')) (e.symm (a, r))) =
          Q a b * σ (e.symm (b, r)) (e.symm (a, r)) := by
        intro a r b
        have hcond : ∀ r' : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
            (∀ k : Fin n, k ≠ i → k ≠ j → e.symm (a, r) k = e.symm (b, r') k) ↔ r' = r := by
          intro r'; constructor
          · intro h; funext k
            have hk := h k.1 k.2.1 k.2.2
            simp only [e, splitTwoSitesEquiv, Equiv.coe_fn_symm_mk, dif_neg k.2.1, dif_neg k.2.2] at hk
            exact hk.symm
          · rintro rfl k hki hkj
            simp only [e, splitTwoSitesEquiv, Equiv.coe_fn_symm_mk, dif_neg hki, dif_neg hkj]
        have hemb : ∀ x y : Fin n → Fin 2, embedTwoQubit i j Q x y =
            if ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k then Q (x i, x j) (y i, y j) else 0 :=
          fun _ _ => rfl
        have hterm : ∀ r' : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
            embedTwoQubit i j Q (e.symm (a, r)) (e.symm (b, r')) * σ (e.symm (b, r')) (e.symm (a, r)) =
            if r' = r then Q a b * σ (e.symm (b, r)) (e.symm (a, r)) else 0 := by
          intro r'; rw [hemb]
          by_cases hrr : r' = r
          · subst hrr
            simp only [eq_true ((hcond r').mpr rfl), ↓reduceIte]
            simp [e, splitTwoSitesEquiv, hij.symm]
          · simp only [eq_false (show ¬(∀ k : Fin n, k ≠ i → k ≠ j → e.symm (a, r) k = e.symm (b, r') k) from
              fun h => hrr ((hcond r').mp h)), eq_false hrr, ↓reduceIte, zero_mul]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hinner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    · intro x
      exact Fintype.sum_equiv e _ _ fun y => by simp [e.symm_apply_apply]
  refine ⟨⟨?_, ?_⟩, htr_mul⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, partialTraceTwoQubit, star_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h := congrFun (congrFun hσ.1.isHermitian.eq (e.symm (a, r))) (e.symm (b, r))
      simpa [Matrix.conjTranspose_apply] using h
    · have hsum : star v ⬝ᵥ (partialTraceTwoQubit hij σ).mulVec v =
          ∑ r : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
            let w : (Fin n → Fin 2) → ℂ := fun x => if (e x).2 = r then v (e x).1 else 0
            star w ⬝ᵥ σ.mulVec w := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, partialTraceTwoQubit]
        have hterm : ∀ r : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
            let w : (Fin n → Fin 2) → ℂ := fun x => if (e x).2 = r then v (e x).1 else 0
            (∑ x : Fin n → Fin 2, star (w x) * ∑ y : Fin n → Fin 2, σ x y * w y) =
            ∑ a : Fin 2 × Fin 2, star (v a) * ∑ b : Fin 2 × Fin 2,
              σ (e.symm (a, r)) (e.symm (b, r)) * v b := by
          intro r; dsimp only
          rw [Fintype.sum_equiv e _ (fun p =>
            star (if p.2 = r then v p.1 else 0) *
              ∑ q : (Fin 2 × Fin 2) × ({k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2),
                σ (e.symm p) (e.symm q) * (if q.2 = r then v q.1 else 0))]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [apply_ite star, star_zero, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            congr 1
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · intro x
            simp only [e.symm_apply_apply]
            congr 1
            exact Fintype.sum_equiv e _ _ fun y => by simp [e.symm_apply_apply]
        simp_rw [hterm]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
      rw [hsum]
      exact Finset.sum_nonneg fun r _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ.1).2 _
  · have h1 := htr_mul 1
    rw [Matrix.one_mul] at h1
    rw [h1]
    have he1 : embedTwoQubit i j (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
      ext x y; simp only [embedTwoQubit, Matrix.one_apply]
      by_cases h : x = y
      · subst h; simp
      · by_cases hrest : ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k
        · have hne : (x i, x j) ≠ (y i, y j) := fun hij_eq => h (funext fun k =>
            if hki : k = i then hki ▸ (Prod.mk.inj hij_eq).1
            else if hkj : k = j then hkj ▸ (Prod.mk.inj hij_eq).2
            else hrest k hki hkj)
          simp [h, hrest, hne]
        · simp [h, hrest]
    rw [he1, Matrix.one_mul, hσ.2]

/-- Every `n`-qubit quantum state `σ` induces a feasible SDP solution `(M, ρ)` with exact
    objective value `(hamiltonian edges * σ).trace.re`. -/
lemma sdp_feasible_of_multiQubitState {n : ℕ} (edges : List (WeightedEdge n))
    {σ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hσ : IsMultiQubitState σ) :
    ∃ (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsSDPFeasible edges M ρ ∧
      sdpObjective edges ρ = (hamiltonian edges * σ).trace.re ∧
      (∀ idx : Fin edges.length, ρ idx = partialTraceTwoQubit (edges[idx]).distinct σ) := by
  let O : SDPIdx n → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
    | none => 1
    | some (i, a) => embedOneQubit i (pauli a)
  have hO_herm : ∀ u : SDPIdx n, (O u).IsHermitian := fun u => by
    cases u with
    | none => exact Matrix.isHermitian_one
    | some ia => exact embedOneQubit_isHermitian ia.1 (pauli_isHermitian ia.2)
  let M : Matrix (SDPIdx n) (SDPIdx n) ℝ := Matrix.of fun u v => (σ * (O u * O v)).trace.re
  let ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun idx => partialTraceTwoQubit (edges[idx]).distinct σ
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c => ?_⟩
    · ext u v
      simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.of_apply]
      have hconj : star (σ * (O u * O v)).trace = (σ * (O v * O u)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hσ.1.isHermitian.eq, (hO_herm u).eq, (hO_herm v).eq, Matrix.trace_mul_cycle, Matrix.mul_assoc]
      have := congrArg Complex.re hconj
      simpa [Complex.star_def] using this.symm
    · let A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := ∑ u : SDPIdx n, (c u : ℂ) • O u
      have hA_herm : A.IsHermitian := by
        change (∑ u : SDPIdx n, (c u : ℂ) • O u)ᴴ = _
        rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hO_herm u).eq]
      have hAA_psd : (A * A).PosSemidef := by
        have : A * A = Aᴴ * A := by rw [hA_herm.eq]
        rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self A
      have hquad : star c ⬝ᵥ M.mulVec c = (σ * (A * A)).trace.re := by
        have hexp : σ * (A * A) = ∑ u : SDPIdx n, ∑ v : SDPIdx n, ((c u * c v : ℝ) : ℂ) • (σ * (O u * O v)) := by
          dsimp only [A]
          rw [Matrix.sum_mul, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Matrix.mul_sum, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
          rw [mul_comm (c v : ℂ) (c u : ℂ)]
        rw [hexp, Matrix.trace_sum]
        simp_rw [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simp only [dotProduct, Matrix.mulVec, star_trivial, M, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [hquad]
      exact posSemidef_trace_mul_nonneg hσ.1 hAA_psd
  have hM00 : M none none = 1 := by
    simp [M, O, hσ.2]
  have hM_site : ∀ (i : Fin n) (a b : Fin 3), M (some (i, a)) (some (i, b)) = if a = b then 1 else 0 := by
    intro i a b
    simp only [M, Matrix.of_apply, O, embedOneQubit_mul]
    by_cases hab : a = b
    · subst hab; rw [pauli_sq, embedOneQubit_one, Matrix.mul_one, hσ.2]; simp
    · simp only [hab, ↓reduceIte]
      -- `pauli a * pauli b = ± I • pauli c` is skew-Hermitian, so `(σ * embedOneQubit i (pauli a * pauli b)).trace` is purely imaginary!
      have hskew : (pauli a * pauli b)ᴴ = -(pauli a * pauli b) := by
        have ht := pauli_mul_table
        have hanti : pauli b * pauli a = -(pauli a * pauli b) := by
          fin_cases a <;> fin_cases b
          · exact absurd rfl hab
          · change pauli 1 * pauli 0 = -(pauli 0 * pauli 1); rw [ht.2.1, ht.1, neg_smul]
          · change pauli 2 * pauli 0 = -(pauli 0 * pauli 2); rw [ht.2.2.2.2.1, ht.2.2.2.2.2, ← neg_smul, neg_neg]
          · change pauli 0 * pauli 1 = -(pauli 1 * pauli 0); rw [ht.1, ht.2.1, ← neg_smul, neg_neg]
          · exact absurd rfl hab
          · change pauli 2 * pauli 1 = -(pauli 1 * pauli 2); rw [ht.2.2.2.1, ht.2.2.1, neg_smul]
          · change pauli 0 * pauli 2 = -(pauli 2 * pauli 0); rw [ht.2.2.2.2.2, ht.2.2.2.2.1, neg_smul]
          · change pauli 1 * pauli 2 = -(pauli 2 * pauli 1); rw [ht.2.2.1, ht.2.2.2.1, ← neg_smul, neg_neg]
          · exact absurd rfl hab
        rw [Matrix.conjTranspose_mul, (pauli_isHermitian a).eq, (pauli_isHermitian b).eq, hanti]
      have hemb_skew : (embedOneQubit i (pauli a * pauli b))ᴴ = -embedOneQubit i (pauli a * pauli b) := by
        ext x y; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, embedOneQubit]
        have hiff : (∀ k : Fin n, k ≠ i → y k = x k) ↔ (∀ k : Fin n, k ≠ i → x k = y k) :=
          ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
        by_cases h : ∀ k : Fin n, k ≠ i → x k = y k
        · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
          have h' := congrFun (congrFun hskew (x i)) (y i)
          simpa [Matrix.conjTranspose_apply] using h'
        · simp only [eq_false h, eq_false (show ¬(∀ k : Fin n, k ≠ i → y k = x k) from fun h' => h (hiff.mp h')),
            ↓reduceIte, star_zero, neg_zero]
      have hconj : star (σ * embedOneQubit i (pauli a * pauli b)).trace =
          -(σ * embedOneQubit i (pauli a * pauli b)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hσ.1.isHermitian.eq, hemb_skew,
          Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
      have := congrArg Complex.re hconj
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
      linarith
  have hM_edges : ∀ idx : Fin edges.length,
      let e := edges[idx]
      IsTwoQubitState (ρ idx) ∧
      (∀ a : Fin 3, M none (some (e.site1, a)) = (ρ idx * twoQubitKron (pauli a) 1).trace.re) ∧
      (∀ b : Fin 3, M none (some (e.site2, b)) = (ρ idx * twoQubitKron 1 (pauli b)).trace.re) ∧
      (∀ a b : Fin 3, M (some (e.site1, a)) (some (e.site2, b)) =
        (ρ idx * twoQubitKron (pauli a) (pauli b)).trace.re) := by
    intro idx
    dsimp only
    set e := edges[idx]
    have hp := partialTraceTwoQubit_props e.distinct hσ
    refine ⟨hp.1, fun a => ?_, fun b => ?_, fun a b => ?_⟩
    · have h1 : embedTwoQubit e.site1 e.site2 (twoQubitKron (pauli a) 1) = embedOneQubit e.site1 (pauli a) := by
        rw [← embedOneQubit_mul_disjoint e.distinct, embedOneQubit_one, Matrix.mul_one]
      have htr := hp.2 (twoQubitKron (pauli a) 1)
      rw [h1, Matrix.trace_mul_comm, Matrix.trace_mul_comm (embedOneQubit e.site1 (pauli a))] at htr
      simp [M, O, ρ, htr]
    · have h1 : embedTwoQubit e.site1 e.site2 (twoQubitKron 1 (pauli b)) = embedOneQubit e.site2 (pauli b) := by
        rw [← embedOneQubit_mul_disjoint e.distinct, embedOneQubit_one, Matrix.one_mul]
      have htr := hp.2 (twoQubitKron 1 (pauli b))
      rw [h1, Matrix.trace_mul_comm, Matrix.trace_mul_comm (embedOneQubit e.site2 (pauli b))] at htr
      simp [M, O, ρ, htr]
    · have h1 := embedOneQubit_mul_disjoint e.distinct (pauli a) (pauli b)
      dsimp only [M, Matrix.of_apply, O, ρ]
      rw [h1, Matrix.trace_mul_comm, ← hp.2 (twoQubitKron (pauli a) (pauli b)), Matrix.trace_mul_comm]
  have hobj : sdpObjective edges ρ = (hamiltonian edges * σ).trace.re := by
    unfold sdpObjective hamiltonian
    have hsum_list : ∀ (l : List (WeightedEdge n)),
        ((l.map fun e => (e.weight : ℂ) • embedTwoQubit e.site1 e.site2 e.proj).sum * σ).trace.re =
        ∑ idx : Fin l.length, (l[idx]).weight * (embedTwoQubit (l[idx]).site1 (l[idx]).site2 (l[idx]).proj * σ).trace.re := by
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Fin.sum_univ_succ, List.length_cons,
          Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
    rw [hsum_list edges]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [(partialTraceTwoQubit_props (edges[idx]).distinct hσ).2 (edges[idx]).proj]
  exact ⟨M, ρ, ⟨hM_psd, hM00, hM_site, hM_edges⟩, hobj, fun _ => rfl⟩

/-- `C7`: Quantum relaxation bound: `lambdaMax (hamiltonian edges) ≤ sdpOptimum edges` for every
    `n` and every finite edge list `edges`. -/
theorem lambdaMax_le_sdpOptimum {n : ℕ} (edges : List (WeightedEdge n)) :
    lambdaMax (hamiltonian edges) ≤ sdpOptimum edges := by
  obtain ⟨M0, ρ0, hfeas0, hopt0, hmax0⟩ := exists_sdp_optimum edges
  let σ1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) • 1
  have hσ1 : IsMultiQubitState σ1 := by
    refine ⟨(Matrix.PosSemidef.one).smul (by positivity), ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    push_cast; field_simp [show ((2 : ℂ) ^ n) ≠ 0 by positivity]
  have hstate_ne : {v : ℝ | ∃ σ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
      IsMultiQubitState σ ∧ v = (hamiltonian edges * σ).trace.re}.Nonempty :=
    ⟨_, σ1, hσ1, rfl⟩
  unfold lambdaMax
  refine csSup_le hstate_ne ?_
  rintro v ⟨σ, hσ, rfl⟩
  obtain ⟨M, ρ, hfeas, hobj, _⟩ := sdp_feasible_of_multiQubitState edges hσ
  rw [← hobj]
  exact hmax0 M ρ hfeas

/-! ## 5. Global Expected Hamiltonian Guarantees (Theorems 1–4 / Conjectures 3 & 12) -/

private lemma twoQubitKron_posSemidef {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (twoQubitKron A B).PosSemidef := by
  let bA := hA.isHermitian.eigenvectorBasis
  let evA := hA.isHermitian.eigenvalues
  let UA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i k => bA k i
  have hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 := by
    have h1 : UAᴴ * UA = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UA, Matrix.of_apply, Matrix.one_apply]
      have horth := orthonormal_iff_ite.mp bA.orthonormal i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      simpa [dotProduct, eq_comm, mul_comm] using horth
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hA_eq : A = UA * Matrix.diagonal (fun k => (evA k : ℂ)) * UAᴴ := by
    have hdiag : UAᴴ * A * UA = Matrix.diagonal (fun k => (evA k : ℂ)) := by
      ext i j
      have hmul : A.mulVec (fun r => bA j r) = (evA j : ℂ) • (fun r => bA j r) := by
        simpa using hA.isHermitian.mulVec_eigenvectorBasis j
      calc (UAᴴ * A * UA) i j
          = ∑ r, star (bA i r) * (A.mulVec (fun s => bA j s)) r := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
                UA, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        _ = (evA j : ℂ) * (UAᴴ * UA) i j := by
              rw [hmul]
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UA, Matrix.of_apply,
                Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = Matrix.diagonal (fun k => (evA k : ℂ)) i j := by
              rw [hUA.1, Matrix.one_apply, Matrix.diagonal_apply]
              split_ifs with h
              · subst h; simp
              · simp
    calc A = (UA * UAᴴ) * A * (UA * UAᴴ) := by rw [hUA.2, Matrix.one_mul, Matrix.mul_one]
      _ = UA * (UAᴴ * A * UA) * UAᴴ := by simp [Matrix.mul_assoc]
      _ = UA * Matrix.diagonal (fun k => (evA k : ℂ)) * UAᴴ := by rw [hdiag]
  let bB := hB.isHermitian.eigenvectorBasis
  let evB := hB.isHermitian.eigenvalues
  let UB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i k => bB k i
  have hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1 := by
    have h1 : UBᴴ * UB = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UB, Matrix.of_apply, Matrix.one_apply]
      have horth := orthonormal_iff_ite.mp bB.orthonormal i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      simpa [dotProduct, eq_comm, mul_comm] using horth
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hB_eq : B = UB * Matrix.diagonal (fun k => (evB k : ℂ)) * UBᴴ := by
    have hdiag : UBᴴ * B * UB = Matrix.diagonal (fun k => (evB k : ℂ)) := by
      ext i j
      have hmul : B.mulVec (fun r => bB j r) = (evB j : ℂ) • (fun r => bB j r) := by
        simpa using hB.isHermitian.mulVec_eigenvectorBasis j
      calc (UBᴴ * B * UB) i j
          = ∑ r, star (bB i r) * (B.mulVec (fun s => bB j s)) r := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
                UB, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        _ = (evB j : ℂ) * (UBᴴ * UB) i j := by
              rw [hmul]
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UB, Matrix.of_apply,
                Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = Matrix.diagonal (fun k => (evB k : ℂ)) i j := by
              rw [hUB.1, Matrix.one_apply, Matrix.diagonal_apply]
              split_ifs with h
              · subst h; simp
              · simp
    calc B = (UB * UBᴴ) * B * (UB * UBᴴ) := by rw [hUB.2, Matrix.one_mul, Matrix.mul_one]
      _ = UB * (UBᴴ * B * UB) * UBᴴ := by simp [Matrix.mul_assoc]
      _ = UB * Matrix.diagonal (fun k => (evB k : ℂ)) * UBᴴ := by rw [hdiag]
  have hD_psd : (Matrix.diagonal (fun kl : Fin 2 × Fin 2 => ((evA kl.1 * evB kl.2 : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro kl; rw [Complex.le_def]
    exact ⟨by simpa using mul_nonneg (hA.eigenvalues_nonneg kl.1) (hB.eigenvalues_nonneg kl.2), by simp⟩
  have hkron_eq : twoQubitKron A B =
      ((twoQubitKron UA UB)ᴴ)ᴴ *
        Matrix.diagonal (fun kl : Fin 2 × Fin 2 => ((evA kl.1 * evB kl.2 : ℝ) : ℂ)) *
      (twoQubitKron UA UB)ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose, hA_eq, hB_eq,
      ← twoQubitKron_mul, ← twoQubitKron_mul, ← twoQubitKron_conjTranspose]
    congr 1; congr 1
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [twoQubitKron, Matrix.diagonal_apply, Prod.mk.injEq, Complex.ofReal_mul]
    split_ifs <;> simp_all
  rw [hkron_eq]
  exact hD_psd.conjTranspose_mul_mul_same (twoQubitKron UA UB)ᴴ

set_option maxHeartbeats 400000 in
/-- Linearity of `expectedHamiltonianValue` across weighted edges. -/
lemma expectedHamiltonianValue_eq_sum {n m : ℕ} (L : Matrix (SDPIdx n) (Fin m) ℝ)
    (edges : List (WeightedEdge n)) :
    expectedHamiltonianValue L edges =
      ∑ idx : Fin edges.length, (edges[idx]).weight * expectedEdgeValue L (edges[idx]) := by
  unfold expectedHamiltonianValue expectedEdgeValue hamiltonian
  have hpt : ∀ g : Fin m → ℝ,
      ((edges.map fun e => (e.weight : ℂ) • embedTwoQubit e.site1 e.site2 e.proj).sum *
        roundedState L g).trace.re =
      ∑ idx : Fin edges.length, (edges[idx]).weight *
        (embedTwoQubit (edges[idx]).site1 (edges[idx]).site2 (edges[idx]).proj *
          roundedState L g).trace.re := by
    intro g
    induction edges with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Fin.sum_univ_succ, List.length_cons,
        Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
  have hint_edge : ∀ e : WeightedEdge n,
      Integrable (fun g : Fin m → ℝ =>
        (embedTwoQubit e.site1 e.site2 e.proj * roundedState L g).trace.re) (stdGauss m) := by
    intro e
    -- Express via `embedTwoQubit_mul_productState_trace` + boundedness of `roundedDir`
    have heq : ∀ g : Fin m → ℝ,
        (embedTwoQubit e.site1 e.site2 e.proj * roundedState L g).trace.re =
        (e.proj * twoQubitKron (blochMat (roundedDir L e.site1 g))
          (blochMat (roundedDir L e.site2 g))).trace.re := fun g => by
      unfold roundedState; rw [embedTwoQubit_mul_productState_trace e.distinct]
    simp_rw [heq]
    have hgw_meas : Measurable (fun g : Fin m → ℝ => gaussW L g) := by
      unfold gaussW; exact Finset.measurable_sum _ fun r _ => measurable_const.mul (measurable_pi_apply r)
    have hgx_meas : ∀ i : Fin n, Measurable (fun g : Fin m → ℝ => gaussX L i g) := fun i => by
      unfold gaussX
      exact measurable_pi_iff.mpr fun a =>
        Finset.measurable_sum _ fun r _ => measurable_const.mul (measurable_pi_apply r)
    have hdir_a : ∀ (i : Fin n) (a : Fin 3), Measurable (fun g : Fin m → ℝ => roundedDir L i g a) := fun i a =>
      (roundedSign_measurable.comp hgw_meas).mul
        ((measurable_pi_apply a).comp (unitNormalize_measurable.comp (hgx_meas i)))
    have hmeas : Measurable (fun g : Fin m → ℝ =>
        (e.proj * twoQubitKron (blochMat (roundedDir L e.site1 g))
          (blochMat (roundedDir L e.site2 g))).trace.re) := by
      have hrew : (fun g : Fin m → ℝ =>
          (e.proj * twoQubitKron (blochMat (roundedDir L e.site1 g))
            (blochMat (roundedDir L e.site2 g))).trace.re) = fun g =>
          ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
            (e.proj p q * (((1 : ℂ) / 2) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) q.1 p.1 +
              ∑ a : Fin 3, (roundedDir L e.site1 g a : ℂ) * pauli a q.1 p.1) *
              (((1 : ℂ) / 2) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) q.2 p.2 +
              ∑ b : Fin 3, (roundedDir L e.site2 g b : ℂ) * pauli b q.2 p.2)))).re := by
        funext g
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, twoQubitKron, blochMat,
          Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul, Complex.re_sum]
      rw [hrew]
      refine Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun q _ =>
        Complex.continuous_re.measurable.comp (measurable_const.mul ((measurable_const.mul
          (measurable_const.add (Finset.measurable_sum _ fun a _ =>
            (Complex.continuous_ofReal.measurable.comp (hdir_a e.site1 a)).mul measurable_const))).mul
          (measurable_const.mul (measurable_const.add (Finset.measurable_sum _ fun b _ =>
            (Complex.continuous_ofReal.measurable.comp (hdir_a e.site2 b)).mul measurable_const)))))
    -- Uniform bound `|(e.proj * (R_1 ⊗ R_2)).trace.re| ≤ 1` (since `R_1 ⊗ R_2` is a state and `0 ≤ P ≤ I`!)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun g => ?_)
    have hnorm1 : ∀ i : Fin n, ∑ a : Fin 3, (roundedDir L i g a) ^ 2 ≤ 1 := fun i => by
      unfold roundedDir
      have h1 : ∀ a : Fin 3, (roundedSign (gaussW L g) * unitNormalize (gaussX L i g) a) ^ 2 =
          (unitNormalize (gaussX L i g) a) ^ 2 := fun a => by
        rw [mul_pow, show roundedSign (gaussW L g) ^ 2 = 1 by
          rw [sq, roundedSign_mul_self], one_mul]
      simp_rw [h1]
      unfold unitNormalize
      split_ifs with hr
      · simp [Fin.sum_univ_three]
      · have hpos : 0 < ∑ a : Fin 3, (gaussX L i g a) ^ 2 := by
          have hnn : 0 ≤ ∑ a : Fin 3, (gaussX L i g a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          exact lt_of_le_of_ne hnn fun h0 => hr (by rw [← h0, Real.sqrt_zero])
        simp only [div_pow, ← Finset.sum_div, Real.sq_sqrt hpos.le, div_self hpos.ne', le_rfl]
    have hR1 := blochMat_posSemidef (hnorm1 e.site1)
    have hR2 := blochMat_posSemidef (hnorm1 e.site2)
    have hR12_psd : (twoQubitKron (blochMat (roundedDir L e.site1 g))
        (blochMat (roundedDir L e.site2 g))).PosSemidef := twoQubitKron_posSemidef hR1 hR2
    have hspec := projector_spectral_props e.isProjector
    have hlo : 0 ≤ (e.proj * twoQubitKron (blochMat (roundedDir L e.site1 g))
        (blochMat (roundedDir L e.site2 g))).trace.re :=
      posSemidef_trace_mul_nonneg hspec.1 hR12_psd
    have hhi : (e.proj * twoQubitKron (blochMat (roundedDir L e.site1 g))
        (blochMat (roundedDir L e.site2 g))).trace.re ≤ 1 := by
      have hcomp := posSemidef_trace_mul_nonneg hspec.2.1 hR12_psd
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
        twoQubitKron_trace, blochMat_trace, blochMat_trace, mul_one, Complex.one_re] at hcomp
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hlo]; exact hhi
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum _ fun idx _ => (hint_edge (edges[idx])).const_mul _]
  refine Finset.sum_congr rfl fun idx _ => MeasureTheory.integral_const_mul _ _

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
  rw [expectedHamiltonianValue_eq_sum, sdpObjective, Finset.mul_sum]
  refine Finset.sum_le_sum fun idx _ => ?_
  have hmem : edges[idx] ∈ edges := List.getElem_mem idx.isLt
  have hedge := edge_guarantee_general hfeas hL idx hk (hrank _ hmem)
  calc boundB k * ((edges[idx]).weight * ((edges[idx]).proj * ρ idx).trace.re)
      = (edges[idx]).weight * (boundB k * ((edges[idx]).proj * ρ idx).trace.re) := by ring
    _ ≤ (edges[idx]).weight * expectedEdgeValue L (edges[idx]) :=
        mul_le_mul_of_nonneg_left hedge (edges[idx]).weight_nonneg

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
  refine ⟨mul_le_mul_of_nonneg_left (lambdaMax_le_sdpOptimum edges) (boundB_nonneg k), ?_⟩
  rw [← hopt]
  exact hamiltonian_guarantee_general_feasible hfeas hL hk hrank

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
  rw [expectedHamiltonianValue_eq_sum, sdpObjective, Finset.mul_sum]
  refine Finset.sum_le_sum fun idx _ => ?_
  have hmem : edges[idx] ∈ edges := List.getElem_mem idx.isLt
  have hedge := edge_guarantee_strict hfeas hL idx
    (by simp only [List.get_eq_getElem, ← Fin.getElem_fin]; exact hsq _ hmem) hk
    (by simp only [List.get_eq_getElem, ← Fin.getElem_fin]; exact hrank _ hmem)
  simp only [List.get_eq_getElem, ← Fin.getElem_fin] at hedge
  calc boundC k * ((edges[idx]).weight * ((edges[idx]).proj * ρ idx).trace.re)
      = (edges[idx]).weight * (boundC k * ((edges[idx]).proj * ρ idx).trace.re) := by ring
    _ ≤ (edges[idx]).weight * expectedEdgeValue L (edges[idx]) :=
        mul_le_mul_of_nonneg_left hedge (edges[idx]).weight_nonneg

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
  refine ⟨mul_le_mul_of_nonneg_left (lambdaMax_le_sdpOptimum edges) (boundC_nonneg k), ?_⟩
  rw [← hopt]
  exact hamiltonian_guarantee_strict_feasible hfeas hL hk hrank hsq

/-! ## 6. Exact Two-Qubit Witness Constructions, Sharpness, and Rank-1 Separation -/

/-- Equivalence between `Fin 2 → Fin 2` and `Fin 2 × Fin 2` for `n = 2` qubits. -/
def fin2FunEquiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun x := (x 0, x 1)
  invFun p k := if k = 0 then p.1 else p.2
  left_inv x := by funext k; fin_cases k <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl

private lemma multiQubitState_of_twoQubitState
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : IsTwoQubitState ρ) :
    IsMultiQubitState (fun x y : Fin 2 → Fin 2 => ρ (x 0, x 1) (y 0, y 1)) := by
  let σ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := fun x y => ρ (x 0, x 1) (y 0, y 1)
  refine ⟨?_, ?_⟩
  · change σ.PosSemidef
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · change σᴴ = σ
      ext x y
      change star (ρ (y 0, y 1) (x 0, x 1)) = ρ (x 0, x 1) (y 0, y 1)
      have h := congrFun (congrFun hρ.1.isHermitian.eq (x 0, x 1)) (y 0, y 1)
      simpa [Matrix.conjTranspose_apply] using h
    · let w : Fin 2 × Fin 2 → ℂ := fun p => v (fin2FunEquiv.symm p)
      have hval : star v ⬝ᵥ σ.mulVec v = star w ⬝ᵥ ρ.mulVec w := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, σ, w]
        rw [Fintype.sum_equiv fin2FunEquiv _ (fun p => star (v (fin2FunEquiv.symm p)) *
          ∑ q : Fin 2 × Fin 2, ρ p q * v (fin2FunEquiv.symm q))]
        · intro x
          simp only [fin2FunEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          have hx : (fun k : Fin 2 => if k = 0 then x 0 else x 1) = x := by
            funext k; fin_cases k <;> rfl
          rw [hx]; congr 1
          exact Fintype.sum_equiv fin2FunEquiv _ _ fun y => by
            have hy : (fun k : Fin 2 => if k = 0 then y 0 else y 1) = y := by
              funext k; fin_cases k <;> rfl
            simp [fin2FunEquiv, hy]
      rw [hval]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 w
  · have htr : ρ.trace = 1 := hρ.2
    simp only [Matrix.trace, Matrix.diag, σ] at htr ⊢
    exact (Fintype.sum_equiv fin2FunEquiv _ (fun p => ρ p p) (fun _ => rfl)).trans htr

/-- Embed any two-qubit state `ρ` as an `n = 2` multi-qubit state to obtain an explicit SDP
    feasible point `(M, fun _ => ρ)` and Gram factor `L * Lᵀ = M` for a single edge `(0, 1)`. -/
lemma single_edge_sdp_witness (e : WeightedEdge 2) (h0 : e.site1 = 0) (h1 : e.site2 = 1)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : IsTwoQubitState ρ) :
    ∃ (M : Matrix (SDPIdx 2) (SDPIdx 2) ℝ) (L : Matrix (SDPIdx 2) (Fin 7) ℝ),
      IsSDPFeasible [e] M (fun _ => ρ) ∧ L * Lᵀ = M := by
  let σ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
    fun x y => ρ (x 0, x 1) (y 0, y 1)
  have hσ : IsMultiQubitState σ := multiQubitState_of_twoQubitState hρ
  obtain ⟨M, ρs, hfeas, _hobj, hρs⟩ := sdp_feasible_of_multiQubitState [e] hσ
  have hρ0 : ρs 0 = ρ := by
    have h0' : ρs 0 = partialTraceTwoQubit e.distinct σ := hρs 0
    rw [h0']
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [partialTraceTwoQubit, σ]
    haveI : IsEmpty {k : Fin 2 // k ≠ e.site1 ∧ k ≠ e.site2} :=
      ⟨fun ⟨k, hk1, hk2⟩ => by rw [h0] at hk1; rw [h1] at hk2; fin_cases k <;> contradiction⟩
    rw [Fintype.sum_unique]
    have hL0 : ∀ r, (splitTwoSitesEquiv e.distinct).symm ((a1, a2), r) 0 = a1 := fun r => by
      simp [splitTwoSitesEquiv, h0]
    have hL1 : ∀ r, (splitTwoSitesEquiv e.distinct).symm ((a1, a2), r) 1 = a2 := fun r => by
      simp [splitTwoSitesEquiv, h0, h1]
    have hR0 : ∀ r, (splitTwoSitesEquiv e.distinct).symm ((b1, b2), r) 0 = b1 := fun r => by
      simp [splitTwoSitesEquiv, h0]
    have hR1 : ∀ r, (splitTwoSitesEquiv e.distinct).symm ((b1, b2), r) 1 = b2 := fun r => by
      simp [splitTwoSitesEquiv, h0, h1]
    rw [hL0, hL1, hR0, hR1]
  have hρs_eq : ρs = fun _ => ρ := by
    funext idx; fin_cases idx; exact hρ0
  rw [hρs_eq] at hfeas
  obtain ⟨L, hL⟩ := exists_gram_factor hfeas.1
  exact ⟨M, L, hfeas, hL⟩

/-- Direct evaluation of `expectedEdgeValue` when `ρ = pauliState a b (diagonal t)` is already
    diagonal in the Pauli basis! -/
lemma expectedEdgeValue_pauliState_diag {n m : ℕ} {edges : List (WeightedEdge n)}
    {M : Matrix (SDPIdx n) (SDPIdx n) ℝ}
    {ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hfeas : IsSDPFeasible edges M ρ) {L : Matrix (SDPIdx n) (Fin m) ℝ} (hL : L * Lᵀ = M)
    (idx : Fin edges.length) {a b t : Fin 3 → ℝ}
    (hρ_eq : ρ idx = pauliState a b (Matrix.diagonal t)) :
    expectedEdgeValue L (edges[idx]) =
      ((edges[idx]).proj *
        pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
          (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b)
          (Matrix.diagonal (qIntegral t))).trace.re := by
  -- Use `U = V = 1` (identity `SO(3)` rotations, `W = 1`) directly via `stdGauss_linear_4d_law` & `stdGauss_quad_6d_law`!
  -- Wait: even simpler, from `expectedEdgeValue_eq_rotated_schwinger`, the rotated Schwinger trace
  -- equals the unrotated Schwinger trace when `U = V = 1`, OR we can prove it directly in 30 lines!
  set e := edges[idx]
  obtain ⟨_hM_psd, hM00, hM_site, hM_edges⟩ := hfeas
  obtain ⟨hρ_state, hMa, hMb, hMT⟩ := hM_edges idx
  let w : Fin m → ℝ := fun r => L none r
  let LX : Matrix (Fin 3) (Fin m) ℝ := Matrix.of fun k r => L (some (e.site1, k)) r
  let LY : Matrix (Fin 3) (Fin m) ℝ := Matrix.of fun k r => L (some (e.site2, k)) r
  have hw_norm : ∑ r : Fin m, (w r) ^ 2 = 1 := by
    have h := congrFun (congrFun hL none) none
    simpa [Matrix.mul_apply, Matrix.transpose_apply, w, sq, hM00] using h
  have hLX_orth : LX * LXᵀ = 1 := by
    ext p q; have h := congrFun (congrFun hL (some (e.site1, p))) (some (e.site1, q))
    simpa [Matrix.mul_apply, Matrix.transpose_apply, LX, Matrix.one_apply, hM_site] using h
  have hLY_orth : LY * LYᵀ = 1 := by
    ext p q; have h := congrFun (congrFun hL (some (e.site2, p))) (some (e.site2, q))
    simpa [Matrix.mul_apply, Matrix.transpose_apply, LY, Matrix.one_apply, hM_site] using h
  have hm := pauliState_moments a b (Matrix.diagonal t)
  have hLX_w : LX.mulVec w = a := by
    funext p
    have hsym := congrFun (congrFun hL (some (e.site1, p))) none
    have hM_sym : M (some (e.site1, p)) none = M none (some (e.site1, p)) := by
      rw [← hL]; simp [Matrix.mul_apply, mul_comm]
    have hMp : M none (some (e.site1, p)) = a p := by rw [hMa p, hρ_eq, hm.2.1 p]; simp
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, LX, w, hM_sym, hMp] using hsym
  have hLY_w : LY.mulVec w = b := by
    funext p
    have hsym := congrFun (congrFun hL (some (e.site2, p))) none
    have hM_sym : M (some (e.site2, p)) none = M none (some (e.site2, p)) := by
      rw [← hL]; simp [Matrix.mul_apply, mul_comm]
    have hMp : M none (some (e.site2, p)) = b p := by rw [hMb p, hρ_eq, hm.2.2.1 p]; simp
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, LY, w, hM_sym, hMp] using hsym
  have hLXY : LX * LYᵀ = Matrix.diagonal t := by
    ext p q
    have h := congrFun (congrFun hL (some (e.site1, p))) (some (e.site2, q))
    have hMpq : M (some (e.site1, p)) (some (e.site2, q)) = Matrix.diagonal t p q := by
      rw [hMT p q, hρ_eq, hm.2.2.2 p q]; simp
    simpa [Matrix.mul_apply, Matrix.transpose_apply, LX, LY, hMpq] using h
  have hbell_psd : (bellUᴴ * pauliState a b (Matrix.diagonal t) * bellU).PosSemidef :=
    (bellU_posSemidef_iff _).mp (hρ_eq ▸ hρ_state.1)
  rw [bellU_conj_pauliState_diag] at hbell_psd
  have hab_sq := pauliState_diag_marginal_normSq_le_one (hρ_eq ▸ hρ_state.1)
  have ht_abs : ∀ k : Fin 3, |t k| ≤ 1 := by
    have hnn := bell_psd_diag_nonneg (hA := by ext i j; fin_cases i <;> fin_cases j <;> simp [skewFromXY]) hbell_psd
    intro k; have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
    simp [Fin.sum_univ_three, bellSign] at h0 h1 h2 h3
    rw [abs_le]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl <;>
      (constructor <;> linarith)
  have ha_star : ∀ k : Fin 3,
      ∫ g : Fin m → ℝ, roundedSign (w ⬝ᵥ g) * unitNormalize (LX.mulVec g) k ∂(stdGauss m) =
        hIntegral (∑ j : Fin 3, (a j) ^ 2) * a k := by
    intro k
    have hlaw := stdGauss_linear_4d_law hw_norm hLX_orth; rw [hLX_w] at hlaw
    let F : ℝ × (Fin 3 → ℝ) → ℝ := fun p => roundedSign p.1 * unitNormalize p.2 k
    have hF_meas : Measurable F :=
      (roundedSign_measurable.comp measurable_fst).mul
        ((measurable_pi_apply k).comp (unitNormalize_measurable.comp measurable_snd))
    have hm1 : Measurable (fun g : Fin m → ℝ => (w ⬝ᵥ g, LX.mulVec g)) :=
      Continuous.measurable (by fun_prop)
    have hm2 : Measurable (fun z : Fin 4 → ℝ =>
        (a ⬝ᵥ (fun j : Fin 3 => z j.succ) + Real.sqrt (1 - ∑ j : Fin 3, (a j) ^ 2) * z 0,
         fun j : Fin 3 => z j.succ)) := Continuous.measurable (by fun_prop)
    have h1 := MeasureTheory.integral_map (μ := stdGauss m) hm1.aemeasurable (f := F) hF_meas.aestronglyMeasurable
    have h2 := MeasureTheory.integral_map (μ := stdGauss 4) hm2.aemeasurable (f := F) hF_meas.aestronglyMeasurable
    calc ∫ g : Fin m → ℝ, roundedSign (w ⬝ᵥ g) * unitNormalize (LX.mulVec g) k ∂(stdGauss m)
        = ∫ p, F p ∂(Measure.map (fun g => (w ⬝ᵥ g, LX.mulVec g)) (stdGauss m)) := h1.symm
      _ = ∫ z : Fin 4 → ℝ, roundedSign (a ⬝ᵥ (fun j : Fin 3 => z j.succ) +
            Real.sqrt (1 - ∑ j : Fin 3, (a j) ^ 2) * z 0) *
            unitNormalize (fun j : Fin 3 => z j.succ) k ∂(stdGauss 4) := by rw [hlaw]; exact h2
      _ = hIntegral (∑ j : Fin 3, (a j) ^ 2) * a k := linear_gauss4_eq_hIntegral hab_sq.1 k
  have hb_star : ∀ k : Fin 3,
      ∫ g : Fin m → ℝ, roundedSign (w ⬝ᵥ g) * unitNormalize (LY.mulVec g) k ∂(stdGauss m) =
        hIntegral (∑ j : Fin 3, (b j) ^ 2) * b k := by
    intro k
    have hlaw := stdGauss_linear_4d_law hw_norm hLY_orth; rw [hLY_w] at hlaw
    let F : ℝ × (Fin 3 → ℝ) → ℝ := fun p => roundedSign p.1 * unitNormalize p.2 k
    have hF_meas : Measurable F :=
      (roundedSign_measurable.comp measurable_fst).mul
        ((measurable_pi_apply k).comp (unitNormalize_measurable.comp measurable_snd))
    have hm1 : Measurable (fun g : Fin m → ℝ => (w ⬝ᵥ g, LY.mulVec g)) :=
      Continuous.measurable (by fun_prop)
    have hm2 : Measurable (fun z : Fin 4 → ℝ =>
        (b ⬝ᵥ (fun j : Fin 3 => z j.succ) + Real.sqrt (1 - ∑ j : Fin 3, (b j) ^ 2) * z 0,
         fun j : Fin 3 => z j.succ)) := Continuous.measurable (by fun_prop)
    have h1 := MeasureTheory.integral_map (μ := stdGauss m) hm1.aemeasurable (f := F) hF_meas.aestronglyMeasurable
    have h2 := MeasureTheory.integral_map (μ := stdGauss 4) hm2.aemeasurable (f := F) hF_meas.aestronglyMeasurable
    calc ∫ g : Fin m → ℝ, roundedSign (w ⬝ᵥ g) * unitNormalize (LY.mulVec g) k ∂(stdGauss m)
        = ∫ p, F p ∂(Measure.map (fun g => (w ⬝ᵥ g, LY.mulVec g)) (stdGauss m)) := h1.symm
      _ = ∫ z : Fin 4 → ℝ, roundedSign (b ⬝ᵥ (fun j : Fin 3 => z j.succ) +
            Real.sqrt (1 - ∑ j : Fin 3, (b j) ^ 2) * z 0) *
            unitNormalize (fun j : Fin 3 => z j.succ) k ∂(stdGauss 4) := by rw [hlaw]; exact h2
      _ = hIntegral (∑ j : Fin 3, (b j) ^ 2) * b k := linear_gauss4_eq_hIntegral hab_sq.2 k
  have hT_star : ∀ p q : Fin 3,
      ∫ g : Fin m → ℝ, unitNormalize (LX.mulVec g) p * unitNormalize (LY.mulVec g) q ∂(stdGauss m) =
        Matrix.diagonal (qIntegral t) p q := by
    intro p q
    have hlaw := stdGauss_quad_6d_law hLX_orth hLY_orth hLXY
    let F : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun xy => unitNormalize xy.1 p * unitNormalize xy.2 q
    have hF_meas : Measurable F :=
      ((measurable_pi_apply p).comp (unitNormalize_measurable.comp measurable_fst)).mul
        ((measurable_pi_apply q).comp (unitNormalize_measurable.comp measurable_snd))
    have hm1 : Measurable (fun g : Fin m → ℝ => (LX.mulVec g, LY.mulVec g)) :=
      Continuous.measurable (by fun_prop)
    have hm2 : Measurable (fun z : Fin 6 → ℝ =>
        (fun k : Fin 3 => z (Fin.castAdd 3 k),
         fun k : Fin 3 => t k * z (Fin.castAdd 3 k) + Real.sqrt (1 - (t k) ^ 2) * z (Fin.natAdd 3 k))) :=
      Continuous.measurable (by fun_prop)
    have h1 := MeasureTheory.integral_map (μ := stdGauss m) hm1.aemeasurable (f := F) hF_meas.aestronglyMeasurable
    have h2 := MeasureTheory.integral_map (μ := stdGauss 6) hm2.aemeasurable (f := F) hF_meas.aestronglyMeasurable
    calc ∫ g : Fin m → ℝ, unitNormalize (LX.mulVec g) p * unitNormalize (LY.mulVec g) q ∂(stdGauss m)
        = ∫ xy, F xy ∂(Measure.map (fun g => (LX.mulVec g, LY.mulVec g)) (stdGauss m)) := h1.symm
      _ = if p = q then qIntegral t p else 0 := by rw [hlaw, h2]; exact quad_gauss6_eq_qIntegral ht_abs p q
      _ = Matrix.diagonal (qIntegral t) p q := by simp [Matrix.diagonal_apply]
  have hpoint : ∀ g : Fin m → ℝ,
      (embedTwoQubit e.site1 e.site2 e.proj * roundedState L g).trace.re =
        (1 / 4 : ℝ) * (e.proj.trace.re +
          ∑ p : Fin 3, (e.proj * twoQubitKron (pauli p) 1).trace.re *
            (roundedSign (w ⬝ᵥ g) * unitNormalize (LX.mulVec g) p) +
          ∑ q : Fin 3, (e.proj * twoQubitKron 1 (pauli q)).trace.re *
            (roundedSign (w ⬝ᵥ g) * unitNormalize (LY.mulVec g) q) +
          ∑ p : Fin 3, ∑ q : Fin 3, (e.proj * twoQubitKron (pauli p) (pauli q)).trace.re *
            (unitNormalize (LX.mulVec g) p * unitNormalize (LY.mulVec g) q)) := by
    intro g
    unfold roundedState
    rw [embedTwoQubit_mul_productState_trace e.distinct]
    have hkron : twoQubitKron (blochMat (roundedDir L e.site1 g)) (blochMat (roundedDir L e.site2 g)) =
        pauliState (fun p => roundedSign (w ⬝ᵥ g) * unitNormalize (LX.mulVec g) p)
          (fun q => roundedSign (w ⬝ᵥ g) * unitNormalize (LY.mulVec g) q)
          (Matrix.of fun p q => unitNormalize (LX.mulVec g) p * unitNormalize (LY.mulVec g) q) := by
      ext ⟨i1, i2⟩ ⟨j1, j2⟩
      have h1_eq : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i1, i2) (j1, j2) =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) i1 j1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i2 j2 := by
        rw [← twoQubitKron_one_one]; rfl
      have hX_eq : gaussX L e.site1 g = LX.mulVec g := rfl
      have hY_eq : gaussX L e.site2 g = LY.mulVec g := rfl
      have hw_eq : gaussW L g = w ⬝ᵥ g := rfl
      have hss : (roundedSign (w ⬝ᵥ g) : ℂ) * (roundedSign (w ⬝ᵥ g) : ℂ) = 1 := by
        exact_mod_cast roundedSign_mul_self (w ⬝ᵥ g)
      simp only [twoQubitKron, blochMat, pauliState, roundedDir, Matrix.smul_apply,
        Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, Complex.ofReal_mul,
        h1_eq, hX_eq, hY_eq, hw_eq, Fin.sum_univ_three]
      linear_combination
        ((1 / 4 : ℂ) * ((unitNormalize (LX.mulVec g) 0 : ℂ) * pauli 0 i1 j1 +
            (unitNormalize (LX.mulVec g) 1 : ℂ) * pauli 1 i1 j1 +
            (unitNormalize (LX.mulVec g) 2 : ℂ) * pauli 2 i1 j1) *
          ((unitNormalize (LY.mulVec g) 0 : ℂ) * pauli 0 i2 j2 +
            (unitNormalize (LY.mulVec g) 1 : ℂ) * pauli 1 i2 j2 +
            (unitNormalize (LY.mulVec g) 2 : ℂ) * pauli 2 i2 j2)) * hss
    rw [hkron]
    have hexp := twoQubit_trace_pauli_expansion e.proj
      (pauliState (fun p => roundedSign (w ⬝ᵥ g) * unitNormalize (LX.mulVec g) p)
        (fun q => roundedSign (w ⬝ᵥ g) * unitNormalize (LY.mulVec g) q)
        (Matrix.of fun p q => unitNormalize (LX.mulVec g) p * unitNormalize (LY.mulVec g) q))
    have hm' := pauliState_moments (fun p => roundedSign (w ⬝ᵥ g) * unitNormalize (LX.mulVec g) p)
      (fun q => roundedSign (w ⬝ᵥ g) * unitNormalize (LY.mulVec g) q)
      (Matrix.of fun p q => unitNormalize (LX.mulVec g) p * unitNormalize (LY.mulVec g) q)
    rw [hm'.1] at hexp
    simp_rw [hm'.2.1, hm'.2.2.1, hm'.2.2.2, Matrix.of_apply] at hexp
    have hre := congrArg Complex.re hexp
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num] at hre
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.re_sum,
      Complex.one_re, Complex.one_im, mul_zero, sub_zero, mul_one] at hre
    linarith
  have hint_lin_X : ∀ p : Fin 3, Integrable (fun g : Fin m → ℝ =>
      roundedSign (w ⬝ᵥ g) * unitNormalize (LX.mulVec g) p) (stdGauss m) := fun p =>
    Integrable.of_bound
      (((roundedSign_measurable.comp (Continuous.measurable (by fun_prop))).mul
        ((measurable_pi_apply p).comp (unitNormalize_measurable.comp (Continuous.measurable (by fun_prop)))))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul, roundedSign_abs, one_mul]; exact unitNormalize_abs_le_one _ p)
  have hint_lin_Y : ∀ q : Fin 3, Integrable (fun g : Fin m → ℝ =>
      roundedSign (w ⬝ᵥ g) * unitNormalize (LY.mulVec g) q) (stdGauss m) := fun q =>
    Integrable.of_bound
      (((roundedSign_measurable.comp (Continuous.measurable (by fun_prop))).mul
        ((measurable_pi_apply q).comp (unitNormalize_measurable.comp (Continuous.measurable (by fun_prop)))))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul, roundedSign_abs, one_mul]; exact unitNormalize_abs_le_one _ q)
  have hint_quad : ∀ p q : Fin 3, Integrable (fun g : Fin m → ℝ =>
      unitNormalize (LX.mulVec g) p * unitNormalize (LY.mulVec g) q) (stdGauss m) := fun p q =>
    Integrable.of_bound
      ((((measurable_pi_apply p).comp (unitNormalize_measurable.comp (Continuous.measurable (by fun_prop)))).mul
        ((measurable_pi_apply q).comp (unitNormalize_measurable.comp (Continuous.measurable (by fun_prop)))))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |unitNormalize (LX.mulVec g) p| * |unitNormalize (LY.mulVec g) q|
            ≤ 1 * 1 := mul_le_mul (unitNormalize_abs_le_one _ p) (unitNormalize_abs_le_one _ q) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  have h1_int : Integrable (fun _ : Fin m → ℝ => e.proj.trace.re) (stdGauss m) := integrable_const _
  have h2_int : Integrable (fun g : Fin m → ℝ =>
      ∑ p : Fin 3, (e.proj * twoQubitKron (pauli p) 1).trace.re *
        (roundedSign (w ⬝ᵥ g) * unitNormalize (LX.mulVec g) p)) (stdGauss m) :=
    MeasureTheory.integrable_finsetSum _ fun p _ => (hint_lin_X p).const_mul _
  have h3_int : Integrable (fun g : Fin m → ℝ =>
      ∑ q : Fin 3, (e.proj * twoQubitKron 1 (pauli q)).trace.re *
        (roundedSign (w ⬝ᵥ g) * unitNormalize (LY.mulVec g) q)) (stdGauss m) :=
    MeasureTheory.integrable_finsetSum _ fun q _ => (hint_lin_Y q).const_mul _
  have h4_int : Integrable (fun g : Fin m → ℝ =>
      ∑ p : Fin 3, ∑ q : Fin 3, (e.proj * twoQubitKron (pauli p) (pauli q)).trace.re *
        (unitNormalize (LX.mulVec g) p * unitNormalize (LY.mulVec g) q)) (stdGauss m) :=
    MeasureTheory.integrable_finsetSum _ fun p _ =>
      MeasureTheory.integrable_finsetSum _ fun q _ => (hint_quad p q).const_mul _
  have h12_int : Integrable (fun g : Fin m → ℝ =>
      e.proj.trace.re + ∑ p : Fin 3, (e.proj * twoQubitKron (pauli p) 1).trace.re *
        (roundedSign (w ⬝ᵥ g) * unitNormalize (LX.mulVec g) p)) (stdGauss m) := h1_int.add h2_int
  have h123_int : Integrable (fun g : Fin m → ℝ =>
      e.proj.trace.re + ∑ p : Fin 3, (e.proj * twoQubitKron (pauli p) 1).trace.re *
        (roundedSign (w ⬝ᵥ g) * unitNormalize (LX.mulVec g) p) +
      ∑ q : Fin 3, (e.proj * twoQubitKron 1 (pauli q)).trace.re *
        (roundedSign (w ⬝ᵥ g) * unitNormalize (LY.mulVec g) q)) (stdGauss m) := h12_int.add h3_int
  unfold expectedEdgeValue
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add h123_int h4_int,
    MeasureTheory.integral_add h12_int h3_int,
    MeasureTheory.integral_add h1_int h2_int,
    MeasureTheory.integral_const, probReal_univ, one_smul,
    MeasureTheory.integral_finsetSum _ fun p _ => (hint_lin_X p).const_mul _,
    MeasureTheory.integral_finsetSum _ fun q _ => (hint_lin_Y q).const_mul _,
    MeasureTheory.integral_finsetSum _ fun p _ =>
      MeasureTheory.integrable_finsetSum _ fun q _ => (hint_quad p q).const_mul _]
  simp_rw [MeasureTheory.integral_finsetSum _ fun q _ => (hint_quad _ q).const_mul _,
    MeasureTheory.integral_const_mul, ha_star, hb_star, hT_star]
  have hexp_R := twoQubit_trace_pauli_expansion e.proj
    (pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
      (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b)
      (Matrix.diagonal (qIntegral t)))
  have hRm := pauliState_moments (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
    (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b)
    (Matrix.diagonal (qIntegral t))
  rw [hRm.1] at hexp_R
  simp_rw [hRm.2.1, hRm.2.2.1, hRm.2.2.2] at hexp_R
  have hre_R := congrArg Complex.re hexp_R
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num] at hre_R
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.re_sum,
    Complex.one_re, Complex.one_im, mul_zero, sub_zero, mul_one, Pi.smul_apply, smul_eq_mul] at hre_R
  linarith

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
  obtain ⟨⟨x₀, hx₀, hC1_eq, _⟩, _, _⟩ := C1_attained_and_bounds
  -- Bell projector `P = |Φ_+⟩⟨Φ_+| = pauliState 0 0 (diagonal ![1, -1, 1])`
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliState 0 0 (Matrix.diagonal ![1, -1, 1])
  let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliState 0 0 (Matrix.diagonal ![x₀, -x₀, x₀])
  have hP_bell : bellUᴴ * P * bellU = Matrix.diagonal ![(1 : ℂ), 0, 0, 0] := by
    dsimp only [P]; rw [bellU_conj_pauliState_diag]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, bellSign, Fin.sum_univ_three, skewFromXY] <;> norm_num
  have hP_proj : IsTwoQubitProjector P := by
    refine ⟨pauliState_isHermitian _ _ _, ?_⟩
    have hsq : bellUᴴ * (P * P) * bellU = bellUᴴ * P * bellU := by
      calc bellUᴴ * (P * P) * bellU
          = bellUᴴ * P * (bellU * bellUᴴ) * P * bellU := by
              rw [bellU_unitary.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = (bellUᴴ * P * bellU) * (bellUᴴ * P * bellU) := by simp [Matrix.mul_assoc]
        _ = bellUᴴ * P * bellU := by
              rw [hP_bell]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
    calc P * P = (bellU * bellUᴴ) * (P * P) * (bellU * bellUᴴ) := by
            rw [bellU_unitary.2, Matrix.one_mul, Matrix.mul_one]
      _ = bellU * (bellUᴴ * (P * P) * bellU) * bellUᴴ := by simp [Matrix.mul_assoc]
      _ = bellU * (bellUᴴ * P * bellU) * bellUᴴ := by rw [hsq]
      _ = (bellU * bellUᴴ) * P * (bellU * bellUᴴ) := by simp [Matrix.mul_assoc]
      _ = P := by rw [bellU_unitary.2, Matrix.one_mul, Matrix.mul_one]
  have hP_rank : P.rank = 1 := by
    have htr : P.trace = 1 := (pauliState_moments _ _ _).1
    have hsp := (projector_spectral_props hP_proj).2.2.1
    rw [htr] at hsp; exact_mod_cast hsp.symm
  have hP_sq : IsStrictlyQuadratic P := fun a => by
    have hm := pauliState_moments 0 0 (Matrix.diagonal ![1, -1, 1])
    exact ⟨by simpa using hm.2.1 a, by simpa using hm.2.2.1 a⟩
  have hρ_state : IsTwoQubitState ρ := by
    refine ⟨?_, (pauliState_moments _ _ _).1⟩
    rw [bellU_posSemidef_iff]; dsimp only [ρ]; rw [bellU_conj_pauliState_diag]
    have hsk0 : (skewFromXY (![(0 : ℝ) / 4, 0 / 4, -0 / 4]) ![0 / 4, 0 / 4, 0 / 4]).map Complex.ofReal = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [skewFromXY]
    simp only [Pi.zero_apply, hsk0, smul_zero, add_zero, Matrix.posSemidef_diagonal_iff, Complex.le_def]
    intro s
    refine ⟨?_, by simp⟩
    fin_cases s <;> simp [bellSign, Fin.sum_univ_three] <;> linarith [hx₀.1, hx₀.2]
  let e : WeightedEdge 2 :=
    { site1 := 0, site2 := 1, distinct := by decide, weight := 1, weight_nonneg := zero_le_one,
      proj := P, isProjector := hP_proj }
  obtain ⟨M, L, hfeas, hL⟩ := single_edge_sdp_witness e rfl rfl hρ_state
  have hde : (P * ρ).trace.re = (1 + 3 * x₀) / 4 := by
    have hexp := twoQubit_trace_pauli_expansion P ρ
    have hmP := pauliState_moments 0 0 (Matrix.diagonal ![1, -1, 1])
    have hmρ := pauliState_moments 0 0 (Matrix.diagonal ![x₀, -x₀, x₀])
    have hP_tr : P.trace = 1 := hmP.1
    have hρ_tr : ρ.trace = 1 := hmρ.1
    have hP1 : ∀ a, (P * twoQubitKron (pauli a) 1).trace = 0 := fun a => by simpa [P] using hmP.2.1 a
    have hP2 : ∀ b, (P * twoQubitKron 1 (pauli b)).trace = 0 := fun b => by simpa [P] using hmP.2.2.1 b
    have hP3 : ∀ a b, (P * twoQubitKron (pauli a) (pauli b)).trace =
        Complex.ofReal (Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ) a b) := fun a b => hmP.2.2.2 a b
    have hρ3 : ∀ a b, (ρ * twoQubitKron (pauli a) (pauli b)).trace =
        Complex.ofReal (Matrix.diagonal (![x₀, -x₀, x₀] : Fin 3 → ℝ) a b) := fun a b => hmρ.2.2.2 a b
    rw [hP_tr, hρ_tr] at hexp
    simp only [hP1, hP2, hP3, hρ3, zero_mul, Finset.sum_const_zero, add_zero] at hexp
    have hre := congrArg Complex.re hexp
    simp [Fin.sum_univ_three, Matrix.diagonal] at hre
    linarith
  have hae : expectedEdgeValue L e = (1 + 3 * fIso x₀) / 4 := by
    have h1 := expectedEdgeValue_pauliState_diag hfeas hL (0 : Fin [e].length) rfl
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at h1
    rw [h1]
    dsimp only [e]
    have hq : qIntegral ![x₀, -x₀, x₀] = ![fIso x₀, -fIso x₀, fIso x₀] := by
      funext k
      have hflip := qIntegral_sign_flip ![x₀, -x₀, x₀] ![1, -1, 1] (fun j => by fin_cases j <;> simp) k
      have hfun : (fun j : Fin 3 => (![1, -1, 1] : Fin 3 → ℝ) j * (![x₀, -x₀, x₀] : Fin 3 → ℝ) j) =
          fun _ => x₀ := by funext j; fin_cases j <;> simp
      rw [hfun, qIntegral_iso hx₀.1 hx₀.2] at hflip
      fin_cases k <;> simp at hflip ⊢ <;> linarith
    set R' := pauliState (hIntegral (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) • 0)
      (hIntegral (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) • 0)
      (Matrix.diagonal (qIntegral ![x₀, -x₀, x₀]))
    have hexp := twoQubit_trace_pauli_expansion P R'
    have hmP := pauliState_moments 0 0 (Matrix.diagonal ![1, -1, 1])
    have hmR := pauliState_moments (hIntegral (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) • 0)
      (hIntegral (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) • 0)
      (Matrix.diagonal (qIntegral ![x₀, -x₀, x₀]))
    have hP_tr : P.trace = 1 := hmP.1
    have hR_tr : R'.trace = 1 := hmR.1
    rw [hP_tr, hR_tr] at hexp
    have hP1 : ∀ a, (P * twoQubitKron (pauli a) 1).trace = 0 := fun a => by simpa [P] using hmP.2.1 a
    have hP2 : ∀ b, (P * twoQubitKron 1 (pauli b)).trace = 0 := fun b => by simpa [P] using hmP.2.2.1 b
    have hP3 : ∀ a b, (P * twoQubitKron (pauli a) (pauli b)).trace =
        Complex.ofReal (Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ) a b) := fun a b => hmP.2.2.2 a b
    have hR3 : ∀ a b, (R' * twoQubitKron (pauli a) (pauli b)).trace =
        Complex.ofReal (Matrix.diagonal (qIntegral ![x₀, -x₀, x₀]) a b) := fun a b => hmR.2.2.2 a b
    simp only [hP1, hP2, hP3, hR3, hq, zero_mul, Finset.sum_const_zero, add_zero] at hexp
    have hre := congrArg Complex.re hexp
    simp [Fin.sum_univ_three, Matrix.diagonal] at hre
    linarith
  refine ⟨e, M, L, ρ, rfl, hP_rank, hP_sq, hfeas, hL, by dsimp [e]; rw [hde]; linarith [hx₀.1], ?_⟩
  dsimp only [e]; rw [hae, hde, ← hC1_eq]
  have hden : 1 + 3 * x₀ ≠ 0 := by linarith [hx₀.1]
  field_simp [hden]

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
  have hP2_pauli : P2_proj = (2 : ℂ) • pauliState 0 0 (Matrix.diagonal ![1, 0, 0]) := by
    unfold P2_proj pauliState
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp [twoQubitKron_one_one, Fin.sum_univ_three, Matrix.diagonal]; ring
  have hP2_proj : IsTwoQubitProjector P2_proj := by
    unfold P2_proj
    refine ⟨?_, ?_⟩
    · change (((1 : ℂ) / 2) • (1 + twoQubitKron (pauli 0) (pauli 0)))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        (twoQubitKron_isHermitian (pauli_isHermitian 0) (pauli_isHermitian 0)).eq]
      simp
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, twoQubitKron_mul, pauli_sq, twoQubitKron_one_one]
      ext p q; simp; ring
  have hP2_tr : P2_proj.trace = 2 := by
    rw [hP2_pauli, Matrix.trace_smul, (pauliState_moments _ _ _).1, smul_eq_mul, mul_one]
  have hP2_rank : P2_proj.rank = 2 := by
    have hsp := (projector_spectral_props hP2_proj).2.2.1
    rw [hP2_tr] at hsp; exact_mod_cast hsp.symm
  have hP2_sq : IsStrictlyQuadratic P2_proj := fun a => by
    rw [hP2_pauli, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
    have hm := pauliState_moments 0 0 (Matrix.diagonal ![1, 0, 0])
    exact ⟨by simp [hm.2.1 a], by simp [hm.2.2.1 a]⟩
  let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((1 : ℂ) / 2) • P2_proj
  have hρ_eq : ρ = pauliState 0 0 (Matrix.diagonal ![1, 0, 0]) := by
    dsimp only [ρ]; rw [hP2_pauli, smul_smul]; norm_num
  have hρ_state : IsTwoQubitState ρ := by
    refine ⟨(projector_spectral_props hP2_proj).1.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩), ?_⟩
    dsimp only [ρ]; rw [Matrix.trace_smul, hP2_tr, smul_eq_mul]; norm_num
  let e : WeightedEdge 2 :=
    { site1 := 0, site2 := 1, distinct := by decide, weight := 1, weight_nonneg := zero_le_one,
      proj := P2_proj, isProjector := hP2_proj }
  obtain ⟨M, L, hfeas, hL⟩ := single_edge_sdp_witness e rfl rfl hρ_state
  have hde : (P2_proj * ρ).trace.re = 1 := by
    dsimp only [ρ]; rw [Matrix.mul_smul, hP2_proj.2, Matrix.trace_smul, hP2_tr, smul_eq_mul]
    norm_num
  have hobj1 : sdpObjective [e] (fun _ => ρ) = 1 := by
    simp [sdpObjective, e, hde]
  have hopt_le1 : sdpOptimum [e] ≤ 1 := by
    obtain ⟨M', ρ', hf', hopt', _⟩ := exists_sdp_optimum [e]
    rw [← hopt']
    have hρ'_st := (hf'.2.2.2 0).1
    have hcomp := posSemidef_trace_mul_nonneg (projector_spectral_props hP2_proj).2.1 hρ'_st.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ'_st.2, Complex.sub_re, Complex.one_re] at hcomp
    simp only [sdpObjective, List.length_singleton, Fin.sum_univ_one, Fin.getElem_fin,
      Fin.val_zero, List.getElem_cons_zero, e, one_mul]
    linarith
  have hopt1 : sdpOptimum [e] = 1 := by
    obtain ⟨_, _, _, _, hmax⟩ := exists_sdp_optimum [e]
    exact le_antisymm hopt_le1 (hobj1 ▸ hmax M (fun _ => ρ) hfeas)
  have hlam1 : lambdaMax (hamiltonian [e]) = 1 := by
    refine le_antisymm (hopt1 ▸ lambdaMax_le_sdpOptimum [e]) ?_
    let σ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := fun x y => ρ (x 0, x 1) (y 0, y 1)
    have hσ : IsMultiQubitState σ := multiQubitState_of_twoQubitState hρ_state
    have hHσ : (hamiltonian [e] * σ).trace.re = 1 := by
      obtain ⟨_, _, _, hobj_σ, hρs_σ⟩ := sdp_feasible_of_multiQubitState [e] hσ
      have hρ0 : partialTraceTwoQubit e.distinct σ = ρ := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        simp only [partialTraceTwoQubit, σ]
        haveI : IsEmpty {k : Fin 2 // k ≠ e.site1 ∧ k ≠ e.site2} :=
          ⟨fun ⟨k, hk1, hk2⟩ => by dsimp [e] at hk1 hk2; fin_cases k <;> contradiction⟩
        rw [Fintype.sum_unique]
        simp [splitTwoSitesEquiv, e]
      rw [← hobj_σ]; simp [sdpObjective, hρs_σ 0, hρ0, e, hde]
    refine le_csSup ⟨1, ?_⟩ ⟨σ, hσ, hHσ.symm⟩
    rintro v ⟨σ', hσ', rfl⟩
    obtain ⟨M', ρ', hf', hobj', _⟩ := sdp_feasible_of_multiQubitState [e] hσ'
    obtain ⟨_, _, _, _, hmax'⟩ := exists_sdp_optimum [e]
    linarith [hmax' M' ρ' hf', hopt1]
  have hexp_B2 : expectedHamiltonianValue L [e] = B2 := by
    rw [expectedHamiltonianValue_eq_sum]
    simp only [List.length_singleton, Fin.sum_univ_one, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]
    have h1 := expectedEdgeValue_pauliState_diag hfeas hL (0 : Fin [e].length) hρ_eq
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at h1
    rw [one_mul, h1]
    dsimp only [e]
    have hq0 : qIntegral ![1, 0, 0] 0 = 1 - Real.log 2 := q0Func_one_eq
    set R' := pauliState (hIntegral (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) • 0)
      (hIntegral (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) • 0)
      (Matrix.diagonal (qIntegral ![1, 0, 0]))
    have hexp := twoQubit_trace_pauli_expansion P2_proj R'
    have hmR := pauliState_moments (hIntegral (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) • 0)
      (hIntegral (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) • 0)
      (Matrix.diagonal (qIntegral ![1, 0, 0]))
    have hP2_m : ∀ a b : Fin 3, (P2_proj * twoQubitKron (pauli a) (pauli b)).trace =
        if a = 0 ∧ b = 0 then 2 else 0 := fun a b => by
      rw [hP2_pauli, Matrix.smul_mul, Matrix.trace_smul, (pauliState_moments 0 0 (Matrix.diagonal ![1, 0, 0])).2.2.2 a b]
      fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]
    have hR_tr : R'.trace = 1 := hmR.1
    have hR3 : ∀ a b, (R' * twoQubitKron (pauli a) (pauli b)).trace =
        Complex.ofReal (Matrix.diagonal (qIntegral ![1, 0, 0]) a b) := fun a b => hmR.2.2.2 a b
    rw [hP2_tr, hR_tr] at hexp
    simp only [(hP2_sq _).1, (hP2_sq _).2, zero_mul, Finset.sum_const_zero, add_zero, hP2_m, hR3] at hexp
    have hre := congrArg Complex.re hexp
    simp [Fin.sum_univ_three, Matrix.diagonal_apply] at hre
    unfold B2
    rw [hq0] at hre
    linarith
  exact ⟨e, M, L, ρ, rfl, rfl, hP2_rank, hP2_sq, rfl, hfeas, hL, hobj1, hopt1, hlam1, hexp_B2⟩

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
  have hs00 : singletVec (0, 0) = 0 := rfl
  have hs01 : singletVec (0, 1) = (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) := rfl
  have hs10 : singletVec (1, 0) = -((1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)) := rfl
  have hs11 : singletVec (1, 1) = 0 := rfl
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hP3_pauli : P3_proj = (3 : ℂ) • pauliState 0 0 (Matrix.diagonal ![1 / 3, 1 / 3, 1 / 3]) := by
    unfold P3_proj pauliState
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    rcases (show i1 = 0 ∨ i1 = 1 by fin_cases i1 <;> simp) with rfl | rfl <;>
    rcases (show i2 = 0 ∨ i2 = 1 by fin_cases i2 <;> simp) with rfl | rfl <;>
    rcases (show j1 = 0 ∨ j1 = 1 by fin_cases j1 <;> simp) with rfl | rfl <;>
    rcases (show j2 = 0 ∨ j2 = 1 by fin_cases j2 <;> simp) with rfl | rfl <;>
      simp [hs00, hs01, hs10, hs11, twoQubitKron, pauli, Matrix.diagonal, Fin.sum_univ_three] <;>
      (try ring) <;>
      (try (simp only [inv_pow, hsq2]; norm_num))
  have hP3_proj : IsTwoQubitProjector P3_proj := by
    have hnorm : ∑ p : Fin 2 × Fin 2, star (singletVec p) * singletVec p = 1 := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, hs00, hs01, hs10, hs11]
      field_simp [hsq2_ne]; rw [hsq2]; ring
    have hS_herm : (Matrix.of fun p q => singletVec p * star (singletVec q)).IsHermitian := by
      ext p q; simp [Matrix.conjTranspose_apply, mul_comm]
    have hS_idem : (Matrix.of fun p q => singletVec p * star (singletVec q)) *
        (Matrix.of fun p q => singletVec p * star (singletVec q)) =
        Matrix.of fun p q => singletVec p * star (singletVec q) := by
      ext p q; simp only [Matrix.mul_apply, Matrix.of_apply]
      calc ∑ r, (singletVec p * star (singletVec r)) * (singletVec r * star (singletVec q))
          = (singletVec p * star (singletVec q)) * ∑ r, star (singletVec r) * singletVec r := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = singletVec p * star (singletVec q) := by rw [hnorm, mul_one]
    unfold P3_proj
    refine ⟨?_, ?_⟩
    · change (1 - Matrix.of fun p q => singletVec p * star (singletVec q))ᴴ = _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS_herm.eq]
    · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hS_idem]; abel
  have hP3_tr : P3_proj.trace = 3 := by
    rw [hP3_pauli, Matrix.trace_smul, (pauliState_moments _ _ _).1, smul_eq_mul, mul_one]
  have hP3_rank : P3_proj.rank = 3 := by
    have hsp := (projector_spectral_props hP3_proj).2.2.1
    rw [hP3_tr] at hsp; exact_mod_cast hsp.symm
  have hP3_sq : IsStrictlyQuadratic P3_proj := fun a => by
    rw [hP3_pauli, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
    have hm := pauliState_moments 0 0 (Matrix.diagonal ![1 / 3, 1 / 3, 1 / 3])
    exact ⟨by rw [hm.2.1 a]; simp, by rw [hm.2.2.1 a]; simp⟩
  let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((1 : ℂ) / 3) • P3_proj
  have hρ_eq : ρ = pauliState 0 0 (Matrix.diagonal ![1 / 3, 1 / 3, 1 / 3]) := by
    dsimp only [ρ]; rw [hP3_pauli, smul_smul]; norm_num
  have hρ_state : IsTwoQubitState ρ := by
    refine ⟨(projector_spectral_props hP3_proj).1.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩), ?_⟩
    dsimp only [ρ]; rw [Matrix.trace_smul, hP3_tr, smul_eq_mul]; norm_num
  let e : WeightedEdge 2 :=
    { site1 := 0, site2 := 1, distinct := by decide, weight := 1, weight_nonneg := zero_le_one,
      proj := P3_proj, isProjector := hP3_proj }
  obtain ⟨M, L, hfeas, hL⟩ := single_edge_sdp_witness e rfl rfl hρ_state
  have hde : (P3_proj * ρ).trace.re = 1 := by
    dsimp only [ρ]; rw [Matrix.mul_smul, hP3_proj.2, Matrix.trace_smul, hP3_tr, smul_eq_mul]; norm_num
  have hobj1 : sdpObjective [e] (fun _ => ρ) = 1 := by simp [sdpObjective, e, hde]
  have hopt_le1 : sdpOptimum [e] ≤ 1 := by
    obtain ⟨M', ρ', hf', hopt', _⟩ := exists_sdp_optimum [e]
    rw [← hopt']
    have hρ'_st := (hf'.2.2.2 0).1
    have hcomp := posSemidef_trace_mul_nonneg (projector_spectral_props hP3_proj).2.1 hρ'_st.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ'_st.2, Complex.sub_re, Complex.one_re] at hcomp
    simp only [sdpObjective, List.length_singleton, Fin.sum_univ_one, Fin.getElem_fin,
      Fin.val_zero, List.getElem_cons_zero, e, one_mul]
    linarith
  have hopt1 : sdpOptimum [e] = 1 := by
    obtain ⟨_, _, _, _, hmax⟩ := exists_sdp_optimum [e]
    exact le_antisymm hopt_le1 (hobj1 ▸ hmax M (fun _ => ρ) hfeas)
  have hlam1 : lambdaMax (hamiltonian [e]) = 1 := by
    refine le_antisymm (hopt1 ▸ lambdaMax_le_sdpOptimum [e]) ?_
    let σ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := fun x y => ρ (x 0, x 1) (y 0, y 1)
    have hσ : IsMultiQubitState σ := multiQubitState_of_twoQubitState hρ_state
    have hHσ : (hamiltonian [e] * σ).trace.re = 1 := by
      obtain ⟨_, _, _, hobj_σ, hρs_σ⟩ := sdp_feasible_of_multiQubitState [e] hσ
      have hρ0 : partialTraceTwoQubit e.distinct σ = ρ := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        simp only [partialTraceTwoQubit, σ]
        haveI : IsEmpty {k : Fin 2 // k ≠ e.site1 ∧ k ≠ e.site2} :=
          ⟨fun ⟨k, hk1, hk2⟩ => by dsimp [e] at hk1 hk2; fin_cases k <;> contradiction⟩
        rw [Fintype.sum_unique]
        simp [splitTwoSitesEquiv, e]
      rw [← hobj_σ]; simp [sdpObjective, hρs_σ 0, hρ0, e, hde]
    refine le_csSup ⟨1, ?_⟩ ⟨σ, hσ, hHσ.symm⟩
    rintro v ⟨σ', hσ', rfl⟩
    obtain ⟨M', ρ', hf', hobj', _⟩ := sdp_feasible_of_multiQubitState [e] hσ'
    obtain ⟨_, _, _, _, hmax'⟩ := exists_sdp_optimum [e]
    linarith [hmax' M' ρ' hf', hopt1]
  have hexp_B3 : expectedHamiltonianValue L [e] = B3 := by
    rw [expectedHamiltonianValue_eq_sum]
    simp only [List.length_singleton, Fin.sum_univ_one, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]
    have h1 := expectedEdgeValue_pauliState_diag hfeas hL (0 : Fin [e].length) hρ_eq
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at h1
    rw [one_mul, h1]
    dsimp only [e]
    have hq_iso : qIntegral ![1 / 3, 1 / 3, 1 / 3] = fun _ => fIso (1 / 3) := by
      funext k
      have hfun : (![(1 / 3 : ℝ), 1 / 3, 1 / 3] : Fin 3 → ℝ) = fun _ => 1 / 3 := by
        funext j; fin_cases j <;> rfl
      rw [hfun, qIntegral_iso (by norm_num) (by norm_num)]
    set R' := pauliState (hIntegral (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) • 0)
      (hIntegral (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) • 0)
      (Matrix.diagonal (qIntegral ![1 / 3, 1 / 3, 1 / 3]))
    have hexp := twoQubit_trace_pauli_expansion P3_proj R'
    have hmR := pauliState_moments (hIntegral (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) • 0)
      (hIntegral (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) • 0)
      (Matrix.diagonal (qIntegral ![1 / 3, 1 / 3, 1 / 3]))
    have hP3_m : ∀ a b : Fin 3, (P3_proj * twoQubitKron (pauli a) (pauli b)).trace =
        if a = b then 1 else 0 := fun a b => by
      rw [hP3_pauli, Matrix.smul_mul, Matrix.trace_smul,
        (pauliState_moments 0 0 (Matrix.diagonal ![1 / 3, 1 / 3, 1 / 3])).2.2.2 a b]
      fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal] <;> norm_num
    have hR_tr : R'.trace = 1 := hmR.1
    have hR3 : ∀ a b, (R' * twoQubitKron (pauli a) (pauli b)).trace =
        Complex.ofReal (Matrix.diagonal (qIntegral ![1 / 3, 1 / 3, 1 / 3]) a b) := fun a b => hmR.2.2.2 a b
    rw [hP3_tr, hR_tr] at hexp
    simp only [(hP3_sq _).1, (hP3_sq _).2, zero_mul, Finset.sum_const_zero, add_zero, hP3_m, hR3, hq_iso] at hexp
    have hre := congrArg Complex.re hexp
    simp [Fin.sum_univ_three, Matrix.diagonal_apply] at hre
    unfold B3; rw [one_div]; linarith
  exact ⟨e, M, L, ρ, rfl, rfl, hP3_rank, hP3_sq, rfl, hfeas, hL, hobj1, hopt1, hlam1, hexp_B3⟩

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
  have hP_ps := schmidtProj_isProjector_and_state (v := 28 / 197) (by norm_num) (by norm_num)
  have hρ_ps := schmidtProj_isProjector_and_state (v := 12 / 37) (by norm_num) (by norm_num)
  have hP_rank : (schmidtProj (28 / 197)).rank = 1 := by
    have hsp := (projector_spectral_props hP_ps.1).2.2.1
    rw [hP_ps.2.2] at hsp; exact_mod_cast hsp.symm
  let e : WeightedEdge 2 :=
    { site1 := 0, site2 := 1, distinct := by decide, weight := 1, weight_nonneg := zero_le_one,
      proj := schmidtProj (28 / 197), isProjector := hP_ps.1 }
  obtain ⟨M, L, hfeas, hL⟩ := single_edge_sdp_witness e rfl rfl hρ_ps.2
  have hρ_eq : schmidtProj (12 / 37) =
      pauliState ![0, 0, 12 / 37] ![0, 0, 12 / 37] (Matrix.diagonal ![35 / 37, -(35 / 37), 1]) := by
    rw [schmidtProj_eq_pauliState (by norm_num) (by norm_num)]
    have hsq : Real.sqrt (1 - (12 / 37 : ℝ) ^ 2) = 35 / 37 := by
      rw [show (1 - (12 / 37 : ℝ) ^ 2) = (35 / 37 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
  have hsum_sq : ∑ k : Fin 3, ((![0, 0, 12 / 37] : Fin 3 → ℝ) k) ^ 2 = (12 / 37 : ℝ) ^ 2 := by
    simp [Fin.sum_univ_three]
  have hae := expectedEdgeValue_pauliState_diag hfeas hL (0 : Fin [e].length) hρ_eq
  simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, hsum_sq] at hae
  have hsep := rankOne_separation_exact
  refine ⟨e, M, L, schmidtProj (12 / 37), rfl, rfl, hP_rank, rfl, hfeas, hL, hsep.1, ?_⟩
  rw [hae]
  exact hsep.2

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
  rcases hk with rfl | rfl | rfl
  · obtain ⟨e, M, L, ρ, hw, hrk, hsq, hfeas, hL, hpos, heq⟩ := strict_rankOne_sharp
    refine ⟨e, M, L, ρ, hw, hrk, hsq, hfeas, hL, hpos, ?_⟩
    simp only [boundC] at hγ
    rw [heq]; exact mul_lt_mul_of_pos_right hγ hpos
  · obtain ⟨e, M, L, ρ, hw, _, hrk, hsq, _, hfeas, hL, hobj1, _, _, hexp⟩ := optimal_sharpness_rankTwo
    have hde : (e.proj * ρ).trace.re = 1 := by
      simpa [sdpObjective, hw] using hobj1
    have hae : expectedEdgeValue L e = B2 := by
      rw [expectedHamiltonianValue_eq_sum] at hexp
      simpa [hw] using hexp
    refine ⟨e, M, L, ρ, hw, hrk, hsq, hfeas, hL, by linarith, ?_⟩
    simp only [boundC] at hγ
    rw [hae, hde, mul_one]; exact hγ
  · obtain ⟨e, M, L, ρ, hw, _, hrk, hsq, _, hfeas, hL, hobj1, _, _, hexp⟩ := optimal_sharpness_rankThree
    have hde : (e.proj * ρ).trace.re = 1 := by
      simpa [sdpObjective, hw] using hobj1
    have hae : expectedEdgeValue L e = B3 := by
      rw [expectedHamiltonianValue_eq_sum] at hexp
      simpa [hw] using hexp
    refine ⟨e, M, L, ρ, hw, hrk, hsq, hfeas, hL, by linarith, ?_⟩
    simp only [boundC] at hγ
    rw [hae, hde, mul_one]; exact hγ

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
  dsimp only
  have hbr := constants_strict_brackets
  have hopt_nn : 0 ≤ sdpOptimum edges := by
    rw [← hopt]
    unfold sdpObjective
    refine Finset.sum_nonneg fun idx _ => mul_nonneg (edges[idx]).weight_nonneg ?_
    exact posSemidef_trace_mul_nonneg (projector_spectral_props (edges[idx]).isProjector).1
      (hfeas.2.2.2 idx).1.1
  have hlam_le := lambdaMax_le_sdpOptimum edges
  rcases hk with rfl | rfl | rfl
  · simp only [↓reduceIte]
    have h := hamiltonian_guarantee_general_optimal hfeas hopt hL (k := 1) le_rfl hrank
    simp only [boundB] at h
    exact ⟨mul_le_mul_of_nonneg_left hlam_le (by norm_num), by rw [← hbr.1]; exact h.2⟩
  · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have h := hamiltonian_guarantee_general_optimal hfeas hopt hL (k := 2) (by decide) hrank
    simp only [boundB] at h
    have hlt : (653 / 1000 : ℝ) ≤ B2 := by linarith [hbr.2.2.2.2.2.1, hbr.2.2.2.2.2.2.1]
    exact ⟨mul_le_mul_of_nonneg_left hlam_le (by norm_num),
      le_trans (mul_le_mul_of_nonneg_right hlt hopt_nn) h.2⟩
  · simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have h := hamiltonian_guarantee_general_optimal hfeas hopt hL (k := 3) (by decide) hrank
    simp only [boundB] at h
    have hlt : (821 / 1000 : ℝ) ≤ B3 := by
      linarith [hbr.2.2.2.2.2.2.2.2.2.1, hbr.2.2.2.2.2.2.2.2.2.2.1]
    exact ⟨mul_le_mul_of_nonneg_left hlam_le (by norm_num),
      le_trans (mul_le_mul_of_nonneg_right hlt hopt_nn) h.2⟩

end QuantumGaussianRounding
