/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QuantumGaussianRounding.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli Expansion, SU(2)/SO(3) Rotations, Bell Basis, and Quaternionic Skew Algebra

Draft 4 develops the Pauli and Bell calculations in Sections 2, 4 and 5, gives the Bell
decomposition in equation (4) and uses the area estimates in Section 6.
Section and equation references below follow the proof notes
*Proof of the Gaussian rounding bounds* (`proof.md`).

This module proves the following in pure-kernel Lean 4.
- Pauli orthogonality, Bloch operators, and the exact Pauli expansion of every
  two-qubit operator `H`.
- Single-qubit `SU(2)` Givens rotations implementing `SO(3)` rotations on Pauli
  coordinates.
- The phased Bell basis unitary `bellU` (factored as `(√2)⁻¹ • bellUInt`),
  diagonalization of `σ_a ⊗ σ_a` with the four negative-product sign rows
  `bellSign`, and imaginary skew-symmetric action of single-site Pauli matrices.
- Real `4 × 4` skew-symmetric Hodge dual `*A`, self-dual / anti-self-dual
  quaternionic decomposition `K = K_+ + K_-`, exact Pfaffian `pf(K) = x² - y²`,
  operator norm `‖K‖ = x + y`, PSD characterizations, and area-expansion bounds.
-/

@[expose] public section

namespace QuantumGaussianRounding

open scoped BigOperators Matrix ComplexOrder

/-! ## Pauli Matrix Algebra -/

lemma pauli_isHermitian (a : Fin 3) : (pauli a).IsHermitian := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]

lemma pauli_sq (a : Fin 3) : pauli a * pauli a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli_trace (a : Fin 3) : (pauli a).trace = 0 := by
  fin_cases a <;> simp [pauli, Matrix.trace, Fin.sum_univ_two]

lemma pauli_mul_trace (a b : Fin 3) :
    (pauli a * pauli b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli, Matrix.trace, Fin.sum_univ_two] <;> ring

lemma twoQubitKron_one_one :
    twoQubitKron (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [twoQubitKron]

lemma twoQubitKron_mul (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitKron A₁ B₁ * twoQubitKron A₂ B₂ = twoQubitKron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [twoQubitKron, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 _ => by ring

lemma twoQubitKron_trace (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoQubitKron A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, twoQubitKron, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

lemma twoQubitKron_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoQubitKron A B)ᴴ = twoQubitKron Aᴴ Bᴴ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [twoQubitKron, Matrix.conjTranspose_apply]

lemma twoQubitKron_isHermitian {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (twoQubitKron A B).IsHermitian := by
  change (twoQubitKron A B)ᴴ = twoQubitKron A B
  rw [twoQubitKron_conjTranspose, hA.eq, hB.eq]

lemma blochMat_trace (v : Fin 3 → ℝ) : (blochMat v).trace = 1 := by
  unfold blochMat
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_sum]
  simp [Matrix.trace_smul, pauli_trace]

lemma blochMat_isHermitian (v : Fin 3 → ℝ) : (blochMat v).IsHermitian := by
  unfold blochMat
  change (((1 : ℂ) / 2) • (1 + ∑ a : Fin 3, (v a : ℂ) • pauli a))ᴴ = _
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_sum]
  have h12 : star ((1 : ℂ) / 2) = (1 : ℂ) / 2 := by simp
  rw [h12]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, (pauli_isHermitian a).eq]
  simp

lemma blochMat_pauli_trace (v : Fin 3 → ℝ) (a : Fin 3) :
    (blochMat v * pauli a).trace = (v a : ℂ) := by
  unfold blochMat
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul,
    Matrix.trace_smul, Matrix.trace_add, pauli_trace, zero_add, Matrix.trace_sum]
  have hsum : ∑ b : Fin 3, ((v b : ℂ) • pauli b * pauli a).trace = 2 * (v a : ℂ) := by
    calc ∑ b : Fin 3, ((v b : ℂ) • pauli b * pauli a).trace
        = ∑ b : Fin 3, if b = a then 2 * (v a : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pauli_mul_trace]
          split_ifs with hba
          · subst hba; ring
          · ring
      _ = 2 * (v a : ℂ) := by simp
  rw [hsum, smul_eq_mul]
  ring

lemma blochMat_posSemidef {v : Fin 3 → ℝ} (hv : ∑ a : Fin 3, (v a) ^ 2 ≤ 1) :
    (blochMat v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨blochMat_isHermitian v, fun x => ?_⟩
  set a0 := (x 0).re
  set b0 := (x 0).im
  set a1 := (x 1).re
  set b1 := (x 1).im
  have hx0 : x 0 = (a0 : ℂ) + (b0 : ℂ) * Complex.I := (Complex.re_add_im (x 0)).symm
  have hx1 : x 1 = (a1 : ℂ) + (b1 : ℂ) * Complex.I := (Complex.re_add_im (x 1)).symm
  have hval : star x ⬝ᵥ (blochMat v).mulVec x =
      (((1 + v 2) / 2 * (a0 ^ 2 + b0 ^ 2) + (1 - v 2) / 2 * (a1 ^ 2 + b1 ^ 2) +
        v 0 * (a0 * a1 + b0 * b1) + v 1 * (a0 * b1 - b0 * a1) : ℝ) : ℂ) := by
    have hmat :
        blochMat v 0 0 = (((1 + v 2) / 2 : ℝ) : ℂ) ∧
        blochMat v 0 1 = (((v 0 / 2 : ℝ) : ℂ) - Complex.I * ((v 1 / 2 : ℝ) : ℂ)) ∧
        blochMat v 1 0 = (((v 0 / 2 : ℝ) : ℂ) + Complex.I * ((v 1 / 2 : ℝ) : ℂ)) ∧
        blochMat v 1 1 = (((1 - v 2) / 2 : ℝ) : ℂ) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp [blochMat, pauli, Fin.sum_univ_three]; ring)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, hmat.1, hmat.2.1,
      hmat.2.2.1, hmat.2.2.2, hx0, hx1]
    apply Complex.ext
    · simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]; ring
    · simp [Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]; ring
  rw [hval]
  have hvsum : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 ≤ 1 := by
    simpa [Fin.sum_univ_three] using hv
  have h01 : (v 0) ^ 2 + (v 1) ^ 2 ≤ 1 - (v 2) ^ 2 := by linarith
  have h1p : 0 ≤ 1 + v 2 := by nlinarith
  have h1m : 0 ≤ 1 - v 2 := by nlinarith
  set P := (1 + v 2) / 2 * (a0 ^ 2 + b0 ^ 2)
  set Q := (1 - v 2) / 2 * (a1 ^ 2 + b1 ^ 2)
  set C := v 0 * (a0 * a1 + b0 * b1) + v 1 * (a0 * b1 - b0 * a1)
  have hP_nn : 0 ≤ P := mul_nonneg (by linarith) (by positivity)
  have hQ_nn : 0 ≤ Q := mul_nonneg (by linarith) (by positivity)
  have hcs : C ^ 2 ≤ ((v 0) ^ 2 + (v 1) ^ 2) * ((a0 ^ 2 + b0 ^ 2) * (a1 ^ 2 + b1 ^ 2)) := by
    have h : ((v 0) ^ 2 + (v 1) ^ 2) * ((a0 ^ 2 + b0 ^ 2) * (a1 ^ 2 + b1 ^ 2)) - C ^ 2 =
        (v 0 * (a0 * b1 - b0 * a1) - v 1 * (a0 * a1 + b0 * b1)) ^ 2 := by dsimp [C]; ring
    nlinarith [sq_nonneg (v 0 * (a0 * b1 - b0 * a1) - v 1 * (a0 * a1 + b0 * b1))]
  have hC2_le : C ^ 2 ≤ 4 * P * Q := by
    have h4 : 4 * P * Q = (1 - (v 2) ^ 2) * ((a0 ^ 2 + b0 ^ 2) * (a1 ^ 2 + b1 ^ 2)) := by
      dsimp [P, Q]; ring
    rw [h4]
    exact le_trans hcs (mul_le_mul_of_nonneg_right h01 (by positivity))
  have hC_ge : -(P + Q) ≤ C := by
    have h1 : C ^ 2 ≤ (P + Q) ^ 2 := by nlinarith [sq_nonneg (P - Q), hC2_le]
    nlinarith
  have hnonneg : 0 ≤ P + Q + C := by linarith
  exact Complex.le_def.mpr ⟨by rw [Complex.zero_re, Complex.ofReal_re]; dsimp [P, Q, C] at hnonneg; linarith,
    by rw [Complex.zero_im, Complex.ofReal_im]⟩

/-- Exact 1-qubit Pauli expansion `2 • M = Tr(M) I + ∑_a Tr(M σ_a) σ_a`. -/
lemma oneQubit_pauli_expansion (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (2 : ℂ) • M =
      M.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ a : Fin 3, (M * pauli a).trace • pauli a := by
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    ring_nf
    try simp [Complex.I_sq]
    try ring)

/-- Exact Pauli expansion of any two-qubit matrix `H` on `ℂ^2 ⊗ ℂ^2`. -/
lemma twoQubit_pauli_expansion (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (4 : ℂ) • H =
      H.trace • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      (∑ a : Fin 3, (H * twoQubitKron (pauli a) 1).trace • twoQubitKron (pauli a) 1) +
      (∑ b : Fin 3, (H * twoQubitKron 1 (pauli b)).trace • twoQubitKron 1 (pauli b)) +
      (∑ a : Fin 3, ∑ b : Fin 3,
        (H * twoQubitKron (pauli a) (pauli b)).trace • twoQubitKron (pauli a) (pauli b)) := by
  -- Apply 1-qubit Pauli expansion twice (first qubit, then second qubit) — zero 16-case blowup!
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  let M1 : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun p2 q2 => fun p1 q1 => H (p1, p2) (q1, q2)
  have h1 : ∀ p2 q2 : Fin 2, (2 : ℂ) * H (i1, p2) (j1, q2) =
      (M1 p2 q2).trace * (1 : Matrix (Fin 2) (Fin 2) ℂ) i1 j1 +
      ∑ a : Fin 3, (M1 p2 q2 * pauli a).trace * pauli a i1 j1 := by
    intro p2 q2
    have hm := congrFun (congrFun (oneQubit_pauli_expansion (M1 p2 q2)) i1) j1
    simpa only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul] using hm
  let N0 : Matrix (Fin 2) (Fin 2) ℂ := fun p2 q2 => (M1 p2 q2).trace
  let Na : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a => fun p2 q2 => (M1 p2 q2 * pauli a).trace
  have hN0 := congrFun (congrFun (oneQubit_pauli_expansion N0) i2) j2
  have hNa : ∀ a : Fin 3,
      (2 : ℂ) * Na a i2 j2 =
        (Na a).trace * (1 : Matrix (Fin 2) (Fin 2) ℂ) i2 j2 +
        ∑ b : Fin 3, (Na a * pauli b).trace * pauli b i2 j2 := fun a => by
    have hm := congrFun (congrFun (oneQubit_pauli_expansion (Na a)) i2) j2
    simpa only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul] using hm
  have htr0 : N0.trace = H.trace := by
    simp only [N0, M1, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have htr_1b : ∀ b : Fin 3, (N0 * pauli b).trace = (H * twoQubitKron 1 (pauli b)).trace := by
    intro b
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [N0, M1, Matrix.trace, Matrix.diag, twoQubitKron, Fin.sum_univ_two, Matrix.one_apply]
    simp; ring
  have htr_a1 : ∀ a : Fin 3, (Na a).trace = (H * twoQubitKron (pauli a) 1).trace := by
    intro a
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Na, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [M1, twoQubitKron, Matrix.one_apply]
    simp; ring
  have htr_ab : ∀ a b : Fin 3, (Na a * pauli b).trace = (H * twoQubitKron (pauli a) (pauli b)).trace := by
    intro a b
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Na, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [M1, twoQubitKron]
    ring
  have h4 : (4 : ℂ) * H (i1, i2) (j1, j2) = (2 : ℂ) * ((2 : ℂ) * H (i1, i2) (j1, j2)) := by ring
  have hN0' : (2 : ℂ) * N0 i2 j2 =
      H.trace * (1 : Matrix (Fin 2) (Fin 2) ℂ) i2 j2 +
      ∑ b : Fin 3, (H * twoQubitKron 1 (pauli b)).trace * pauli b i2 j2 := by
    simpa [htr0, htr_1b, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul] using hN0
  have hNa' : ∀ a : Fin 3, (2 : ℂ) * Na a i2 j2 =
      (H * twoQubitKron (pauli a) 1).trace * (1 : Matrix (Fin 2) (Fin 2) ℂ) i2 j2 +
      ∑ b : Fin 3, (H * twoQubitKron (pauli a) (pauli b)).trace * pauli b i2 j2 := fun a => by
    simpa [htr_a1 a, htr_ab a] using hNa a
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
  rw [h4, h1 i2 j2, mul_add]
  change (2 : ℂ) * (N0 i2 j2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i1 j1) +
      (2 : ℂ) * ∑ a : Fin 3, Na a i2 j2 * pauli a i1 j1 = _
  rw [← mul_assoc, hN0', Finset.mul_sum]
  have hsum_a : ∑ a : Fin 3, (2 : ℂ) * (Na a i2 j2 * pauli a i1 j1) =
      (∑ a : Fin 3, (H * twoQubitKron (pauli a) 1).trace * twoQubitKron (pauli a) 1 (i1, i2) (j1, j2)) +
      (∑ a : Fin 3, ∑ b : Fin 3, (H * twoQubitKron (pauli a) (pauli b)).trace *
        twoQubitKron (pauli a) (pauli b) (i1, i2) (j1, j2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, hNa' a, add_mul, Finset.sum_mul]
    simp only [twoQubitKron]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun b _ => by ring
  rw [hsum_a, add_mul, Finset.sum_mul]
  have h1_eq : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i1, i2) (j1, j2) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i1 j1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i2 j2 := by
    rw [← twoQubitKron_one_one]; rfl
  rw [h1_eq]
  have hsum_b : ∑ b : Fin 3, (H * twoQubitKron 1 (pauli b)).trace * pauli b i2 j2 *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i1 j1 =
      ∑ b : Fin 3, (H * twoQubitKron 1 (pauli b)).trace *
        twoQubitKron 1 (pauli b) (i1, i2) (j1, j2) := by
    refine Finset.sum_congr rfl fun b _ => by simp only [twoQubitKron]; ring
  rw [hsum_b]
  ring

/-- Bilinear trace pairing `Tr(P ρ)` (no conjugate transpose) of two complex two-qubit matrices via
    their Pauli coordinates. -/
lemma twoQubit_trace_pauli_expansion (P ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (4 : ℂ) * (P * ρ).trace =
      P.trace * ρ.trace +
      (∑ a : Fin 3, (P * twoQubitKron (pauli a) 1).trace * (ρ * twoQubitKron (pauli a) 1).trace) +
      (∑ b : Fin 3, (P * twoQubitKron 1 (pauli b)).trace * (ρ * twoQubitKron 1 (pauli b)).trace) +
      (∑ a : Fin 3, ∑ b : Fin 3,
        (P * twoQubitKron (pauli a) (pauli b)).trace *
          (ρ * twoQubitKron (pauli a) (pauli b)).trace) := by
  have h4 : (4 : ℂ) * (P * ρ).trace = ((4 : ℂ) • P * ρ).trace := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [h4, twoQubit_pauli_expansion P]
  simp only [Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have hcomm : ∀ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, (A * ρ).trace = (ρ * A).trace :=
    fun A => Matrix.trace_mul_comm A ρ
  simp_rw [hcomm]

/-- Pauli coordinates of a two-qubit product Bloch operator. -/
lemma twoQubitKron_bloch_moments (u v : Fin 3 → ℝ) :
    (twoQubitKron (blochMat u) (blochMat v)).trace = 1 ∧
    (∀ a : Fin 3, (twoQubitKron (blochMat u) (blochMat v) * twoQubitKron (pauli a) 1).trace = (u a : ℂ)) ∧
    (∀ b : Fin 3, (twoQubitKron (blochMat u) (blochMat v) * twoQubitKron 1 (pauli b)).trace = (v b : ℂ)) ∧
    (∀ a b : Fin 3, (twoQubitKron (blochMat u) (blochMat v) * twoQubitKron (pauli a) (pauli b)).trace =
      (u a : ℂ) * (v b : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twoQubitKron_trace, blochMat_trace, blochMat_trace, mul_one]
  · intro a
    rw [twoQubitKron_mul, Matrix.mul_one, twoQubitKron_trace, blochMat_pauli_trace, blochMat_trace, mul_one]
  · intro b
    rw [twoQubitKron_mul, Matrix.mul_one, twoQubitKron_trace, blochMat_trace, one_mul, blochMat_pauli_trace]
  · intro a b
    rw [twoQubitKron_mul, twoQubitKron_trace, blochMat_pauli_trace, blochMat_pauli_trace]

/-- Construct a two-qubit Hermitian operator from its Pauli data `(a, b, T)` (with trace `1`). -/
noncomputable def pauliState (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 : ℂ) / 4) •
    (1 + (∑ i : Fin 3, (a i : ℂ) • twoQubitKron (pauli i) 1) +
      (∑ j : Fin 3, (b j : ℂ) • twoQubitKron 1 (pauli j)) +
      (∑ i : Fin 3, ∑ j : Fin 3, (T i j : ℂ) • twoQubitKron (pauli i) (pauli j)))

lemma pauliState_isHermitian (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (pauliState a b T).IsHermitian := by
  ext p q
  simp only [pauliState, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sum_apply, smul_eq_mul, Complex.star_def, map_mul, map_add, map_sum,
    Complex.conj_ofReal, Matrix.one_apply]
  have h1 : (starRingEnd ℂ) ((1 : ℂ) / 4) = (1 : ℂ) / 4 := by
    simp only [map_div₀, map_one, map_ofNat]
  have h1p : ∀ i : Fin 3,
      (starRingEnd ℂ) (twoQubitKron (pauli i) 1 q p) = twoQubitKron (pauli i) 1 p q := fun i => by
    have h := congrFun (congrFun (twoQubitKron_isHermitian (pauli_isHermitian i) Matrix.isHermitian_one).eq p) q
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using h
  have hp1 : ∀ j : Fin 3,
      (starRingEnd ℂ) (twoQubitKron 1 (pauli j) q p) = twoQubitKron 1 (pauli j) p q := fun j => by
    have h := congrFun (congrFun (twoQubitKron_isHermitian Matrix.isHermitian_one (pauli_isHermitian j)).eq p) q
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using h
  have hpp : ∀ i j : Fin 3,
      (starRingEnd ℂ) (twoQubitKron (pauli i) (pauli j) q p) = twoQubitKron (pauli i) (pauli j) p q :=
    fun i j => by
      have h := congrFun (congrFun (twoQubitKron_isHermitian (pauli_isHermitian i) (pauli_isHermitian j)).eq p) q
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using h
  simp only [h1, h1p, hp1, hpp]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hqp : q ≠ p := Ne.symm hpq; simp [hpq, hqp]

lemma pauliState_moments (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (pauliState a b T).trace = 1 ∧
    (∀ i : Fin 3, (pauliState a b T * twoQubitKron (pauli i) 1).trace = (a i : ℂ)) ∧
    (∀ j : Fin 3, (pauliState a b T * twoQubitKron 1 (pauli j)).trace = (b j : ℂ)) ∧
    (∀ i j : Fin 3, (pauliState a b T * twoQubitKron (pauli i) (pauli j)).trace = (T i j : ℂ)) := by
  have h11 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).trace = 4 := by
    rw [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]; norm_num
  have h1_p : ∀ i : Fin 3, (twoQubitKron (pauli i) 1).trace = 0 := fun i => by
    rw [twoQubitKron_trace, pauli_trace, zero_mul]
  have hp_1 : ∀ j : Fin 3, (twoQubitKron 1 (pauli j)).trace = 0 := fun j => by
    rw [twoQubitKron_trace, pauli_trace, mul_zero]
  have hp_p : ∀ i j : Fin 3, (twoQubitKron (pauli i) (pauli j)).trace = 0 := fun i j => by
    rw [twoQubitKron_trace, pauli_trace, zero_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pauliState
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, h11]
    have hA : (∑ x : Fin 3, (a x : ℂ) • twoQubitKron (pauli x) 1).trace = 0 := by
      rw [Matrix.trace_sum]
      exact Finset.sum_eq_zero fun x _ => by rw [Matrix.trace_smul, h1_p x, smul_zero]
    have hB : (∑ y : Fin 3, (b y : ℂ) • twoQubitKron 1 (pauli y)).trace = 0 := by
      rw [Matrix.trace_sum]
      exact Finset.sum_eq_zero fun y _ => by rw [Matrix.trace_smul, hp_1 y, smul_zero]
    have hT : (∑ x : Fin 3, ∑ y : Fin 3, (T x y : ℂ) • twoQubitKron (pauli x) (pauli y)).trace = 0 := by
      rw [Matrix.trace_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Matrix.trace_sum]
      exact Finset.sum_eq_zero fun y _ => by rw [Matrix.trace_smul, hp_p x y, smul_zero]
    rw [hA, hB, hT, add_zero, add_zero, add_zero, smul_eq_mul]; norm_num
  · intro i
    unfold pauliState
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, h1_p i, zero_add]
    have hA : ((∑ x : Fin 3, (a x : ℂ) • twoQubitKron (pauli x) 1) * twoQubitKron (pauli i) 1).trace =
        4 * (a i : ℂ) := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      calc ∑ x : Fin 3, ((a x : ℂ) • twoQubitKron (pauli x) 1 * twoQubitKron (pauli i) 1).trace
          = ∑ x : Fin 3, if x = i then 4 * (a i : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, twoQubitKron_mul, Matrix.one_mul,
              twoQubitKron_trace, pauli_mul_trace, Matrix.trace_one, Fintype.card_fin]
            split_ifs with hxi
            · subst hxi; norm_num; ring
            · simp
        _ = 4 * (a i : ℂ) := by simp
    have hB : ((∑ y : Fin 3, (b y : ℂ) • twoQubitKron 1 (pauli y)) * twoQubitKron (pauli i) 1).trace = 0 := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, twoQubitKron_mul, Matrix.one_mul,
        Matrix.mul_one, twoQubitKron_trace, pauli_trace, zero_mul, mul_zero]
    have hT : ((∑ x : Fin 3, ∑ y : Fin 3, (T x y : ℂ) • twoQubitKron (pauli x) (pauli y)) *
        twoQubitKron (pauli i) 1).trace = 0 := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, twoQubitKron_mul, Matrix.mul_one,
        twoQubitKron_trace, pauli_trace, mul_zero, mul_zero]
    rw [hA, hB, hT, add_zero, add_zero, smul_eq_mul]; ring
  · intro j
    unfold pauliState
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hp_1 j, zero_add]
    have hA : ((∑ x : Fin 3, (a x : ℂ) • twoQubitKron (pauli x) 1) * twoQubitKron 1 (pauli j)).trace = 0 := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, twoQubitKron_mul, Matrix.mul_one,
        Matrix.one_mul, twoQubitKron_trace, pauli_trace, zero_mul, mul_zero]
    have hB : ((∑ y : Fin 3, (b y : ℂ) • twoQubitKron 1 (pauli y)) * twoQubitKron 1 (pauli j)).trace =
        4 * (b j : ℂ) := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      calc ∑ y : Fin 3, ((b y : ℂ) • twoQubitKron 1 (pauli y) * twoQubitKron 1 (pauli j)).trace
          = ∑ y : Fin 3, if y = j then 4 * (b j : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, twoQubitKron_mul, Matrix.one_mul,
              twoQubitKron_trace, pauli_mul_trace, Matrix.trace_one, Fintype.card_fin]
            split_ifs with hyj
            · subst hyj; norm_num; ring
            · simp
        _ = 4 * (b j : ℂ) := by simp
    have hT : ((∑ x : Fin 3, ∑ y : Fin 3, (T x y : ℂ) • twoQubitKron (pauli x) (pauli y)) *
        twoQubitKron 1 (pauli j)).trace = 0 := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, twoQubitKron_mul, Matrix.mul_one,
        twoQubitKron_trace, pauli_trace, zero_mul, mul_zero]
    rw [hA, hB, hT, zero_add, add_zero, smul_eq_mul]; ring
  · intro i j
    unfold pauliState
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hp_p i j, zero_add]
    have hA : ((∑ x : Fin 3, (a x : ℂ) • twoQubitKron (pauli x) 1) * twoQubitKron (pauli i) (pauli j)).trace = 0 := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, twoQubitKron_mul, Matrix.one_mul,
        twoQubitKron_trace, pauli_trace, mul_zero, mul_zero]
    have hB : ((∑ y : Fin 3, (b y : ℂ) • twoQubitKron 1 (pauli y)) * twoQubitKron (pauli i) (pauli j)).trace = 0 := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, twoQubitKron_mul, Matrix.one_mul,
        twoQubitKron_trace, pauli_trace, zero_mul, mul_zero]
    have hT : ((∑ x : Fin 3, ∑ y : Fin 3, (T x y : ℂ) • twoQubitKron (pauli x) (pauli y)) *
        twoQubitKron (pauli i) (pauli j)).trace = 4 * (T i j : ℂ) := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      calc ∑ x : Fin 3, ((∑ y : Fin 3, (T x y : ℂ) • twoQubitKron (pauli x) (pauli y)) *
            twoQubitKron (pauli i) (pauli j)).trace
          = ∑ x : Fin 3, if x = i then 4 * (T i j : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Matrix.sum_mul, Matrix.trace_sum]
            calc ∑ y : Fin 3, ((T x y : ℂ) • twoQubitKron (pauli x) (pauli y) *
                  twoQubitKron (pauli i) (pauli j)).trace
                = ∑ y : Fin 3, if x = i then (if y = j then 4 * (T i j : ℂ) else 0) else 0 := by
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, twoQubitKron_mul,
                    twoQubitKron_trace, pauli_mul_trace, pauli_mul_trace]
                  split_ifs with hxi hyj
                  · subst hxi; subst hyj; ring
                  · simp
                  · simp
                  · simp
              _ = if x = i then 4 * (T i j : ℂ) else 0 := by
                  by_cases hxi : x = i
                  · simp [hxi]
                  · simp [hxi]
        _ = 4 * (T i j : ℂ) := by simp
    rw [hA, hB, hT, zero_add, zero_add, smul_eq_mul]; ring

/-- Any two-qubit state `ρ` equals `pauliState a b T` with its real Pauli moments. -/
lemma twoQubitState_eq_pauliState {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : IsTwoQubitState ρ) :
    ρ = pauliState
      (fun i => (ρ * twoQubitKron (pauli i) 1).trace.re)
      (fun j => (ρ * twoQubitKron 1 (pauli j)).trace.re)
      (fun i j => (ρ * twoQubitKron (pauli i) (pauli j)).trace.re) := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hreal : ∀ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, A.IsHermitian →
      ((ρ * A).trace.re : ℂ) = (ρ * A).trace := by
    intro A hA
    have hstar : star (ρ * A).trace = (ρ * A).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hH.eq, Matrix.trace_mul_comm]
    have him : (ρ * A).trace.im = 0 := by
      have := congrArg Complex.im hstar; simp at this; linarith
    exact Complex.ext rfl (by simp [him])
  have h4 := twoQubit_pauli_expansion ρ
  rw [hρ.2, one_smul] at h4
  have heq : (4 : ℂ) • pauliState
      (fun i => (ρ * twoQubitKron (pauli i) 1).trace.re)
      (fun j => (ρ * twoQubitKron 1 (pauli j)).trace.re)
      (fun i j => (ρ * twoQubitKron (pauli i) (pauli j)).trace.re) = (4 : ℂ) • ρ := by
    unfold pauliState
    rw [smul_smul]
    have h41 : (4 : ℂ) * ((1 : ℂ) / 4) = 1 := by norm_num
    rw [h41, one_smul, h4]
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hreal _ (twoQubitKron_isHermitian (pauli_isHermitian i) Matrix.isHermitian_one)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hreal _ (twoQubitKron_isHermitian Matrix.isHermitian_one (pauli_isHermitian j))]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hreal _ (twoQubitKron_isHermitian (pauli_isHermitian i) (pauli_isHermitian j))]
  exact (smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0) heq).symm

/-! ## Single-Qubit SU(2) Rotations Implementing SO(3) on Pauli Coordinates -/

/-- Elementary `SU(2)` rotation `exp(-i φ σ_a / 2) = cos(φ/2) I - i sin(φ/2) σ_a`. -/
noncomputable def su2AxisRot (a : Fin 3) (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (φ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * (Real.sin (φ / 2) : ℂ)) • pauli a

/-- Corresponding elementary `SO(3)` rotation matrix around axis `a` by angle `φ`. -/
noncomputable def so3AxisRot : Fin 3 → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  | ⟨0, _⟩, φ => !![1, 0, 0; 0, Real.cos φ, -Real.sin φ; 0, Real.sin φ, Real.cos φ]
  | ⟨1, _⟩, φ => !![Real.cos φ, 0, Real.sin φ; 0, 1, 0; -Real.sin φ, 0, Real.cos φ]
  | ⟨2, _⟩, φ => !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, 1]

lemma su2AxisRot_conjTranspose (a : Fin 3) (φ : ℝ) :
    (su2AxisRot a φ)ᴴ =
      (Real.cos (φ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sin (φ / 2) : ℂ)) • pauli a := by
  unfold su2AxisRot
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, (pauli_isHermitian a).eq]
  have hc : star (Real.cos (φ / 2) : ℂ) = (Real.cos (φ / 2) : ℂ) := Complex.conj_ofReal _
  have hs : star (Complex.I * (Real.sin (φ / 2) : ℂ)) = -(Complex.I * (Real.sin (φ / 2) : ℂ)) := by
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hc, hs, neg_smul, sub_neg_eq_add]

lemma su2AxisRot_unitary (a : Fin 3) (φ : ℝ) :
    (su2AxisRot a φ)ᴴ * su2AxisRot a φ = 1 ∧ su2AxisRot a φ * (su2AxisRot a φ)ᴴ = 1 := by
  have hcs : (Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  have hconj := su2AxisRot_conjTranspose a φ
  set c : ℂ := (Real.cos (φ / 2) : ℂ)
  set s : ℂ := (Real.sin (φ / 2) : ℂ)
  have hsq : pauli a * pauli a = 1 := pauli_sq a
  constructor
  · rw [hconj]; unfold su2AxisRot
    change (c • 1 + (Complex.I * s) • pauli a) * (c • 1 - (Complex.I * s) • pauli a) = 1
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hsq, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : Complex.I * s * (Complex.I * s) = -(s ^ 2) := by ring_nf; rw [Complex.I_sq]; ring
    rw [hI]; linear_combination hcs * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
  · rw [hconj]; unfold su2AxisRot
    change (c • 1 - (Complex.I * s) • pauli a) * (c • 1 + (Complex.I * s) • pauli a) = 1
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hsq, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : Complex.I * s * (Complex.I * s) = -(s ^ 2) := by ring_nf; rw [Complex.I_sq]; ring
    rw [hI]; linear_combination hcs * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j

lemma pauli_mul_table :
    pauli 0 * pauli 1 = Complex.I • pauli 2 ∧
    pauli 1 * pauli 0 = (-Complex.I) • pauli 2 ∧
    pauli 1 * pauli 2 = Complex.I • pauli 0 ∧
    pauli 2 * pauli 1 = (-Complex.I) • pauli 0 ∧
    pauli 2 * pauli 0 = Complex.I • pauli 1 ∧
    pauli 0 * pauli 2 = (-Complex.I) • pauli 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two])

lemma su2AxisRot_conj_pauli (a b : Fin 3) (φ : ℝ) :
    su2AxisRot a φ * pauli b * (su2AxisRot a φ)ᴴ =
      ∑ c : Fin 3, (so3AxisRot a φ c b : ℂ) • pauli c := by
  have hcos : (Real.cos φ : ℂ) = (Real.cos (φ / 2) : ℂ) ^ 2 - (Real.sin (φ / 2) : ℂ) ^ 2 := by
    have h := Real.cos_two_mul (φ / 2)
    have h2 : 2 * (φ / 2) = φ := by ring
    rw [h2] at h
    have hcs := Real.cos_sq_add_sin_sq (φ / 2)
    exact_mod_cast (by linarith : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2)
  have hsin : (Real.sin φ : ℂ) = 2 * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ) := by
    have h := Real.sin_two_mul (φ / 2)
    have h2 : 2 * (φ / 2) = φ := by ring
    rw [h2] at h
    exact_mod_cast h
  by_cases hab : a = b
  · subst hab
    have hcomm : su2AxisRot a φ * pauli a = pauli a * su2AxisRot a φ := by
      unfold su2AxisRot
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [hcomm, Matrix.mul_assoc, (su2AxisRot_unitary a φ).2, Matrix.mul_one]
    fin_cases a <;> simp [so3AxisRot, Fin.sum_univ_three]
  · set c : ℂ := (Real.cos (φ / 2) : ℂ)
    set s : ℂ := (Real.sin (φ / 2) : ℂ)
    have hanti : pauli a * pauli b = -(pauli b * pauli a) := by
      have ht := pauli_mul_table
      match a, b, hab with
      | ⟨0, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨1, _⟩, h | ⟨2, _⟩, ⟨2, _⟩, h => exact absurd rfl h
      | ⟨0, _⟩, ⟨1, _⟩, _ =>
        change pauli 0 * pauli 1 = -(pauli 1 * pauli 0); rw [ht.1, ht.2.1, ← neg_smul, neg_neg]
      | ⟨0, _⟩, ⟨2, _⟩, _ =>
        change pauli 0 * pauli 2 = -(pauli 2 * pauli 0); rw [ht.2.2.2.2.2, ht.2.2.2.2.1, ← neg_smul]
      | ⟨1, _⟩, ⟨0, _⟩, _ =>
        change pauli 1 * pauli 0 = -(pauli 0 * pauli 1); rw [ht.2.1, ht.1, ← neg_smul]
      | ⟨1, _⟩, ⟨2, _⟩, _ =>
        change pauli 1 * pauli 2 = -(pauli 2 * pauli 1); rw [ht.2.2.1, ht.2.2.2.1, ← neg_smul, neg_neg]
      | ⟨2, _⟩, ⟨0, _⟩, _ =>
        change pauli 2 * pauli 0 = -(pauli 0 * pauli 2); rw [ht.2.2.2.2.1, ht.2.2.2.2.2, ← neg_smul, neg_neg]
      | ⟨2, _⟩, ⟨1, _⟩, _ =>
        change pauli 2 * pauli 1 = -(pauli 1 * pauli 2); rw [ht.2.2.2.1, ht.2.2.1, ← neg_smul]
    have hswap : pauli b * (su2AxisRot a φ)ᴴ = su2AxisRot a φ * pauli b := by
      rw [su2AxisRot_conjTranspose]; unfold su2AxisRot
      change pauli b * (c • 1 + (Complex.I * s) • pauli a) =
        (c • 1 - (Complex.I * s) • pauli a) * pauli b
      rw [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hanti,
        smul_neg, sub_eq_add_neg, neg_neg]
    have hsq : su2AxisRot a φ * su2AxisRot a φ =
        (Real.cos φ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin φ : ℂ)) • pauli a := by
      unfold su2AxisRot
      change (c • 1 - (Complex.I * s) • pauli a) * (c • 1 - (Complex.I * s) • pauli a) = _
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        pauli_sq a, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hcos, hsin]
      have hI2 : Complex.I * s * (Complex.I * s) = -(s ^ 2) := by ring_nf; rw [Complex.I_sq]; ring
      rw [hI2]; ring
    rw [Matrix.mul_assoc, hswap, ← Matrix.mul_assoc, hsq, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul]
    have ht := pauli_mul_table
    have hIpos : Complex.I * (Real.sin φ : ℂ) * Complex.I = -(Real.sin φ : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring
    have hIneg : Complex.I * (Real.sin φ : ℂ) * -Complex.I = (Real.sin φ : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring
    match a, b, hab with
    | ⟨0, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨1, _⟩, h | ⟨2, _⟩, ⟨2, _⟩, h => exact absurd rfl h
    | ⟨0, _⟩, ⟨1, _⟩, _ =>
      change (Real.cos φ : ℂ) • pauli 1 - (Complex.I * (Real.sin φ : ℂ)) • (pauli 0 * pauli 1) =
        ∑ x : Fin 3, (so3AxisRot 0 φ x 1 : ℂ) • pauli x
      rw [ht.1, smul_smul, hIpos, neg_smul, sub_neg_eq_add]
      ext i j; simp [so3AxisRot, Fin.sum_univ_three, Complex.real_smul]
    | ⟨0, _⟩, ⟨2, _⟩, _ =>
      change (Real.cos φ : ℂ) • pauli 2 - (Complex.I * (Real.sin φ : ℂ)) • (pauli 0 * pauli 2) =
        ∑ x : Fin 3, (so3AxisRot 0 φ x 2 : ℂ) • pauli x
      rw [ht.2.2.2.2.2, smul_smul, hIneg, sub_eq_add_neg, ← neg_smul]
      ext i j; simp [so3AxisRot, Fin.sum_univ_three, Complex.real_smul]; ring
    | ⟨1, _⟩, ⟨0, _⟩, _ =>
      change (Real.cos φ : ℂ) • pauli 0 - (Complex.I * (Real.sin φ : ℂ)) • (pauli 1 * pauli 0) =
        ∑ x : Fin 3, (so3AxisRot 1 φ x 0 : ℂ) • pauli x
      rw [ht.2.1, smul_smul, hIneg, sub_eq_add_neg, ← neg_smul]
      ext i j; simp [so3AxisRot, Fin.sum_univ_three, Complex.real_smul]
    | ⟨1, _⟩, ⟨2, _⟩, _ =>
      change (Real.cos φ : ℂ) • pauli 2 - (Complex.I * (Real.sin φ : ℂ)) • (pauli 1 * pauli 2) =
        ∑ x : Fin 3, (so3AxisRot 1 φ x 2 : ℂ) • pauli x
      rw [ht.2.2.1, smul_smul, hIpos, neg_smul, sub_neg_eq_add]
      ext i j; simp [so3AxisRot, Fin.sum_univ_three, Complex.real_smul]; ring
    | ⟨2, _⟩, ⟨0, _⟩, _ =>
      change (Real.cos φ : ℂ) • pauli 0 - (Complex.I * (Real.sin φ : ℂ)) • (pauli 2 * pauli 0) =
        ∑ x : Fin 3, (so3AxisRot 2 φ x 0 : ℂ) • pauli x
      rw [ht.2.2.2.2.1, smul_smul, hIpos, neg_smul, sub_neg_eq_add]
      ext i j; simp [so3AxisRot, Fin.sum_univ_three, Complex.real_smul]
    | ⟨2, _⟩, ⟨1, _⟩, _ =>
      change (Real.cos φ : ℂ) • pauli 1 - (Complex.I * (Real.sin φ : ℂ)) • (pauli 2 * pauli 1) =
        ∑ x : Fin 3, (so3AxisRot 2 φ x 1 : ℂ) • pauli x
      rw [ht.2.2.2.1, smul_smul, hIneg, sub_eq_add_neg, ← neg_smul]
      ext i j; simp [so3AxisRot, Fin.sum_univ_three, Complex.real_smul]; ring

/-! ## Bell Basis Unitary (Gaussian-Integer Factor) and Diagonalization -/

/-- The four negative-product Bell sign triples `(s_1, s_2, s_3)` for
    `Φ_+, i Φ_-, i Ψ_+, Ψ_-` respectively. -/
def bellSign : Fin 4 → Fin 3 → ℝ
  | ⟨0, _⟩ => ![1, -1, 1]
  | ⟨1, _⟩ => ![-1, 1, 1]
  | ⟨2, _⟩ => ![1, 1, -1]
  | ⟨3, _⟩ => ![-1, -1, -1]

/-- Computable Gaussian integer arithmetic (`ℤ[i]` as `ℤ × ℤ`) for instantaneous kernel-checked
    `4 × 4` Bell-basis matrix identities (zero `fin_cases` blowup). -/
def gAdd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def gMul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def gConj (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)
def gToC (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

lemma gToC_add (z w : ℤ × ℤ) : gToC (gAdd z w) = gToC z + gToC w := by
  unfold gToC gAdd; push_cast; ring

lemma gToC_mul (z w : ℤ × ℤ) : gToC (gMul z w) = gToC z * gToC w := by
  unfold gToC gMul; push_cast; ring_nf; rw [Complex.I_sq]; ring

lemma gToC_conj (z : ℤ × ℤ) : gToC (gConj z) = star (gToC z) := by
  unfold gToC gConj; simp

def gSum4 (f : Fin 4 → ℤ × ℤ) : ℤ × ℤ :=
  gAdd (gAdd (f 0) (f 1)) (gAdd (f 2) (f 3))

def gSum22 (f : Fin 2 × Fin 2 → ℤ × ℤ) : ℤ × ℤ :=
  gAdd (gAdd (f (0, 0)) (f (0, 1))) (gAdd (f (1, 0)) (f (1, 1)))

lemma gToC_gSum4 (f : Fin 4 → ℤ × ℤ) : gToC (gSum4 f) = ∑ k : Fin 4, gToC (f k) := by
  simp only [gSum4, gToC_add, Fin.sum_univ_four]; ring

lemma gToC_gSum22 (f : Fin 2 × Fin 2 → ℤ × ℤ) :
    gToC (gSum22 f) = ∑ k : Fin 2 × Fin 2, gToC (f k) := by
  simp only [gSum22, gToC_add, Fintype.sum_prod_type, Fin.sum_univ_two]

def gMatMul4 {α γ : Type*} (A : Matrix α (Fin 4) (ℤ × ℤ)) (B : Matrix (Fin 4) γ (ℤ × ℤ)) :
    Matrix α γ (ℤ × ℤ) :=
  fun i j => gSum4 (fun k => gMul (A i k) (B k j))

def gMatMul22 {α γ : Type*} (A : Matrix α (Fin 2 × Fin 2) (ℤ × ℤ))
    (B : Matrix (Fin 2 × Fin 2) γ (ℤ × ℤ)) : Matrix α γ (ℤ × ℤ) :=
  fun i j => gSum22 (fun k => gMul (A i k) (B k j))

lemma gToC_matMul4 {α γ : Type*} (A : Matrix α (Fin 4) (ℤ × ℤ)) (B : Matrix (Fin 4) γ (ℤ × ℤ)) :
    (gMatMul4 A B).map gToC = A.map gToC * B.map gToC := by
  ext i j
  simp only [Matrix.map_apply, gMatMul4, Matrix.mul_apply, gToC_gSum4, gToC_mul]

lemma gToC_matMul22 {α γ : Type*} (A : Matrix α (Fin 2 × Fin 2) (ℤ × ℤ))
    (B : Matrix (Fin 2 × Fin 2) γ (ℤ × ℤ)) :
    (gMatMul22 A B).map gToC = A.map gToC * B.map gToC := by
  ext i j
  simp only [Matrix.map_apply, gMatMul22, Matrix.mul_apply, gToC_gSum22, gToC_mul]

def gMatConjT {α β : Type*} (A : Matrix α β (ℤ × ℤ)) : Matrix β α (ℤ × ℤ) :=
  fun j i => gConj (A i j)

lemma gToC_conjT {α β : Type*} (A : Matrix α β (ℤ × ℤ)) :
    (gMatConjT A).map gToC = (A.map gToC)ᴴ := by
  ext j i
  simp only [Matrix.map_apply, gMatConjT, Matrix.conjTranspose_apply, gToC_conj]

/-- Gaussian-integer matrix for `bellUInt`. -/
def bellUIntG : Matrix (Fin 2 × Fin 2) (Fin 4) (ℤ × ℤ) := fun p j =>
  match p.1.1, p.2.1, j.1 with
  | 0, 0, 0 => (1, 0)
  | 1, 1, 0 => (1, 0)
  | 0, 0, 1 => (0, 1)
  | 1, 1, 1 => (0, -1)
  | 0, 1, 2 => (0, 1)
  | 1, 0, 2 => (0, 1)
  | 0, 1, 3 => (1, 0)
  | 1, 0, 3 => (-1, 0)
  | _, _, _ => (0, 0)

def pauliG (a : Fin 3) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := fun i j =>
  match a.1, i.1, j.1 with
  | 0, 0, 1 => (1, 0)
  | 0, 1, 0 => (1, 0)
  | 1, 0, 1 => (0, -1)
  | 1, 1, 0 => (0, 1)
  | 2, 0, 0 => (1, 0)
  | 2, 1, 1 => (-1, 0)
  | _, _, _ => (0, 0)

def oneG2 : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := fun i j => if i = j then (1, 0) else (0, 0)

def kronG (A B : Matrix (Fin 2) (Fin 2) (ℤ × ℤ)) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ℤ × ℤ) :=
  fun p q => gMul (A p.1 q.1) (B p.2 q.2)

lemma pauliG_map (a : Fin 3) : (pauliG a).map gToC = pauli a := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauliG, pauli, gToC]

lemma oneG2_map : oneG2.map gToC = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [oneG2, gToC]

lemma kronG_map (A B : Matrix (Fin 2) (Fin 2) (ℤ × ℤ)) :
    (kronG A B).map gToC = twoQubitKron (A.map gToC) (B.map gToC) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [kronG, twoQubitKron, gToC_mul]

/-- Unnormalized phased Bell matrix `√2 · bellU` with exact Gaussian-integer entries `{0, ±1, ±i}`. -/
def bellUInt : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ :=
  bellUIntG.map gToC

/-- Phased Bell basis unitary `bellU = (√2)⁻¹ • bellUInt` with columns
    `Φ_+`, `i Φ_-`, `i Ψ_+`, `Ψ_-`. -/
noncomputable def bellU : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • bellUInt

lemma bellU_conjTranspose : bellUᴴ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • bellUIntᴴ := by
  unfold bellU
  rw [Matrix.conjTranspose_smul]
  have hs : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
    simp
  rw [hs]

lemma inv_sqrt_two_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 : ℂ) / 2 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h, zero_mul] at h2; norm_num at h2
  field_simp [hne]; linear_combination -h2

lemma bellUInt_unitary : bellUIntᴴ * bellUInt = (2 : ℂ) • 1 ∧ bellUInt * bellUIntᴴ = (2 : ℂ) • 1 := by
  have h1 : ∀ i j : Fin 4,
      gMatMul22 (gMatConjT bellUIntG) bellUIntG i j = (if i = j then (2, 0) else (0, 0)) := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : ∀ p q : Fin 2 × Fin 2,
      gMatMul4 bellUIntG (gMatConjT bellUIntG) p q = (if p = q then (2, 0) else (0, 0)) := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> rfl
  constructor
  · unfold bellUInt
    rw [← gToC_conjT, ← gToC_matMul22]
    ext i j
    simp only [Matrix.map_apply, h1 i j, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [gToC, hij]
  · unfold bellUInt
    rw [← gToC_conjT, ← gToC_matMul4]
    ext p q
    simp only [Matrix.map_apply, h2 p q, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hpq : p = q <;> simp [gToC, hpq]

lemma bellU_unitary : bellUᴴ * bellU = 1 ∧ bellU * bellUᴴ = 1 := by
  have hscale : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * 2) = 1 := by
    rw [← mul_assoc, inv_sqrt_two_sq]; norm_num
  rw [bellU_conjTranspose, bellU]
  simp only [Matrix.smul_mul, Matrix.mul_smul, bellUInt_unitary.1, bellUInt_unitary.2,
    smul_smul, hscale, one_smul, and_self]

/-- Helper turning `M * bellUInt = bellUInt * D` into `bellUᴴ * M * bellU = D`. -/
lemma bellU_conj_of_intertwine (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (D : Matrix (Fin 4) (Fin 4) ℂ) (h : M * bellUInt = bellUInt * D) :
    bellUᴴ * M * bellU = D := by
  have hscale : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * 2 = 1 := by
    rw [inv_sqrt_two_sq]; norm_num
  rw [bellU_conjTranspose, bellU, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, h, ← Matrix.mul_assoc, bellUInt_unitary.1, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, smul_smul, hscale, one_smul]

def bellSignInt : Fin 4 → Fin 3 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => -1
  | ⟨3, _⟩, _ => -1

lemma bellU_conj_pauli_diag (a : Fin 3) :
    bellUᴴ * twoQubitKron (pauli a) (pauli a) * bellU =
      Matrix.diagonal (fun s : Fin 4 => (bellSign s a : ℂ)) := by
  refine bellU_conj_of_intertwine _ _ ?_
  let diagG : Fin 3 → Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
    fun a i j => if i = j then (bellSignInt i a, 0) else (0, 0)
  have hG : ∀ (a : Fin 3) (p : Fin 2 × Fin 2) (j : Fin 4),
      gMatMul22 (kronG (pauliG a) (pauliG a)) bellUIntG p j =
      gMatMul4 bellUIntG (diagG a) p j := by
    intro a ⟨p1, p2⟩ j
    fin_cases a <;> fin_cases p1 <;> fin_cases p2 <;> fin_cases j <;> rfl
  have hG' : gMatMul22 (kronG (pauliG a) (pauliG a)) bellUIntG = gMatMul4 bellUIntG (diagG a) :=
    funext fun p => funext fun j => hG a p j
  have hmap := congrArg (Matrix.map · gToC) hG'
  rw [gToC_matMul22, gToC_matMul4, kronG_map, pauliG_map] at hmap
  change twoQubitKron (pauli a) (pauli a) * bellUInt = bellUInt * _
  rw [show bellUInt = bellUIntG.map gToC from rfl, hmap]
  congr 1
  ext i j
  change gToC (diagG a i j) = _
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases i <;>
      simp [diagG, bellSign, bellSignInt, gToC, Matrix.diagonal]
  · simp [diagG, gToC, Matrix.diagonal, hij]

/-! ## Real 4×4 Skew-Symmetric Hodge Dual and Quaternionic Decomposition -/

/-- A real `4 × 4` matrix is skew-symmetric if `Aᵀ = -A`. -/
def IsSkew4 (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Aᵀ = -A

/-- Hodge dual `*A` on real `4 × 4` matrices: exchanges `(01, 02, 03)` with `(23, -13, 12)`. -/
def hodgeDual (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,       A 2 3,  -A 1 3,  A 1 2;
    -A 2 3,   0,       A 0 3, -A 0 2;
     A 1 3,  -A 0 3,   0,      A 0 1;
    -A 1 2,   A 0 2,  -A 0 1,  0]

/-- Self-dual triple `X_A = (A₀₁+A₂₃, A₀₂-A₁₃, A₀₃+A₁₂) / 2` (second-site local Pauli). -/
noncomputable def skewX (A : Matrix (Fin 4) (Fin 4) ℝ) : Fin 3 → ℝ :=
  ![(A 0 1 + A 2 3) / 2, (A 0 2 - A 1 3) / 2, (A 0 3 + A 1 2) / 2]

/-- Anti-self-dual triple `Y_A = (A₀₁-A₂₃, A₀₂+A₁₃, A₀₃-A₁₂) / 2` (first-site local Pauli). -/
noncomputable def skewY (A : Matrix (Fin 4) (Fin 4) ℝ) : Fin 3 → ℝ :=
  ![(A 0 1 - A 2 3) / 2, (A 0 2 + A 1 3) / 2, (A 0 3 - A 1 2) / 2]

/-- Pfaffian `pf(A) = A₀₁ A₂₃ - A₀₂ A₁₃ + A₀₃ A₁₂` of a real `4 × 4` skew matrix. -/
def pfaffian (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

/-- Real skew matrix reconstructed from self-dual triple `X` and anti-self-dual triple `Y`. -/
def skewFromXY (X Y : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,              X 0 + Y 0,   X 1 + Y 1,   X 2 + Y 2;
    -(X 0 + Y 0),    0,           X 2 - Y 2, -(X 1 - Y 1);
    -(X 1 + Y 1),  -(X 2 - Y 2),  0,           X 0 - Y 0;
    -(X 2 + Y 2),    X 1 - Y 1, -(X 0 - Y 0),  0]

lemma hodgeDual_isSkew (A : Matrix (Fin 4) (Fin 4) ℝ) : IsSkew4 (hodgeDual A) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodgeDual]

lemma isSkew4_diag_zero {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSkew4 A) (i : Fin 4) :
    A i i = 0 := by
  have h := congrFun (congrFun hA i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith

lemma isSkew4_entry_neg {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSkew4 A) (i j : Fin 4) :
    A j i = -A i j := by
  have h := congrFun (congrFun hA i) j
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using h

lemma dotProduct_mulVec_skew {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkew4 K) (x y : Fin 4 → ℝ) :
    y ⬝ᵥ K.mulVec x = -(x ⬝ᵥ K.mulVec y) := by
  have h1 : y ⬝ᵥ K.mulVec x = (Kᵀ.mulVec y) ⬝ᵥ x := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hK, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

lemma dotProduct_mulVec_skew_self {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkew4 K) (x : Fin 4 → ℝ) :
    x ⬝ᵥ K.mulVec x = 0 := by
  have h := dotProduct_mulVec_skew hK x x
  linarith

lemma dotProduct_mulVec_self_transpose (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    (M.mulVec v) ⬝ᵥ (M.mulVec v) = v ⬝ᵥ (Mᵀ * M).mulVec v := by
  rw [← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Exact Lagrange identity on `Fin 4`. -/
lemma lagrange_fin4 (a b : Fin 4 → ℝ) :
    (∑ i : Fin 4, (a i) ^ 2) * (∑ i : Fin 4, (b i) ^ 2) - (a ⬝ᵥ b) ^ 2 =
      (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
      (a 0 * b 3 - a 3 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 +
      (a 1 * b 3 - a 3 * b 1) ^ 2 + (a 2 * b 3 - a 3 * b 2) ^ 2 := by
  simp only [Fin.sum_univ_four, dotProduct]
  ring

lemma isSkew4_eq_skewFromXY {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSkew4 A) :
    A = skewFromXY (skewX A) (skewY A) := by
  ext i j
  have hd0 := isSkew4_diag_zero hA 0
  have hd1 := isSkew4_diag_zero hA 1
  have hd2 := isSkew4_diag_zero hA 2
  have hd3 := isSkew4_diag_zero hA 3
  have h10 := isSkew4_entry_neg hA 0 1
  have h20 := isSkew4_entry_neg hA 0 2
  have h30 := isSkew4_entry_neg hA 0 3
  have h21 := isSkew4_entry_neg hA 1 2
  have h31 := isSkew4_entry_neg hA 1 3
  have h32 := isSkew4_entry_neg hA 2 3
  fin_cases i <;> fin_cases j <;>
    (simp [skewFromXY, skewX, skewY]; linarith)

lemma hodgeDual_involutive {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSkew4 A) :
    hodgeDual (hodgeDual A) = A := by
  rw [isSkew4_eq_skewFromXY hA]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hodgeDual, skewFromXY]

lemma hodgeDual_skewFromXY (X Y : Fin 3 → ℝ) :
    hodgeDual (skewFromXY X Y) = skewFromXY X (-Y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hodgeDual, skewFromXY] <;> ring

lemma pfaffian_eq_sq_sub (A : Matrix (Fin 4) (Fin 4) ℝ) :
    pfaffian A = (∑ a : Fin 3, (skewX A a) ^ 2) - (∑ a : Fin 3, (skewY A a) ^ 2) := by
  simp [pfaffian, skewX, skewY, Fin.sum_univ_three]; ring

/-- Self-dual quaternionic matrix `K_+ = skewFromXY X 0` satisfies `K_+ᵀ * K_+ = ‖X‖² I`. -/
lemma skewFromXY_selfDual_mul (X : Fin 3 → ℝ) :
    (skewFromXY X 0)ᵀ * skewFromXY X 0 = (∑ a : Fin 3, (X a) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewFromXY, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

/-- Anti-self-dual quaternionic matrix `K_- = skewFromXY 0 Y` satisfies `K_-ᵀ * K_- = ‖Y‖² I`. -/
lemma skewFromXY_antiSelfDual_mul (Y : Fin 3 → ℝ) :
    (skewFromXY 0 Y)ᵀ * skewFromXY 0 Y = (∑ a : Fin 3, (Y a) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewFromXY, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

/-- Self-dual and anti-self-dual skew matrices commute: `K_+ * K_- = K_- * K_+`. -/
lemma skewFromXY_comm (X Y : Fin 3 → ℝ) :
    skewFromXY X 0 * skewFromXY 0 Y = skewFromXY 0 Y * skewFromXY X 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewFromXY, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma skewFromXY_add (X Y : Fin 3 → ℝ) :
    skewFromXY X Y = skewFromXY X 0 + skewFromXY 0 Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewFromXY] <;> ring

/-- Exact Frobenius squared norm `∑_{i,j} K_{ij}² = 4 (‖X_K‖² + ‖Y_K‖²)`. -/
lemma skew_frobenius_sq {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkew4 K) :
    ∑ i : Fin 4, ∑ j : Fin 4, (K i j) ^ 2 =
      4 * ((∑ a : Fin 3, (skewX K a) ^ 2) + (∑ a : Fin 3, (skewY K a) ^ 2)) := by
  conv_lhs => rw [isSkew4_eq_skewFromXY hK]
  simp [skewFromXY, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

/-- Operator norm bound for any real `4 × 4` skew matrix:
    `‖K v‖₂ ≤ (‖X_K‖ + ‖Y_K‖) ‖v‖₂`. -/
lemma skew_mulVec_normSq_le {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkew4 K) (v : Fin 4 → ℝ) :
    (∑ i : Fin 4, (K.mulVec v i) ^ 2) ≤
      (Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2) +
        Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2)) ^ 2 *
      (∑ i : Fin 4, (v i) ^ 2) := by
  set x2 := ∑ a : Fin 3, (skewX K a) ^ 2
  set y2 := ∑ a : Fin 3, (skewY K a) ^ 2
  set Kp := skewFromXY (skewX K) 0
  set Km := skewFromXY 0 (skewY K)
  have hKeq : K = Kp + Km := by rw [isSkew4_eq_skewFromXY hK, skewFromXY_add]
  have hKp_sq : ∑ i : Fin 4, (Kp.mulVec v i) ^ 2 = x2 * ∑ i : Fin 4, (v i) ^ 2 := by
    have h1 : ∑ i : Fin 4, (Kp.mulVec v i) ^ 2 = (Kp.mulVec v) ⬝ᵥ (Kp.mulVec v) := by
      simp [dotProduct, sq]
    rw [h1, dotProduct_mulVec_self_transpose, skewFromXY_selfDual_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp [x2, dotProduct, sq]
  have hKm_sq : ∑ i : Fin 4, (Km.mulVec v i) ^ 2 = y2 * ∑ i : Fin 4, (v i) ^ 2 := by
    have h1 : ∑ i : Fin 4, (Km.mulVec v i) ^ 2 = (Km.mulVec v) ⬝ᵥ (Km.mulVec v) := by
      simp [dotProduct, sq]
    rw [h1, dotProduct_mulVec_self_transpose, skewFromXY_antiSelfDual_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp [y2, dotProduct, sq]
  have hexp : ∑ i : Fin 4, (K.mulVec v i) ^ 2 =
      (∑ i : Fin 4, (Kp.mulVec v i) ^ 2) + (∑ i : Fin 4, (Km.mulVec v i) ^ 2) +
      2 * ∑ i : Fin 4, Kp.mulVec v i * Km.mulVec v i := by
    rw [hKeq]
    simp only [Matrix.add_mulVec, Pi.add_apply]
    calc ∑ i : Fin 4, (Kp.mulVec v i + Km.mulVec v i) ^ 2
        = ∑ i : Fin 4, ((Kp.mulVec v i) ^ 2 + (Km.mulVec v i) ^ 2 +
            2 * (Kp.mulVec v i * Km.mulVec v i)) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs : (∑ i : Fin 4, Kp.mulVec v i * Km.mulVec v i) ^ 2 ≤
      (∑ i : Fin 4, (Kp.mulVec v i) ^ 2) * (∑ i : Fin 4, (Km.mulVec v i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Kp.mulVec v) (Km.mulVec v)
  have hx2_nn : 0 ≤ x2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy2_nn : 0 ≤ y2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv_nn : 0 ≤ ∑ i : Fin 4, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcross : ∑ i : Fin 4, Kp.mulVec v i * Km.mulVec v i ≤
      Real.sqrt x2 * Real.sqrt y2 * ∑ i : Fin 4, (v i) ^ 2 := by
    have hrhs_nn : 0 ≤ Real.sqrt x2 * Real.sqrt y2 * ∑ i : Fin 4, (v i) ^ 2 := by positivity
    rw [hKp_sq, hKm_sq] at hcs
    have hsq_eq : (Real.sqrt x2 * Real.sqrt y2 * ∑ i : Fin 4, (v i) ^ 2) ^ 2 =
        x2 * (∑ i : Fin 4, (v i) ^ 2) * (y2 * (∑ i : Fin 4, (v i) ^ 2)) := by
      have hx : Real.sqrt x2 ^ 2 = x2 := Real.sq_sqrt hx2_nn
      have hy : Real.sqrt y2 ^ 2 = y2 := Real.sq_sqrt hy2_nn
      ring_nf; rw [hx, hy]; ring
    nlinarith [sq_nonneg ((∑ i : Fin 4, Kp.mulVec v i * Km.mulVec v i) -
      Real.sqrt x2 * Real.sqrt y2 * ∑ i : Fin 4, (v i) ^ 2)]
  rw [hexp, hKp_sq, hKm_sq]
  have hx : Real.sqrt x2 ^ 2 = x2 := Real.sq_sqrt hx2_nn
  have hy : Real.sqrt y2 ^ 2 = y2 := Real.sq_sqrt hy2_nn
  have hexpand_rhs : (Real.sqrt x2 + Real.sqrt y2) ^ 2 = x2 + y2 + 2 * (Real.sqrt x2 * Real.sqrt y2) := by
    ring_nf; rw [hx, hy]
  rw [hexpand_rhs]
  nlinarith

def skewFromXYG (X Y : Fin 3 → ℤ) : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) := fun i j =>
  (0, match i.1, j.1 with
    | 0, 1 => X 0 + Y 0
    | 0, 2 => X 1 + Y 1
    | 0, 3 => X 2 + Y 2
    | 1, 0 => -(X 0 + Y 0)
    | 1, 2 => X 2 - Y 2
    | 1, 3 => -(X 1 - Y 1)
    | 2, 0 => -(X 1 + Y 1)
    | 2, 1 => -(X 2 - Y 2)
    | 2, 3 => X 0 - Y 0
    | 3, 0 => -(X 2 + Y 2)
    | 3, 1 => X 1 - Y 1
    | 3, 2 => -(X 0 - Y 0)
    | _, _ => 0)

lemma skewFromXYG_map (X Y : Fin 3 → ℤ) :
    (skewFromXYG X Y).map gToC =
      Complex.I • (skewFromXY (fun k => (X k : ℝ)) (fun k => (Y k : ℝ))).map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewFromXYG, skewFromXY, gToC] <;> ring

/-- Exact Bell-basis images of the single-site Pauli matrices `σ_a ⊗ I` and `I ⊗ σ_a`. -/
lemma bellU_conj_pauli_left_right :
    (bellUᴴ * twoQubitKron (pauli 0) 1 * bellU =
      Complex.I • (skewFromXY 0 ![0, 1, 0]).map Complex.ofReal) ∧
    (bellUᴴ * twoQubitKron (pauli 1) 1 * bellU =
      Complex.I • (skewFromXY 0 ![0, 0, 1]).map Complex.ofReal) ∧
    (bellUᴴ * twoQubitKron (pauli 2) 1 * bellU =
      Complex.I • (skewFromXY 0 ![1, 0, 0]).map Complex.ofReal) ∧
    (bellUᴴ * twoQubitKron 1 (pauli 0) * bellU =
      Complex.I • (skewFromXY ![0, 1, 0] 0).map Complex.ofReal) ∧
    (bellUᴴ * twoQubitKron 1 (pauli 1) * bellU =
      Complex.I • (skewFromXY ![0, 0, -1] 0).map Complex.ofReal) ∧
    (bellUᴴ * twoQubitKron 1 (pauli 2) * bellU =
      Complex.I • (skewFromXY ![1, 0, 0] 0).map Complex.ofReal) := by
  have hG :
      (∀ p j, gMatMul22 (kronG (pauliG 0) oneG2) bellUIntG p j = gMatMul4 bellUIntG (skewFromXYG 0 ![0, 1, 0]) p j) ∧
      (∀ p j, gMatMul22 (kronG (pauliG 1) oneG2) bellUIntG p j = gMatMul4 bellUIntG (skewFromXYG 0 ![0, 0, 1]) p j) ∧
      (∀ p j, gMatMul22 (kronG (pauliG 2) oneG2) bellUIntG p j = gMatMul4 bellUIntG (skewFromXYG 0 ![1, 0, 0]) p j) ∧
      (∀ p j, gMatMul22 (kronG oneG2 (pauliG 0)) bellUIntG p j = gMatMul4 bellUIntG (skewFromXYG ![0, 1, 0] 0) p j) ∧
      (∀ p j, gMatMul22 (kronG oneG2 (pauliG 1)) bellUIntG p j = gMatMul4 bellUIntG (skewFromXYG ![0, 0, -1] 0) p j) ∧
      (∀ p j, gMatMul22 (kronG oneG2 (pauliG 2)) bellUIntG p j = gMatMul4 bellUIntG (skewFromXYG ![1, 0, 0] 0) p j) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro ⟨p1, p2⟩ j; fin_cases p1 <;> fin_cases p2 <;> fin_cases j <;> rfl)
  have hcast : ∀ (X Y : Fin 3 → ℤ) (Xr Yr : Fin 3 → ℝ),
      (∀ k, (X k : ℝ) = Xr k) → (∀ k, (Y k : ℝ) = Yr k) →
      (skewFromXYG X Y).map gToC = Complex.I • (skewFromXY Xr Yr).map Complex.ofReal := by
    intro X Y Xr Yr hX hY
    rw [skewFromXYG_map, show (fun k => (X k : ℝ)) = Xr from funext hX,
      show (fun k => (Y k : ℝ)) = Yr from funext hY]
  have hstep : ∀ (A B : Matrix (Fin 2) (Fin 2) (ℤ × ℤ)) (X Y : Fin 3 → ℤ) (Xr Yr : Fin 3 → ℝ),
      (∀ p j, gMatMul22 (kronG A B) bellUIntG p j = gMatMul4 bellUIntG (skewFromXYG X Y) p j) →
      (∀ k, (X k : ℝ) = Xr k) → (∀ k, (Y k : ℝ) = Yr k) →
      bellUᴴ * twoQubitKron (A.map gToC) (B.map gToC) * bellU =
        Complex.I • (skewFromXY Xr Yr).map Complex.ofReal := by
    intro A B X Y Xr Yr hEq hX hY
    refine bellU_conj_of_intertwine _ _ ?_
    have hm : gMatMul22 (kronG A B) bellUIntG = gMatMul4 bellUIntG (skewFromXYG X Y) :=
      funext fun p => funext fun j => hEq p j
    have h := congrArg (Matrix.map · gToC) hm
    rw [gToC_matMul22, gToC_matMul4, kronG_map, hcast X Y Xr Yr hX hY] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [pauliG_map, oneG2_map] using
      hstep (pauliG 0) oneG2 0 ![0, 1, 0] 0 ![0, 1, 0] hG.1
        (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp)
  · simpa [pauliG_map, oneG2_map] using
      hstep (pauliG 1) oneG2 0 ![0, 0, 1] 0 ![0, 0, 1] hG.2.1
        (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp)
  · simpa [pauliG_map, oneG2_map] using
      hstep (pauliG 2) oneG2 0 ![1, 0, 0] 0 ![1, 0, 0] hG.2.2.1
        (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp)
  · simpa [pauliG_map, oneG2_map] using
      hstep oneG2 (pauliG 0) ![0, 1, 0] 0 ![0, 1, 0] 0 hG.2.2.2.1
        (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp)
  · simpa [pauliG_map, oneG2_map] using
      hstep oneG2 (pauliG 1) ![0, 0, -1] 0 ![0, 0, -1] 0 hG.2.2.2.2.1
        (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp)
  · simpa [pauliG_map, oneG2_map] using
      hstep oneG2 (pauliG 2) ![1, 0, 0] 0 ![1, 0, 0] 0 hG.2.2.2.2.2
        (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp)

/-- Exact Bell-basis decomposition `bellUᴴ * pauliState a b (diagonal t) * bellU = D + i A`
    (Equation `(3)` of the proof). -/
lemma bellU_conj_pauliState_diag (a b t : Fin 3 → ℝ) :
    bellUᴴ * pauliState a b (Matrix.diagonal t) * bellU =
      Matrix.diagonal (fun s : Fin 4 => (((1 + ∑ k : Fin 3, bellSign s k * t k) / 4 : ℝ) : ℂ)) +
      Complex.I •
        (skewFromXY ![b 2 / 4, b 0 / 4, -b 1 / 4] ![a 2 / 4, a 0 / 4, a 1 / 4]).map Complex.ofReal := by
  have hU1 := bellU_unitary.1
  have hD := bellU_conj_pauli_diag
  have hLR := bellU_conj_pauli_left_right
  have h4 : bellUᴴ * ((4 : ℂ) • pauliState a b (Matrix.diagonal t)) * bellU =
      (4 : ℂ) • (bellUᴴ * pauliState a b (Matrix.diagonal t) * bellU) := by
    simp [Matrix.mul_smul, Matrix.smul_mul]
  apply smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0)
  dsimp only
  rw [← h4]
  have hps : (4 : ℂ) • pauliState a b (Matrix.diagonal t) =
      1 + (∑ i : Fin 3, (a i : ℂ) • twoQubitKron (pauli i) 1) +
        (∑ j : Fin 3, (b j : ℂ) • twoQubitKron 1 (pauli j)) +
        (∑ i : Fin 3, (t i : ℂ) • twoQubitKron (pauli i) (pauli i)) := by
    unfold pauliState
    rw [smul_smul]
    have h41 : (4 : ℂ) * ((1 : ℂ) / 4) = 1 := by norm_num
    rw [h41, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ j : Fin 3, ((Matrix.diagonal t i j : ℝ) : ℂ) • twoQubitKron (pauli i) (pauli j)
        = ∑ j : Fin 3, if j = i then (t i : ℂ) • twoQubitKron (pauli i) (pauli i) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp [Matrix.diagonal]
          · have hij : i ≠ j := Ne.symm hji; simp [Matrix.diagonal, hij, hji]
      _ = (t i : ℂ) • twoQubitKron (pauli i) (pauli i) := by simp
  rw [hps]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU1,
    Matrix.mul_smul, Matrix.smul_mul, Fin.sum_univ_three]
  rw [hLR.1, hLR.2.1, hLR.2.2.1, hLR.2.2.2.1, hLR.2.2.2.2.1, hLR.2.2.2.2.2,
    hD 0, hD 1, hD 2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bellSign, skewFromXY, Matrix.diagonal] <;> ring

/-- Exact Hodge-dual scaling identity for the rounded skew matrix:
    `A_* = m • A + d • (*A)` when `X_{A_*} = h_r • X_A` and `Y_{A_*} = h_l • Y_A`. -/
lemma skewFromXY_scale_eq_hodge (X Y : Fin 3 → ℝ) (hr hl : ℝ) :
    skewFromXY (hr • X) (hl • Y) =
      ((hr + hl) / 2) • skewFromXY X Y + ((hr - hl) / 2) • hodgeDual (skewFromXY X Y) := by
  rw [hodgeDual_skewFromXY]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewFromXY] <;> ring

lemma skewFromXY_selfDual_antiSelfDual_trace (X Y : Fin 3 → ℝ) :
    ((skewFromXY X 0)ᵀ * skewFromXY 0 Y).trace = 0 := by
  simp [skewFromXY, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]; ring

/-- Exact complex quadratic form of `diag(g) + i L` on `w = u + i v ∈ ℂ^4`. -/
lemma bell_diag_skew_quad (g : Fin 4 → ℝ) {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : IsSkew4 L)
    (w : Fin 4 → ℂ) :
    star w ⬝ᵥ (Matrix.diagonal (fun i => (g i : ℂ)) + Complex.I • L.map Complex.ofReal).mulVec w =
      (((∑ i : Fin 4, g i * ((w i).re ^ 2 + (w i).im ^ 2)) +
        2 * ((fun i => (w i).im) ⬝ᵥ L.mulVec (fun i => (w i).re)) : ℝ) : ℂ) := by
  let u : Fin 4 → ℝ := fun i => (w i).re
  let v : Fin 4 → ℝ := fun i => (w i).im
  have hw : ∀ i : Fin 4, w i = (u i : ℂ) + (v i : ℂ) * Complex.I :=
    fun i => (Complex.re_add_im (w i)).symm
  have h1 : star w ⬝ᵥ (Matrix.diagonal (fun i => (g i : ℂ))).mulVec w =
      ((∑ i : Fin 4, g i * ((u i) ^ 2 + (v i) ^ 2) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, sq]; ring
    · simp [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, sq]; ring
  have h2 : star w ⬝ᵥ (Complex.I • L.map Complex.ofReal).mulVec w =
      ((2 * (v ⬝ᵥ L.mulVec u) : ℝ) : ℂ) := by
    have hpair := dotProduct_mulVec_skew hL u v
    have hq_u := dotProduct_mulVec_skew_self hL u
    have hq_v := dotProduct_mulVec_skew_self hL v
    have hterm_c : ∀ i j : Fin 4,
        star (w i) * ((L i j : ℝ) : ℂ) * w j =
        (((u i * (L i j * u j) + v i * (L i j * v j)) : ℝ) : ℂ) +
        Complex.I * (((u i * (L i j * v j) - v i * (L i j * u j)) : ℝ) : ℂ) := by
      intro i j; rw [hw i, hw j]
      apply Complex.ext
      · simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      · simp [Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have hexp : star w ⬝ᵥ (L.map Complex.ofReal).mulVec w =
        (((u ⬝ᵥ L.mulVec u) + (v ⬝ᵥ L.mulVec v) : ℝ) : ℂ) +
        Complex.I * (((u ⬝ᵥ L.mulVec v) - (v ⬝ᵥ L.mulVec u) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum]
      have hrew : ∀ i j : Fin 4, star (w i) * (((L i j : ℝ) : ℂ) * w j) =
          (((u i * (L i j * u j) + v i * (L i j * v j)) : ℝ) : ℂ) +
          Complex.I * (((u i * (L i j * v j) - v i * (L i j * u j)) : ℝ) : ℂ) := fun i j => by
        rw [← mul_assoc, hterm_c i j]
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · simp only [Complex.ofReal_add, Complex.ofReal_sum, Finset.sum_add_distrib]
        congr 1 <;> (refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum, Complex.ofReal_sum])
      · congr 1
        simp only [Complex.ofReal_sub, Complex.ofReal_sum, Finset.sum_sub_distrib]
        congr 1 <;> (refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum, Complex.ofReal_sum])
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hexp, hq_u, hq_v, hpair]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.add_re, Complex.mul_im]; ring
    · simp [Complex.mul_im, Complex.add_im, Complex.mul_re]
  rw [Matrix.add_mulVec, dotProduct_add, h1, h2]
  simp [u, v]

/-- Existence of a real unit vector `u ∈ ℝ^4` attaining the exact operator norm
    `‖K u‖₂ = ‖X_K‖ + ‖Y_K‖` of any real `4 × 4` skew matrix `K`. -/
lemma skew_exists_unit_attaining_norm {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkew4 K) :
    ∃ u : Fin 4 → ℝ, (∑ i : Fin 4, (u i) ^ 2) = 1 ∧
      (∑ i : Fin 4, (K.mulVec u i) ^ 2) =
        (Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2) +
          Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2)) ^ 2 := by
  set x2 := ∑ a : Fin 3, (skewX K a) ^ 2
  set y2 := ∑ a : Fin 3, (skewY K a) ^ 2
  set x := Real.sqrt x2
  set y := Real.sqrt y2
  set Kp := skewFromXY (skewX K) 0
  set Km := skewFromXY 0 (skewY K)
  have hx2_nn : 0 ≤ x2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy2_nn : 0 ≤ y2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hKeq : K = Kp + Km := by rw [isSkew4_eq_skewFromXY hK, skewFromXY_add]
  have hKp_norm : ∀ v : Fin 4 → ℝ, ∑ i : Fin 4, (Kp.mulVec v i) ^ 2 = x2 * ∑ i : Fin 4, (v i) ^ 2 := by
    intro v
    have h1 : ∑ i : Fin 4, (Kp.mulVec v i) ^ 2 = (Kp.mulVec v) ⬝ᵥ (Kp.mulVec v) := by simp [dotProduct, sq]
    rw [h1, dotProduct_mulVec_self_transpose, skewFromXY_selfDual_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]; simp [x2, dotProduct, sq]
  have hKm_norm : ∀ v : Fin 4 → ℝ, ∑ i : Fin 4, (Km.mulVec v i) ^ 2 = y2 * ∑ i : Fin 4, (v i) ^ 2 := by
    intro v
    have h1 : ∑ i : Fin 4, (Km.mulVec v i) ^ 2 = (Km.mulVec v) ⬝ᵥ (Km.mulVec v) := by simp [dotProduct, sq]
    rw [h1, dotProduct_mulVec_self_transpose, skewFromXY_antiSelfDual_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]; simp [y2, dotProduct, sq]
  by_cases hxy0 : x = 0 ∨ y = 0
  · refine ⟨![1, 0, 0, 0], by simp [Fin.sum_univ_four], ?_⟩
    rcases hxy0 with hx0 | hy0
    · have hx20 : x2 = 0 := by have := congrArg (· ^ 2) hx0; simpa [x, Real.sq_sqrt hx2_nn] using this
      have hKp0 : Kp.mulVec ![1, 0, 0, 0] = 0 := by
        funext i
        have h := hKp_norm ![1, 0, 0, 0]; rw [hx20, zero_mul] at h
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ i))
      rw [hKeq, Matrix.add_mulVec, hKp0, zero_add, hKm_norm, hx0, zero_add]
      simp [Fin.sum_univ_four, y, Real.sq_sqrt hy2_nn]
    · have hy20 : y2 = 0 := by have := congrArg (· ^ 2) hy0; simpa [y, Real.sq_sqrt hy2_nn] using this
      have hKm0 : Km.mulVec ![1, 0, 0, 0] = 0 := by
        funext i
        have h := hKm_norm ![1, 0, 0, 0]; rw [hy20, zero_mul] at h
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ i))
      rw [hKeq, Matrix.add_mulVec, hKm0, add_zero, hKp_norm, hy0, add_zero]
      simp [Fin.sum_univ_four, x, Real.sq_sqrt hx2_nn]
  · push Not at hxy0
    have hx_pos : 0 < x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hxy0.1)
    have hy_pos : 0 < y := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hxy0.2)
    let M : Matrix (Fin 4) (Fin 4) ℝ := (x * y)⁻¹ • (Kpᵀ * Km)
    have hM_sq : M * M = 1 := by
      have hKp_sk : Kpᵀ = -Kp := by ext i j; fin_cases i <;> fin_cases j <;> simp [Kp, skewFromXY]
      have hKm_sk : Kmᵀ = -Km := by ext i j; fin_cases i <;> fin_cases j <;> simp [Km, skewFromXY]
      have hprod : (Kpᵀ * Km) * (Kpᵀ * Km) = (x2 * y2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
        have hcomm : Km * Kp = Kp * Km := (skewFromXY_comm (skewX K) (skewY K)).symm
        have hstep : (Kp * Kp) * (Km * Km) = (Kpᵀ * Kp) * (Kmᵀ * Km) := by
          rw [hKp_sk, hKm_sk]; simp [Matrix.mul_assoc]
        calc (Kpᵀ * Km) * (Kpᵀ * Km)
            = (-Kp * Km) * (-Kp * Km) := by rw [hKp_sk]
          _ = Kp * (Km * Kp) * Km := by simp [Matrix.mul_assoc]
          _ = Kp * (Kp * Km) * Km := by rw [hcomm]
          _ = (Kp * Kp) * (Km * Km) := by simp [Matrix.mul_assoc]
          _ = (Kpᵀ * Kp) * (Kmᵀ * Km) := hstep
          _ = (x2 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * (y2 • 1) := by
              rw [skewFromXY_selfDual_mul, skewFromXY_antiSelfDual_mul]
          _ = (x2 * y2) • 1 := by
              rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      dsimp only [M]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod, smul_smul]
      have hxy_sq : (x * y) ^ 2 = x2 * y2 := by rw [mul_pow, Real.sq_sqrt hx2_nn, Real.sq_sqrt hy2_nn]
      have hne : x * y ≠ 0 := by positivity
      have h1 : (x * y)⁻¹ * (x * y)⁻¹ * (x2 * y2) = 1 := by rw [← hxy_sq]; field_simp [hne]
      rw [h1, one_smul]
    have htr : ((1 : Matrix (Fin 4) (Fin 4) ℝ) + M).trace = 4 := by
      rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]
      dsimp only [M]
      rw [Matrix.trace_smul, skewFromXY_selfDual_antiSelfDual_trace]
      norm_num
    have hne_zero : (1 : Matrix (Fin 4) (Fin 4) ℝ) + M ≠ 0 := by
      intro h0; rw [h0, Matrix.trace_zero] at htr; norm_num at htr
    have hex_col : ∃ k : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℝ) + M).mulVec (Pi.single k 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne_zero
      ext i k
      have hk := congrFun (hall k) i
      simpa [Matrix.mulVec_single] using hk
    obtain ⟨k, hk⟩ := hex_col
    set v0 := ((1 : Matrix (Fin 4) (Fin 4) ℝ) + M).mulVec (Pi.single k 1)
    have hv0_pos : 0 < ∑ i : Fin 4, (v0 i) ^ 2 := by
      have hnn : 0 ≤ ∑ i : Fin 4, (v0 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine lt_of_le_of_ne hnn (fun h0 => hk ?_)
      funext i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0.symm i (Finset.mem_univ i))
    have hMv0 : M.mulVec v0 = v0 := by
      dsimp only [v0]
      rw [Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.mul_one, hM_sq, add_comm]
    let r := Real.sqrt (∑ i : Fin 4, (v0 i) ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv0_pos
    let u : Fin 4 → ℝ := fun i => v0 i / r
    have hu_norm : ∑ i : Fin 4, (u i) ^ 2 = 1 := by
      dsimp only [u]
      have h1 : ∑ i : Fin 4, (v0 i / r) ^ 2 = (∑ i : Fin 4, (v0 i) ^ 2) / r ^ 2 := by
        simp_rw [div_pow, ← Finset.sum_div]
      rw [h1, Real.sq_sqrt hv0_pos.le, div_self hv0_pos.ne']
    have hMu : M.mulVec u = u := by
      have hu_eq : u = r⁻¹ • v0 := by funext i; simp [u, div_eq_inv_mul]
      rw [hu_eq, Matrix.mulVec_smul, hMv0]
    have hcross : (Kp.mulVec u) ⬝ᵥ (Km.mulVec u) = x * y := by
      have h1 : (Kp.mulVec u) ⬝ᵥ (Km.mulVec u) = u ⬝ᵥ (Kpᵀ * Km).mulVec u := by
        rw [← Matrix.mulVec_mulVec]
        set w := Km.mulVec u
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : (Kpᵀ * Km).mulVec u = (x * y) • M.mulVec u := by
        dsimp only [M]
        rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      rw [h1, h2, hMu, dotProduct_smul, smul_eq_mul]
      have hu_dot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu_norm
      rw [hu_dot, mul_one]
    refine ⟨u, hu_norm, ?_⟩
    have hexp : ∑ i : Fin 4, (K.mulVec u i) ^ 2 =
        (∑ i : Fin 4, (Kp.mulVec u i) ^ 2) + (∑ i : Fin 4, (Km.mulVec u i) ^ 2) +
        2 * ((Kp.mulVec u) ⬝ᵥ (Km.mulVec u)) := by
      rw [hKeq]
      simp only [Matrix.add_mulVec, Pi.add_apply, dotProduct]
      calc ∑ i : Fin 4, (Kp.mulVec u i + Km.mulVec u i) ^ 2
          = ∑ i : Fin 4, ((Kp.mulVec u i) ^ 2 + (Km.mulVec u i) ^ 2 +
              2 * (Kp.mulVec u i * Km.mulVec u i)) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hKp_norm, hKm_norm, hu_norm, mul_one, mul_one, hcross]
    have hx : x ^ 2 = x2 := Real.sq_sqrt hx2_nn
    have hy : y ^ 2 = y2 := Real.sq_sqrt hy2_nn
    ring_nf; rw [hx, hy]; ring

/-- Exact PSD characterization of `I + i K ≥ 0` for real `4 × 4` skew `K`:
    if `1 + i K` is positive semidefinite on `ℂ^4`, then `‖X_K‖ + ‖Y_K‖ ≤ 1`. -/
lemma skew_norm_le_one_of_posSemidef {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsSkew4 K)
    (hpsd : ((1 : Matrix (Fin 4) (Fin 4) ℂ) + Complex.I • K.map Complex.ofReal).PosSemidef) :
    Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2) +
      Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2) ≤ 1 := by
  set nrm := Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2) +
    Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2)
  by_cases hn0 : nrm = 0
  · linarith
  have hn_pos : 0 < nrm := lt_of_le_of_ne (by positivity) (Ne.symm hn0)
  obtain ⟨u, hu1, hKu⟩ := skew_exists_unit_attaining_norm hK
  let v : Fin 4 → ℝ := fun i => -(K.mulVec u i) / nrm
  let w : Fin 4 → ℂ := fun i => (u i : ℂ) + (v i : ℂ) * Complex.I
  have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 w
  have h1_diag : (1 : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.diagonal (fun _ : Fin 4 => ((1 : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, hij]
  rw [h1_diag, bell_diag_skew_quad (fun _ => 1) hK w] at hge
  have hge_re : 0 ≤ (∑ i : Fin 4, (1 : ℝ) * ((w i).re ^ 2 + (w i).im ^ 2)) +
      2 * ((fun i => (w i).im) ⬝ᵥ K.mulVec (fun i => (w i).re)) := by
    have h := (Complex.le_def.mp hge).1
    rw [Complex.zero_re, Complex.ofReal_re] at h
    exact h
  have hw_re : ∀ i : Fin 4, (w i).re = u i := fun i => by simp [w]
  have hw_im : ∀ i : Fin 4, (w i).im = v i := fun i => by simp [w]
  have hw_re_f : (fun i => (w i).re) = u := funext hw_re
  have hw_im_f : (fun i => (w i).im) = v := funext hw_im
  simp_rw [hw_re, hw_im] at hge_re
  have hv_norm : ∑ i : Fin 4, (v i) ^ 2 = 1 := by
    dsimp only [v]
    have h1 : ∑ i : Fin 4, (-(K.mulVec u i) / nrm) ^ 2 =
        (∑ i : Fin 4, (K.mulVec u i) ^ 2) / nrm ^ 2 := by
      simp_rw [neg_div, neg_sq, div_pow, ← Finset.sum_div]
    rw [h1, hKu, div_self (pow_ne_zero 2 hn_pos.ne')]
  have hcross : v ⬝ᵥ K.mulVec u = -nrm := by
    simp only [dotProduct, v]
    have h1 : ∑ i : Fin 4, (-(K.mulVec u i) / nrm) * K.mulVec u i =
        -(∑ i : Fin 4, (K.mulVec u i) ^ 2) / nrm := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hKu, neg_div, sq, mul_div_cancel_right₀ _ hn_pos.ne']
  have hsum_uv : ∑ i : Fin 4, (1 : ℝ) * ((u i) ^ 2 + (v i) ^ 2) = 2 := by
    simp only [one_mul, Finset.sum_add_distrib, hu1, hv_norm]; norm_num
  rw [hsum_uv, hcross] at hge_re
  linarith

/-- Positive semidefiniteness `D + i A ≥ 0` with `D = diag(p)` (`p_i > 0`) implies
    `‖X_K‖ + ‖Y_K‖ ≤ 1` for `K = D^{-1/2} A D^{-1/2}`, hence `|pf(A)| ≤ √(p₀ p₁ p₂ p₃)`. -/
lemma bell_psd_scaled_norm_and_pfaffian {p : Fin 4 → ℝ} (hp : ∀ i : Fin 4, 0 < p i)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSkew4 A)
    (hpsd : (Matrix.diagonal (fun i => (p i : ℂ)) +
      Complex.I • A.map Complex.ofReal).PosSemidef) :
    let K : Matrix (Fin 4) (Fin 4) ℝ := fun i j => A i j / (Real.sqrt (p i) * Real.sqrt (p j))
    IsSkew4 K ∧
    Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2) +
      Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2) ≤ 1 ∧
    |pfaffian A| ≤ Real.sqrt (p 0 * p 1 * p 2 * p 3) := by
  dsimp only
  let K : Matrix (Fin 4) (Fin 4) ℝ := fun i j => A i j / (Real.sqrt (p i) * Real.sqrt (p j))
  have hK_sk : IsSkew4 K := by
    ext i j
    change A j i / (Real.sqrt (p j) * Real.sqrt (p i)) = -(A i j / (Real.sqrt (p i) * Real.sqrt (p j)))
    rw [isSkew4_entry_neg hA i j, mul_comm (Real.sqrt (p j)), neg_div]
  have hK_psd : ((1 : Matrix (Fin 4) (Fin 4) ℂ) + Complex.I • K.map Complex.ofReal).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · change ((1 : Matrix (Fin 4) (Fin 4) ℂ) + Complex.I • K.map Complex.ofReal)ᴴ = _
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul]
      congr 1
      ext i j
      simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, smul_eq_mul,
        Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      rw [isSkew4_entry_neg hK_sk i j]; simp
    · let y : Fin 4 → ℂ := fun i => x i / ((Real.sqrt (p i) : ℝ) : ℂ)
      have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 y
      have h1_diag : (1 : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.diagonal (fun _ : Fin 4 => ((1 : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, hij]
      rw [h1_diag, bell_diag_skew_quad (fun _ => 1) hK_sk x]
      rw [bell_diag_skew_quad p hA y] at hge
      have hy_re : ∀ i : Fin 4, (y i).re = (x i).re / Real.sqrt (p i) := by
        intro i; simp [y, Complex.div_ofReal_re]
      have hy_im : ∀ i : Fin 4, (y i).im = (x i).im / Real.sqrt (p i) := by
        intro i; simp [y, Complex.div_ofReal_im]
      have hreal_eq :
          (∑ i : Fin 4, (1 : ℝ) * ((x i).re ^ 2 + (x i).im ^ 2)) +
            2 * ((fun i => (x i).im) ⬝ᵥ K.mulVec (fun i => (x i).re)) =
          (∑ i : Fin 4, p i * ((y i).re ^ 2 + (y i).im ^ 2)) +
            2 * ((fun i => (y i).im) ⬝ᵥ A.mulVec (fun i => (y i).re)) := by
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [hy_re i, hy_im i, div_pow, div_pow, Real.sq_sqrt (hp i).le]
          have hpi : p i ≠ 0 := (hp i).ne'
          field_simp [hpi]
        · congr 1
          simp only [dotProduct, Matrix.mulVec, hy_re, hy_im, K]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      rw [hreal_eq]
      exact hge
  have hnorm := skew_norm_le_one_of_posSemidef hK_sk hK_psd
  refine ⟨hK_sk, hnorm, ?_⟩
  have hpf_K : |pfaffian K| ≤ 1 := by
    rw [pfaffian_eq_sq_sub]
    set x := Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2)
    set y := Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2)
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
    have hx2 : ∑ a : Fin 3, (skewX K a) ^ 2 = x ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hy2 : ∑ a : Fin 3, (skewY K a) ^ 2 = y ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    rw [hx2, hy2, abs_le]
    constructor <;> nlinarith
  have hpf_rel : pfaffian A = Real.sqrt (p 0 * p 1 * p 2 * p 3) * pfaffian K := by
    have h01 : 0 ≤ p 0 * p 1 := mul_nonneg (hp 0).le (hp 1).le
    have h012 : 0 ≤ p 0 * p 1 * p 2 := mul_nonneg h01 (hp 2).le
    have hprod_sq : Real.sqrt (p 0 * p 1 * p 2 * p 3) =
        Real.sqrt (p 0) * Real.sqrt (p 1) * Real.sqrt (p 2) * Real.sqrt (p 3) := by
      rw [Real.sqrt_mul h012, Real.sqrt_mul h01, Real.sqrt_mul (hp 0).le]
    rw [hprod_sq]
    simp only [pfaffian, K]
    have h0 : Real.sqrt (p 0) ≠ 0 := (Real.sqrt_pos.mpr (hp 0)).ne'
    have h1 : Real.sqrt (p 1) ≠ 0 := (Real.sqrt_pos.mpr (hp 1)).ne'
    have h2 : Real.sqrt (p 2) ≠ 0 := (Real.sqrt_pos.mpr (hp 2)).ne'
    have h3 : Real.sqrt (p 3) ≠ 0 := (Real.sqrt_pos.mpr (hp 3)).ne'
    field_simp [h0, h1, h2, h3]
  rw [hpf_rel, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [Real.sqrt_nonneg (p 0 * p 1 * p 2 * p 3)]

/-- Area-expansion operator norm bound (Section 3):
    if `D + i A ≥ 0` with `D = diag(p)` (`p_i > 0`) and `p_i * p_j ≤ M2` for all `i ≠ j`,
    then `‖X_A‖ + ‖Y_A‖ ≤ √M2`. -/
lemma bell_psd_area_bound {p : Fin 4 → ℝ} (hp : ∀ i : Fin 4, 0 < p i)
    {M2 : ℝ} (hM2 : ∀ i j : Fin 4, i ≠ j → p i * p j ≤ M2)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSkew4 A)
    (hpsd : (Matrix.diagonal (fun i => (p i : ℂ)) +
      Complex.I • A.map Complex.ofReal).PosSemidef) :
    Real.sqrt (∑ a : Fin 3, (skewX A a) ^ 2) +
      Real.sqrt (∑ a : Fin 3, (skewY A a) ^ 2) ≤ Real.sqrt M2 := by
  set nrm := Real.sqrt (∑ a : Fin 3, (skewX A a) ^ 2) +
    Real.sqrt (∑ a : Fin 3, (skewY A a) ^ 2)
  have hM2_nn : 0 ≤ M2 := le_trans (mul_nonneg (hp 0).le (hp 1).le) (hM2 0 1 (by decide))
  by_cases hn0 : nrm = 0
  · rw [hn0]; exact Real.sqrt_nonneg M2
  have hn_pos : 0 < nrm := lt_of_le_of_ne (by positivity) (Ne.symm hn0)
  obtain ⟨hK_sk, hK_norm, _⟩ := bell_psd_scaled_norm_and_pfaffian hp hA hpsd
  set K : Matrix (Fin 4) (Fin 4) ℝ := fun i j => A i j / (Real.sqrt (p i) * Real.sqrt (p j))
  obtain ⟨u, hu1, hAu⟩ := skew_exists_unit_attaining_norm hA
  let v : Fin 4 → ℝ := fun i => A.mulVec u i / nrm
  have hv1 : ∑ i : Fin 4, (v i) ^ 2 = 1 := by
    dsimp only [v]
    have h1 : ∑ i : Fin 4, (A.mulVec u i / nrm) ^ 2 = (∑ i : Fin 4, (A.mulVec u i) ^ 2) / nrm ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
    rw [h1, hAu, div_self (pow_ne_zero 2 hn_pos.ne')]
  have huv0 : u ⬝ᵥ v = 0 := by
    have hquad := dotProduct_mulVec_skew_self hA u
    simp only [dotProduct, v]
    have h1 : ∑ i : Fin 4, u i * (A.mulVec u i / nrm) = (u ⬝ᵥ A.mulVec u) / nrm := by
      simp only [dotProduct, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hquad, zero_div]
  have hbilin : v ⬝ᵥ A.mulVec u = nrm := by
    simp only [dotProduct, v]
    have h1 : ∑ i : Fin 4, (A.mulVec u i / nrm) * A.mulVec u i = (∑ i : Fin 4, (A.mulVec u i) ^ 2) / nrm := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hAu, sq, mul_div_cancel_right₀ _ hn_pos.ne']
  let U : Fin 4 → ℝ := fun i => Real.sqrt (p i) * u i
  let V : Fin 4 → ℝ := fun i => Real.sqrt (p i) * v i
  have hUV_eq : V ⬝ᵥ K.mulVec U = nrm := by
    rw [← hbilin]
    simp only [dotProduct, Matrix.mulVec, U, V, K]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : Real.sqrt (p i) ≠ 0 := (Real.sqrt_pos.mpr (hp i)).ne'
    have hj : Real.sqrt (p j) ≠ 0 := (Real.sqrt_pos.mpr (hp j)).ne'
    field_simp [hi, hj]
  have hU_sq_pos : 0 < ∑ i : Fin 4, (U i) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin 4, (U i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn (fun h0 => ?_)
    have hall : ∀ i : Fin 4, u i = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0.symm i (Finset.mem_univ i)
      exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hi)).resolve_left (Real.sqrt_pos.mpr (hp i)).ne'
    simp [hall] at hu1
  let cproj : ℝ := (V ⬝ᵥ U) / (∑ i : Fin 4, (U i) ^ 2)
  let V' : Fin 4 → ℝ := fun i => V i - cproj * U i
  have hKV' : V' ⬝ᵥ K.mulVec U = nrm := by
    have hquadU := dotProduct_mulVec_skew_self hK_sk U
    have hlin : V' ⬝ᵥ K.mulVec U = V ⬝ᵥ K.mulVec U - cproj * (U ⬝ᵥ K.mulVec U) := by
      simp only [dotProduct, V', Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlin, hUV_eq, hquadU, mul_zero, sub_zero]
  have hV'_sq : (∑ i : Fin 4, (V' i) ^ 2) * (∑ i : Fin 4, (U i) ^ 2) =
      (∑ i : Fin 4, (V i) ^ 2) * (∑ i : Fin 4, (U i) ^ 2) - (V ⬝ᵥ U) ^ 2 := by
    have hexp : ∑ i : Fin 4, (V' i) ^ 2 =
        (∑ i : Fin 4, (V i) ^ 2) - 2 * cproj * (V ⬝ᵥ U) + cproj ^ 2 * (∑ i : Fin 4, (U i) ^ 2) := by
      simp only [V', dotProduct]
      calc ∑ i : Fin 4, (V i - cproj * U i) ^ 2
          = ∑ i : Fin 4, ((V i) ^ 2 - 2 * cproj * (V i * U i) + cproj ^ 2 * (U i) ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp]; dsimp only [cproj]; field_simp [hU_sq_pos.ne']; ring
  have hnrm_sq_le : nrm ^ 2 ≤ (∑ i : Fin 4, (V i) ^ 2) * (∑ i : Fin 4, (U i) ^ 2) - (V ⬝ᵥ U) ^ 2 := by
    have hcs : (V' ⬝ᵥ K.mulVec U) ^ 2 ≤
        (∑ i : Fin 4, (V' i) ^ 2) * (∑ i : Fin 4, (K.mulVec U i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ V' (K.mulVec U)
    have hKU_le : ∑ i : Fin 4, (K.mulVec U i) ^ 2 ≤ ∑ i : Fin 4, (U i) ^ 2 := by
      have h1 := skew_mulVec_normSq_le hK_sk U
      have hKnn : 0 ≤ Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2) +
          Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2) := by positivity
      have h2 : (Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2) +
          Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2)) ^ 2 ≤ 1 := by nlinarith [hK_norm, hKnn]
      nlinarith [h1, h2]
    rw [hKV'] at hcs
    rw [← hV'_sq]
    exact le_trans hcs (mul_le_mul_of_nonneg_left hKU_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hlagr : (∑ i : Fin 4, (V i) ^ 2) * (∑ i : Fin 4, (U i) ^ 2) - (V ⬝ᵥ U) ^ 2 ≤ M2 := by
    rw [lagrange_fin4 V U]
    have hterm : ∀ i j : Fin 4, (V i * U j - V j * U i) ^ 2 = p i * p j * (v i * u j - v j * u i) ^ 2 := by
      intro i j
      have h1 : V i * U j - V j * U i = Real.sqrt (p i) * Real.sqrt (p j) * (v i * u j - v j * u i) := by
        dsimp only [U, V]; ring
      rw [h1, mul_pow, mul_pow, Real.sq_sqrt (hp i).le, Real.sq_sqrt (hp j).le]
    simp_rw [hterm]
    have hid_uv : (v 0 * u 1 - v 1 * u 0) ^ 2 + (v 0 * u 2 - v 2 * u 0) ^ 2 +
        (v 0 * u 3 - v 3 * u 0) ^ 2 + (v 1 * u 2 - v 2 * u 1) ^ 2 +
        (v 1 * u 3 - v 3 * u 1) ^ 2 + (v 2 * u 3 - v 3 * u 2) ^ 2 = 1 := by
      rw [← lagrange_fin4 v u, hv1, hu1, dotProduct_comm, huv0]; ring
    have h01 := hM2 0 1 (by decide)
    have h02 := hM2 0 2 (by decide)
    have h03 := hM2 0 3 (by decide)
    have h12 := hM2 1 2 (by decide)
    have h13 := hM2 1 3 (by decide)
    have h23 := hM2 2 3 (by decide)
    nlinarith [sq_nonneg (v 0 * u 1 - v 1 * u 0), sq_nonneg (v 0 * u 2 - v 2 * u 0),
      sq_nonneg (v 0 * u 3 - v 3 * u 0), sq_nonneg (v 1 * u 2 - v 2 * u 1),
      sq_nonneg (v 1 * u 3 - v 3 * u 1), sq_nonneg (v 2 * u 3 - v 3 * u 2)]
  have hle_sq : nrm ^ 2 ≤ M2 := le_trans hnrm_sq_le hlagr
  calc nrm = Real.sqrt (nrm ^ 2) := (Real.sqrt_sq hn_pos.le).symm
    _ ≤ Real.sqrt M2 := Real.sqrt_le_sqrt hle_sq

/-- Converse PSD criterion: if `g_i > 0` and the scaled skew matrix
    `K_{ij} = L_{ij} / √(g_i g_j)` has operator norm `‖X_K‖ + ‖Y_K‖ ≤ 1`,
    then `diag(g) + i L` is positive semidefinite on `ℂ^4`. -/
lemma bell_posSemidef_of_scaled_norm_le_one {g : Fin 4 → ℝ} (hg : ∀ i : Fin 4, 0 < g i)
    {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : IsSkew4 L)
    (hnorm :
      let K : Matrix (Fin 4) (Fin 4) ℝ := fun i j => L i j / (Real.sqrt (g i) * Real.sqrt (g j))
      Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2) +
        Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2) ≤ 1) :
    (Matrix.diagonal (fun i => (g i : ℂ)) + Complex.I • L.map Complex.ofReal).PosSemidef := by
  dsimp only at hnorm
  let K : Matrix (Fin 4) (Fin 4) ℝ := fun i j => L i j / (Real.sqrt (g i) * Real.sqrt (g j))
  have hK_sk : IsSkew4 K := by
    ext i j
    change L j i / (Real.sqrt (g j) * Real.sqrt (g i)) = -(L i j / (Real.sqrt (g i) * Real.sqrt (g j)))
    rw [isSkew4_entry_neg hL i j, mul_comm (Real.sqrt (g j)), neg_div]
  have hH : (Matrix.diagonal (fun i => (g i : ℂ)) + Complex.I • L.map Complex.ofReal).IsHermitian := by
    change (Matrix.diagonal (fun i => (g i : ℂ)) + Complex.I • L.map Complex.ofReal)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.diagonal_conjTranspose, Matrix.conjTranspose_smul]
    congr 1
    · ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    · ext i j
      simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, smul_eq_mul,
        Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      rw [isSkew4_entry_neg hL i j]; simp
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun w => ?_⟩
  rw [bell_diag_skew_quad g hL w]
  let x : Fin 4 → ℝ := fun i => Real.sqrt (g i) * (w i).re
  let y : Fin 4 → ℝ := fun i => Real.sqrt (g i) * (w i).im
  have hxy : (∑ i : Fin 4, g i * ((w i).re ^ 2 + (w i).im ^ 2)) +
      2 * ((fun i => (w i).im) ⬝ᵥ L.mulVec (fun i => (w i).re)) =
      (∑ i : Fin 4, (x i) ^ 2) + (∑ i : Fin 4, (y i) ^ 2) + 2 * (y ⬝ᵥ K.mulVec x) := by
    congr 1
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : Real.sqrt (g i) ^ 2 = g i := Real.sq_sqrt (hg i).le
      simp only [x, y, mul_pow, hsq]; ring
    · congr 1
      simp only [dotProduct, Matrix.mulVec, x, y, K]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi : Real.sqrt (g i) ≠ 0 := (Real.sqrt_pos.mpr (hg i)).ne'
      have hj : Real.sqrt (g j) ≠ 0 := (Real.sqrt_pos.mpr (hg j)).ne'
      field_simp [hi, hj]
  have hnonneg : 0 ≤ (∑ i : Fin 4, (x i) ^ 2) + (∑ i : Fin 4, (y i) ^ 2) + 2 * (y ⬝ᵥ K.mulVec x) := by
    have hcs : (y ⬝ᵥ K.mulVec x) ^ 2 ≤
        (∑ i : Fin 4, (y i) ^ 2) * (∑ i : Fin 4, (K.mulVec x i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (K.mulVec x)
    have hKx : ∑ i : Fin 4, (K.mulVec x i) ^ 2 ≤ ∑ i : Fin 4, (x i) ^ 2 := by
      have h1 := skew_mulVec_normSq_le hK_sk x
      have hKnn : 0 ≤ Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2) +
          Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2) := by positivity
      have h2 : (Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2) +
          Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2)) ^ 2 ≤ 1 := by nlinarith [hnorm, hKnn]
      have hnnx : 0 ≤ ∑ i : Fin 4, (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [h1, h2, hnnx]
    have hprod : (y ⬝ᵥ K.mulVec x) ^ 2 ≤ (∑ i : Fin 4, (y i) ^ 2) * (∑ i : Fin 4, (x i) ^ 2) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hKx (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    set X := ∑ i : Fin 4, (x i) ^ 2
    set Y := ∑ i : Fin 4, (y i) ^ 2
    have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (2 * (y ⬝ᵥ K.mulVec x)) ^ 2 ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y), hprod]
    nlinarith
  rw [hxy]
  exact Complex.le_def.mpr ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact hnonneg,
    by rw [Complex.zero_im, Complex.ofReal_im]⟩

/-- Pair-product area criterion (Section 3): if `g_i > 0` for all `i : Fin 4` and
    `(‖X_L‖ + ‖Y_L‖)² ≤ g_i * g_j` for every distinct pair `i ≠ j`, then
    `diag(g) + i L` is positive semidefinite on `ℂ^4`. -/
lemma bell_posSemidef_of_pair_products {g : Fin 4 → ℝ} (hg : ∀ i : Fin 4, 0 < g i)
    {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : IsSkew4 L)
    (hpair : ∀ i j : Fin 4, i ≠ j →
      (Real.sqrt (∑ a : Fin 3, (skewX L a) ^ 2) +
        Real.sqrt (∑ a : Fin 3, (skewY L a) ^ 2)) ^ 2 ≤ g i * g j) :
    (Matrix.diagonal (fun i => (g i : ℂ)) + Complex.I • L.map Complex.ofReal).PosSemidef := by
  refine bell_posSemidef_of_scaled_norm_le_one hg hL ?_
  set K : Matrix (Fin 4) (Fin 4) ℝ := fun i j => L i j / (Real.sqrt (g i) * Real.sqrt (g j))
  have hK_sk : IsSkew4 K := by
    ext i j
    change L j i / (Real.sqrt (g j) * Real.sqrt (g i)) = -(L i j / (Real.sqrt (g i) * Real.sqrt (g j)))
    rw [isSkew4_entry_neg hL i j, mul_comm (Real.sqrt (g j)), neg_div]
  set nrmK := Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2) +
    Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2)
  set nrmL := Real.sqrt (∑ a : Fin 3, (skewX L a) ^ 2) +
    Real.sqrt (∑ a : Fin 3, (skewY L a) ^ 2)
  by_cases hn0 : nrmK = 0
  · linarith
  have hn_pos : 0 < nrmK := lt_of_le_of_ne (by positivity) (Ne.symm hn0)
  obtain ⟨u, hu1, hKu⟩ := skew_exists_unit_attaining_norm hK_sk
  let v : Fin 4 → ℝ := fun i => K.mulVec u i / nrmK
  have hv1 : ∑ i : Fin 4, (v i) ^ 2 = 1 := by
    dsimp only [v]
    have h1 : ∑ i : Fin 4, (K.mulVec u i / nrmK) ^ 2 = (∑ i : Fin 4, (K.mulVec u i) ^ 2) / nrmK ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
    rw [h1, hKu, div_self (pow_ne_zero 2 hn_pos.ne')]
  have huv0 : u ⬝ᵥ v = 0 := by
    have hquad := dotProduct_mulVec_skew_self hK_sk u
    simp only [dotProduct, v]
    have h1 : ∑ i : Fin 4, u i * (K.mulVec u i / nrmK) = (u ⬝ᵥ K.mulVec u) / nrmK := by
      simp only [dotProduct, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hquad, zero_div]
  have hbilin : v ⬝ᵥ K.mulVec u = nrmK := by
    simp only [dotProduct, v]
    have h1 : ∑ i : Fin 4, (K.mulVec u i / nrmK) * K.mulVec u i = (∑ i : Fin 4, (K.mulVec u i) ^ 2) / nrmK := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hKu, sq, mul_div_cancel_right₀ _ hn_pos.ne']
  let U : Fin 4 → ℝ := fun i => u i / Real.sqrt (g i)
  let V : Fin 4 → ℝ := fun i => v i / Real.sqrt (g i)
  have hUV_eq : V ⬝ᵥ L.mulVec U = nrmK := by
    rw [← hbilin]
    simp only [dotProduct, Matrix.mulVec, U, V, K]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hU_sq_pos : 0 < ∑ i : Fin 4, (U i) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin 4, (U i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn (fun h0 => ?_)
    have hall : ∀ i : Fin 4, u i = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0.symm i (Finset.mem_univ i)
      exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hi)).resolve_right (Real.sqrt_pos.mpr (hg i)).ne'
    simp [hall] at hu1
  let cproj : ℝ := (V ⬝ᵥ U) / (∑ i : Fin 4, (U i) ^ 2)
  let V' : Fin 4 → ℝ := fun i => V i - cproj * U i
  have hLV' : V' ⬝ᵥ L.mulVec U = nrmK := by
    have hquadU := dotProduct_mulVec_skew_self hL U
    have hlin : V' ⬝ᵥ L.mulVec U = V ⬝ᵥ L.mulVec U - cproj * (U ⬝ᵥ L.mulVec U) := by
      simp only [dotProduct, V', Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlin, hUV_eq, hquadU, mul_zero, sub_zero]
  have hV'_sq : (∑ i : Fin 4, (V' i) ^ 2) * (∑ i : Fin 4, (U i) ^ 2) =
      (∑ i : Fin 4, (V i) ^ 2) * (∑ i : Fin 4, (U i) ^ 2) - (V ⬝ᵥ U) ^ 2 := by
    have hexp : ∑ i : Fin 4, (V' i) ^ 2 =
        (∑ i : Fin 4, (V i) ^ 2) - 2 * cproj * (V ⬝ᵥ U) + cproj ^ 2 * (∑ i : Fin 4, (U i) ^ 2) := by
      simp only [V', dotProduct]
      calc ∑ i : Fin 4, (V i - cproj * U i) ^ 2
          = ∑ i : Fin 4, ((V i) ^ 2 - 2 * cproj * (V i * U i) + cproj ^ 2 * (U i) ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp]; dsimp only [cproj]; field_simp [hU_sq_pos.ne']; ring
  have hnrmK_sq : nrmK ^ 2 ≤ nrmL ^ 2 * ((∑ i : Fin 4, (V i) ^ 2) * (∑ i : Fin 4, (U i) ^ 2) - (V ⬝ᵥ U) ^ 2) := by
    have hcs : (V' ⬝ᵥ L.mulVec U) ^ 2 ≤
        (∑ i : Fin 4, (V' i) ^ 2) * (∑ i : Fin 4, (L.mulVec U i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ V' (L.mulVec U)
    have hLU := skew_mulVec_normSq_le hL U
    rw [hLV'] at hcs
    calc nrmK ^ 2
        ≤ (∑ i : Fin 4, (V' i) ^ 2) * (nrmL ^ 2 * ∑ i : Fin 4, (U i) ^ 2) :=
          le_trans hcs (mul_le_mul_of_nonneg_left hLU (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = nrmL ^ 2 * ((∑ i : Fin 4, (V' i) ^ 2) * (∑ i : Fin 4, (U i) ^ 2)) := by ring
      _ = nrmL ^ 2 * ((∑ i : Fin 4, (V i) ^ 2) * (∑ i : Fin 4, (U i) ^ 2) - (V ⬝ᵥ U) ^ 2) := by rw [hV'_sq]
  have hlagr : nrmL ^ 2 * ((∑ i : Fin 4, (V i) ^ 2) * (∑ i : Fin 4, (U i) ^ 2) - (V ⬝ᵥ U) ^ 2) ≤ 1 := by
    rw [lagrange_fin4 V U]
    have hterm : ∀ i j : Fin 4, (V i * U j - V j * U i) ^ 2 = (v i * u j - v j * u i) ^ 2 / (g i * g j) := by
      intro i j
      have h1 : V i * U j - V j * U i = (v i * u j - v j * u i) / (Real.sqrt (g i) * Real.sqrt (g j)) := by
        dsimp only [U, V]; ring
      rw [h1, div_pow, mul_pow, Real.sq_sqrt (hg i).le, Real.sq_sqrt (hg j).le]
    simp_rw [hterm]
    have hdiv_le : ∀ i j : Fin 4, i ≠ j → nrmL ^ 2 / (g i * g j) ≤ 1 := fun i j hij =>
      (div_le_one (mul_pos (hg i) (hg j))).mpr (hpair i j hij)
    have hpiece : ∀ (a : ℝ) (i j : Fin 4), i ≠ j →
        nrmL ^ 2 * (a ^ 2 / (g i * g j)) ≤ a ^ 2 := fun a i j hij => by
      have h1 : nrmL ^ 2 * (a ^ 2 / (g i * g j)) = (nrmL ^ 2 / (g i * g j)) * a ^ 2 := by ring
      rw [h1]; exact mul_le_of_le_one_left (sq_nonneg a) (hdiv_le i j hij)
    have hid_uv : (v 0 * u 1 - v 1 * u 0) ^ 2 + (v 0 * u 2 - v 2 * u 0) ^ 2 +
        (v 0 * u 3 - v 3 * u 0) ^ 2 + (v 1 * u 2 - v 2 * u 1) ^ 2 +
        (v 1 * u 3 - v 3 * u 1) ^ 2 + (v 2 * u 3 - v 3 * u 2) ^ 2 = 1 := by
      rw [← lagrange_fin4 v u, hv1, hu1, dotProduct_comm, huv0]; ring
    have h01 := hpiece (v 0 * u 1 - v 1 * u 0) 0 1 (by decide)
    have h02 := hpiece (v 0 * u 2 - v 2 * u 0) 0 2 (by decide)
    have h03 := hpiece (v 0 * u 3 - v 3 * u 0) 0 3 (by decide)
    have h12 := hpiece (v 1 * u 2 - v 2 * u 1) 1 2 (by decide)
    have h13 := hpiece (v 1 * u 3 - v 3 * u 1) 1 3 (by decide)
    have h23 := hpiece (v 2 * u 3 - v 3 * u 2) 2 3 (by decide)
    linarith
  have hsq1 : nrmK ^ 2 ≤ 1 := le_trans hnrmK_sq hlagr
  nlinarith

/-- Positive semidefiniteness of `diag(p) + i A` implies `p i ≥ 0` for every `i : Fin 4`. -/
lemma bell_psd_diag_nonneg {p : Fin 4 → ℝ} {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSkew4 A)
    (hpsd : (Matrix.diagonal (fun i => (p i : ℂ)) +
      Complex.I • A.map Complex.ofReal).PosSemidef) (i : Fin 4) :
    0 ≤ p i := by
  let e : Fin 4 → ℂ := Pi.single i (1 : ℂ)
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 e
  rw [bell_diag_skew_quad p hA e] at hq
  have him0 : (fun k : Fin 4 => (e k).im) = 0 := by
    funext k; by_cases hk : k = i <;> simp [e, Pi.single, hk]
  have hsum : ∑ k : Fin 4, p k * ((e k).re ^ 2 + (e k).im ^ 2) = p i := by
    rw [Finset.sum_eq_single i]
    · simp [e, Pi.single]
    · intro k _ hki; simp [e, Pi.single, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [him0, hsum, zero_dotProduct, mul_zero, add_zero] at hq
  have hre := (Complex.le_def.mp hq).1
  simpa using hre

/-- Unitary equivalence of PSD between computational basis and phased Bell basis. -/
lemma bellU_posSemidef_iff (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    M.PosSemidef ↔ (bellUᴴ * M * bellU).PosSemidef := by
  constructor
  · intro h; exact h.conjTranspose_mul_mul_same bellU
  · intro h
    have h2 := h.conjTranspose_mul_mul_same bellUᴴ
    have heq : (bellUᴴ)ᴴ * (bellUᴴ * M * bellU) * bellUᴴ = M := by
      rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        bellU_unitary.2, Matrix.one_mul, Matrix.mul_assoc, bellU_unitary.2, Matrix.mul_one]
    rwa [heq] at h2

/-- Boundary-inclusive area-expansion bound and Pfaffian bound (`0 ≤ p i`, allowing zero entries)
    obtained via interior perturbation `(1 - ε) (diag(p) + i A) + (ε / 4) I`. -/
lemma bell_psd_area_and_pfaffian_nonneg {p : Fin 4 → ℝ} (hp : ∀ i : Fin 4, 0 ≤ p i)
    {M2 : ℝ} (hM2 : ∀ i j : Fin 4, i ≠ j → p i * p j ≤ M2)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSkew4 A)
    (hpsd : (Matrix.diagonal (fun i => (p i : ℂ)) +
      Complex.I • A.map Complex.ofReal).PosSemidef) :
    (Real.sqrt (∑ a : Fin 3, (skewX A a) ^ 2) +
      Real.sqrt (∑ a : Fin 3, (skewY A a) ^ 2) ≤ Real.sqrt M2) ∧
    |pfaffian A| ≤ Real.sqrt (p 0 * p 1 * p 2 * p 3) := by
  set nrm := Real.sqrt (∑ a : Fin 3, (skewX A a) ^ 2) +
    Real.sqrt (∑ a : Fin 3, (skewY A a) ^ 2)
  have hM2_nn : 0 ≤ M2 := le_trans (mul_nonneg (hp 0) (hp 1)) (hM2 0 1 (by decide))
  set S := ∑ i : Fin 4, p i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hp i
  have hp_le_S : ∀ i : Fin 4, p i ≤ S := fun i =>
    Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hpert : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ((1 - ε) * nrm) ^ 2 ≤ M2 + ε * (S + 1) ∧
      ((1 - ε) ^ 2 * |pfaffian A|) ^ 2 ≤
        p 0 * p 1 * p 2 * p 3 + ε * (4 * (S + 1) ^ 3 + 6 * (S + 1) ^ 2 + 4 * (S + 1) + 1) := by
    intro ε hε0 hε1
    let pε : Fin 4 → ℝ := fun i => (1 - ε) * p i + ε / 4
    let Aε : Matrix (Fin 4) (Fin 4) ℝ := (1 - ε) • A
    have hpε_pos : ∀ i : Fin 4, 0 < pε i := fun i => by
      dsimp only [pε]; nlinarith [hp i]
    have hAε_sk : IsSkew4 Aε := by
      unfold IsSkew4; dsimp only [Aε]; rw [Matrix.transpose_smul, hA, smul_neg]
    have hpsd_ε : (Matrix.diagonal (fun i => (pε i : ℂ)) +
        Complex.I • Aε.map Complex.ofReal).PosSemidef := by
      have hdecomp : Matrix.diagonal (fun i => (pε i : ℂ)) + Complex.I • Aε.map Complex.ofReal =
          ((1 - ε : ℝ) : ℂ) • (Matrix.diagonal (fun i => (p i : ℂ)) + Complex.I • A.map Complex.ofReal) +
          ((ε / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [pε, Aε, Matrix.diagonal, isSkew4_diag_zero hA i]
        · simp [pε, Aε, Matrix.diagonal, hij]; ring
      rw [hdecomp]
      have h1 : (((1 - ε : ℝ) : ℂ) • (Matrix.diagonal (fun i => (p i : ℂ)) +
          Complex.I • A.map Complex.ofReal)).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x => ?_⟩
        · change (((1 - ε : ℝ) : ℂ) • _)ᴴ = _
          rw [Matrix.conjTranspose_smul, hpsd.isHermitian.eq]; simp
        · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          have hx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
          have hre := (Complex.le_def.mp hx).1
          have him := (Complex.le_def.mp hx).2
          rw [Complex.le_def]; simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him ⊢
          exact ⟨by nlinarith, by nlinarith⟩
      have h2 : (((ε / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x => ?_⟩
        · change (((ε / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))ᴴ = _
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp
        · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
          have hdot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp Matrix.PosSemidef.one).2 x
          rw [Matrix.one_mulVec] at hdot
          have hre := (Complex.le_def.mp hdot).1
          have him := (Complex.le_def.mp hdot).2
          rw [Complex.le_def]; simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him ⊢
          exact ⟨by nlinarith, by nlinarith⟩
      exact h1.add h2
    have hXε : ∀ a : Fin 3, skewX Aε a = (1 - ε) * skewX A a := fun a => by
      fin_cases a <;> simp [skewX, Aε] <;> ring
    have hYε : ∀ a : Fin 3, skewY Aε a = (1 - ε) * skewY A a := fun a => by
      fin_cases a <;> simp [skewY, Aε] <;> ring
    have hnrmε : Real.sqrt (∑ a : Fin 3, (skewX Aε a) ^ 2) +
        Real.sqrt (∑ a : Fin 3, (skewY Aε a) ^ 2) = (1 - ε) * nrm := by
      have h1 : ∑ a : Fin 3, (skewX Aε a) ^ 2 = (1 - ε) ^ 2 * ∑ a : Fin 3, (skewX A a) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [hXε a]; ring
      have h2 : ∑ a : Fin 3, (skewY Aε a) ^ 2 = (1 - ε) ^ 2 * ∑ a : Fin 3, (skewY A a) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [hYε a]; ring
      rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by linarith)]
      dsimp only [nrm]; ring
    have hpfε : pfaffian Aε = (1 - ε) ^ 2 * pfaffian A := by
      simp [pfaffian, Aε]; ring
    have hpair_ε : ∀ i j : Fin 4, i ≠ j → pε i * pε j ≤ M2 + ε * (S + 1) := by
      intro i j hij
      have hij_le := hM2 i j hij
      have h1e2 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
      have hpipj : (1 - ε) ^ 2 * (p i * p j) ≤ M2 := by
        calc (1 - ε) ^ 2 * (p i * p j) ≤ 1 * (p i * p j) :=
              mul_le_mul_of_nonneg_right h1e2 (mul_nonneg (hp i) (hp j))
          _ = p i * p j := one_mul _
          _ ≤ M2 := hij_le
      have hpi_le : p i ≤ S := hp_le_S i
      have hpj_le : p j ≤ S := hp_le_S j
      dsimp only [pε]
      have hexp : ((1 - ε) * p i + ε / 4) * ((1 - ε) * p j + ε / 4) =
          (1 - ε) ^ 2 * (p i * p j) + (ε / 4) * (1 - ε) * (p i + p j) + ε ^ 2 / 16 := by ring
      have hlin1 : (ε / 4) * (1 - ε) * (p i + p j) ≤ (ε / 2) * S := by nlinarith [hp i, hp j]
      have hlin1' : (ε / 2) * S ≤ ε * S := by nlinarith
      have hlin2 : ε ^ 2 / 16 ≤ ε := by nlinarith
      linarith
    have harea := bell_psd_area_bound hpε_pos hpair_ε hAε_sk hpsd_ε
    rw [hnrmε] at harea
    have hpf_b := (bell_psd_scaled_norm_and_pfaffian hpε_pos hAε_sk hpsd_ε).2.2
    rw [hpfε, abs_mul, abs_of_nonneg (sq_nonneg (1 - ε))] at hpf_b
    constructor
    · have h1 : ((1 - ε) * nrm) ^ 2 ≤ (Real.sqrt (M2 + ε * (S + 1))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) harea 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    · have hprod_le : pε 0 * pε 1 * pε 2 * pε 3 ≤
          p 0 * p 1 * p 2 * p 3 + ε * (4 * (S + 1) ^ 3 + 6 * (S + 1) ^ 2 + 4 * (S + 1) + 1) := by
        have hle1 : ∀ i : Fin 4, pε i ≤ p i + ε := fun i => by dsimp only [pε]; nlinarith [hp i]
        have h12 : pε 0 * pε 1 ≤ (p 0 + ε) * (p 1 + ε) :=
          mul_le_mul (hle1 0) (hle1 1) (hpε_pos 1).le (by linarith [hp 0])
        have h34 : pε 2 * pε 3 ≤ (p 2 + ε) * (p 3 + ε) :=
          mul_le_mul (hle1 2) (hle1 3) (hpε_pos 3).le (by linarith [hp 2])
        have h1234 : pε 0 * pε 1 * pε 2 * pε 3 ≤ (p 0 + ε) * (p 1 + ε) * (p 2 + ε) * (p 3 + ε) := by
          have := mul_le_mul h12 h34 (mul_nonneg (hpε_pos 2).le (hpε_pos 3).le)
            (mul_nonneg (by linarith [hp 0]) (by linarith [hp 1]))
          linarith
        have hp0 : p 0 ≤ S + 1 := by linarith [hp_le_S 0]
        have hp1 : p 1 ≤ S + 1 := by linarith [hp_le_S 1]
        have hp2 : p 2 ≤ S + 1 := by linarith [hp_le_S 2]
        have hp3 : p 3 ≤ S + 1 := by linarith [hp_le_S 3]
        have hB : 0 ≤ S + 1 := by linarith
        have hε2 : ε ^ 2 ≤ ε := by nlinarith
        have hε3 : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
        have hε4 : ε ^ 4 ≤ ε := by nlinarith [sq_nonneg ε, sq_nonneg (ε ^ 2)]
        have hmul2 : ∀ a b : ℝ, 0 ≤ a → a ≤ S + 1 → 0 ≤ b → b ≤ S + 1 → a * b ≤ (S + 1) ^ 2 := by
          intro a b ha0 ha1 hb0 hb1; rw [sq]; exact mul_le_mul ha1 hb1 hb0 hB
        have hmul3 : ∀ a b c : ℝ, 0 ≤ a → a ≤ S + 1 → 0 ≤ b → b ≤ S + 1 → 0 ≤ c → c ≤ S + 1 →
            a * b * c ≤ (S + 1) ^ 3 := by
          intro a b c ha0 ha1 hb0 hb1 hc0 hc1
          have hab := hmul2 a b ha0 ha1 hb0 hb1
          calc a * b * c ≤ (S + 1) ^ 2 * (S + 1) := mul_le_mul hab hc1 hc0 (sq_nonneg _)
            _ = (S + 1) ^ 3 := by ring
        have h3_0 := hmul3 (p 0) (p 1) (p 2) (hp 0) hp0 (hp 1) hp1 (hp 2) hp2
        have h3_1 := hmul3 (p 0) (p 1) (p 3) (hp 0) hp0 (hp 1) hp1 (hp 3) hp3
        have h3_2 := hmul3 (p 0) (p 2) (p 3) (hp 0) hp0 (hp 2) hp2 (hp 3) hp3
        have h3_3 := hmul3 (p 1) (p 2) (p 3) (hp 1) hp1 (hp 2) hp2 (hp 3) hp3
        have h2_01 := hmul2 (p 0) (p 1) (hp 0) hp0 (hp 1) hp1
        have h2_02 := hmul2 (p 0) (p 2) (hp 0) hp0 (hp 2) hp2
        have h2_03 := hmul2 (p 0) (p 3) (hp 0) hp0 (hp 3) hp3
        have h2_12 := hmul2 (p 1) (p 2) (hp 1) hp1 (hp 2) hp2
        have h2_13 := hmul2 (p 1) (p 3) (hp 1) hp1 (hp 3) hp3
        have h2_23 := hmul2 (p 2) (p 3) (hp 2) hp2 (hp 3) hp3
        have hexp : (p 0 + ε) * (p 1 + ε) * (p 2 + ε) * (p 3 + ε) - p 0 * p 1 * p 2 * p 3 =
            ε * (p 0 * p 1 * p 2 + p 0 * p 1 * p 3 + p 0 * p 2 * p 3 + p 1 * p 2 * p 3) +
            ε ^ 2 * (p 0 * p 1 + p 0 * p 2 + p 0 * p 3 + p 1 * p 2 + p 1 * p 3 + p 2 * p 3) +
            ε ^ 3 * (p 0 + p 1 + p 2 + p 3) + ε ^ 4 := by ring
        have hs3 : p 0 * p 1 * p 2 + p 0 * p 1 * p 3 + p 0 * p 2 * p 3 + p 1 * p 2 * p 3 ≤ 4 * (S + 1) ^ 3 := by
          linarith
        have hs2 : p 0 * p 1 + p 0 * p 2 + p 0 * p 3 + p 1 * p 2 + p 1 * p 3 + p 2 * p 3 ≤ 6 * (S + 1) ^ 2 := by
          linarith
        have hs1 : p 0 + p 1 + p 2 + p 3 ≤ 4 * (S + 1) := by linarith
        have h_t1 : ε * (p 0 * p 1 * p 2 + p 0 * p 1 * p 3 + p 0 * p 2 * p 3 + p 1 * p 2 * p 3) ≤
            ε * (4 * (S + 1) ^ 3) := mul_le_mul_of_nonneg_left hs3 hε0.le
        have h_t2 : ε ^ 2 * (p 0 * p 1 + p 0 * p 2 + p 0 * p 3 + p 1 * p 2 + p 1 * p 3 + p 2 * p 3) ≤
            ε * (6 * (S + 1) ^ 2) :=
          le_trans (mul_le_mul_of_nonneg_left hs2 (sq_nonneg ε))
            (mul_le_mul_of_nonneg_right hε2 (by positivity))
        have h_t3 : ε ^ 3 * (p 0 + p 1 + p 2 + p 3) ≤ ε * (4 * (S + 1)) :=
          le_trans (mul_le_mul_of_nonneg_left hs1 (by positivity))
            (mul_le_mul_of_nonneg_right hε3 (by positivity))
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hpf_b 2
      have hprod_nn : 0 ≤ pε 0 * pε 1 * pε 2 * pε 3 :=
        mul_nonneg (mul_nonneg (mul_nonneg (hpε_pos 0).le (hpε_pos 1).le) (hpε_pos 2).le) (hpε_pos 3).le
      rw [Real.sq_sqrt hprod_nn] at hsq
      linarith
  constructor
  · have hsq_le : nrm ^ 2 ≤ M2 := by
      by_contra hgt
      push Not at hgt
      set δ := nrm ^ 2 - M2
      have hδ : 0 < δ := by linarith
      set C := 2 * nrm ^ 2 + S + 1
      have hC : 0 < C := by positivity
      set ε := min (1 / 2 : ℝ) (δ / (2 * C))
      have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hε_le : ε ≤ δ / (2 * C) := min_le_right _ _
      have hb := (hpert ε hε0 hε1).1
      have h1e : 1 - 2 * ε ≤ (1 - ε) ^ 2 := by
        have hdiff : (1 - ε) ^ 2 - (1 - 2 * ε) = ε ^ 2 := by ring
        linarith [sq_nonneg ε]
      have hlow : (1 - 2 * ε) * nrm ^ 2 ≤ ((1 - ε) * nrm) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1e (sq_nonneg nrm)
      have hεC : ε * C ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_right hε_le hC.le
        have heq : δ / (2 * C) * C = δ / 2 := by field_simp [hC.ne']
        linarith
      have h_comb : (1 - 2 * ε) * nrm ^ 2 ≤ M2 + ε * (S + 1) := le_trans hlow hb
      have h_exp : (1 - 2 * ε) * nrm ^ 2 = nrm ^ 2 - ε * (2 * nrm ^ 2) := by ring
      have h_C_eq : ε * C = ε * (2 * nrm ^ 2) + ε * (S + 1) := by dsimp only [C]; ring
      rw [h_exp] at h_comb
      linarith
    calc nrm = Real.sqrt (nrm ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt M2 := Real.sqrt_le_sqrt hsq_le
  · have hpf_sq : |pfaffian A| ^ 2 ≤ p 0 * p 1 * p 2 * p 3 := by
      by_contra hgt
      push Not at hgt
      set δ := |pfaffian A| ^ 2 - p 0 * p 1 * p 2 * p 3
      have hδ : 0 < δ := by linarith
      set K0 := 4 * (S + 1) ^ 3 + 6 * (S + 1) ^ 2 + 4 * (S + 1) + 1
      set C := 4 * |pfaffian A| ^ 2 + K0
      have hC : 0 < C := by positivity
      set ε := min (1 / 2 : ℝ) (δ / (2 * C))
      have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hε_le : ε ≤ δ / (2 * C) := min_le_right _ _
      have hb := (hpert ε hε0 hε1).2
      have h1e4 : 1 - 4 * ε ≤ (1 - ε) ^ 4 := by
        have hdiff : (1 - ε) ^ 4 - (1 - 4 * ε) = ε ^ 2 * (6 - 4 * ε + ε ^ 2) := by ring
        have hpos : 0 ≤ ε ^ 2 * (6 - 4 * ε + ε ^ 2) :=
          mul_nonneg (sq_nonneg ε) (by linarith [hε1, sq_nonneg ε])
        linarith
      have hlow : (1 - 4 * ε) * |pfaffian A| ^ 2 ≤ ((1 - ε) ^ 2 * |pfaffian A|) ^ 2 := by
        have heq : ((1 - ε) ^ 2 * |pfaffian A|) ^ 2 = (1 - ε) ^ 4 * |pfaffian A| ^ 2 := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_right h1e4 (sq_nonneg _)
      have hεC : ε * C ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_right hε_le hC.le
        have heq : δ / (2 * C) * C = δ / 2 := by field_simp [hC.ne']
        linarith
      have h_comb : (1 - 4 * ε) * |pfaffian A| ^ 2 ≤ p 0 * p 1 * p 2 * p 3 + ε * K0 :=
        le_trans hlow hb
      have h_exp : (1 - 4 * ε) * |pfaffian A| ^ 2 = |pfaffian A| ^ 2 - ε * (4 * |pfaffian A| ^ 2) := by
        ring
      have h_C_eq : ε * C = ε * (4 * |pfaffian A| ^ 2) + ε * K0 := by dsimp only [C]; ring
      rw [h_exp] at h_comb
      linarith
    calc |pfaffian A| = Real.sqrt (|pfaffian A| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ Real.sqrt (p 0 * p 1 * p 2 * p 3) := Real.sqrt_le_sqrt hpf_sq

/-- If `diag(p) + i * skewFromXY X Y` is positive semidefinite with `∑ p = 1`, then the
    self-dual and anti-self-dual vector norms satisfy `4 * ‖X‖ ≤ 1` and `4 * ‖Y‖ ≤ 1`. -/
lemma bell_psd_xy_normSq_le {p : Fin 4 → ℝ} {X Y : Fin 3 → ℝ}
    (hp_sum1 : ∑ s : Fin 4, p s = 1)
    (hpsd : (Matrix.diagonal (fun s : Fin 4 => (p s : ℂ)) +
      Complex.I • (skewFromXY X Y).map Complex.ofReal).PosSemidef) :
    ∑ k : Fin 3, (X k) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 ∧ ∑ k : Fin 3, (Y k) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := skewFromXY X Y
  have hA_sk : IsSkew4 A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, skewFromXY]
  have h_bound_half : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ), 0 ≤ s →
      (∀ j : Fin 4, ∑ k : Fin 4, (M j k) ^ 2 = (s / 4) ^ 2) →
      (∑ k : Fin 4, ∑ j : Fin 4, M j k * A j k = s ^ 2 / 4) → s ≤ 1 := by
    intro M s hs0 hrow htr
    by_cases hs : s = 0
    · linarith
    have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hq_k : ∀ k : Fin 4,
        0 ≤ p k + (4 / s) ^ 2 * (∑ j : Fin 4, p j * (M j k) ^ 2) -
          2 * (4 / s) * (∑ j : Fin 4, M j k * A j k) := by
      intro k
      let w : Fin 4 → ℂ := fun j =>
        (((if j = k then (1 : ℝ) else 0) : ℝ) : ℂ) +
        (((-(4 / s) * M j k : ℝ) : ℂ) * Complex.I)
      have hw_re : ∀ j : Fin 4, (w j).re = if j = k then 1 else 0 := fun j => by
        simp [w]
      have hw_im : ∀ j : Fin 4, (w j).im = -(4 / s) * M j k := fun j => by
        simp [w]
      have hpsd_w := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 w
      rw [bell_diag_skew_quad p hA_sk w] at hpsd_w
      have hre := (Complex.le_def.mp hpsd_w).1
      simp only [Complex.zero_re, Complex.ofReal_re] at hre
      have h1 : ∑ j : Fin 4, p j * ((w j).re ^ 2 + (w j).im ^ 2) =
          p k + (4 / s) ^ 2 * ∑ j : Fin 4, p j * (M j k) ^ 2 := by
        simp_rw [hw_re, hw_im]
        have ha : ∑ j : Fin 4, p j * ((if j = k then (1 : ℝ) else 0) ^ 2 + (-(4 / s) * M j k) ^ 2) =
            (∑ j : Fin 4, p j * (if j = k then (1 : ℝ) else 0) ^ 2) +
            (4 / s) ^ 2 * ∑ j : Fin 4, p j * (M j k) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [ha]
        have hb : ∑ j : Fin 4, p j * (if j = k then (1 : ℝ) else 0) ^ 2 = p k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hb]
      have h2 : (fun j => (w j).im) ⬝ᵥ A.mulVec (fun j => (w j).re) =
          -(4 / s) * ∑ j : Fin 4, M j k * A j k := by
        simp only [dotProduct, Matrix.mulVec, hw_re, hw_im]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsum_j : ∑ m : Fin 4, A j m * (if m = k then (1 : ℝ) else 0) = A j k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro m _ hmk; simp [hmk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hsum_j]; ring
      rw [h1, h2] at hre
      linarith
    have htot := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hq_k k
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp_sum1, ← Finset.mul_sum,
      ← Finset.mul_sum, htr] at htot
    have hswap : ∑ k : Fin 4, ∑ j : Fin 4, p j * (M j k) ^ 2 = (s / 4) ^ 2 := by
      rw [Finset.sum_comm]
      calc ∑ j : Fin 4, ∑ k : Fin 4, p j * (M j k) ^ 2
          = ∑ j : Fin 4, p j * (∑ k : Fin 4, (M j k) ^ 2) :=
            Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ j : Fin 4, p j * (s / 4) ^ 2 := Finset.sum_congr rfl fun j _ => by rw [hrow j]
        _ = (∑ j : Fin 4, p j) * (s / 4) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = (s / 4) ^ 2 := by rw [hp_sum1, one_mul]
    rw [hswap] at htot
    have h1 : (4 / s) ^ 2 * (s / 4) ^ 2 = 1 := by field_simp [hs_pos.ne']
    have h2 : 2 * (4 / s) * (s ^ 2 / 4) = 2 * s := by field_simp [hs_pos.ne']
    rw [h1, h2] at htot
    linarith
  set r := 4 * Real.sqrt (∑ k : Fin 3, (X k) ^ 2)
  set l := 4 * Real.sqrt (∑ k : Fin 3, (Y k) ^ 2)
  have hr_nn : 0 ≤ r := by positivity
  have hl_nn : 0 ≤ l := by positivity
  have hr_sq : ∑ k : Fin 3, (X k) ^ 2 = (r / 4) ^ 2 := by
    dsimp only [r]
    rw [show 4 * Real.sqrt (∑ k : Fin 3, (X k) ^ 2) / 4 = Real.sqrt (∑ k : Fin 3, (X k) ^ 2) by ring,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hl_sq : ∑ k : Fin 3, (Y k) ^ 2 = (l / 4) ^ 2 := by
    dsimp only [l]
    rw [show 4 * Real.sqrt (∑ k : Fin 3, (Y k) ^ 2) / 4 = Real.sqrt (∑ k : Fin 3, (Y k) ^ 2) by ring,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hr1 : r ≤ 1 := by
    refine h_bound_half (skewFromXY X 0) r hr_nn ?_ ?_
    · intro j
      fin_cases j <;> (simp [skewFromXY, Fin.sum_univ_four]; simp [Fin.sum_univ_three] at hr_sq; linarith)
    · simp [A, skewFromXY, Fin.sum_univ_four]; simp [Fin.sum_univ_three] at hr_sq; linarith
  have hl1 : l ≤ 1 := by
    refine h_bound_half (skewFromXY 0 Y) l hl_nn ?_ ?_
    · intro j
      fin_cases j <;> (simp [skewFromXY, Fin.sum_univ_four]; simp [Fin.sum_univ_three] at hl_sq; linarith)
    · simp [A, skewFromXY, Fin.sum_univ_four]; simp [Fin.sum_univ_three] at hl_sq; linarith
  exact ⟨by rw [hr_sq]; nlinarith, by rw [hl_sq]; nlinarith⟩

/-- Any positive semidefinite diagonal-correlation two-qubit Pauli state has Bloch marginal lengths
    `∑ (a k)² ≤ 1` and `∑ (b k)² ≤ 1`. -/
lemma pauliState_diag_marginal_normSq_le_one {a b t : Fin 3 → ℝ}
    (hpsd : (pauliState a b (Matrix.diagonal t)).PosSemidef) :
    ∑ k : Fin 3, (a k) ^ 2 ≤ 1 ∧ ∑ k : Fin 3, (b k) ^ 2 ≤ 1 := by
  have hb : (bellUᴴ * pauliState a b (Matrix.diagonal t) * bellU).PosSemidef :=
    (bellU_posSemidef_iff _).mp hpsd
  rw [bellU_conj_pauliState_diag] at hb
  have hsum1 : ∑ s : Fin 4, (1 + ∑ k : Fin 3, bellSign s k * t k) / 4 = 1 := by
    simp [bellSign, Fin.sum_univ_four, Fin.sum_univ_three]; ring
  have hxy := bell_psd_xy_normSq_le hsum1 hb
  constructor
  · have h := hxy.2; simp [Fin.sum_univ_three] at h ⊢; linarith
  · have h := hxy.1; simp [Fin.sum_univ_three] at h ⊢; linarith

end QuantumGaussianRounding
