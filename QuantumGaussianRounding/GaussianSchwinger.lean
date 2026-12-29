/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import QuantumGaussianRounding.BellSkew
public import QuantumGaussianRounding.SchwingerAnalysis

/-!
# Gaussian Rounding Reduction, Local Unitary Implementation of `SO(3)` Rotations, and Schwinger Identities

Draft 4 presents the Gaussian reduction in Sections 2 and 4 and gives the expected
rounded two-site state in equation (2). References below to Section 1 and equation (1)
follow the proof notes *Proof of the Gaussian rounding bounds* (`proof.md`).

For a feasible SDP point `(M, ρ)` and Gram factor `L * Lᵀ = M`, this module's theorem
`expectedEdgeValue_eq_rotated_schwinger` gives the Schwinger formula for
`expectedEdgeValue` in the diagonal Pauli frame.
In `AggregationAndSharpness.lean`, `expectedHamiltonianValue_eq_sum` expresses
`expectedHamiltonianValue` as the weighted sum of the expected edge values.

1. Multi-qubit trace reduction `Tr(P_e^{(i,j)} R) = Tr(P_e (R_i ⊗ R_j))`.
2. Explicit ZYZ Euler construction of a single-qubit unitary implementing each `SO(3)` rotation,
   and real `3 × 3` signed SVD
   `Uᵀ T V = diag(t)` with `U, V ∈ SO(3)`, preserving state positivity,
   projector rank, strict quadraticity, and trace pairings.
3. Orthogonal invariance of `stdGauss m`, factorization invariance across any
   `m` and `L * Lᵀ = M`, and canonical 4D/6D Gaussian coordinate reductions.
4. Direct Schwinger-parameter proof of Equation `(1)`:
   `a_* = h(|a|²) a`, `b_* = h(|b|²) b`, `T_* = diag(qIntegral t)` uniformly
   for all `|a|, |b| ≤ 1` and `t ∈ [-1, 1]³` (including singular/boundary cases).
-/

@[expose] public section

namespace QuantumGaussianRounding

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory

/-! ## 1. Multi-Qubit Trace Reduction for Product States -/

/-- Index equivalence splitting `Fin n → Fin 2` into sites `(i, j)` and the remaining `n - 2` sites. -/
def splitTwoSitesEquiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Fin n → Fin 2) ≃ (Fin 2 × Fin 2) × ({k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2) where
  toFun x := ((x i, x j), fun k => x k.1)
  invFun p k :=
    if hki : k = i then p.1.1
    else if hkj : k = j then p.1.2
    else p.2 ⟨k, hki, hkj⟩
  left_inv x := by
    funext k
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [hki, hkj]
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, r⟩
    ext
    · simp
    · simp [hij.symm]
    · rename_i k
      simp [k.2.1, k.2.2]

/-- Multi-qubit product-state trace reduction on any edge `(i, j)` with `i ≠ j`:
    `Tr(P^{(i, j)} (⨂_k blochMat (θ k))) = Tr(P (blochMat (θ i) ⊗ blochMat (θ j)))`. -/
lemma embedTwoQubit_mul_productState_trace {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (θ : Fin n → Fin 3 → ℝ) :
    (embedTwoQubit i j P * productState θ).trace =
      (P * twoQubitKron (blochMat (θ i)) (blochMat (θ j))).trace := by
  let e := splitTwoSitesEquiv hij
  have hprod_split : ∀ (x y : Fin n → Fin 2),
      (∏ k : Fin n, blochMat (θ k) (y k) (x k)) =
        blochMat (θ i) (y i) (x i) * blochMat (θ j) (y j) (x j) *
          ∏ k : {k : Fin n // k ≠ i ∧ k ≠ j}, blochMat (θ k.1) (y k.1) (x k.1) := by
    intro x y
    have h1 : (∏ k : Fin n, blochMat (θ k) (y k) (x k)) =
        blochMat (θ i) (y i) (x i) *
          ∏ k ∈ Finset.univ.erase i, blochMat (θ k) (y k) (x k) :=
      (Finset.mul_prod_erase Finset.univ (fun k => blochMat (θ k) (y k) (x k)) (Finset.mem_univ i)).symm
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have h2 : (∏ k ∈ Finset.univ.erase i, blochMat (θ k) (y k) (x k)) =
        blochMat (θ j) (y j) (x j) *
          ∏ k ∈ (Finset.univ.erase i).erase j, blochMat (θ k) (y k) (x k) :=
      (Finset.mul_prod_erase (Finset.univ.erase i) (fun k => blochMat (θ k) (y k) (x k)) hj_mem).symm
    rw [h1, h2, ← mul_assoc]
    congr 1
    symm
    refine Finset.prod_bij (fun (k : {k : Fin n // k ≠ i ∧ k ≠ j}) _ => k.1) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_erase.mpr ⟨k.2.2, Finset.mem_erase.mpr ⟨k.2.1, Finset.mem_univ _⟩⟩
    · intro k₁ _ k₂ _ h; exact Subtype.ext h
    · intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      exact ⟨⟨k, hki, hkj⟩, Finset.mem_univ _, rfl⟩
    · intro k _; rfl
  have hrest_sum : (∑ r : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
      ∏ k : {k : Fin n // k ≠ i ∧ k ≠ j}, blochMat (θ k.1) (r k) (r k)) = 1 := by
    rw [← Fintype.prod_sum (fun (k : {k : Fin n // k ≠ i ∧ k ≠ j}) (b : Fin 2) => blochMat (θ k.1) b b)]
    refine Finset.prod_eq_one fun k _ => ?_
    simpa [Matrix.trace, Matrix.diag] using blochMat_trace (θ k.1)
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  rw [Fintype.sum_equiv e _ (fun p => ∑ q : (Fin 2 × Fin 2) × ({k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2),
      embedTwoQubit i j P (e.symm p) (e.symm q) * productState θ (e.symm q) (e.symm p))]
  · rw [Fintype.sum_prod_type]
    have hinner_split : ∀ (p : (Fin 2 × Fin 2) × ({k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2)),
        (∑ q : (Fin 2 × Fin 2) × ({k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2),
          embedTwoQubit i j P (e.symm p) (e.symm q) * productState θ (e.symm q) (e.symm p)) =
        ∑ b : Fin 2 × Fin 2, ∑ r' : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
          embedTwoQubit i j P (e.symm p) (e.symm (b, r')) *
            productState θ (e.symm (b, r')) (e.symm p) :=
      fun p => Fintype.sum_prod_type _
    simp_rw [hinner_split]
    have hinner : ∀ (a : Fin 2 × Fin 2) (r : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2)
        (b : Fin 2 × Fin 2),
        (∑ r' : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
          embedTwoQubit i j P (e.symm (a, r)) (e.symm (b, r')) *
            productState θ (e.symm (b, r')) (e.symm (a, r))) =
        P a b * twoQubitKron (blochMat (θ i)) (blochMat (θ j)) b a *
          ∏ k : {k : Fin n // k ≠ i ∧ k ≠ j}, blochMat (θ k.1) (r k) (r k) := by
      intro a r b
      have hcond : ∀ r' : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
          (∀ k : Fin n, k ≠ i → k ≠ j → e.symm (a, r) k = e.symm (b, r') k) ↔ r' = r := by
        intro r'
        constructor
        · intro h
          funext k
          have hk := h k.1 k.2.1 k.2.2
          simp only [e, splitTwoSitesEquiv, Equiv.coe_fn_symm_mk, k.2.1, k.2.2, ↓reduceDIte] at hk
          exact hk.symm
        · intro hr' k hki hkj
          subst hr'
          simp only [e, splitTwoSitesEquiv, Equiv.coe_fn_symm_mk, hki, hkj, ↓reduceDIte]
      have hterm : ∀ r' : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
          embedTwoQubit i j P (e.symm (a, r)) (e.symm (b, r')) *
            productState θ (e.symm (b, r')) (e.symm (a, r)) =
          if r' = r then
            P a b * twoQubitKron (blochMat (θ i)) (blochMat (θ j)) b a *
              ∏ k : {k : Fin n // k ≠ i ∧ k ≠ j}, blochMat (θ k.1) (r k) (r k)
          else 0 := by
        intro r'
        have hemb : ∀ x y : Fin n → Fin 2, embedTwoQubit i j P x y =
            if ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k then P (x i, x j) (y i, y j) else 0 :=
          fun _ _ => rfl
        rw [hemb]
        by_cases hrr : r' = r
        · subst hrr
          have htrue : ∀ k : Fin n, k ≠ i → k ≠ j → e.symm (a, r') k = e.symm (b, r') k :=
            (hcond r').mpr rfl
          rw [ite_eq_left_of_eq_true _ _ (eq_true htrue), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          unfold productState
          rw [hprod_split]
          have hxi : e.symm (a, r') i = a.1 := by simp [e, splitTwoSitesEquiv]
          have hxj : e.symm (a, r') j = a.2 := by simp [e, splitTwoSitesEquiv, hij.symm]
          have hyi : e.symm (b, r') i = b.1 := by simp [e, splitTwoSitesEquiv]
          have hyj : e.symm (b, r') j = b.2 := by simp [e, splitTwoSitesEquiv, hij.symm]
          have hxk : ∀ k : {k : Fin n // k ≠ i ∧ k ≠ j}, e.symm (a, r') k.1 = r' k := fun k => by
            simp [e, splitTwoSitesEquiv, k.2.1, k.2.2]
          have hyk : ∀ k : {k : Fin n // k ≠ i ∧ k ≠ j}, e.symm (b, r') k.1 = r' k := fun k => by
            simp [e, splitTwoSitesEquiv, k.2.1, k.2.2]
          simp only [hxi, hxj, hyi, hyj, hxk, hyk, twoQubitKron, Prod.mk.eta]
          ring
        · have hfalse : ¬(∀ k : Fin n, k ≠ i → k ≠ j → e.symm (a, r) k = e.symm (b, r') k) :=
            fun h => hrr ((hcond r').mp h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse), ite_eq_right_of_eq_false _ _ (eq_false hrr), zero_mul]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    trans (∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
        P a b * twoQubitKron (blochMat (θ i)) (blochMat (θ j)) b a) *
      (∑ r : {k : Fin n // k ≠ i ∧ k ≠ j} → Fin 2,
        ∏ k : {k : Fin n // k ≠ i ∧ k ≠ j}, blochMat (θ k.1) (r k) (r k))
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
    · rw [hrest_sum, mul_one, Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply]
  · intro x
    refine Fintype.sum_equiv e _ _ fun y => ?_
    rw [e.symm_apply_apply, e.symm_apply_apply]

/-! ## 2. Unitary ZYZ Euler Implementation of `SO(3)` Rotations and Real `3 × 3` Signed SVD -/

/-- Proper orthogonal `3 × 3` real matrices `SO(3)`. -/
def IsSO3 (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Rᵀ * R = 1 ∧ R.det = 1

lemma IsSO3.mul_transpose {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) :
    R * Rᵀ = 1 :=
  mul_eq_one_comm.mp hR.1

lemma IsSO3.one : IsSO3 (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨by simp, Matrix.det_one⟩

lemma IsSO3.transpose {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) : IsSO3 Rᵀ :=
  ⟨by simpa using hR.mul_transpose, by rw [Matrix.det_transpose]; exact hR.2⟩

lemma IsSO3.mul {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ} (h₁ : IsSO3 R₁) (h₂ : IsSO3 R₂) :
    IsSO3 (R₁ * R₂) := by
  refine ⟨?_, by rw [Matrix.det_mul, h₁.2, h₂.2, mul_one]⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R₁ᵀ R₁ R₂, h₁.1,
    Matrix.one_mul, h₂.1]

lemma so3AxisRot_isSO3 (a : Fin 3) (φ : ℝ) : IsSO3 (so3AxisRot a φ) := by
  have hcs := Real.cos_sq_add_sin_sq φ
  fin_cases a
  · refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [so3AxisRot, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
    · simp [so3AxisRot, Matrix.det_fin_three]; linarith
  · refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [so3AxisRot, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
    · simp [so3AxisRot, Matrix.det_fin_three]; linarith
  · refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [so3AxisRot, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
    · simp [so3AxisRot, Matrix.det_fin_three]; linarith

lemma exists_angle_cos_sin {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = c ∧ Real.sin φ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hsq : Real.sqrt (1 - c ^ 2) = |s| := by
    rw [show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, ?_⟩
    rw [Real.sin_arccos, hsq, abs_of_nonneg hs]
  · refine ⟨-Real.arccos c, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hc1 hc2]
    · rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg (lt_of_not_ge hs), neg_neg]

lemma mat3_eq_so3Z {Q : Matrix (Fin 3) (Fin 3) ℝ} {γ : ℝ}
    (h00 : Q 0 0 = Real.cos γ) (h01 : Q 0 1 = -Real.sin γ) (h02 : Q 0 2 = 0)
    (h10 : Q 1 0 = Real.sin γ) (h11 : Q 1 1 = Real.cos γ) (h12 : Q 1 2 = 0)
    (h20 : Q 2 0 = 0) (h21 : Q 2 1 = 0) (h22 : Q 2 2 = 1) :
    Q = so3AxisRot 2 γ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3AxisRot, h00, h01, h02, h10, h11, h12, h20, h21, h22]

set_option maxHeartbeats 400000 in
/-- ZYZ Euler decomposition for every `R ∈ SO(3)`. -/
lemma so3_euler_zyz {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) :
    ∃ α β γ : ℝ, R = so3AxisRot 2 α * so3AxisRot 1 β * so3AxisRot 2 γ := by
  have hcol2 : R 0 2 ^ 2 + R 1 2 ^ 2 + R 2 2 ^ 2 = 1 := by
    have h := congrFun (congrFun hR.1 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at h
    linarith
  have hz1 : -1 ≤ R 2 2 := by nlinarith [sq_nonneg (R 0 2), sq_nonneg (R 1 2)]
  have hz2 : R 2 2 ≤ 1 := by nlinarith [sq_nonneg (R 0 2), sq_nonneg (R 1 2)]
  set β : ℝ := Real.arccos (R 2 2)
  have hcosβ : Real.cos β = R 2 2 := Real.cos_arccos hz1 hz2
  have hsinβ_nn : 0 ≤ Real.sin β := Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsinβ_sq : Real.sin β ^ 2 = R 0 2 ^ 2 + R 1 2 ^ 2 := by
    have := Real.cos_sq_add_sin_sq β; rw [hcosβ] at this; linarith
  have hex_α : ∃ α : ℝ, Real.cos α * Real.sin β = R 0 2 ∧ Real.sin α * Real.sin β = R 1 2 := by
    by_cases hs0 : Real.sin β = 0
    · refine ⟨0, ?_, ?_⟩
      · have h0 : R 0 2 = 0 := by nlinarith [sq_nonneg (R 1 2)]
        simp [hs0, h0]
      · have h1 : R 1 2 = 0 := by nlinarith [sq_nonneg (R 0 2)]
        simp [hs0, h1]
    · have hcs : (R 0 2 / Real.sin β) ^ 2 + (R 1 2 / Real.sin β) ^ 2 = 1 := by
        field_simp [hs0]; linarith
      obtain ⟨α, hca, hsa⟩ := exists_angle_cos_sin hcs
      exact ⟨α, by rw [hca]; field_simp [hs0], by rw [hsa]; field_simp [hs0]⟩
  obtain ⟨α, hα0, hα1⟩ := hex_α
  obtain ⟨P, hP_def⟩ : ∃ P : Matrix (Fin 3) (Fin 3) ℝ, P = so3AxisRot 2 α * so3AxisRot 1 β := ⟨_, rfl⟩
  have hP : IsSO3 P := hP_def ▸ (so3AxisRot_isSO3 2 α).mul (so3AxisRot_isSO3 1 β)
  have hPcol2 : P 0 2 = R 0 2 ∧ P 1 2 = R 1 2 ∧ P 2 2 = R 2 2 := by
    rw [hP_def]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [so3AxisRot, Matrix.mul_apply, Fin.sum_univ_three, hα0, hα1, hcosβ]
  obtain ⟨Q, hQ_def⟩ : ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q = Pᵀ * R := ⟨_, rfl⟩
  have hQ : IsSO3 Q := hQ_def ▸ hP.transpose.mul hR
  have hQ02 : Q 0 2 = 0 := by
    have hP02 : (Pᵀ * P) 0 2 = 0 := by
      have h := congrFun (congrFun hP.1 0) 2; simpa using h
    calc Q 0 2 = ∑ k : Fin 3, P k 0 * R k 2 := by rw [hQ_def]; simp [Matrix.mul_apply]
      _ = ∑ k : Fin 3, P k 0 * P k 2 := by simp [Fin.sum_univ_three, hPcol2.1, hPcol2.2.1, hPcol2.2.2]
      _ = (Pᵀ * P) 0 2 := by simp [Matrix.mul_apply]
      _ = 0 := hP02
  have hQ12 : Q 1 2 = 0 := by
    have hP12 : (Pᵀ * P) 1 2 = 0 := by
      have h := congrFun (congrFun hP.1 1) 2; simpa using h
    calc Q 1 2 = ∑ k : Fin 3, P k 1 * R k 2 := by rw [hQ_def]; simp [Matrix.mul_apply]
      _ = ∑ k : Fin 3, P k 1 * P k 2 := by simp [Fin.sum_univ_three, hPcol2.1, hPcol2.2.1, hPcol2.2.2]
      _ = (Pᵀ * P) 1 2 := by simp [Matrix.mul_apply]
      _ = 0 := hP12
  have hQ22 : Q 2 2 = 1 := by
    calc Q 2 2 = ∑ k : Fin 3, P k 2 * R k 2 := by rw [hQ_def]; simp [Matrix.mul_apply]
      _ = R 0 2 ^ 2 + R 1 2 ^ 2 + R 2 2 ^ 2 := by
        simp [Fin.sum_univ_three, hPcol2.1, hPcol2.2.1, hPcol2.2.2]; ring
      _ = 1 := hcol2
  have hQrow2 : Q 2 0 ^ 2 + Q 2 1 ^ 2 + Q 2 2 ^ 2 = 1 := by
    have h := congrFun (congrFun hQ.mul_transpose 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at h
    linarith
  have hQ20 : Q 2 0 = 0 := by rw [hQ22] at hQrow2; nlinarith [sq_nonneg (Q 2 1)]
  have hQ21 : Q 2 1 = 0 := by rw [hQ22] at hQrow2; nlinarith [sq_nonneg (Q 2 0)]
  have hQc0 : Q 0 0 ^ 2 + Q 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hQ.1 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_three, hQ20] at h
    linarith
  have hQc1 : Q 0 1 ^ 2 + Q 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hQ.1 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_three, hQ21] at h
    linarith
  have hQdet : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by
    have h := hQ.2
    rw [Matrix.det_fin_three] at h
    simp only [hQ02, hQ12, hQ20, hQ21, hQ22] at h
    linarith
  have hQ11 : Q 1 1 = Q 0 0 := by
    have hid : (Q 0 0 - Q 1 1) ^ 2 + (Q 0 1 + Q 1 0) ^ 2 =
        (Q 0 0 ^ 2 + Q 1 0 ^ 2) + (Q 0 1 ^ 2 + Q 1 1 ^ 2) - 2 * (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) := by ring
    nlinarith [sq_nonneg (Q 0 1 + Q 1 0)]
  have hQ01 : Q 0 1 = -Q 1 0 := by
    have hid : (Q 0 0 - Q 1 1) ^ 2 + (Q 0 1 + Q 1 0) ^ 2 =
        (Q 0 0 ^ 2 + Q 1 0 ^ 2) + (Q 0 1 ^ 2 + Q 1 1 ^ 2) - 2 * (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) := by ring
    nlinarith [sq_nonneg (Q 0 0 - Q 1 1)]
  obtain ⟨γ, hcγ, hsγ⟩ := exists_angle_cos_sin hQc0
  have hQ_eq : Q = so3AxisRot 2 γ :=
    mat3_eq_so3Z hcγ.symm (by rw [hQ01, hsγ]) hQ02 hsγ.symm (by rw [hQ11, hcγ]) hQ12 hQ20 hQ21 hQ22
  refine ⟨α, β, γ, ?_⟩
  calc R = (P * Pᵀ) * R := by rw [hP.mul_transpose, Matrix.one_mul]
    _ = P * Q := by rw [hQ_def, Matrix.mul_assoc]
    _ = so3AxisRot 2 α * so3AxisRot 1 β * so3AxisRot 2 γ := by rw [hP_def, hQ_eq]

/-- Every `R ∈ SO(3)` admits a single-qubit unitary `U` implementing
    the adjoint Pauli action `U σ_b Uᴴ = ∑_c R_{cb} σ_c` and `Uᴴ σ_c U = ∑_b R_{cb} σ_b`. -/
lemma exists_su2_of_so3 {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
      (∀ b : Fin 3, U * pauli b * Uᴴ = ∑ c : Fin 3, (R c b : ℂ) • pauli c) ∧
      (∀ c : Fin 3, Uᴴ * pauli c * U = ∑ b : Fin 3, (R c b : ℂ) • pauli b) := by
  obtain ⟨α, β, γ, rfl⟩ := so3_euler_zyz hR
  let U1 := su2AxisRot 2 α
  let U2 := su2AxisRot 1 β
  let U3 := su2AxisRot 2 γ
  let U := U1 * U2 * U3
  have hU1 := su2AxisRot_unitary 2 α
  have hU2 := su2AxisRot_unitary 1 β
  have hU3 := su2AxisRot_unitary 2 γ
  have hunit : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    constructor
    · dsimp only [U]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc U3ᴴ * (U2ᴴ * U1ᴴ) * (U1 * U2 * U3)
          = U3ᴴ * (U2ᴴ * ((U1ᴴ * U1) * U2)) * U3 := by simp [Matrix.mul_assoc]
        _ = U3ᴴ * (U2ᴴ * U2) * U3 := by rw [hU1.1, Matrix.one_mul]
        _ = U3ᴴ * U3 := by rw [hU2.1, Matrix.mul_one]
        _ = 1 := hU3.1
    · dsimp only [U]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc (U1 * U2 * U3) * (U3ᴴ * (U2ᴴ * U1ᴴ))
          = U1 * (U2 * (U3 * U3ᴴ) * U2ᴴ) * U1ᴴ := by simp [Matrix.mul_assoc]
        _ = U1 * (U2 * U2ᴴ) * U1ᴴ := by rw [hU3.2, Matrix.mul_one]
        _ = U1 * U1ᴴ := by rw [hU2.2, Matrix.mul_one]
        _ = 1 := hU1.2
  have hfwd : ∀ b : Fin 3, U * pauli b * Uᴴ =
      ∑ c : Fin 3, ((so3AxisRot 2 α * so3AxisRot 1 β * so3AxisRot 2 γ) c b : ℂ) • pauli c := by
    intro b
    have hstep3 : U3 * pauli b * U3ᴴ = ∑ d : Fin 3, (so3AxisRot 2 γ d b : ℂ) • pauli d :=
      su2AxisRot_conj_pauli 2 b γ
    have hstep2 : ∀ d : Fin 3, U2 * pauli d * U2ᴴ = ∑ e : Fin 3, (so3AxisRot 1 β e d : ℂ) • pauli e :=
      fun d => su2AxisRot_conj_pauli 1 d β
    have hstep1 : ∀ e : Fin 3, U1 * pauli e * U1ᴴ = ∑ c : Fin 3, (so3AxisRot 2 α c e : ℂ) • pauli c :=
      fun e => su2AxisRot_conj_pauli 2 e α
    calc U * pauli b * Uᴴ
        = U1 * (U2 * (U3 * pauli b * U3ᴴ) * U2ᴴ) * U1ᴴ := by
            dsimp only [U]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = U1 * (U2 * (∑ d : Fin 3, (so3AxisRot 2 γ d b : ℂ) • pauli d) * U2ᴴ) * U1ᴴ := by rw [hstep3]
      _ = U1 * (∑ d : Fin 3, (so3AxisRot 2 γ d b : ℂ) • (U2 * pauli d * U2ᴴ)) * U1ᴴ := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = ∑ d : Fin 3, (so3AxisRot 2 γ d b : ℂ) •
            ∑ e : Fin 3, (so3AxisRot 1 β e d : ℂ) • (U1 * pauli e * U1ᴴ) := by
            simp_rw [hstep2]
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = ∑ c : Fin 3, ((so3AxisRot 2 α * so3AxisRot 1 β * so3AxisRot 2 γ) c b : ℂ) • pauli c := by
            simp_rw [hstep1]
            ext p q
            simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
              Matrix.mul_apply, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul]
            ring
  have hbwd : ∀ c : Fin 3, Uᴴ * pauli c * U =
      ∑ b : Fin 3, ((so3AxisRot 2 α * so3AxisRot 1 β * so3AxisRot 2 γ) c b : ℂ) • pauli b := by
    intro c
    set R0 := so3AxisRot 2 α * so3AxisRot 1 β * so3AxisRot 2 γ
    have hR0 : IsSO3 R0 := ((so3AxisRot_isSO3 2 α).mul (so3AxisRot_isSO3 1 β)).mul (so3AxisRot_isSO3 2 γ)
    have hsum : U * (∑ b : Fin 3, (R0 c b : ℂ) • pauli b) * Uᴴ = pauli c := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hfwd]
      ext p q
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hswap : (∑ b : Fin 3, (R0 c b : ℂ) * ∑ d : Fin 3, (R0 d b : ℂ) * pauli d p q) =
          ∑ d : Fin 3, ((∑ b : Fin 3, R0 c b * R0 d b : ℝ) : ℂ) * pauli d p q := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hswap]
      have horth : ∀ d : Fin 3, (∑ b : Fin 3, R0 c b * R0 d b) = if c = d then 1 else 0 := fun d => by
        have h := congrFun (congrFun hR0.mul_transpose c) d
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      simp only [horth, apply_ite, Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    calc Uᴴ * pauli c * U
        = Uᴴ * (U * (∑ b : Fin 3, (R0 c b : ℂ) • pauli b) * Uᴴ) * U := by rw [hsum]
      _ = (Uᴴ * U) * (∑ b : Fin 3, (R0 c b : ℂ) • pauli b) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = ∑ b : Fin 3, (R0 c b : ℂ) • pauli b := by rw [hunit.1, Matrix.one_mul, Matrix.mul_one]
  exact ⟨U, hunit, hfwd, hbwd⟩

/-- 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Given a unit vector `u ∈ ℝ^3`, construct an explicit unit vector `v ⊥ u`. -/
noncomputable def perpUnit3 (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let e : Fin 3 → ℝ := if |u 0| ≤ |u 1| then ![1, 0, 0] else ![0, 1, 0]
  let w := cross3 u e
  let r := Real.sqrt (∑ k : Fin 3, (w k) ^ 2)
  fun k => w k / r

lemma perpUnit3_spec {u : Fin 3 → ℝ} (hu : ∑ k : Fin 3, (u k) ^ 2 = 1) :
    (∑ k : Fin 3, (perpUnit3 u k) ^ 2 = 1) ∧
    (∑ k : Fin 3, u k * perpUnit3 u k = 0) := by
  simp only [Fin.sum_univ_three] at hu
  unfold perpUnit3
  split_ifs with h01
  · have hu0_le : u 0 ^ 2 ≤ 1 / 2 := by
      have habs : u 0 ^ 2 ≤ u 1 ^ 2 := by
        have := mul_self_le_mul_self (abs_nonneg _) h01
        simpa [sq_abs, sq] using this
      nlinarith [sq_nonneg (u 2)]
    have hw_sq : ∑ k : Fin 3, (cross3 u ![1, 0, 0] k) ^ 2 = u 1 ^ 2 + u 2 ^ 2 := by
      simp [cross3, Fin.sum_univ_three]; ring
    have hw_pos : 0 < ∑ k : Fin 3, (cross3 u ![1, 0, 0] k) ^ 2 := by linarith
    have hr_pos : 0 < Real.sqrt (∑ k : Fin 3, (cross3 u ![1, 0, 0] k) ^ 2) := Real.sqrt_pos.mpr hw_pos
    have hr_sq : Real.sqrt (∑ k : Fin 3, (cross3 u ![1, 0, 0] k) ^ 2) ^ 2 =
        ∑ k : Fin 3, (cross3 u ![1, 0, 0] k) ^ 2 := Real.sq_sqrt hw_pos.le
    constructor
    · simp only [div_pow, ← Finset.sum_div, hr_sq, div_self hw_pos.ne']
    · simp only [Fin.sum_univ_three, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [hr_pos.ne']; ring
  · have hu1_le : u 1 ^ 2 ≤ 1 / 2 := by
      have habs : u 1 ^ 2 ≤ u 0 ^ 2 := by
        have hlt : |u 1| ≤ |u 0| := le_of_not_ge h01
        have := mul_self_le_mul_self (abs_nonneg _) hlt
        simpa [sq_abs, sq] using this
      nlinarith [sq_nonneg (u 2)]
    have hw_sq : ∑ k : Fin 3, (cross3 u ![0, 1, 0] k) ^ 2 = u 0 ^ 2 + u 2 ^ 2 := by
      simp [cross3, Fin.sum_univ_three]; ring
    have hw_pos : 0 < ∑ k : Fin 3, (cross3 u ![0, 1, 0] k) ^ 2 := by linarith
    have hr_pos : 0 < Real.sqrt (∑ k : Fin 3, (cross3 u ![0, 1, 0] k) ^ 2) := Real.sqrt_pos.mpr hw_pos
    have hr_sq : Real.sqrt (∑ k : Fin 3, (cross3 u ![0, 1, 0] k) ^ 2) ^ 2 =
        ∑ k : Fin 3, (cross3 u ![0, 1, 0] k) ^ 2 := Real.sq_sqrt hw_pos.le
    constructor
    · simp only [div_pow, ← Finset.sum_div, hr_sq, div_self hw_pos.ne']
    · simp only [Fin.sum_univ_three, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [hr_pos.ne']; ring

lemma cross3_orthonormal_so3 {u v : Fin 3 → ℝ}
    (hu : ∑ k : Fin 3, (u k) ^ 2 = 1) (hv : ∑ k : Fin 3, (v k) ^ 2 = 1)
    (huv : ∑ k : Fin 3, u k * v k = 0) :
    let w := cross3 u v
    (∑ k : Fin 3, (w k) ^ 2 = 1) ∧
    (∑ k : Fin 3, u k * w k = 0) ∧
    (∑ k : Fin 3, v k * w k = 0) ∧
    IsSO3 (Matrix.of fun r c => ![u, v, w] c r) := by
  simp only [Fin.sum_univ_three] at hu hv huv
  dsimp only
  have hw1 : ∑ k : Fin 3, (cross3 u v k) ^ 2 = 1 := by
    simp only [Fin.sum_univ_three, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hid : (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
          (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 := by ring
    rw [hid, hu, hv, huv]; ring
  have huw : ∑ k : Fin 3, u k * cross3 u v k = 0 := by
    simp only [Fin.sum_univ_three, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hvw : ∑ k : Fin 3, v k * cross3 u v k = 0 := by
    simp only [Fin.sum_univ_three, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine ⟨hw1, huw, hvw, ?_, ?_⟩
  · ext i j
    simp only [Fin.sum_univ_three] at hw1 huw hvw
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, cross3]
    linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * hu + hv - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * huv

/-- Given three pairwise orthogonal vectors `b 0, b 1, b 2 ∈ ℝ^3`, construct `U ∈ SO(3)` and
    signed scalars `t : Fin 3 → ℝ` such that `b k = t k • (U col k)`. -/
lemma exists_so3_of_orth_cols (b : Fin 3 → Fin 3 → ℝ)
    (horth : ∀ i j : Fin 3, i ≠ j → ∑ r : Fin 3, b i r * b j r = 0) :
    ∃ (U : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ),
      IsSO3 U ∧ ∀ k r : Fin 3, b k r = t k * U r k := by
  let s : Fin 3 → ℝ := fun k => Real.sqrt (∑ r : Fin 3, (b k r) ^ 2)
  have hs_nn : ∀ k, 0 ≤ s k := fun k => Real.sqrt_nonneg _
  have hs_sq : ∀ k, (s k) ^ 2 = ∑ r : Fin 3, (b k r) ^ 2 := fun k =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb_zero_of_s : ∀ k, s k = 0 → ∀ r, b k r = 0 := fun k hk r => by
    have hsum0 : ∑ i : Fin 3, (b k i) ^ 2 = 0 := by rw [← hs_sq k, hk]; ring
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 r (Finset.mem_univ r))
  let u : Fin 3 → Fin 3 → ℝ := fun k r => b k r / s k
  have hu_unit : ∀ k, s k ≠ 0 → ∑ r : Fin 3, (u k r) ^ 2 = 1 := fun k hk => by
    simp only [u, div_pow, ← Finset.sum_div, ← hs_sq k, div_self (pow_ne_zero 2 hk)]
  have hu_orth : ∀ i j, i ≠ j → s i ≠ 0 → s j ≠ 0 → ∑ r : Fin 3, u i r * u j r = 0 := by
    intro i j hij _ _
    have hrew : ∑ r : Fin 3, (b i r / s i) * (b j r / s j) =
        (∑ r : Fin 3, b i r * b j r) / (s i * s j) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by ring
    change ∑ r : Fin 3, (b i r / s i) * (b j r / s j) = 0
    rw [hrew, horth i j hij, zero_div]
  have hb_eq_su : ∀ k r, s k ≠ 0 → b k r = s k * u k r := fun k r hk => by
    dsimp only [u]; field_simp [hk]
  -- Helper: given an `SO(3)` matrix from an even permutation of 3 orthonormal cols,
  -- handle all 8 zero/nonzero patterns of `(s 0, s 1, s 2)`
  by_cases h0 : s 0 = 0 <;> by_cases h1 : s 1 = 0 <;> by_cases h2 : s 2 = 0
  · -- (0, 0, 0)
    refine ⟨1, 0, IsSO3.one, fun k r => ?_⟩
    fin_cases k
    · simp [hb_zero_of_s 0 h0 r]
    · simp [hb_zero_of_s 1 h1 r]
    · simp [hb_zero_of_s 2 h2 r]
  · -- (0, 0, +)
    have h2u := hu_unit 2 h2
    have hp := perpUnit3_spec h2u
    have hc := cross3_orthonormal_so3 h2u hp.1 hp.2
    -- Columns in order `(perpUnit3 (u 2), cross3 (u 2) (perpUnit3 (u 2)), u 2)` is an even cyclic shift!
    let U0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c => ![u 2, perpUnit3 (u 2), cross3 (u 2) (perpUnit3 (u 2))] c r
    let Pcyc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
    have hPcyc : IsSO3 Pcyc := by
      refine ⟨?_, by simp [Pcyc, Matrix.det_fin_three]⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Pcyc, Matrix.mul_apply, Fin.sum_univ_three]
    refine ⟨U0 * Pcyc, ![0, 0, s 2], hc.2.2.2.mul hPcyc, fun k r => ?_⟩
    fin_cases k
    · simp [hb_zero_of_s 0 h0 r]
    · simp [hb_zero_of_s 1 h1 r]
    · simpa [Pcyc, U0, Matrix.mul_apply, Fin.sum_univ_three] using hb_eq_su 2 r h2
  · -- (0, +, 0)
    have h1u := hu_unit 1 h1
    have hp := perpUnit3_spec h1u
    have hc := cross3_orthonormal_so3 h1u hp.1 hp.2
    let U0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c => ![u 1, perpUnit3 (u 1), cross3 (u 1) (perpUnit3 (u 1))] c r
    let Pcyc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
    have hPcyc : IsSO3 Pcyc := by
      refine ⟨?_, by simp [Pcyc, Matrix.det_fin_three]⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Pcyc, Matrix.mul_apply, Fin.sum_univ_three]
    refine ⟨U0 * Pcyc, ![0, s 1, 0], hc.2.2.2.mul hPcyc, fun k r => ?_⟩
    fin_cases k
    · simp [hb_zero_of_s 0 h0 r]
    · simpa [Pcyc, U0, Matrix.mul_apply, Fin.sum_univ_three] using hb_eq_su 1 r h1
    · simp [hb_zero_of_s 2 h2 r]
  · -- (0, +, +)
    have hc := cross3_orthonormal_so3 (hu_unit 1 h1) (hu_unit 2 h2) (hu_orth 1 2 (by decide) h1 h2)
    let U0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c => ![u 1, u 2, cross3 (u 1) (u 2)] c r
    let Pcyc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
    have hPcyc : IsSO3 Pcyc := by
      refine ⟨?_, by simp [Pcyc, Matrix.det_fin_three]⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Pcyc, Matrix.mul_apply, Fin.sum_univ_three]
    refine ⟨U0 * Pcyc, ![0, s 1, s 2], hc.2.2.2.mul hPcyc, fun k r => ?_⟩
    fin_cases k
    · simp [hb_zero_of_s 0 h0 r]
    · simpa [Pcyc, U0, Matrix.mul_apply, Fin.sum_univ_three] using hb_eq_su 1 r h1
    · simpa [Pcyc, U0, Matrix.mul_apply, Fin.sum_univ_three] using hb_eq_su 2 r h2
  · -- (+, 0, 0)
    have h0u := hu_unit 0 h0
    have hp := perpUnit3_spec h0u
    have hc := cross3_orthonormal_so3 h0u hp.1 hp.2
    refine ⟨Matrix.of fun r c => ![u 0, perpUnit3 (u 0), cross3 (u 0) (perpUnit3 (u 0))] c r,
      ![s 0, 0, 0], hc.2.2.2, fun k r => ?_⟩
    fin_cases k
    · simpa using hb_eq_su 0 r h0
    · simp [hb_zero_of_s 1 h1 r]
    · simp [hb_zero_of_s 2 h2 r]
  · -- (+, 0, +)
    have hc := cross3_orthonormal_so3 (hu_unit 2 h2) (hu_unit 0 h0) (hu_orth 2 0 (by decide) h2 h0)
    let U0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c => ![u 2, u 0, cross3 (u 2) (u 0)] c r
    let Pcyc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
    have hPcyc : IsSO3 Pcyc := by
      refine ⟨?_, by simp [Pcyc, Matrix.det_fin_three]⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Pcyc, Matrix.mul_apply, Fin.sum_univ_three]
    refine ⟨U0 * Pcyc, ![s 0, 0, s 2], hc.2.2.2.mul hPcyc, fun k r => ?_⟩
    fin_cases k
    · simpa [Pcyc, U0, Matrix.mul_apply, Fin.sum_univ_three] using hb_eq_su 0 r h0
    · simp [hb_zero_of_s 1 h1 r]
    · simpa [Pcyc, U0, Matrix.mul_apply, Fin.sum_univ_three] using hb_eq_su 2 r h2
  · -- (+, +, 0)
    have hc := cross3_orthonormal_so3 (hu_unit 0 h0) (hu_unit 1 h1) (hu_orth 0 1 (by decide) h0 h1)
    refine ⟨Matrix.of fun r c => ![u 0, u 1, cross3 (u 0) (u 1)] c r,
      ![s 0, s 1, 0], hc.2.2.2, fun k r => ?_⟩
    fin_cases k
    · simpa using hb_eq_su 0 r h0
    · simpa using hb_eq_su 1 r h1
    · simp [hb_zero_of_s 2 h2 r]
  · -- (+, +, +)
    let U0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c => u c r
    have hU0_orth : U0ᵀ * U0 = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, U0, Matrix.of_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        have h : s i ≠ 0 := by fin_cases i <;> assumption
        simpa [sq] using hu_unit i h
      · have hi : s i ≠ 0 := by fin_cases i <;> assumption
        have hj : s j ≠ 0 := by fin_cases j <;> assumption
        simpa [hij] using hu_orth i j hij hi hj
    have hdet_sq : U0.det ^ 2 = 1 := by
      have h := congrArg Matrix.det hU0_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      linarith
    have hdet_pm : U0.det = 1 ∨ U0.det = -1 := sq_eq_one_iff.mp hdet_sq
    rcases hdet_pm with hpos | hneg
    · refine ⟨U0, s, ⟨hU0_orth, hpos⟩, fun k r => ?_⟩
      have hk : s k ≠ 0 := by fin_cases k <;> assumption
      exact hb_eq_su k r hk
    · let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
      have hJ_orth : Jᵀ * J = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_three]
      have hJ_det : J.det = -1 := by simp [J, Matrix.det_diagonal, Fin.prod_univ_three]
      refine ⟨U0 * J, ![s 0, s 1, -s 2], ⟨?_, ?_⟩, fun k r => ?_⟩
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U0ᵀ U0 J, hU0_orth,
          Matrix.one_mul, hJ_orth]
      · rw [Matrix.det_mul, hneg, hJ_det]; norm_num
      · fin_cases k
        · simpa [J, U0, Matrix.mul_apply, Fin.sum_univ_three] using hb_eq_su 0 r h0
        · simpa [J, U0, Matrix.mul_apply, Fin.sum_univ_three] using hb_eq_su 1 r h1
        · simpa [J, U0, Matrix.mul_apply, Fin.sum_univ_three] using hb_eq_su 2 r h2

/-- Real `3 × 3` signed singular value decomposition with proper rotations `U, V ∈ SO(3)`:
    for every `T : Matrix (Fin 3) (Fin 3) ℝ`, there exist `U, V ∈ SO(3)` and `t : Fin 3 → ℝ`
    with `Uᵀ * T * V = Matrix.diagonal t`. -/
lemma exists_signed_svd_fin3 (T : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ (U V : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ),
      IsSO3 U ∧ IsSO3 V ∧ Uᵀ * T * V = Matrix.diagonal t := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := Tᵀ * T
  have hS : S.IsHermitian := by
    change (Tᵀ * T)ᴴ = Tᵀ * T
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]
  let b := hS.eigenvectorBasis
  let ev := hS.eigenvalues
  let V0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c => b c r
  have hV0_orth : V0ᵀ * V0 = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V0, Matrix.of_apply, Matrix.one_apply]
    have hi := b.orthonormal.1
    have hij := b.orthonormal.2
    by_cases h : i = j
    · subst h
      have h1 : ‖b i‖ = 1 := hi i
      have hsq : ∑ r : Fin 3, (b i r) ^ 2 = 1 := by
        have := congrArg (· ^ 2) h1
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      simpa [sq] using hsq
    · have h0 : @inner ℝ _ _ (b i) (b j) = 0 := hij h
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa [dotProduct, mul_comm, h] using h0
  have hV0_eig : ∀ i j : Fin 3, i ≠ j → (V0ᵀ * S * V0) i j = 0 := by
    intro i j hij
    have hmul : S.mulVec (fun r => b j r) = ev j • (fun r => b j r) := by
      have h := hS.mulVec_eigenvectorBasis j
      simpa using h
    calc (V0ᵀ * S * V0) i j
        = ∑ r : Fin 3, b i r * (S.mulVec (fun s => b j s)) r := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, V0,
              Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      _ = ev j * ∑ r : Fin 3, b i r * b j r := by
            rw [hmul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by simp; ring
      _ = ev j * (V0ᵀ * V0) i j := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, V0, Matrix.of_apply]
      _ = 0 := by rw [hV0_orth, Matrix.one_apply_ne hij, mul_zero]
  -- Ensure `V.det = 1` by flipping column 2 if `V0.det = -1`
  have hdet_sq : V0.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hV0_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; linarith
  let J : Matrix (Fin 3) (Fin 3) ℝ :=
    if V0.det = 1 then 1 else Matrix.diagonal ![1, 1, -1]
  have hJ_orth : Jᵀ * J = 1 := by
    dsimp only [J]; split_ifs
    · simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  let V : Matrix (Fin 3) (Fin 3) ℝ := V0 * J
  have hV : IsSO3 V := by
    refine ⟨?_, ?_⟩
    · dsimp only [V]
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V0ᵀ V0 J, hV0_orth,
        Matrix.one_mul, hJ_orth]
    · dsimp only [V, J]; rw [Matrix.det_mul]
      split_ifs with hd
      · simp [hd]
      · have hneg : V0.det = -1 := (sq_eq_one_iff.mp hdet_sq).resolve_left hd
        simp [hneg, Matrix.det_diagonal, Fin.prod_univ_three]
  have hB_orth : ∀ i j : Fin 3, i ≠ j → ∑ r : Fin 3, (T * V) r i * (T * V) r j = 0 := by
    intro i j hij
    have h1 : ∑ r : Fin 3, (T * V) r i * (T * V) r j = (Jᵀ * (V0ᵀ * S * V0) * J) i j := by
      have hprod : (T * V)ᵀ * (T * V) = Jᵀ * (V0ᵀ * S * V0) * J := by
        dsimp only [V, S]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      calc ∑ r : Fin 3, (T * V) r i * (T * V) r j
          = ((T * V)ᵀ * (T * V)) i j := by simp only [Matrix.mul_apply, Matrix.transpose_apply]
        _ = (Jᵀ * (V0ᵀ * S * V0) * J) i j := congrFun (congrFun hprod i) j
    rw [h1]
    dsimp only [J]; split_ifs
    · simpa using hV0_eig i j hij
    · have hmid : (∑ j_1 : Fin 3, (∑ k : Fin 3, V0 k i * S k j_1) * V0 j_1 j) = 0 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using hV0_eig i j hij
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal, Matrix.of_apply,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, ite_mul, zero_mul, hmid]
  obtain ⟨U, t, hU, hcol⟩ := exists_so3_of_orth_cols (fun k r => (T * V) r k) hB_orth
  refine ⟨U, V, t, hU, hV, ?_⟩
  ext i j
  calc (Uᵀ * T * V) i j
      = ∑ r : Fin 3, U r i * (T * V) r j := by
          rw [Matrix.mul_assoc]; simp [Matrix.mul_apply]
    _ = ∑ r : Fin 3, U r i * (t j * U r j) := by
          refine Finset.sum_congr rfl fun r _ => by rw [hcol j r]
    _ = t j * (Uᵀ * U) i j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
    _ = Matrix.diagonal t i j := by
          rw [hU.1, Matrix.one_apply, Matrix.diagonal_apply]
          split_ifs with h
          · subst h; ring
          · ring

/-! ## 3. Local Unitary Conjugation of States, Projectors, and Strict Quadraticity -/

lemma twoQubitKron_unitary {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) :
    (twoQubitKron U V)ᴴ * twoQubitKron U V = 1 ∧ twoQubitKron U V * (twoQubitKron U V)ᴴ = 1 := by
  constructor
  · rw [twoQubitKron_conjTranspose, twoQubitKron_mul, hU.1, hV.1, twoQubitKron_one_one]
  · rw [twoQubitKron_conjTranspose, twoQubitKron_mul, hU.2, hV.2, twoQubitKron_one_one]

lemma pauliState_conj_local_so3 {U V : Matrix (Fin 3) (Fin 3) ℝ}
    {Uq Vq : Matrix (Fin 2) (Fin 2) ℂ}
    (hUq : Uqᴴ * Uq = 1 ∧ Uq * Uqᴴ = 1) (hVq : Vqᴴ * Vq = 1 ∧ Vq * Vqᴴ = 1)
    (hU_act : ∀ c : Fin 3, Uqᴴ * pauli c * Uq = ∑ d : Fin 3, (U c d : ℂ) • pauli d)
    (hV_act : ∀ c : Fin 3, Vqᴴ * pauli c * Vq = ∑ d : Fin 3, (V c d : ℂ) • pauli d)
    (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    let W := twoQubitKron Uq Vq
    Wᴴ * pauliState a b T * W = pauliState (Uᵀ.mulVec a) (Vᵀ.mulVec b) (Uᵀ * T * V) := by
  dsimp only
  set W := twoQubitKron Uq Vq
  have hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := twoQubitKron_unitary hUq hVq
  have h1 : Wᴴ * 1 * W = 1 := by rw [Matrix.mul_one, hW.1]
  have hL : ∀ c : Fin 3, Wᴴ * twoQubitKron (pauli c) 1 * W =
      ∑ d : Fin 3, (U c d : ℂ) • twoQubitKron (pauli d) 1 := by
    intro c
    calc Wᴴ * twoQubitKron (pauli c) 1 * W
        = twoQubitKron (Uqᴴ * pauli c * Uq) (Vqᴴ * 1 * Vq) := by
            dsimp only [W]; rw [twoQubitKron_conjTranspose, twoQubitKron_mul, twoQubitKron_mul]
      _ = twoQubitKron (∑ d : Fin 3, (U c d : ℂ) • pauli d) 1 := by
            rw [hU_act c, Matrix.mul_one, hVq.1]
      _ = ∑ d : Fin 3, (U c d : ℂ) • twoQubitKron (pauli d) 1 := by
            ext ⟨i1, i2⟩ ⟨j1, j2⟩
            simp only [twoQubitKron, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ => by ring
  have hR : ∀ c : Fin 3, Wᴴ * twoQubitKron 1 (pauli c) * W =
      ∑ d : Fin 3, (V c d : ℂ) • twoQubitKron 1 (pauli d) := by
    intro c
    calc Wᴴ * twoQubitKron 1 (pauli c) * W
        = twoQubitKron (Uqᴴ * 1 * Uq) (Vqᴴ * pauli c * Vq) := by
            dsimp only [W]; rw [twoQubitKron_conjTranspose, twoQubitKron_mul, twoQubitKron_mul]
      _ = twoQubitKron 1 (∑ d : Fin 3, (V c d : ℂ) • pauli d) := by
            rw [hV_act c, Matrix.mul_one, hUq.1]
      _ = ∑ d : Fin 3, (V c d : ℂ) • twoQubitKron 1 (pauli d) := by
            ext ⟨i1, i2⟩ ⟨j1, j2⟩
            simp only [twoQubitKron, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
  have hLR : ∀ c d : Fin 3, Wᴴ * twoQubitKron (pauli c) (pauli d) * W =
      ∑ c' : Fin 3, ∑ d' : Fin 3, ((U c c' * V d d' : ℝ) : ℂ) • twoQubitKron (pauli c') (pauli d') := by
    intro c d
    calc Wᴴ * twoQubitKron (pauli c) (pauli d) * W
        = twoQubitKron (Uqᴴ * pauli c * Uq) (Vqᴴ * pauli d * Vq) := by
            dsimp only [W]; rw [twoQubitKron_conjTranspose, twoQubitKron_mul, twoQubitKron_mul]
      _ = twoQubitKron (∑ c' : Fin 3, (U c c' : ℂ) • pauli c')
            (∑ d' : Fin 3, (V d d' : ℂ) • pauli d') := by rw [hU_act c, hV_act d]
      _ = ∑ c' : Fin 3, ∑ d' : Fin 3,
            ((U c c' * V d d' : ℝ) : ℂ) • twoQubitKron (pauli c') (pauli d') := by
            ext ⟨i1, i2⟩ ⟨j1, j2⟩
            simp only [twoQubitKron, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Complex.ofReal_mul]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d' _ => by ring
  unfold pauliState
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, h1, hL, hR, hLR]
  congr 1
  · congr 1
    · congr 1
      ext p q
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
    · ext p q
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
  · ext p q
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Complex.ofReal_add, Complex.ofReal_mul, Fin.sum_univ_three]
    ring

lemma unitary_conj_preserves_state {W ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) (hρ : IsTwoQubitState ρ) :
    IsTwoQubitState (Wᴴ * ρ * W) := by
  refine ⟨hρ.1.conjTranspose_mul_mul_same W, ?_⟩
  rw [Matrix.trace_mul_cycle, hW.2, Matrix.one_mul, hρ.2]

lemma unitary_conj_preserves_projector {W P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) (hP : IsTwoQubitProjector P) :
    IsTwoQubitProjector (Wᴴ * P * W) := by
  refine ⟨?_, ?_⟩
  · change (Wᴴ * P * W)ᴴ = Wᴴ * P * W
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hP.1.eq, Matrix.mul_assoc]
  · calc (Wᴴ * P * W) * (Wᴴ * P * W)
        = Wᴴ * P * (W * Wᴴ) * P * W := by simp [Matrix.mul_assoc]
      _ = Wᴴ * (P * P) * W := by rw [hW.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Wᴴ * P * W := by rw [hP.2]

lemma unitary_conj_preserves_rank {W P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) :
    (Wᴴ * P * W).rank = P.rank := by
  have h1 : (Wᴴ * P * W).rank ≤ P.rank :=
    le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  have h2 : P.rank ≤ (Wᴴ * P * W).rank := by
    have heq : W * (Wᴴ * P * W) * Wᴴ = P := by
      calc W * (Wᴴ * P * W) * Wᴴ = (W * Wᴴ) * P * (W * Wᴴ) := by simp [Matrix.mul_assoc]
        _ = P := by rw [hW.2, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [← heq]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  exact le_antisymm h1 h2

lemma unitary_conj_preserves_trace_mul {W P Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) :
    ((Wᴴ * P * W) * (Wᴴ * Q * W)).trace = (P * Q).trace := by
  calc ((Wᴴ * P * W) * (Wᴴ * Q * W)).trace
      = (Wᴴ * (P * (W * Wᴴ) * Q) * W).trace := by simp [Matrix.mul_assoc]
    _ = (Wᴴ * (P * Q) * W).trace := by rw [hW.2, Matrix.mul_one]
    _ = (W * Wᴴ * (P * Q)).trace := by rw [Matrix.trace_mul_cycle]
    _ = (P * Q).trace := by rw [hW.2, Matrix.one_mul]

lemma local_so3_conj_preserves_strictlyQuadratic
    {U V : Matrix (Fin 3) (Fin 3) ℝ} {Uq Vq : Matrix (Fin 2) (Fin 2) ℂ}
    (hUq : Uqᴴ * Uq = 1 ∧ Uq * Uqᴴ = 1) (hVq : Vqᴴ * Vq = 1 ∧ Vq * Vqᴴ = 1)
    (hU_fwd : ∀ b : Fin 3, Uq * pauli b * Uqᴴ = ∑ c : Fin 3, (U c b : ℂ) • pauli c)
    (hV_fwd : ∀ b : Fin 3, Vq * pauli b * Vqᴴ = ∑ c : Fin 3, (V c b : ℂ) • pauli c)
    {P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hsq : IsStrictlyQuadratic P) :
    IsStrictlyQuadratic ((twoQubitKron Uq Vq)ᴴ * P * twoQubitKron Uq Vq) := by
  set W := twoQubitKron Uq Vq
  intro a
  constructor
  · have hstep : W * twoQubitKron (pauli a) 1 * Wᴴ =
        ∑ c : Fin 3, (U c a : ℂ) • twoQubitKron (pauli c) 1 := by
      calc W * twoQubitKron (pauli a) 1 * Wᴴ
          = twoQubitKron (Uq * pauli a * Uqᴴ) (Vq * 1 * Vqᴴ) := by
              dsimp only [W]; rw [twoQubitKron_conjTranspose, twoQubitKron_mul, twoQubitKron_mul]
        _ = twoQubitKron (∑ c : Fin 3, (U c a : ℂ) • pauli c) 1 := by
              rw [hU_fwd a, Matrix.mul_one, hVq.2]
        _ = ∑ c : Fin 3, (U c a : ℂ) • twoQubitKron (pauli c) 1 := by
              ext ⟨i1, i2⟩ ⟨j1, j2⟩
              simp only [twoQubitKron, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => by ring
    calc (Wᴴ * P * W * twoQubitKron (pauli a) 1).trace
        = (Wᴴ * (P * (W * twoQubitKron (pauli a) 1))).trace := by simp [Matrix.mul_assoc]
      _ = ((P * (W * twoQubitKron (pauli a) 1)) * Wᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (P * (W * twoQubitKron (pauli a) 1 * Wᴴ)).trace := by simp [Matrix.mul_assoc]
      _ = ∑ c : Fin 3, (U c a : ℂ) * (P * twoQubitKron (pauli c) 1).trace := by
            rw [hstep, Matrix.mul_sum, Matrix.trace_sum]
            refine Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = 0 := by
            refine Finset.sum_eq_zero fun c _ => by rw [(hsq c).1, mul_zero]
  · have hstep : W * twoQubitKron 1 (pauli a) * Wᴴ =
        ∑ c : Fin 3, (V c a : ℂ) • twoQubitKron 1 (pauli c) := by
      calc W * twoQubitKron 1 (pauli a) * Wᴴ
          = twoQubitKron (Uq * 1 * Uqᴴ) (Vq * pauli a * Vqᴴ) := by
              dsimp only [W]; rw [twoQubitKron_conjTranspose, twoQubitKron_mul, twoQubitKron_mul]
        _ = twoQubitKron 1 (∑ c : Fin 3, (V c a : ℂ) • pauli c) := by
              rw [hV_fwd a, Matrix.mul_one, hUq.2]
        _ = ∑ c : Fin 3, (V c a : ℂ) • twoQubitKron 1 (pauli c) := by
              ext ⟨i1, i2⟩ ⟨j1, j2⟩
              simp only [twoQubitKron, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring
    calc (Wᴴ * P * W * twoQubitKron 1 (pauli a)).trace
        = (Wᴴ * (P * (W * twoQubitKron 1 (pauli a)))).trace := by simp [Matrix.mul_assoc]
      _ = ((P * (W * twoQubitKron 1 (pauli a))) * Wᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (P * (W * twoQubitKron 1 (pauli a) * Wᴴ)).trace := by simp [Matrix.mul_assoc]
      _ = ∑ c : Fin 3, (V c a : ℂ) * (P * twoQubitKron 1 (pauli c)).trace := by
            rw [hstep, Matrix.mul_sum, Matrix.trace_sum]
            refine Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = 0 := by
            refine Finset.sum_eq_zero fun c _ => by rw [(hsq c).2, mul_zero]

/-! ## 4. Standard Gaussian Measure `stdGauss m`, Orthogonal Invariance, and Coordinate Reduction -/

/-- Explicit 1D Gaussian density `(2 π)^{-1/2} exp(-x² / 2)` matching `gaussianReal 0 1`. -/
noncomputable def stdGaussPDF1 (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

lemma stdGaussPDF1_pos (x : ℝ) : 0 < stdGaussPDF1 x := by
  unfold stdGaussPDF1
  have := Real.pi_pos
  positivity

lemma stdGaussPDF1_eq_gaussianPDFReal (x : ℝ) :
    stdGaussPDF1 x = gaussianPDFReal 0 1 x := by
  unfold stdGaussPDF1
  rw [gaussianPDFReal_def]
  simp [neg_div]

lemma gaussianReal_zero_one_eq_withDensity :
    gaussianReal 0 1 = volume.withDensity (fun x => ENNReal.ofReal (stdGaussPDF1 x)) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  congr 1; funext x; rw [gaussianPDF_def, stdGaussPDF1_eq_gaussianPDFReal]

/-- Explicit `m`-dimensional Gaussian density `∏_r stdGaussPDF1 (g r)`. -/
noncomputable def stdGaussPDF (m : ℕ) (g : Fin m → ℝ) : ℝ :=
  ∏ r : Fin m, stdGaussPDF1 (g r)

lemma stdGaussPDF_nonneg (m : ℕ) (g : Fin m → ℝ) : 0 ≤ stdGaussPDF m g :=
  Finset.prod_nonneg fun r _ => (stdGaussPDF1_pos (g r)).le

lemma stdGaussPDF_eq_exp (m : ℕ) (g : Fin m → ℝ) :
    stdGaussPDF m g = (Real.sqrt (2 * Real.pi))⁻¹ ^ m * Real.exp (-(∑ r : Fin m, (g r) ^ 2) / 2) := by
  unfold stdGaussPDF stdGaussPDF1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma stdGaussPDF_continuous (m : ℕ) : Continuous (stdGaussPDF m) := by
  unfold stdGaussPDF stdGaussPDF1
  fun_prop

instance stdGauss_isProbabilityMeasure (m : ℕ) : IsProbabilityMeasure (stdGauss m) := by
  unfold stdGauss; infer_instance

lemma lintegral_fin_prod_eq_prod' {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e.symm ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ))
        (Measure.pi μ) := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm
    have hstep : ∫⁻ x : Fin (n + 1) → ℝ, ∏ i, f i (x i) ∂Measure.pi μ =
        ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)
          ∂(μ 0).prod (Measure.pi fun i : Fin n => μ i.succ) := by
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
      refine lintegral_congr fun p => ?_
      simp [e, Fin.prod_univ_succ]
    have hprod_meas : Measurable (fun x : Fin n → ℝ => ∏ i : Fin n, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [hstep, MeasureTheory.lintegral_prod_mul (f := f 0)
      (g := fun x : Fin n → ℝ => ∏ i : Fin n, f i.succ (x i))
      (hf 0).aemeasurable hprod_meas.aemeasurable,
      ih (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

lemma stdGauss_eq_withDensity : ∀ m : ℕ,
    stdGauss m = (volume : Measure (Fin m → ℝ)).withDensity
      (fun g => ENNReal.ofReal (stdGaussPDF m g)) := by
  intro m
  unfold stdGauss
  apply Measure.pi_eq
  intro s hs
  have hmeas_set : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hmeas_set, ← lintegral_indicator hmeas_set]
  have hprod_ind : ∀ g : Fin m → ℝ,
      (Set.univ.pi s).indicator (fun g => ENNReal.ofReal (stdGaussPDF m g)) g =
      ∏ r : Fin m, (s r).indicator (fun x => ENNReal.ofReal (stdGaussPDF1 x)) (g r) := by
    intro g
    by_cases hg : g ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hg, stdGaussPDF,
        ENNReal.ofReal_prod_of_nonneg (fun r _ => (stdGaussPDF1_pos (g r)).le)]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Set.indicator_of_mem (hg r (Set.mem_univ r))]
    · rw [Set.indicator_of_notMem hg]
      simp only [Set.mem_univ_pi, not_forall] at hg
      obtain ⟨r₀, hr₀⟩ := hg
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (Set.indicator_of_notMem hr₀ _)
  simp_rw [hprod_ind]
  rw [show (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ : Fin m => (volume : Measure ℝ)) from rfl]
  have hpi := lintegral_fin_prod_eq_prod' (n := m) (μ := fun _ : Fin m => (volume : Measure ℝ))
    (fun r x => (s r).indicator (fun y => ENNReal.ofReal (stdGaussPDF1 y)) x)
    (fun r => ((Continuous.measurable (by unfold stdGaussPDF1; fun_prop)).ennreal_ofReal).indicator (hs r))
  rw [hpi]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [lintegral_indicator (hs r), gaussianReal_zero_one_eq_withDensity, withDensity_apply _ (hs r)]

/-- Every orthogonal matrix `O : Matrix (Fin m) (Fin m) ℝ` (`Oᵀ * O = 1`) preserves `stdGauss m`. -/
lemma stdGauss_measurePreserving_orth {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : Oᵀ * O = 1) :
    MeasurePreserving (fun g : Fin m → ℝ => O.mulVec g) (stdGauss m) (stdGauss m) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  let eO : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' O) (Matrix.toLin' Oᵀ)
      (by rw [← Matrix.toLin'_mul, hO', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hO, Matrix.toLin'_one])
  have hdet_sq : O.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hO
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; linarith
  have hdet_abs : |O.det| = 1 := by
    rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]
  have heO_meas : Measurable (eO : (Fin m → ℝ) → (Fin m → ℝ)) :=
    eO.toContinuousLinearEquiv.continuous.measurable
  have hvol_mp : MeasurePreserving eO (volume : Measure (Fin m → ℝ)) (volume : Measure (Fin m → ℝ)) := by
    refine ⟨heO_meas, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply heO_meas hs]
    have hpre := MeasureTheory.Measure.addHaar_preimage_linearEquiv (volume : Measure (Fin m → ℝ)) eO s
    have hdet_symm : |(LinearMap.det (eO.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))| = 1 := by
      have h1 : LinearMap.det (eO.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = Oᵀ.det := by
        simp [eO]
      rw [h1, Matrix.det_transpose, hdet_abs]
    rw [hpre, hdet_symm, ENNReal.ofReal_one, one_mul]
  have hpdf_inv : ∀ g : Fin m → ℝ, stdGaussPDF m (eO g) = stdGaussPDF m g := by
    intro g
    rw [stdGaussPDF_eq_exp, stdGaussPDF_eq_exp]
    congr 2
    have hsq : ∑ r : Fin m, (O.mulVec g r) ^ 2 = ∑ r : Fin m, (g r) ^ 2 := by
      calc ∑ r : Fin m, (O.mulVec g r) ^ 2
          = O.mulVec g ⬝ᵥ O.mulVec g := by simp [dotProduct, sq]
        _ = (g ᵥ* Oᵀ) ⬝ᵥ O.mulVec g := by rw [Matrix.vecMul_transpose]
        _ = g ⬝ᵥ Oᵀ.mulVec (O.mulVec g) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = g ⬝ᵥ (Oᵀ * O).mulVec g := by rw [Matrix.mulVec_mulVec]
        _ = g ⬝ᵥ g := by rw [hO, Matrix.one_mulVec]
        _ = ∑ r : Fin m, (g r) ^ 2 := by simp [dotProduct, sq]
    simpa [eO, Matrix.toLin'_apply] using hsq
  have hmeas : Measurable (fun g : Fin m → ℝ => O.mulVec g) := heO_meas
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hmeas hs, stdGauss_eq_withDensity,
    withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  have hsymm_eq : (fun g => ENNReal.ofReal (stdGaussPDF m g)) =
      (fun g => ENNReal.ofReal (stdGaussPDF m (eO g))) := by
    funext g; rw [hpdf_inv g]
  conv_lhs => rw [hsymm_eq]
  exact hvol_mp.setLIntegral_comp_preimage_emb eO.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y => ENNReal.ofReal (stdGaussPDF m y)) s

lemma stdGauss_integral_comp_orth {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ} (hO : Oᵀ * O = 1)
    (f : (Fin m → ℝ) → ℝ) :
    ∫ g : Fin m → ℝ, f (O.mulVec g) ∂(stdGauss m) = ∫ g : Fin m → ℝ, f g ∂(stdGauss m) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  let eO : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' O) (Matrix.toLin' Oᵀ)
      (by rw [← Matrix.toLin'_mul, hO', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hO, Matrix.toLin'_one])
  exact (stdGauss_measurePreserving_orth hO).integral_comp
    eO.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

/-- Projecting `stdGauss m` along any injection `f : Fin k ↪ Fin m` yields `stdGauss k`. -/
lemma stdGauss_measurePreserving_proj {k m : ℕ} (f : Fin k ↪ Fin m) :
    MeasurePreserving (fun g : Fin m → ℝ => fun i : Fin k => g (f i)) (stdGauss m) (stdGauss k) := by
  have hmeas : Measurable (fun g : Fin m → ℝ => fun i : Fin k => g (f i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (f i)
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : Fin m → Set ℝ := fun r =>
    if h : ∃ i : Fin k, f i = r then s (Classical.choose h) else Set.univ
  have hpre : (fun g : Fin m → ℝ => fun i : Fin k => g (f i)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hg r
      dsimp only [t]
      split_ifs with h
      · convert hg (Classical.choose h) using 1
        exact congrArg g (Classical.choose_spec h).symm
      · trivial
    · intro hg i
      have h : ∃ j : Fin k, f j = f i := ⟨i, rfl⟩
      have hi := hg (f i)
      dsimp only [t] at hi
      simp only [h, ↓reduceDIte] at hi
      have heq : Classical.choose h = i := f.injective (Classical.choose_spec h)
      rwa [heq] at hi
  rw [hpre]
  unfold stdGauss
  rw [Measure.pi_pi]
  have hprod : (∏ r : Fin m, gaussianReal 0 1 (t r)) =
      ∏ r ∈ Finset.univ.image f, gaussianReal 0 1 (t r) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun r _ hr => ?_
    have hne : ¬∃ i : Fin k, f i = r := by
      rintro ⟨i, rfl⟩; exact hr (Finset.mem_image_of_mem f (Finset.mem_univ i))
    simp [t, hne, measure_univ]
  rw [hprod, Finset.prod_image (fun a _ b _ h => f.injective h)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : ∃ j : Fin k, f j = f i := ⟨i, rfl⟩
  dsimp only [t]
  simp only [h, ↓reduceDIte, f.injective (Classical.choose_spec h)]

/-- Any `k × m` real matrix `A` with orthonormal rows (`A * Aᵀ = 1`) pushes `stdGauss m` forward
    to `stdGauss k`. -/
lemma stdGauss_measurePreserving_orthonormal_rows {k m : ℕ}
    {A : Matrix (Fin k) (Fin m) ℝ} (hA : A * Aᵀ = 1) :
    MeasurePreserving (fun g : Fin m → ℝ => A.mulVec g) (stdGauss m) (stdGauss k) := by
  let v : Fin k → EuclideanSpace ℝ (Fin m) := fun i => WithLp.toLp 2 (fun r => A i r)
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have h := congrFun (congrFun hA j) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    simpa [v, dotProduct, mul_comm, eq_comm] using h
  have hkm : k ≤ m := by
    have hli := hv_orth.linearIndependent
    have hle := hli.fintype_card_le_finrank
    simpa [finrank_euclideanSpace_fin] using hle
  -- Extend `v` to an orthonormal basis `b` of `EuclideanSpace ℝ (Fin m)` via `Kᗮ`
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range v)
  have hK_dim : Module.finrank ℝ K = k := by
    rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
  have hKperp_dim : Module.finrank ℝ (Kᗮ) = m - k := by
    have hadd := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace_fin, hK_dim] at hadd; omega
  let bperp := (stdOrthonormalBasis ℝ (Kᗮ)).reindex (finCongr hKperp_dim)
  let O : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r c =>
    if hr : (r : ℕ) < k then A ⟨r, hr⟩ c
    else (bperp ⟨r - k, by omega⟩ : EuclideanSpace ℝ (Fin m)) c
  have hO_rows : O * Oᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, O, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k
    · simp only [hi, hj, ↓reduceDIte]
      have h := congrFun (congrFun hA ⟨i, hi⟩) ⟨j, hj⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      have hiff : (⟨(i : ℕ), hi⟩ : Fin k) = ⟨(j : ℕ), hj⟩ ↔ i = j := by
        constructor
        · intro heq; exact Fin.ext (Fin.mk.inj heq)
        · intro heq; subst heq; rfl
      simpa [hiff] using h
    · simp only [hi, hj, ↓reduceDIte]
      have hmem : v ⟨i, hi⟩ ∈ K := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have hperpj : (bperp ⟨j - k, by omega⟩ : EuclideanSpace ℝ (Fin m)) ∈ Kᗮ :=
        (bperp ⟨j - k, by omega⟩).2
      have h0 := Submodule.inner_right_of_mem_orthogonal hmem hperpj
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simpa [v, dotProduct, mul_comm, hij] using h0
    · simp only [hi, hj, ↓reduceDIte]
      have hmem : v ⟨j, hj⟩ ∈ K := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      have hperpi : (bperp ⟨i - k, by omega⟩ : EuclideanSpace ℝ (Fin m)) ∈ Kᗮ :=
        (bperp ⟨i - k, by omega⟩).2
      have h0 := Submodule.inner_left_of_mem_orthogonal hmem hperpi
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      simpa [v, dotProduct, mul_comm, hij] using h0
    · simp only [hi, hj, ↓reduceDIte]
      have horth := orthonormal_iff_ite.mp bperp.orthonormal ⟨i - k, by omega⟩ ⟨j - k, by omega⟩
      have hinner : @inner ℝ _ _ (bperp ⟨i - k, by omega⟩ : EuclideanSpace ℝ (Fin m))
          (bperp ⟨j - k, by omega⟩ : EuclideanSpace ℝ (Fin m)) =
          if (⟨(i : ℕ) - k, by omega⟩ : Fin (m - k)) = ⟨(j : ℕ) - k, by omega⟩ then 1 else 0 := by
        simpa using horth
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
      have hiff : (⟨(i : ℕ) - k, by omega⟩ : Fin (m - k)) = ⟨(j : ℕ) - k, by omega⟩ ↔ i = j := by
        constructor
        · intro heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · intro heq; subst heq; rfl
      simpa [dotProduct, hiff] using hinner
  have hO_orth : Oᵀ * O = 1 := mul_eq_one_comm.mp hO_rows
  have hcomp : (fun g : Fin m → ℝ => A.mulVec g) =
      (fun y : Fin m → ℝ => fun i : Fin k => y (Fin.castLE hkm i)) ∘
      (fun g : Fin m → ℝ => O.mulVec g) := by
    funext g i
    simp [Function.comp, Matrix.mulVec, dotProduct, O, Fin.castLE, i.isLt]
  rw [hcomp]
  exact (stdGauss_measurePreserving_proj (Fin.castLEEmb hkm)).comp
    (stdGauss_measurePreserving_orth hO_orth)

/-- Canonical 4D reduction of `(w · g, L_X g)` for ANY `m`, unit row `w`, and orthonormal `3 × m`
    matrix `L_X`, uniformly covering both `|a| < 1` and `|a| = 1`. -/
lemma stdGauss_linear_4d_law {m : ℕ} {w : Fin m → ℝ} {LX : Matrix (Fin 3) (Fin m) ℝ}
    (hw : ∑ r : Fin m, (w r) ^ 2 = 1) (hLX : LX * LXᵀ = 1) :
    let a : Fin 3 → ℝ := LX.mulVec w
    Measure.map (fun g : Fin m → ℝ => (w ⬝ᵥ g, LX.mulVec g)) (stdGauss m) =
      Measure.map (fun z : Fin 4 → ℝ =>
        (a ⬝ᵥ (fun k : Fin 3 => z k.succ) + Real.sqrt (1 - ∑ k : Fin 3, (a k) ^ 2) * z 0,
         fun k : Fin 3 => z k.succ)) (stdGauss 4) := by
  dsimp only
  set a : Fin 3 → ℝ := LX.mulVec w
  let rem : Fin m → ℝ := fun r => w r - (LXᵀ.mulVec a) r
  have hrem_orth : ∀ k : Fin 3, ∑ r : Fin m, LX k r * rem r = 0 := by
    intro k
    have h1 : ∑ r : Fin m, LX k r * (LXᵀ.mulVec a) r = (LX * LXᵀ).mulVec a k := by
      rw [← Matrix.mulVec_mulVec]; rfl
    calc ∑ r : Fin m, LX k r * rem r
        = (∑ r : Fin m, LX k r * w r) - ∑ r : Fin m, LX k r * (LXᵀ.mulVec a) r := by
            simp only [rem, mul_sub, Finset.sum_sub_distrib]
      _ = a k - (LX * LXᵀ).mulVec a k := by rw [h1]; rfl
      _ = 0 := by rw [hLX, Matrix.one_mulVec, sub_self]
  have hrem_norm : ∑ r : Fin m, (rem r) ^ 2 = 1 - ∑ k : Fin 3, (a k) ^ 2 := by
    have ha_dot : ∑ r : Fin m, w r * (LXᵀ.mulVec a) r = ∑ k : Fin 3, (a k) ^ 2 := by
      calc ∑ r : Fin m, w r * (LXᵀ.mulVec a) r
          = w ⬝ᵥ LXᵀ.mulVec a := rfl
        _ = (LX.mulVec w) ⬝ᵥ a := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ∑ k : Fin 3, (a k) ^ 2 := by simp [a, dotProduct, sq]
    have ha_sq : ∑ r : Fin m, ((LXᵀ.mulVec a) r) ^ 2 = ∑ k : Fin 3, (a k) ^ 2 := by
      calc ∑ r : Fin m, ((LXᵀ.mulVec a) r) ^ 2
          = LXᵀ.mulVec a ⬝ᵥ LXᵀ.mulVec a := by simp [dotProduct, sq]
        _ = (a ᵥ* LXᵀᵀ) ⬝ᵥ LXᵀ.mulVec a := by rw [Matrix.vecMul_transpose]
        _ = a ⬝ᵥ LXᵀᵀ.mulVec (LXᵀ.mulVec a) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = a ⬝ᵥ (LX * LXᵀ).mulVec a := by rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec]
        _ = ∑ k : Fin 3, (a k) ^ 2 := by rw [hLX, Matrix.one_mulVec]; simp [dotProduct, sq]
    calc ∑ r : Fin m, (rem r) ^ 2
        = (∑ r : Fin m, (w r) ^ 2) - 2 * (∑ r : Fin m, w r * (LXᵀ.mulVec a) r) +
          (∑ r : Fin m, ((LXᵀ.mulVec a) r) ^ 2) := by
            simp only [rem, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      _ = 1 - ∑ k : Fin 3, (a k) ^ 2 := by rw [hw, ha_dot, ha_sq]; ring
  set s : ℝ := Real.sqrt (1 - ∑ k : Fin 3, (a k) ^ 2)
  have hs_sq : s ^ 2 = ∑ r : Fin m, (rem r) ^ 2 := by
    dsimp only [s]; rw [← hrem_norm]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hs0 : s = 0
  · -- Singular case `|a| = 1`, `rem = 0`
    have hrem0 : ∀ r : Fin m, rem r = 0 := fun r => by
      have hsum0 : ∑ i : Fin m, (rem i) ^ 2 = 0 := by rw [← hs_sq, hs0]; ring
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 r (Finset.mem_univ r))
    have hw_eq : ∀ g : Fin m → ℝ, w ⬝ᵥ g = a ⬝ᵥ LX.mulVec g := fun g => by
      have hw_r : w = LXᵀ.mulVec a := by funext r; linarith [hrem0 r]
      rw [hw_r, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm]
    let φ : (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ) := fun x => (a ⬝ᵥ x, x)
    have hφ_meas : Measurable φ := (Continuous.measurable (by unfold φ; fun_prop))
    have hL : (fun g : Fin m → ℝ => (w ⬝ᵥ g, LX.mulVec g)) = φ ∘ (fun g => LX.mulVec g) := by
      funext g; simp [φ, hw_eq g]
    have hR : (fun z : Fin 4 → ℝ => (a ⬝ᵥ (fun k : Fin 3 => z k.succ) + s * z 0,
        fun k : Fin 3 => z k.succ)) = φ ∘ (fun z : Fin 4 → ℝ => fun k : Fin 3 => z k.succ) := by
      funext z; simp [φ, hs0]
    rw [hL, hR, ← Measure.map_map hφ_meas (Continuous.measurable (by fun_prop)),
      ← Measure.map_map hφ_meas (measurable_pi_iff.mpr fun k => measurable_pi_apply k.succ)]
    have hproj : (fun z : Fin 4 → ℝ => fun k : Fin 3 => z k.succ) =
        fun z k => z (Fin.succEmb 3 k) := rfl
    rw [(stdGauss_measurePreserving_orthonormal_rows hLX).map_eq, hproj,
      (stdGauss_measurePreserving_proj (Fin.succEmb 3)).map_eq]
  · -- Non-singular case `|a| < 1`: build `4 × m` orthonormal matrix `A`
    let A : Matrix (Fin 4) (Fin m) ℝ := Matrix.of fun i r =>
      Fin.cases (rem r / s) (fun k => LX k r) i
    have hA : A * Aᵀ = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply, Matrix.one_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.cases_zero, ↓reduceIte]
        have hrew : ∑ r : Fin m, (rem r / s) * (rem r / s) = (∑ r : Fin m, (rem r) ^ 2) / s ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by ring
        rw [hrew, ← hs_sq, div_self (pow_ne_zero 2 hs0)]
      · simp only [Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        have hrew : ∑ r : Fin m, (rem r / s) * LX j' r = (∑ r : Fin m, LX j' r * rem r) / s := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by ring
        rw [hrew, hrem_orth j', zero_div]
      · simp only [Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero, ↓reduceIte]
        have hrew : ∑ r : Fin m, LX i' r * (rem r / s) = (∑ r : Fin m, LX i' r * rem r) / s := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by ring
        rw [hrew, hrem_orth i', zero_div]
      · simp only [Fin.cases_succ, Fin.succ_inj]
        have h := congrFun (congrFun hLX i') j'
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    let φ : (Fin 4 → ℝ) → ℝ × (Fin 3 → ℝ) := fun z =>
      (a ⬝ᵥ (fun k : Fin 3 => z k.succ) + s * z 0, fun k : Fin 3 => z k.succ)
    have hφ_meas : Measurable φ := Continuous.measurable (by unfold φ; fun_prop)
    have hL : (fun g : Fin m → ℝ => (w ⬝ᵥ g, LX.mulVec g)) = φ ∘ (fun g => A.mulVec g) := by
      funext g
      ext
      · simp only [Function.comp, φ]
        have hA0 : A.mulVec g 0 = (rem ⬝ᵥ g) / s := by
          simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Fin.cases_zero, Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ => by ring
        have hAs : (fun k : Fin 3 => A.mulVec g k.succ) = LX.mulVec g := by
          funext k; simp [Matrix.mulVec, dotProduct, A]
        rw [hA0, hAs, mul_div_cancel₀ _ hs0]
        have hdot : a ⬝ᵥ LX.mulVec g + rem ⬝ᵥ g = w ⬝ᵥ g := by
          have h1 : a ⬝ᵥ LX.mulVec g = (LXᵀ.mulVec a) ⬝ᵥ g := by
            calc a ⬝ᵥ LX.mulVec g = (a ᵥ* LX) ⬝ᵥ g := Matrix.dotProduct_mulVec _ _ _
              _ = (a ᵥ* LXᵀᵀ) ⬝ᵥ g := by rw [Matrix.transpose_transpose]
              _ = (LXᵀ.mulVec a) ⬝ᵥ g := by rw [Matrix.vecMul_transpose]
          rw [h1]
          simp only [dotProduct, rem, sub_mul, Finset.sum_sub_distrib]
          ring
        exact hdot.symm
      · simp only [Function.comp, φ, Matrix.mulVec, dotProduct, A, Matrix.of_apply, Fin.cases_succ]
    rw [hL, ← Measure.map_map hφ_meas (Continuous.measurable (by fun_prop)),
      (stdGauss_measurePreserving_orthonormal_rows hA).map_eq]

/-- Canonical 6D reduction of `(LX g, LY g)` for ANY `m` and orthonormal `3 × m` blocks `LX, LY`
    with `LX * LYᵀ = diag(t)`, uniformly covering all `t ∈ [-1, 1]³` including `|t_k| = 1`. -/
lemma stdGauss_quad_6d_law {m : ℕ} {LX LY : Matrix (Fin 3) (Fin m) ℝ} {t : Fin 3 → ℝ}
    (hLX : LX * LXᵀ = 1) (hLY : LY * LYᵀ = 1) (hLXY : LX * LYᵀ = Matrix.diagonal t) :
    Measure.map (fun g : Fin m → ℝ => (LX.mulVec g, LY.mulVec g)) (stdGauss m) =
      Measure.map (fun z : Fin 6 → ℝ =>
        (fun k : Fin 3 => z (Fin.castAdd 3 k),
         fun k : Fin 3 => t k * z (Fin.castAdd 3 k) +
           Real.sqrt (1 - (t k) ^ 2) * z (Fin.natAdd 3 k))) (stdGauss 6) := by
  let rem : Fin 3 → Fin m → ℝ := fun k r => LY k r - t k * LX k r
  have hrem_X : ∀ k l : Fin 3, ∑ r : Fin m, LX l r * rem k r = 0 := by
    intro k l
    have hxy := congrFun (congrFun hLXY l) k
    have hxx := congrFun (congrFun hLX l) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply] at hxy hxx
    calc ∑ r : Fin m, LX l r * rem k r
        = (∑ r : Fin m, LX l r * LY k r) - t k * (∑ r : Fin m, LX l r * LX k r) := by
            simp only [rem, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      _ = (if l = k then t l else 0) - t k * (if l = k then 1 else 0) := by rw [hxy, hxx]
      _ = 0 := by
          by_cases h : l = k
          · subst h; simp
          · simp [h]
  have hrem_rem : ∀ k l : Fin 3,
      ∑ r : Fin m, rem k r * rem l r = if k = l then 1 - (t k) ^ 2 else 0 := by
    intro k l
    have hyy := congrFun (congrFun hLY k) l
    have hxy1 := congrFun (congrFun hLXY k) l
    have hxy2 := congrFun (congrFun hLXY l) k
    have hxx := congrFun (congrFun hLX k) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply] at hyy hxy1 hxy2 hxx
    have h1 : ∑ r : Fin m, rem k r * rem l r =
        (∑ r : Fin m, LY k r * LY l r) - t k * (∑ r : Fin m, LX k r * LY l r) -
        t l * (∑ r : Fin m, LX l r * LY k r) + t k * t l * (∑ r : Fin m, LX k r * LX l r) := by
      simp only [rem, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have ha : ∑ r : Fin m, (LY k r * (t l * LX l r)) = ∑ r : Fin m, t l * (LX l r * LY k r) :=
        Finset.sum_congr rfl fun r _ => by ring
      have hb : ∑ r : Fin m, (t k * LX k r * LY l r) = ∑ r : Fin m, t k * (LX k r * LY l r) :=
        Finset.sum_congr rfl fun r _ => by ring
      have hc : ∑ r : Fin m, (t k * LX k r * (t l * LX l r)) =
          ∑ r : Fin m, t k * t l * (LX k r * LX l r) :=
        Finset.sum_congr rfl fun r _ => by ring
      rw [ha, hb, hc]; ring
    rw [h1, hyy, hxy1, hxy2, hxx]
    by_cases h : k = l
    · subst h; simp; ring
    · have h' : l ≠ k := Ne.symm h
      simp [h, h']
  let s : Fin 3 → ℝ := fun k => Real.sqrt (1 - (t k) ^ 2)
  have hs_sq : ∀ k : Fin 3, (s k) ^ 2 = 1 - (t k) ^ 2 := fun k => by
    have hnn : 0 ≤ 1 - (t k) ^ 2 := by
      have h := hrem_rem k k; simp only [↓reduceIte] at h
      rw [← h]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Real.sq_sqrt hnn
  have hrem_zero : ∀ k : Fin 3, s k = 0 → ∀ r : Fin m, rem k r = 0 := fun k hk r => by
    have hsum0 : ∑ i : Fin m, (rem k i) ^ 2 = 0 := by
      have h := hrem_rem k k; simp only [↓reduceIte, ← sq] at h
      rw [h, ← hs_sq k, hk]; ring
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 r (Finset.mem_univ r))
  -- Collect active indices `{k : Fin 3 | s k ≠ 0}` as a sorted list
  let act : List (Fin 3) := (List.finRange 3).filter (fun k => decide (s k ≠ 0))
  have hact_nodup : act.Nodup := (List.nodup_finRange 3).filter _
  have hact_nz : ∀ i : Fin act.length, s (act[i]) ≠ 0 := fun i => by
    have hmem : act[i] ∈ act := List.getElem_mem i.isLt
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  let d : ℕ := act.length
  let A : Matrix (Fin (3 + d)) (Fin m) ℝ := Matrix.of fun i r =>
    if hi : (i : ℕ) < 3 then LX ⟨i, hi⟩ r
    else rem (act[i.1 - 3]'(by omega)) r / s (act[i.1 - 3]'(by omega))
  have hA : A * Aᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : (i : ℕ) < 3 <;> by_cases hj : (j : ℕ) < 3
    · simp only [hi, hj, ↓reduceDIte]
      have h := congrFun (congrFun hLX ⟨i, hi⟩) ⟨j, hj⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      have hiff : (⟨(i : ℕ), hi⟩ : Fin 3) = ⟨(j : ℕ), hj⟩ ↔ i = j := by
        constructor
        · intro heq; exact Fin.ext (Fin.mk.inj heq)
        · intro heq; subst heq; rfl
      simpa [hiff] using h
    · simp only [hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hij, ↓reduceIte]
      have hrew : ∑ r : Fin m, LX ⟨i, hi⟩ r * (rem (act[j.1 - 3]'(by omega)) r / s (act[j.1 - 3]'(by omega))) =
          (∑ r : Fin m, LX ⟨i, hi⟩ r * rem (act[j.1 - 3]'(by omega)) r) / s (act[j.1 - 3]'(by omega)) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hrew, hrem_X, zero_div]
    · simp only [hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hij, ↓reduceIte]
      have hrew : ∑ r : Fin m, (rem (act[i.1 - 3]'(by omega)) r / s (act[i.1 - 3]'(by omega))) * LX ⟨j, hj⟩ r =
          (∑ r : Fin m, LX ⟨j, hj⟩ r * rem (act[i.1 - 3]'(by omega)) r) / s (act[i.1 - 3]'(by omega)) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hrew, hrem_X, zero_div]
    · simp only [hi, hj, ↓reduceDIte]
      let ii : Fin d := ⟨i - 3, by omega⟩
      let jj : Fin d := ⟨j - 3, by omega⟩
      have hrew : ∑ r : Fin m, (rem (act[i.1 - 3]'(by omega)) r / s (act[i.1 - 3]'(by omega))) *
            (rem (act[j.1 - 3]'(by omega)) r / s (act[j.1 - 3]'(by omega))) =
          (∑ r : Fin m, rem (act[ii]) r * rem (act[jj]) r) / (s (act[ii]) * s (act[jj])) := by
        change ∑ r : Fin m, (rem (act[ii]) r / s (act[ii])) * (rem (act[jj]) r / s (act[jj])) = _
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hrew, hrem_rem]
      by_cases hij : i = j
      · have hjj : jj = ii := Fin.ext (by subst hij; rfl)
        subst hij
        rw [hjj]
        simp only [↓reduceIte, ← hs_sq]
        rw [← sq]
        exact div_self (pow_ne_zero 2 (hact_nz ii))
      · have hne_idx : ii ≠ jj := fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp [ii, jj] at this; omega))
        have hne_val : act[ii] ≠ act[jj] := fun h =>
          hne_idx ((List.nodup_iff_injective_getElem.mp hact_nodup) h)
        simp only [hne_val, hij, ↓reduceIte, zero_div]
  -- Embedding `emb : Fin (3 + d) ↪ Fin 6` placing `0,1,2` at `0,1,2` and `3+q` at `3 + act[q]`
  let embFun : Fin (3 + d) → Fin 6 := fun i =>
    if hi : (i : ℕ) < 3 then Fin.castAdd 3 ⟨i, hi⟩
    else Fin.natAdd 3 (act[i.1 - 3]'(by omega))
  have hemb_inj : Function.Injective embFun := by
    intro i j hij
    dsimp only [embFun] at hij
    by_cases hi : (i : ℕ) < 3 <;> by_cases hj : (j : ℕ) < 3
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (by have := congrArg Fin.val hij; simpa using this)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val hij; simp at this; omega
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val hij; simp at this; omega
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hact_eq : act[(⟨i.1 - 3, by omega⟩ : Fin d)] = act[(⟨j.1 - 3, by omega⟩ : Fin d)] := by
        have := congrArg Fin.val hij; simp at this; exact Fin.ext this
      have hidx := (List.nodup_iff_injective_getElem.mp hact_nodup) hact_eq
      exact Fin.ext (by have := congrArg Fin.val hidx; dsimp at this; omega)
  let emb : Fin (3 + d) ↪ Fin 6 := ⟨embFun, hemb_inj⟩
  -- Common readout map `ψ : (Fin (3 + d) → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ)`
  let ψ : (Fin (3 + d) → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun u =>
    (fun k : Fin 3 => u (Fin.castAdd d k),
     fun k : Fin 3 => t k * u (Fin.castAdd d k) +
       if hk : ∃ q : Fin d, act[q] = k then s k * u (Fin.natAdd 3 (Classical.choose hk)) else 0)
  have hψ_meas : Measurable ψ := by
    refine (measurable_pi_iff.mpr fun k => measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun k => (measurable_const.mul (measurable_pi_apply _)).add ?_)
    by_cases hk : ∃ q : Fin d, act[q] = k
    · simp only [hk, ↓reduceDIte]; exact measurable_const.mul (measurable_pi_apply _)
    · simp only [hk, ↓reduceDIte]; exact measurable_const
  have hL : (fun g : Fin m → ℝ => (LX.mulVec g, LY.mulVec g)) = ψ ∘ (fun g => A.mulVec g) := by
    funext g
    ext k
    · simp [Function.comp, ψ, Matrix.mulVec, dotProduct, A]
    · simp only [Function.comp, ψ]
      have hX : A.mulVec g (Fin.castAdd d k) = LX.mulVec g k := by
        simp [Matrix.mulVec, dotProduct, A]
      rw [hX]
      by_cases hsk : s k = 0
      · have hno : ¬∃ q : Fin d, act[q] = k := by
          rintro ⟨q, hq⟩; exact hact_nz q (hq ▸ hsk)
        simp only [hno, ↓reduceDIte, add_zero]
        have hly : ∀ r : Fin m, LY k r = t k * LX k r := fun r => by linarith [hrem_zero k hsk r]
        simp only [Matrix.mulVec, dotProduct, hly, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      · have hmem : k ∈ act := List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hsk⟩
        obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hmem
        have hex : ∃ q' : Fin d, act[q'] = k := ⟨⟨q, hq_lt⟩, hq_eq⟩
        simp only [hex, ↓reduceDIte]
        set q0 := Classical.choose hex
        have hq0 : act[q0] = k := Classical.choose_spec hex
        have hAq0 : A.mulVec g (Fin.natAdd 3 q0) = (rem k ⬝ᵥ g) / s k := by
          have hnot : ¬((3 + (q0 : ℕ)) < 3) := by omega
          simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Fin.val_natAdd, hnot, ↓reduceDIte]
          have hsub : act[3 + q0.1 - 3]'(by omega) = k := by
            have hidx : 3 + q0.1 - 3 = q0.1 := by omega
            simpa [hidx] using hq0
          rw [hsub, Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hAq0, mul_div_cancel₀ _ hsk]
        simp only [Matrix.mulVec, dotProduct, rem, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        have hsum : ∑ r : Fin m, t k * LX k r * g r = ∑ r : Fin m, t k * (LX k r * g r) :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [hsum]; ring
  have hR : (fun z : Fin 6 → ℝ =>
      (fun k : Fin 3 => z (Fin.castAdd 3 k),
       fun k : Fin 3 => t k * z (Fin.castAdd 3 k) + s k * z (Fin.natAdd 3 k))) =
      ψ ∘ (fun z : Fin 6 → ℝ => fun i : Fin (3 + d) => z (emb i)) := by
    funext z
    ext k
    · simp only [Function.comp, ψ, emb, embFun, Function.Embedding.coeFn_mk, Fin.val_castAdd,
        k.isLt, ↓reduceDIte]
    · simp only [Function.comp, ψ]
      have h1 : emb (Fin.castAdd d k) = Fin.castAdd 3 k := by
        simp only [emb, embFun, Function.Embedding.coeFn_mk, Fin.val_castAdd, k.isLt, ↓reduceDIte]
      rw [h1]
      by_cases hsk : s k = 0
      · have hno : ¬∃ q : Fin d, act[q] = k := by
          rintro ⟨q, hq⟩; exact hact_nz q (hq ▸ hsk)
        simp only [hno, ↓reduceDIte, hsk, zero_mul]
      · have hmem : k ∈ act := List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hsk⟩
        obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hmem
        have hex : ∃ q' : Fin d, act[q'] = k := ⟨⟨q, hq_lt⟩, hq_eq⟩
        simp only [hex, ↓reduceDIte]
        set q0 := Classical.choose hex
        have hq0 : act[q0] = k := Classical.choose_spec hex
        have h2 : emb (Fin.natAdd 3 q0) = Fin.natAdd 3 k := by
          have hnot : ¬((3 + (q0 : ℕ)) < 3) := by omega
          simp only [emb, embFun, Function.Embedding.coeFn_mk, Fin.val_natAdd, hnot, ↓reduceDIte]
          have hsub : act[3 + q0.1 - 3]'(by omega) = k := by
            have hidx : 3 + q0.1 - 3 = q0.1 := by omega
            simpa [hidx] using hq0
          rw [hsub]
        rw [h2]
  rw [hL, hR, ← Measure.map_map hψ_meas (Continuous.measurable (by fun_prop)),
    ← Measure.map_map hψ_meas (measurable_pi_iff.mpr fun i => measurable_pi_apply (emb i)),
    (stdGauss_measurePreserving_orthonormal_rows hA).map_eq,
    (stdGauss_measurePreserving_proj emb).map_eq]

/-! ## 5. 1D/2D Gaussian Integrals and Truncated Schwinger Parameterization -/

/-- Truncated Schwinger integral `ψ_R(A) = π^{-1/2} ∫_0^R s^{-1/2} exp(-s A) ds`. -/
noncomputable def schwingerTrunc (R A : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * ∫ s in (0 : ℝ)..R, s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * A)

lemma schwingerTrunc_continuous {R : ℝ} (hR : 0 ≤ R) :
    Continuous (fun A : ℝ => schwingerTrunc R A) := by
  unfold schwingerTrunc
  refine continuous_const.mul ?_
  rw [continuous_iff_continuousAt]
  intro A₀
  simp_rw [intervalIntegral.integral_of_le hR]
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun s => s ^ (-(1 / 2 : ℝ)) * Real.exp (R * (|A₀| + 1))) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun A =>
      ((measurable_id.pow_const _).mul (Continuous.measurable (by fun_prop))).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds A₀ zero_lt_one] with A hA
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hs.1.le _)
    have hA_bd : -A ≤ |A₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hA
      linarith [(abs_sub_le_iff.mp hA.le).2, neg_le_abs A₀]
    calc -s * A = s * (-A) := by ring
      _ ≤ s * (|A₀| + 1) := mul_le_mul_of_nonneg_left hA_bd hs.1.le
      _ ≤ R * (|A₀| + 1) := mul_le_mul_of_nonneg_right hs.2 (by positivity)
  · exact ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) (by norm_num)).1).mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    exact continuousAt_const.mul (by fun_prop)

lemma intervalIntegrable_rpow_neg_half_mul_exp (R A : ℝ) (_hR : 0 ≤ R) :
    IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * A)) volume 0 R := by
  have hr : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact hr.mul_continuousOn (by fun_prop)

/-- Exact change-of-variables formula `ψ_R(A) = A^{-1/2} * (2 / √π) ∫_0^{√(AR)} exp(-u²) du`
    for all `A > 0` and `R ≥ 0`. -/
lemma schwingerTrunc_eq_erf {R A : ℝ} (hR : 0 ≤ R) (hA : 0 < A) :
    schwingerTrunc R A =
      (Real.sqrt A)⁻¹ * ((2 / Real.sqrt Real.pi) *
        ∫ u in (0 : ℝ)..(Real.sqrt (A * R)), Real.exp (-u ^ 2)) := by
  unfold schwingerTrunc
  by_cases hR0 : R = 0
  · subst hR0; simp
  have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  set M : ℝ := Real.sqrt (A * R)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (mul_pos hA hR_pos)
  have hM_sq : M ^ 2 = A * R := Real.sq_sqrt (mul_pos hA hR_pos).le
  have hsub : ∀ ε : ℝ, 0 < ε → ε < M →
      ∫ s in (ε ^ 2 / A)..R, s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * A) =
      (2 / Real.sqrt A) * ∫ u in ε..M, Real.exp (-u ^ 2) := by
    intro ε hε0 hεM
    have hR_eq : M ^ 2 / A = R := by rw [hM_sq]; field_simp [hA.ne']
    rw [← hR_eq]
    have hd : ∀ u ∈ Set.uIcc ε M,
        HasDerivAt (fun x : ℝ => x ^ 2 / A) (2 * u / A) u := fun u _ => by
      have h := (hasDerivAt_pow 2 u).div_const A
      convert h using 1; ring
    have hcont_d : ContinuousOn (fun u : ℝ => 2 * u / A) (Set.uIcc ε M) := by fun_prop
    have hcont_f : ContinuousOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * A))
        ((fun x : ℝ => x ^ 2 / A) '' Set.uIcc ε M) := by
      rintro s ⟨u, hu, rfl⟩
      rw [Set.uIcc_of_le hεM.le] at hu
      have hpos : 0 < u ^ 2 / A := div_pos (sq_pos_of_pos (lt_of_lt_of_le hε0 hu.1)) hA
      exact ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hpos.ne')).mul
        (by fun_prop)).continuousWithinAt
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := ε) (b := M)
      (f := fun x : ℝ => x ^ 2 / A) (f' := fun u => 2 * u / A)
      (g := fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * A)) hd hcont_d hcont_f
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hεM.le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hε0 hu.1
    have hrpow : (u ^ 2 / A) ^ (-(1 / 2 : ℝ)) = Real.sqrt A / u := by
      rw [Real.rpow_neg (div_nonneg (sq_nonneg u) hA.le), ← Real.sqrt_eq_rpow,
        Real.sqrt_div (sq_nonneg u), Real.sqrt_sq hu_pos.le, inv_div]
    dsimp only [Function.comp_apply]
    rw [hrpow, show -(u ^ 2 / A) * A = -u ^ 2 by field_simp [hA.ne']]
    field_simp [hu_pos.ne', hA.ne']
    have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
    nlinarith
  have hint_s := intervalIntegrable_rpow_neg_half_mul_exp R A hR
  have hint_u : IntervalIntegrable (fun u : ℝ => Real.exp (-u ^ 2)) volume 0 M :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-u ^ 2)).intervalIntegrable 0 M
  have htend_l : Filter.Tendsto (fun ε : ℝ => ∫ s in (ε ^ 2 / A)..R, s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * A))
      (nhdsWithin 0 (Set.Ioo 0 M)) (nhds (∫ s in (0 : ℝ)..R, s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * A))) := by
    have hcont : ContinuousOn (fun a : ℝ => ∫ s in a..R, s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * A)) (Set.Icc 0 R) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hint_s Set.right_mem_uIcc
      rw [Set.uIcc_of_le hR] at h
      have hfun : (fun a : ℝ => ∫ s in a..R, s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * A)) =
          fun a => -(∫ s in R..a, s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * A)) := by
        funext a; rw [intervalIntegral.integral_symm]
      rw [hfun]; exact h.neg
    have hmap : Filter.Tendsto (fun ε : ℝ => ε ^ 2 / A) (nhdsWithin 0 (Set.Ioo 0 M)) (nhdsWithin 0 (Set.Icc 0 R)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hc : Continuous (fun ε : ℝ => ε ^ 2 / A) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
        (by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          refine ⟨div_nonneg (sq_nonneg ε) hA.le, ?_⟩
          rw [div_le_iff₀ hA, mul_comm R A, ← hM_sq]
          exact pow_le_pow_left₀ hε.1.le hε.2.le 2)
    exact (hcont 0 ⟨le_rfl, hR⟩).tendsto.comp hmap
  have htend_r : Filter.Tendsto (fun ε : ℝ => (2 / Real.sqrt A) * ∫ u in ε..M, Real.exp (-u ^ 2))
      (nhdsWithin 0 (Set.Ioo 0 M)) (nhds ((2 / Real.sqrt A) * ∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2))) := by
    have hcont : ContinuousOn (fun ε : ℝ => ∫ u in ε..M, Real.exp (-u ^ 2)) (Set.Icc 0 M) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hint_u Set.right_mem_uIcc
      rw [Set.uIcc_of_le hM_pos.le] at h
      have hfun : (fun ε : ℝ => ∫ u in ε..M, Real.exp (-u ^ 2)) =
          fun ε => -(∫ u in M..ε, Real.exp (-u ^ 2)) := by
        funext ε; rw [intervalIntegral.integral_symm]
      rw [hfun]; exact h.neg
    exact Filter.Tendsto.const_mul (2 / Real.sqrt A)
      ((hcont 0 ⟨le_rfl, hM_pos.le⟩).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self))
  have hne : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 M)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    exact closure_Ioo hM_pos.ne ▸ ⟨le_rfl, hM_pos.le⟩
  have heq : ∫ s in (0 : ℝ)..R, s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * A) =
      (2 / Real.sqrt A) * ∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2) :=
    tendsto_nhds_unique htend_l (htend_r.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hsub ε hε.1 hε.2).symm))
  rw [heq]; ring

lemma schwingerTrunc_nonneg_and_le {R A : ℝ} (hR : 0 ≤ R) (hA : 0 < A) :
    0 ≤ schwingerTrunc R A ∧ schwingerTrunc R A ≤ (Real.sqrt A)⁻¹ := by
  rw [schwingerTrunc_eq_erf hR hA]
  set M := Real.sqrt (A * R)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2) :=
    intervalIntegral.integral_nonneg hM fun u _ => (Real.exp_pos _).le
  have hint_le : ∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2) ≤ Real.sqrt Real.pi / 2 := by
    have hg : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-1 * u ^ 2) = Real.sqrt (Real.pi / 1) / 2 :=
      integral_gaussian_Ioi 1
    simp only [neg_mul, one_mul, div_one] at hg
    rw [← hg, intervalIntegral.integral_of_le hM]
    refine MeasureTheory.setIntegral_mono_set
      ((integrable_exp_neg_mul_sq zero_lt_one).integrableOn.congr_fun (fun u _ => by simp) measurableSet_Ioi)
      (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun u hu => hu.1)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hA_sq : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  refine ⟨by positivity, ?_⟩
  have hfac : (2 / Real.sqrt Real.pi) * ∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2) ≤ 1 := by
    calc (2 / Real.sqrt Real.pi) * ∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2)
        ≤ (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 1 := by field_simp [hpi.ne']
  calc (Real.sqrt A)⁻¹ * ((2 / Real.sqrt Real.pi) * ∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2))
      ≤ (Real.sqrt A)⁻¹ * 1 := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (Real.sqrt A)⁻¹ := mul_one _

lemma tendsto_schwingerTrunc {A : ℝ} (hA : 0 < A) :
    Filter.Tendsto (fun R : ℝ => schwingerTrunc R A) Filter.atTop (nhds (Real.sqrt A)⁻¹) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have ht_M : Filter.Tendsto (fun R : ℝ => Real.sqrt (A * R)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max 0 (b ^ 2 / A), fun R hR => ?_⟩
    have h1 : b ^ 2 / A ≤ R := le_trans (le_max_right _ _) hR
    have h2 : b ^ 2 ≤ A * R := by rwa [div_le_iff₀' hA] at h1
    exact le_trans (le_abs_self b) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2)
  have ht_erf : Filter.Tendsto (fun M : ℝ => ∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2))
      Filter.atTop (nhds (Real.sqrt Real.pi / 2)) := by
    have hg : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
      have h := integral_gaussian_Ioi 1
      simpa using h
    rw [← hg]
    exact intervalIntegral_tendsto_integral_Ioi 0
      ((integrable_exp_neg_mul_sq zero_lt_one).integrableOn.congr_fun (fun u _ => by simp) measurableSet_Ioi)
      Filter.tendsto_id
  have ht_prod : Filter.Tendsto (fun R : ℝ =>
      (Real.sqrt A)⁻¹ * ((2 / Real.sqrt Real.pi) *
        ∫ u in (0 : ℝ)..(Real.sqrt (A * R)), Real.exp (-u ^ 2)))
      Filter.atTop (nhds ((Real.sqrt A)⁻¹ * ((2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2)))) :=
    ((ht_erf.comp ht_M).const_mul (2 / Real.sqrt Real.pi)).const_mul (Real.sqrt A)⁻¹
  have hlim_eq : (Real.sqrt A)⁻¹ * ((2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2)) = (Real.sqrt A)⁻¹ := by
    field_simp [hpi.ne']
  rw [hlim_eq] at ht_prod
  exact ht_prod.congr' (by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    exact (schwingerTrunc_eq_erf hR hA).symm)

/-! ### Elementary 1D and 2D Gaussian Moments -/

lemma integral_gaussianReal_eq_volume {f : ℝ → ℝ} :
    ∫ x, f x ∂(gaussianReal 0 1) = ∫ x, stdGaussPDF1 x * f x := by
  rw [gaussianReal_zero_one_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (Continuous.measurable (by unfold stdGaussPDF1; fun_prop) |>.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (stdGaussPDF1_pos x).le, smul_eq_mul]

lemma integral_exp_neg_mul_sq_add_linear' {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2 + b * x) =
      Real.sqrt (Real.pi / a) * Real.exp (b ^ 2 / (4 * a)) := by
  have hcomp : ∀ x : ℝ, Real.exp (-a * x ^ 2 + b * x) =
      Real.exp (b ^ 2 / (4 * a)) * Real.exp (-a * (x - b / (2 * a)) ^ 2) := fun x => by
    rw [← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
  simp_rw [hcomp]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun x : ℝ => Real.exp (-a * x ^ 2)) (b / (2 * a)),
    integral_gaussian a, mul_comm]

lemma integral_mul_exp_neg_mul_sq_eq_zero (a : ℝ) :
    ∫ x : ℝ, x * Real.exp (-a * x ^ 2) = 0 := by
  have h := MeasureTheory.integral_neg_eq_self (fun x : ℝ => x * Real.exp (-a * x ^ 2)) volume
  have hneg : (fun x : ℝ => (-x) * Real.exp (-a * (-x) ^ 2)) =
      fun x : ℝ => -(x * Real.exp (-a * x ^ 2)) := by funext x; ring_nf
  rw [hneg, MeasureTheory.integral_neg] at h
  linarith

lemma integral_mul_exp_neg_mul_sq_add_linear' {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ x : ℝ, x * Real.exp (-a * x ^ 2 + b * x) =
      (b / (2 * a)) * Real.sqrt (Real.pi / a) * Real.exp (b ^ 2 / (4 * a)) := by
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => x * Real.exp (-a * x ^ 2 + b * x)) (b / (2 * a))
  rw [← hshift]
  have hrew : ∀ x : ℝ, (x + b / (2 * a)) * Real.exp (-a * (x + b / (2 * a)) ^ 2 + b * (x + b / (2 * a))) =
      Real.exp (b ^ 2 / (4 * a)) * (x * Real.exp (-a * x ^ 2)) +
      (b / (2 * a) * Real.exp (b ^ 2 / (4 * a))) * Real.exp (-a * x ^ 2) := fun x => by
    have hexp : -a * (x + b / (2 * a)) ^ 2 + b * (x + b / (2 * a)) = b ^ 2 / (4 * a) + (-a * x ^ 2) := by
      field_simp [ha.ne']; ring
    rw [hexp, Real.exp_add]; ring
  simp_rw [hrew]
  have hint1 : Integrable (fun x : ℝ => x * Real.exp (-a * x ^ 2)) := by
    have hdom : Integrable (fun x : ℝ => Real.exp (-(a / 2) * x ^ 2) * (1 / (a / 2))) :=
      (integrable_exp_neg_mul_sq (by linarith)).mul_const _
    refine (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (Real.sqrt (1 / a)) |>.mono'
      (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |x| ≤ Real.sqrt (1 / a) * Real.exp ((a / 2) * x ^ 2) := by
      have hsq2 : x ^ 2 ≤ (1 / a) * Real.exp ((a / 2) * x ^ 2) ^ 2 := by
        have hge : a * x ^ 2 + 1 ≤ Real.exp (a * x ^ 2) := Real.add_one_le_exp _
        have h4 : Real.exp (a * x ^ 2) = Real.exp ((a / 2) * x ^ 2) ^ 2 := by
          rw [pow_two (Real.exp _), ← Real.exp_add]; congr 1; ring
        rw [← h4, one_div_mul_eq_div, le_div_iff₀' ha]; linarith
      have hsr := Real.sqrt_le_sqrt hsq2
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le] at hsr
    calc |x| * Real.exp (-a * x ^ 2)
        ≤ Real.sqrt (1 / a) * Real.exp ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.sqrt (1 / a) * Real.exp (-(a / 2) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [MeasureTheory.integral_add (hint1.const_mul _) ((integrable_exp_neg_mul_sq ha).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_mul_exp_neg_mul_sq_eq_zero, mul_zero, zero_add, integral_gaussian a]
  ring

lemma integral_sq_exp_neg_mul_sq' {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = Real.sqrt (Real.pi / a) / (2 * a) := by
  have hint : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) := by
    refine (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (2 / a) |>.mono'
      (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)]
    have hex : (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) := by linarith [Real.add_one_le_exp ((a / 2) * x ^ 2)]
    have hx2 : x ^ 2 ≤ (2 / a) * Real.exp ((a / 2) * x ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
    calc x ^ 2 * Real.exp (-a * x ^ 2)
        ≤ (2 / a) * Real.exp ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2) :=
          mul_le_mul_of_nonneg_right hx2 (Real.exp_pos _).le
      _ = (2 / a) * Real.exp (-(a / 2) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hftc : ∀ R : ℝ, ∫ x in (-R)..R, x ^ 2 * Real.exp (-a * x ^ 2) =
      (-R / a) * Real.exp (-a * R ^ 2) + (1 / (2 * a)) * ∫ x in (-R)..R, Real.exp (-a * x ^ 2) := by
    intro R
    have hd : ∀ x ∈ Set.uIcc (-R) R,
        HasDerivAt (fun t : ℝ => (-t / (2 * a)) * Real.exp (-a * t ^ 2))
          (x ^ 2 * Real.exp (-a * x ^ 2) - (1 / (2 * a)) * Real.exp (-a * x ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -t / (2 * a)) (-1 / (2 * a)) x :=
        (hasDerivAt_id' x).neg.div_const (2 * a)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t ^ 2))
          (Real.exp (-a * x ^ 2) * (-2 * a * x)) x := by
        have hp : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-2 * a * x) x := by
          have h := (hasDerivAt_pow 2 x).const_mul (-a); convert h using 1; ring
        exact hp.exp
      convert h1.mul h2 using 1; field_simp [ha.ne']; ring
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2) - (1 / (2 * a)) * Real.exp (-a * x ^ 2)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)).intervalIntegrable _ _)
        (((by fun_prop : Continuous fun x : ℝ => Real.exp (-a * x ^ 2)).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul] at hsub
    have hrhs : (-R / (2 * a)) * Real.exp (-a * R ^ 2) - (-(-R) / (2 * a)) * Real.exp (-a * (-R) ^ 2) =
        (-R / a) * Real.exp (-a * R ^ 2) := by rw [neg_sq]; ring
    linarith
  have ht1 : Filter.Tendsto (fun R : ℝ => ∫ x in (-R)..R, x ^ 2 * Real.exp (-a * x ^ 2))
      Filter.atTop (nhds (∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2))) :=
    intervalIntegral_tendsto_integral hint Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have ht2 : Filter.Tendsto (fun R : ℝ => ∫ x in (-R)..R, Real.exp (-a * x ^ 2))
      Filter.atTop (nhds (Real.sqrt (Real.pi / a))) := by
    rw [← integral_gaussian a]
    exact intervalIntegral_tendsto_integral (integrable_exp_neg_mul_sq ha)
      Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have ht0 : Filter.Tendsto (fun R : ℝ => (-R / a) * Real.exp (-a * R ^ 2)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun R => 1 / (a ^ 2 * R)) ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos hR, abs_of_pos ha,
        abs_of_pos (Real.exp_pos _)]
      have hex : a * R ^ 2 ≤ Real.exp (a * R ^ 2) := by linarith [Real.add_one_le_exp (a * R ^ 2)]
      have hinv : Real.exp (-a * R ^ 2) ≤ 1 / (a * R ^ 2) := by
        rw [neg_mul, Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hex
      calc R / a * Real.exp (-a * R ^ 2) ≤ R / a * (1 / (a * R ^ 2)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 1 / (a ^ 2 * R) := by field_simp [ha.ne', hR.ne']
    · have hinv : Filter.Tendsto (fun R : ℝ => (a ^ 2 * R)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos ha) Filter.tendsto_id)
      simpa [one_div] using hinv
  have htr : Filter.Tendsto (fun R : ℝ => (-R / a) * Real.exp (-a * R ^ 2) +
      (1 / (2 * a)) * ∫ x in (-R)..R, Real.exp (-a * x ^ 2))
      Filter.atTop (nhds (0 + (1 / (2 * a)) * Real.sqrt (Real.pi / a))) :=
    ht0.add (ht2.const_mul _)
  have heq := tendsto_nhds_unique ht1 (htr.congr fun R => (hftc R).symm)
  rw [heq]; ring

lemma gauss1_abs :
    ∫ x, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  rw [integral_gaussianReal_eq_volume]
  have hrew : (fun x : ℝ => stdGaussPDF1 x * |x|) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-x ^ 2 / 2)) := by
    funext x; unfold stdGaussPDF1; ring
  rw [hrew, MeasureTheory.integral_const_mul]
  have hpos : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2) = 1 := by
    have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Set.Ioi 0) := by
      have hdom : IntegrableOn (fun x : ℝ => 2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) (Set.Ioi 0) :=
        ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2).integrableOn
      refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.le (Real.exp_pos _).le)]
      have h1 : x ≤ 2 * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
        have hsq : x ^ 2 ≤ 4 * Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
          nlinarith [Real.add_one_le_exp ((1 / 2 : ℝ) * x ^ 2), sq_nonneg x]
        have hsr := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq hx.le, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          show Real.sqrt (Real.exp ((1 / 2 : ℝ) * x ^ 2)) = Real.exp ((1 / 4 : ℝ) * x ^ 2) by
            rw [← Real.exp_half]; congr 1; ring] at hsr
        exact hsr
      calc x * Real.exp (-x ^ 2 / 2) ≤ 2 * Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have ht1 : Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, x * Real.exp (-x ^ 2 / 2))
        Filter.atTop (nhds (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2))) :=
      intervalIntegral_tendsto_integral_Ioi 0 hint Filter.tendsto_id
    have hftc : ∀ R : ℝ, ∫ x in (0 : ℝ)..R, x * Real.exp (-x ^ 2 / 2) = 1 - Real.exp (-R ^ 2 / 2) := by
      intro R
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
        intro x _
        have hp : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
          have h := ((hasDerivAt_pow 2 x).neg).div_const 2; convert h using 1; ring
        have h := hp.exp.neg
        convert h using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ => x * Real.exp (-x ^ 2 / 2)).intervalIntegrable 0 R)]
      simp; ring
    have ht2 : Filter.Tendsto (fun R : ℝ => 1 - Real.exp (-R ^ 2 / 2)) Filter.atTop (nhds 1) := by
      have he : Filter.Tendsto (fun R : ℝ => Real.exp (-R ^ 2 / 2)) Filter.atTop (nhds 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        rw [Filter.tendsto_atBot]
        intro b
        rw [Filter.eventually_atTop]
        refine ⟨max 1 (2 * |b| + 1), fun R hR => ?_⟩
        have h1 : 1 ≤ R := le_trans (le_max_left _ _) hR
        have h2 : 2 * |b| + 1 ≤ R := le_trans (le_max_right _ _) hR
        nlinarith [le_abs_self b, neg_le_abs b]
      simpa using tendsto_const_nhds.sub he
    exact tendsto_nhds_unique ht1 (ht2.congr fun R => (hftc R).symm)
  have hfull : ∫ x : ℝ, |x| * Real.exp (-x ^ 2 / 2) = 2 := by
    have hint_pos : IntegrableOn (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) (Set.Ioi 0) := by
      have hpos_int : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Set.Ioi 0) := by
        refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2).integrableOn.mono'
          (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.le (Real.exp_pos _).le)]
        have hsq : x ^ 2 ≤ 4 * Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
          nlinarith [Real.add_one_le_exp ((1 / 2 : ℝ) * x ^ 2), sq_nonneg x]
        have hsr := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq hx.le, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          show Real.sqrt (Real.exp ((1 / 2 : ℝ) * x ^ 2)) = Real.exp ((1 / 4 : ℝ) * x ^ 2) by
            rw [← Real.exp_half]; congr 1; ring] at hsr
        calc x * Real.exp (-x ^ 2 / 2) ≤ 2 * Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-x ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right hsr (Real.exp_pos _).le
          _ = 2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      exact hpos_int.congr_fun (fun x hx => by simp [abs_of_pos hx]) measurableSet_Ioi
    have hmp_neg : MeasurePreserving Neg.neg (volume : Measure ℝ) volume := Measure.measurePreserving_neg volume
    have hpre_neg : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
    have hneg_eq : ∫ x in Set.Iic (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) =
        ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← hpre_neg]
      have h := hmp_neg.setIntegral_preimage_emb (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding
        (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) (Set.Ioi 0)
      rw [← h]
      refine MeasureTheory.setIntegral_congr_fun (hpre_neg ▸ measurableSet_Iio) fun x _ => by simp
    have hint_neg : IntegrableOn (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) (Set.Iic 0) := by
      have hiio : IntegrableOn (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) (Set.Iio 0) := by
        have h := (hmp_neg.integrableOn_comp_preimage (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding
          (s := Set.Ioi 0) (f := fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2))).mpr hint_pos
        rw [hpre_neg] at h
        exact h.congr_fun (fun x _ => by simp) measurableSet_Iio
      exact hiio.congr_set_ae Iio_ae_eq_Iic.symm
    have hint_all : Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) volume := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact hint_neg.union hint_pos
    have hsplit := MeasureTheory.integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint_all
    have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) := Set.compl_Iic
    rw [hcompl, hneg_eq] at hsplit
    have hpos' : ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) = 1 := by
      rw [← hpos]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => by simp [abs_of_pos hx]
    linarith
  rw [hfull]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [(Real.sqrt_pos.mpr hpi).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  nlinarith

/-- 2D Gaussian sign-linear identity: for ANY `α, β ∈ ℝ` with `α² + β² > 0`,
    `𝔼_{(u, z) ~ N(0, I_2)}[u * roundedSign (α u + β z)] = (α / √(α² + β²)) √(2 / π)`. -/
lemma gauss2_mul_roundedSign {α β : ℝ} (hpos : 0 < α ^ 2 + β ^ 2) :
    ∫ z : Fin 2 → ℝ, z 0 * roundedSign (α * z 0 + β * z 1) ∂(stdGauss 2) =
      (α / Real.sqrt (α ^ 2 + β ^ 2)) * Real.sqrt (2 / Real.pi) := by
  set ρ : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hpos
  have hρ_sq : ρ ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt hpos.le
  let O : Matrix (Fin 2) (Fin 2) ℝ := !![α / ρ, -β / ρ; β / ρ, α / ρ]
  have hO : Oᵀ * O = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, O, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      (try simp) <;>
      (field_simp [hρ_pos.ne']; nlinarith)
  have hchg : ∫ z : Fin 2 → ℝ, z 0 * roundedSign (α * z 0 + β * z 1) ∂(stdGauss 2) =
      ∫ w : Fin 2 → ℝ, (O.mulVec w 0) * roundedSign (α * (O.mulVec w 0) + β * (O.mulVec w 1)) ∂(stdGauss 2) :=
    (stdGauss_integral_comp_orth hO (fun z : Fin 2 → ℝ => z 0 * roundedSign (α * z 0 + β * z 1))).symm
  rw [hchg]
  have hlin : ∀ w : Fin 2 → ℝ,
      O.mulVec w 0 = (α / ρ) * w 0 - (β / ρ) * w 1 ∧
      α * (O.mulVec w 0) + β * (O.mulVec w 1) = ρ * w 0 := fun w => by
    constructor
    · simp [O, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [O, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [hρ_pos.ne']; rw [hρ_sq]; ring
  have hsign : ∀ w : Fin 2 → ℝ, roundedSign (ρ * w 0) = roundedSign (w 0) := fun w => by
    unfold roundedSign
    have hiff : ρ * w 0 < 0 ↔ w 0 < 0 := mul_neg_iff.trans (by simp [not_lt_of_gt hρ_pos, hρ_pos])
    simp [hiff]
  have hrew : (fun w : Fin 2 → ℝ => (O.mulVec w 0) * roundedSign (α * (O.mulVec w 0) + β * (O.mulVec w 1))) =
      fun w : Fin 2 → ℝ => (α / ρ) * (w 0 * roundedSign (w 0)) - (β / ρ) * (w 1 * roundedSign (w 0)) := by
    funext w; rw [(hlin w).2, (hlin w).1, hsign w]; ring
  rw [hrew]
  -- Split `stdGauss 2` into `(gaussianReal 0 1).prod (gaussianReal 0 1)`
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have hmp2 : MeasurePreserving e2 (stdGauss 2) ((gaussianReal 0 1).prod (stdGauss 1)) := by
    unfold stdGauss
    exact MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 2 => gaussianReal 0 1) 0
  have hint_abs1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
    rw [gaussianReal_zero_one_eq_withDensity]
    rw [integrable_withDensity_iff (Continuous.measurable (by unfold stdGaussPDF1; fun_prop) |>.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hdom : Integrable (fun x : ℝ => 2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2
    refine hdom.mono' (((Continuous.measurable (by fun_prop)).mul
      ((Continuous.measurable (by unfold stdGaussPDF1; fun_prop)).ennreal_ofReal.ennreal_toReal)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg x) ENNReal.toReal_nonneg),
      ENNReal.toReal_ofReal (stdGaussPDF1_pos x).le]
    unfold stdGaussPDF1
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [pi_bounds_d13.1])
      exact inv_le_one_of_one_le₀ h1
    have hx_le : |x| ≤ 2 * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
      have hsq : x ^ 2 ≤ 4 * Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
        nlinarith [Real.add_one_le_exp ((1 / 2 : ℝ) * x ^ 2), sq_nonneg x]
      have hsr := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        show Real.sqrt (Real.exp ((1 / 2 : ℝ) * x ^ 2)) = Real.exp ((1 / 4 : ℝ) * x ^ 2) by
          rw [← Real.exp_half]; congr 1; ring] at hsr
      exact hsr
    calc |x| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
        ≤ |x| * (1 * Real.exp (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le) (abs_nonneg x)
      _ ≤ 2 * Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-x ^ 2 / 2) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h1_int : Integrable (fun w : Fin 2 → ℝ => w 0 * roundedSign (w 0)) (stdGauss 2) := by
    have heq : (fun w : Fin 2 → ℝ => w 0 * roundedSign (w 0)) = fun w => |w 0| := by
      funext w; unfold roundedSign; split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (le_of_not_gt h)]; ring
    rw [heq]
    have hmp0' : MeasurePreserving (fun w : Fin 2 → ℝ => w 0) (stdGauss 2) (gaussianReal 0 1) := by
      have h1 := stdGauss_measurePreserving_proj (⟨fun _ : Fin 1 => (0 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩)
      have h2 : MeasurePreserving (fun v : Fin 1 → ℝ => v 0) (stdGauss 1) (gaussianReal 0 1) := by
        unfold stdGauss; exact MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
      exact h2.comp h1
    exact hmp0'.integrable_comp_of_integrable hint_abs1
  have h2_int : Integrable (fun w : Fin 2 → ℝ => w 1 * roundedSign (w 0)) (stdGauss 2) := by
    have hmp1' : MeasurePreserving (fun w : Fin 2 → ℝ => w 1) (stdGauss 2) (gaussianReal 0 1) := by
      have h1 := stdGauss_measurePreserving_proj (⟨fun _ : Fin 1 => (1 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩)
      have h2 : MeasurePreserving (fun v : Fin 1 → ℝ => v 0) (stdGauss 1) (gaussianReal 0 1) := by
        unfold stdGauss; exact MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
      exact h2.comp h1
    refine (hmp1'.integrable_comp_of_integrable hint_abs1).mono' ?_ ?_
    · exact ((measurable_pi_apply 1).mul
        (Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
          measurable_const measurable_const)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hs : |roundedSign (w 0)| = 1 := by unfold roundedSign; split_ifs <;> norm_num
      rw [hs, mul_one]; exact le_rfl
  rw [MeasureTheory.integral_sub (h1_int.const_mul _) (h2_int.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hterm1 : ∫ w : Fin 2 → ℝ, w 0 * roundedSign (w 0) ∂(stdGauss 2) = Real.sqrt (2 / Real.pi) := by
    have heq : (fun w : Fin 2 → ℝ => w 0 * roundedSign (w 0)) = fun w => |w 0| := by
      funext w; unfold roundedSign; split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (le_of_not_gt h)]; ring
    rw [heq]
    have hmp0' : MeasurePreserving (fun w : Fin 2 → ℝ => w 0) (stdGauss 2) (gaussianReal 0 1) := by
      have h1 := stdGauss_measurePreserving_proj (⟨fun _ : Fin 1 => (0 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩)
      have h2 : MeasurePreserving (fun v : Fin 1 → ℝ => v 0) (stdGauss 1) (gaussianReal 0 1) := by
        unfold stdGauss; exact MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
      exact h2.comp h1
    have hmap := MeasureTheory.integral_map (μ := stdGauss 2) hmp0'.measurable.aemeasurable
      (f := fun x : ℝ => |x|) (Continuous.measurable (by fun_prop)).aestronglyMeasurable
    rw [hmp0'.map_eq, gauss1_abs] at hmap
    exact hmap.symm
  have hterm2 : ∫ w : Fin 2 → ℝ, w 1 * roundedSign (w 0) ∂(stdGauss 2) = 0 := by
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    have hF : Fᵀ * F = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_two]
    have h := stdGauss_integral_comp_orth hF (fun w : Fin 2 → ℝ => w 1 * roundedSign (w 0))
    have hneg : (fun w : Fin 2 → ℝ => F.mulVec w 1 * roundedSign (F.mulVec w 0)) =
        fun w : Fin 2 → ℝ => -(w 1 * roundedSign (w 0)) := by
      funext w; simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hneg, MeasureTheory.integral_neg] at h
    linarith
  rw [hterm1, hterm2, mul_zero, sub_zero]

/-- 2D tilted correlated pair moments `I_0` and `I_1` (uniformly for all `|t| ≤ 1`, `r, l ≥ 0`). -/
lemma gauss2_tilted_pair {r l t : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) (ht : |t| ≤ 1) :
    let s := Real.sqrt (1 - t ^ 2)
    let L := (1 + 2 * r) * (1 + 2 * l) - 4 * r * l * t ^ 2
    (∫ p : ℝ × ℝ, Real.exp (-r * p.1 ^ 2 - l * (t * p.1 + s * p.2) ^ 2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = L ^ (-(1 / 2 : ℝ))) ∧
    (∫ p : ℝ × ℝ, p.1 * (t * p.1 + s * p.2) * Real.exp (-r * p.1 ^ 2 - l * (t * p.1 + s * p.2) ^ 2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = t * L ^ (-(3 / 2 : ℝ))) := by
  dsimp only
  set s := Real.sqrt (1 - t ^ 2)
  set L := (1 + 2 * r) * (1 + 2 * l) - 4 * r * l * t ^ 2
  have ht2 : t ^ 2 ≤ 1 := by have := abs_le.mp ht; nlinarith
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  set A : ℝ := 1 + 2 * l * s ^ 2
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hL_pos : 0 < L := by
    dsimp only [L]
    have : 4 * r * l * t ^ 2 ≤ 4 * r * l := mul_le_of_le_one_right (by positivity) ht2
    nlinarith
  have hL_alg : A * (1 + 2 * r + 2 * l * t ^ 2) - 4 * l ^ 2 * t ^ 2 * s ^ 2 = L := by
    dsimp only [A, L]; rw [hs2]; ring
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by linarith [Real.pi_pos])
  -- Inner `y`-integrals for fixed `x : ℝ`
  have hinner0 : ∀ x : ℝ,
      ∫ y : ℝ, Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2) ∂(gaussianReal 0 1) =
        A ^ (-(1 / 2 : ℝ)) * Real.exp (-(L / (2 * A) - 1 / 2) * x ^ 2) := by
    intro x
    rw [integral_gaussianReal_eq_volume]
    have hrew : ∀ y : ℝ, stdGaussPDF1 y * Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r + l * t ^ 2) * x ^ 2)) *
          Real.exp (-(A / 2) * y ^ 2 + (-2 * l * t * s * x) * y) := fun y => by
      unfold stdGaussPDF1
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; dsimp only [A]; ring
    simp_rw [hrew]
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_sq_add_linear' (by positivity : 0 < A / 2)]
    have hfac : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (A / 2)) = A ^ (-(1 / 2 : ℝ)) := by
      rw [show Real.pi / (A / 2) = (2 * Real.pi) / A by field_simp [hA_pos.ne'],
        Real.sqrt_div (by linarith [Real.pi_pos]), Real.rpow_neg hA_pos.le, ← Real.sqrt_eq_rpow]
      field_simp [h2pi_pos.ne', (Real.sqrt_pos.mpr hA_pos).ne']
    have hexp : -(r + l * t ^ 2) * x ^ 2 + (-2 * l * t * s * x) ^ 2 / (4 * (A / 2)) =
        -(L / (2 * A) - 1 / 2) * x ^ 2 := by
      field_simp [hA_pos.ne']; nlinarith [hL_alg]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r + l * t ^ 2) * x ^ 2) *
          (Real.sqrt (Real.pi / (A / 2)) * Real.exp ((-2 * l * t * s * x) ^ 2 / (4 * (A / 2))))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (A / 2))) *
            Real.exp (-(r + l * t ^ 2) * x ^ 2 + (-2 * l * t * s * x) ^ 2 / (4 * (A / 2))) := by
            rw [Real.exp_add]; ring
      _ = A ^ (-(1 / 2 : ℝ)) * Real.exp (-(L / (2 * A) - 1 / 2) * x ^ 2) := by rw [hfac, hexp]
  have hinner1 : ∀ x : ℝ,
      ∫ y : ℝ, x * (t * x + s * y) * Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2) ∂(gaussianReal 0 1) =
        (t / A) * A ^ (-(1 / 2 : ℝ)) * (x ^ 2 * Real.exp (-(L / (2 * A) - 1 / 2) * x ^ 2)) := by
    intro x
    have hsplit : ∀ y : ℝ, x * (t * x + s * y) * Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2) =
        (t * x ^ 2) * Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2) +
        (s * x) * (y * Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2)) := fun y => by ring
    simp_rw [hsplit]
    have hint_e : Integrable (fun y : ℝ => Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2)) (gaussianReal 0 1) :=
      Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x, sq_nonneg (t * x + s * y)]))
    have hint_ye : Integrable (fun y : ℝ => y * Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2)) (gaussianReal 0 1) := by
      rw [gaussianReal_zero_one_eq_withDensity,
        integrable_withDensity_iff (Continuous.measurable (by unfold stdGaussPDF1; fun_prop) |>.ennreal_ofReal)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2).mono'
        (((Continuous.measurable (by fun_prop)).mul
          ((Continuous.measurable (by unfold stdGaussPDF1; fun_prop)).ennreal_ofReal.ennreal_toReal)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal (stdGaussPDF1_pos y).le]
      have he1 : Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x, sq_nonneg (t * x + s * y)])
      unfold stdGaussPDF1
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [pi_bounds_d13.1]))
      have hy_le : |y| ≤ 2 * Real.exp ((1 / 4 : ℝ) * y ^ 2) := by
        have hsq : y ^ 2 ≤ 4 * Real.exp ((1 / 2 : ℝ) * y ^ 2) := by
          nlinarith [Real.add_one_le_exp ((1 / 2 : ℝ) * y ^ 2), sq_nonneg y]
        have hsr := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          show Real.sqrt (Real.exp ((1 / 2 : ℝ) * y ^ 2)) = Real.exp ((1 / 4 : ℝ) * y ^ 2) by
            rw [← Real.exp_half]; congr 1; ring] at hsr
        exact hsr
      calc |y| * Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2))
          ≤ |y| * 1 * (1 * Real.exp (-y ^ 2 / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left he1 (abs_nonneg y))
              (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le) (by positivity) (by positivity)
        _ ≤ 2 * Real.exp ((1 / 4 : ℝ) * y ^ 2) * Real.exp (-y ^ 2 / 2) := by
            rw [mul_one, one_mul]; exact mul_le_mul_of_nonneg_right hy_le (Real.exp_pos _).le
        _ = 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [MeasureTheory.integral_add (hint_e.const_mul _) (hint_ye.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hinner0 x]
    have hye_val : ∫ y : ℝ, y * Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2) ∂(gaussianReal 0 1) =
        (-2 * l * t * s * x / A) * A ^ (-(1 / 2 : ℝ)) * Real.exp (-(L / (2 * A) - 1 / 2) * x ^ 2) := by
      rw [integral_gaussianReal_eq_volume]
      have hrew : ∀ y : ℝ, stdGaussPDF1 y * (y * Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2)) =
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r + l * t ^ 2) * x ^ 2)) *
            (y * Real.exp (-(A / 2) * y ^ 2 + (-2 * l * t * s * x) * y)) := fun y => by
        unfold stdGaussPDF1
        have hexp : Real.exp (-y ^ 2 / 2) * Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2) =
            Real.exp (-(r + l * t ^ 2) * x ^ 2) * Real.exp (-(A / 2) * y ^ 2 + (-2 * l * t * s * x) * y) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [A]; ring
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
              (y * Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2))
            = (Real.sqrt (2 * Real.pi))⁻¹ * y *
                (Real.exp (-y ^ 2 / 2) * Real.exp (-r * x ^ 2 - l * (t * x + s * y) ^ 2)) := by ring
          _ = _ := by rw [hexp]; ring
      simp_rw [hrew]
      rw [MeasureTheory.integral_const_mul,
        integral_mul_exp_neg_mul_sq_add_linear' (by positivity : 0 < A / 2)]
      have hfac : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (A / 2)) = A ^ (-(1 / 2 : ℝ)) := by
        rw [show Real.pi / (A / 2) = (2 * Real.pi) / A by field_simp [hA_pos.ne'],
          Real.sqrt_div (by linarith [Real.pi_pos]), Real.rpow_neg hA_pos.le, ← Real.sqrt_eq_rpow]
        field_simp [h2pi_pos.ne', (Real.sqrt_pos.mpr hA_pos).ne']
      have hexp : -(r + l * t ^ 2) * x ^ 2 + (-2 * l * t * s * x) ^ 2 / (4 * (A / 2)) =
          -(L / (2 * A) - 1 / 2) * x ^ 2 := by
        field_simp [hA_pos.ne']; nlinarith [hL_alg]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r + l * t ^ 2) * x ^ 2) *
            ((-2 * l * t * s * x) / (2 * (A / 2)) * Real.sqrt (Real.pi / (A / 2)) *
              Real.exp ((-2 * l * t * s * x) ^ 2 / (4 * (A / 2))))
          = (-2 * l * t * s * x / A) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (A / 2))) *
              Real.exp (-(r + l * t ^ 2) * x ^ 2 + (-2 * l * t * s * x) ^ 2 / (4 * (A / 2))) := by
              rw [Real.exp_add]; field_simp [hA_pos.ne']
        _ = _ := by rw [hfac, hexp]
    rw [hye_val]
    have hcoeff : t - 2 * l * t * s ^ 2 / A = t / A := by dsimp only [A]; field_simp [hA_pos.ne']; ring
    calc t * x ^ 2 * (A ^ (-(1 / 2 : ℝ)) * Real.exp (-(L / (2 * A) - 1 / 2) * x ^ 2)) +
          s * x * ((-2 * l * t * s * x / A) * A ^ (-(1 / 2 : ℝ)) * Real.exp (-(L / (2 * A) - 1 / 2) * x ^ 2))
        = (t - 2 * l * t * s ^ 2 / A) * A ^ (-(1 / 2 : ℝ)) * (x ^ 2 * Real.exp (-(L / (2 * A) - 1 / 2) * x ^ 2)) := by
            ring
      _ = _ := by rw [hcoeff]
  constructor
  · have hint0 : Integrable (fun p : ℝ × ℝ => Real.exp (-r * p.1 ^ 2 - l * (t * p.1 + s * p.2) ^ 2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg p.1, sq_nonneg (t * p.1 + s * p.2)]))
    rw [MeasureTheory.integral_prod _ hint0]
    simp_rw [hinner0]
    rw [MeasureTheory.integral_const_mul, integral_gaussianReal_eq_volume]
    have hrew : ∀ x : ℝ, stdGaussPDF1 x * Real.exp (-(L / (2 * A) - 1 / 2) * x ^ 2) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(L / (2 * A)) * x ^ 2) := fun x => by
      unfold stdGaussPDF1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    simp_rw [hrew]
    rw [MeasureTheory.integral_const_mul, integral_gaussian (L / (2 * A))]
    rw [show Real.pi / (L / (2 * A)) = (2 * Real.pi) * (A / L) by field_simp [hA_pos.ne', hL_pos.ne'],
      Real.sqrt_mul (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi) (A / L), Real.sqrt_div hA_pos.le,
      Real.rpow_neg hA_pos.le, Real.rpow_neg hL_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    field_simp [h2pi_pos.ne', (Real.sqrt_pos.mpr hA_pos).ne', (Real.sqrt_pos.mpr hL_pos).ne']
  · have hint1 : Integrable (fun p : ℝ × ℝ => p.1 * (t * p.1 + s * p.2) *
        Real.exp (-r * p.1 ^ 2 - l * (t * p.1 + s * p.2) ^ 2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      have hsq1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
        rw [gaussianReal_zero_one_eq_withDensity,
          integrable_withDensity_iff (Continuous.measurable (by unfold stdGaussPDF1; fun_prop) |>.ennreal_ofReal)
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4).mono'
          (((Continuous.measurable (by fun_prop)).mul
            ((Continuous.measurable (by unfold stdGaussPDF1; fun_prop)).ennreal_ofReal.ennreal_toReal)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) ENNReal.toReal_nonneg),
          ENNReal.toReal_ofReal (stdGaussPDF1_pos x).le]
        unfold stdGaussPDF1
        have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [pi_bounds_d13.1]))
        have hx2 : x ^ 2 ≤ 4 * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
          nlinarith [Real.add_one_le_exp ((1 / 4 : ℝ) * x ^ 2), sq_nonneg x]
        calc x ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
            ≤ x ^ 2 * (1 * Real.exp (-x ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le) (sq_nonneg x)
          _ ≤ 4 * Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-x ^ 2 / 2) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right hx2 (Real.exp_pos _).le
          _ = 4 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hdom : Integrable (fun p : ℝ × ℝ => 2 * (p.1 ^ 2 + p.2 ^ 2))
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        ((hsq1.comp_fst (gaussianReal 0 1)).add (hsq1.comp_snd (gaussianReal 0 1))).const_mul 2
      refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have he1 : Real.exp (-r * p.1 ^ 2 - l * (t * p.1 + s * p.2) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg p.1, sq_nonneg (t * p.1 + s * p.2)])
      have hquad : |p.1 * (t * p.1 + s * p.2)| ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
        have habs_t : |t| ≤ 1 := ht
        have habs_s : |s| ≤ 1 := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_one.mpr (by nlinarith)
        calc |p.1 * (t * p.1 + s * p.2)|
            = |p.1| * |t * p.1 + s * p.2| := abs_mul _ _
          _ ≤ |p.1| * (|t| * |p.1| + |s| * |p.2|) :=
              mul_le_mul_of_nonneg_left (by simpa [abs_mul] using abs_add_le (t * p.1) (s * p.2)) (abs_nonneg _)
          _ ≤ |p.1| * (1 * |p.1| + 1 * |p.2|) :=
              mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right habs_t (abs_nonneg _))
                (mul_le_mul_of_nonneg_right habs_s (abs_nonneg _))) (abs_nonneg _)
          _ ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
              nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg (|p.1| - |p.2|)]
      calc |p.1 * (t * p.1 + s * p.2)| * Real.exp (-r * p.1 ^ 2 - l * (t * p.1 + s * p.2) ^ 2)
          ≤ |p.1 * (t * p.1 + s * p.2)| * 1 := mul_le_mul_of_nonneg_left he1 (abs_nonneg _)
        _ ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) := by linarith
    rw [MeasureTheory.integral_prod _ hint1]
    simp_rw [hinner1]
    rw [MeasureTheory.integral_const_mul, integral_gaussianReal_eq_volume]
    have hrew : ∀ x : ℝ, stdGaussPDF1 x * (x ^ 2 * Real.exp (-(L / (2 * A) - 1 / 2) * x ^ 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 2 * Real.exp (-(L / (2 * A)) * x ^ 2)) := fun x => by
      unfold stdGaussPDF1
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * (x ^ 2 * Real.exp (-(L / (2 * A) - 1 / 2) * x ^ 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 2 * (Real.exp (-x ^ 2 / 2) * Real.exp (-(L / (2 * A) - 1 / 2) * x ^ 2))) := by
              ring
        _ = _ := by rw [← Real.exp_add]; congr 3; ring
    simp_rw [hrew]
    rw [MeasureTheory.integral_const_mul, integral_sq_exp_neg_mul_sq' (by positivity : 0 < L / (2 * A))]
    have h32 : L ^ (-(3 / 2 : ℝ)) = L⁻¹ * (Real.sqrt L)⁻¹ := by
      rw [Real.rpow_neg hL_pos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow, mul_inv]
    rw [h32, show Real.pi / (L / (2 * A)) = (2 * Real.pi) * (A / L) by field_simp [hA_pos.ne', hL_pos.ne'],
      Real.sqrt_mul (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi) (A / L), Real.sqrt_div hA_pos.le,
      Real.rpow_neg hA_pos.le, ← Real.sqrt_eq_rpow]
    field_simp [h2pi_pos.ne', (Real.sqrt_pos.mpr hA_pos).ne', (Real.sqrt_pos.mpr hL_pos).ne',
      hA_pos.ne', hL_pos.ne']

/-! ## 6. Direct Schwinger Evaluation of Linear and Quadratic Gaussian Rounding Moments -/

lemma unitNormalize_measurable : Measurable unitNormalize := by
  unfold unitNormalize
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_eq_fun (Continuous.measurable (by fun_prop)) measurable_const
  · refine measurable_pi_iff.mpr fun a => (measurable_pi_apply a).div (Continuous.measurable (by fun_prop))

lemma unitNormalize_abs_le_one (v : Fin 3 → ℝ) (a : Fin 3) : |unitNormalize v a| ≤ 1 := by
  unfold unitNormalize
  split_ifs with hr
  · by_cases ha : a = 0 <;> simp [ha]
  · have hpos : 0 < Real.sqrt (∑ k : Fin 3, (v k) ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    have hle : (v a) ^ 2 ≤ ∑ k : Fin 3, (v k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ a)
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hle

lemma unitNormalize_eq_div_of_ne_zero {v : Fin 3 → ℝ} (hv : ∑ k : Fin 3, (v k) ^ 2 ≠ 0) (a : Fin 3) :
    unitNormalize v a = v a * (Real.sqrt (∑ k : Fin 3, (v k) ^ 2))⁻¹ := by
  have hpos : 0 < ∑ k : Fin 3, (v k) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv)
  have hr : Real.sqrt (∑ k : Fin 3, (v k) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  unfold unitNormalize
  simp [hr, div_eq_mul_inv]

lemma unitNormalize_mulVec_orth {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1)
    {v : Fin 3 → ℝ} (hv : ∑ k : Fin 3, (v k) ^ 2 ≠ 0) :
    unitNormalize (Q.mulVec v) = Q.mulVec (unitNormalize v) := by
  have hnorm : ∑ k : Fin 3, (Q.mulVec v k) ^ 2 = ∑ k : Fin 3, (v k) ^ 2 := by
    calc ∑ k : Fin 3, (Q.mulVec v k) ^ 2
        = Q.mulVec v ⬝ᵥ Q.mulVec v := by simp [dotProduct, sq]
      _ = (v ᵥ* Qᵀ) ⬝ᵥ Q.mulVec v := by rw [Matrix.vecMul_transpose]
      _ = v ⬝ᵥ Qᵀ.mulVec (Q.mulVec v) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = v ⬝ᵥ (Qᵀ * Q).mulVec v := by rw [Matrix.mulVec_mulVec]
      _ = ∑ k : Fin 3, (v k) ^ 2 := by rw [hQ, Matrix.one_mulVec]; simp [dotProduct, sq]
  funext a
  rw [unitNormalize_eq_div_of_ne_zero (hnorm ▸ hv), hnorm]
  simp only [Matrix.mulVec, dotProduct, unitNormalize_eq_div_of_ne_zero hv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma roundedSign_measurable : Measurable roundedSign :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

lemma roundedSign_abs (w : ℝ) : |roundedSign w| = 1 := by
  unfold roundedSign; split_ifs <;> norm_num

lemma roundedSign_mul_self (w : ℝ) : roundedSign w * roundedSign w = 1 := by
  unfold roundedSign; split_ifs <;> norm_num

/-- Null-event lemma: for `z ~ stdGauss 3`, `∑ k, (z k)² = 0` has probability `0`. -/
lemma stdGauss3_normSq_ne_zero_ae :
    ∀ᵐ x : Fin 3 → ℝ ∂(stdGauss 3), ∑ k : Fin 3, (x k) ^ 2 ≠ 0 := by
  have hzero : stdGauss 3 ({0} : Set (Fin 3 → ℝ)) = 0 := by
    rw [stdGauss_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0)]
    have hvol : (volume : Measure (Fin 3 → ℝ)) ({0} : Set (Fin 3 → ℝ)) = 0 := by simp
    exact MeasureTheory.setLIntegral_measure_zero _ _ hvol
  rw [ae_iff]
  refine measure_mono_null ?_ hzero
  intro x hx
  simp only [Set.mem_ofPred_eq, not_not] at hx
  rw [Set.mem_singleton_iff]
  funext k
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hx k (Finset.mem_univ k))

lemma gauss1_exp_sq {s : ℝ} (hs : 0 ≤ s) :
    ∫ x : ℝ, Real.exp (-s * x ^ 2) ∂(gaussianReal 0 1) = (1 + 2 * s) ^ (-(1 / 2 : ℝ)) := by
  have h1s : 0 < 1 + 2 * s := by linarith
  have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by linarith [Real.pi_pos])
  rw [integral_gaussianReal_eq_volume]
  have hrew : ∀ x : ℝ, stdGaussPDF1 x * Real.exp (-s * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + 2 * s) / 2) * x ^ 2) := fun x => by
    unfold stdGaussPDF1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [hrew]
  rw [MeasureTheory.integral_const_mul, integral_gaussian ((1 + 2 * s) / 2),
    show Real.pi / ((1 + 2 * s) / 2) = (2 * Real.pi) / (1 + 2 * s) by field_simp [h1s.ne'],
    Real.sqrt_div (by linarith [Real.pi_pos]), Real.rpow_neg h1s.le, ← Real.sqrt_eq_rpow]
  field_simp [h2pi.ne', (Real.sqrt_pos.mpr h1s).ne']

/-- Tilted 4D linear-sign expectation at fixed Schwinger parameter `s ≥ 0` and `r ∈ [0, 1]`. -/
lemma stdGauss4_linear_tilted {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ∫ z : Fin 4 → ℝ,
      roundedSign (r * z 1 + Real.sqrt (1 - r ^ 2) * z 0) * z 1 *
        Real.exp (-s * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)) ∂(stdGauss 4) =
      Real.sqrt (2 / Real.pi) * r * (1 + 2 * s) ^ (-(2 : ℝ)) *
        (1 + 2 * s * (1 - r ^ 2)) ^ (-(1 / 2 : ℝ)) := by
  have h1s : 0 < 1 + 2 * s := by linarith
  have hsr : 0 < Real.sqrt (1 + 2 * s) := Real.sqrt_pos.mpr h1s
  -- Split `Fin 4 → ℝ` into `(Fin 2 → ℝ) × (Fin 2 → ℝ)` via `(z 0, z 1)` and `(z 2, z 3)`
  let e4 : (Fin 4 → ℝ) ≃ᵐ (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    { toFun := fun z => (fun i : Fin 2 => z (Fin.castAdd 2 i), fun i : Fin 2 => z (Fin.natAdd 2 i))
      invFun := fun p j => if hj : (j : ℕ) < 2 then p.1 ⟨j, hj⟩ else p.2 ⟨j - 2, by omega⟩
      left_inv := fun z => by
        funext j; by_cases hj : (j : ℕ) < 2
        · simp [hj]
        · simp only [hj, ↓reduceDIte, Fin.natAdd]
          congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun p => by
        rcases p with ⟨p1, p2⟩
        apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
      measurable_toFun := (measurable_pi_iff.mpr fun i => measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
      measurable_invFun := measurable_pi_iff.mpr fun j => by
        change Measurable fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
          if hj' : (j : ℕ) < 2 then p.1 ⟨j, hj'⟩ else p.2 ⟨j - 2, by omega⟩
        by_cases hj : (j : ℕ) < 2
        · simp only [hj, ↓reduceDIte]
          exact (measurable_pi_apply _).comp measurable_fst
        · simp only [hj, ↓reduceDIte]
          exact (measurable_pi_apply _).comp measurable_snd }
  have hmp_e4 : MeasurePreserving e4 (stdGauss 4) ((stdGauss 2).prod (stdGauss 2)) := by
    have hinv : Measure.map e4.symm ((stdGauss 2).prod (stdGauss 2)) = stdGauss 4 := by
      unfold stdGauss
      refine (Measure.pi_eq fun s hs => ?_).symm
      rw [Measure.map_apply e4.symm.measurable (MeasurableSet.univ_pi hs)]
      have hpre : e4.symm ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun i : Fin 2 => s (Fin.castAdd 2 i)) ×ˢ
          Set.univ.pi (fun i : Fin 2 => s (Fin.natAdd 2 i)) := by
        ext ⟨p1, p2⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
          Fin.forall_fin_two, Fin.forall_fin_two]
        change (p1 0 ∈ s 0 ∧ p1 1 ∈ s 1 ∧ p2 0 ∈ s 2 ∧ p2 1 ∈ s 3 ∧ ∀ i : Fin 0, _) ↔
          (p1 0 ∈ s 0 ∧ p1 1 ∈ s 1) ∧ p2 0 ∈ s 2 ∧ p2 1 ∈ s 3
        exact ⟨fun ⟨h0, h1, h2, h3, _⟩ => ⟨⟨h0, h1⟩, h2, h3⟩,
          fun ⟨⟨h0, h1⟩, h2, h3⟩ => ⟨h0, h1, h2, h3, fun i => i.elim0⟩⟩
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
        Fin.prod_univ_four, Fin.prod_univ_two, Fin.prod_univ_two]
      have h0 : Fin.castAdd 2 (0 : Fin 2) = 0 := rfl
      have h1 : Fin.castAdd 2 (1 : Fin 2) = 1 := rfl
      have h2 : Fin.natAdd 2 (0 : Fin 2) = 2 := rfl
      have h3 : Fin.natAdd 2 (1 : Fin 2) = 3 := rfl
      rw [h0, h1, h2, h3]; ring
    refine ⟨e4.measurable, ?_⟩
    calc Measure.map e4 (stdGauss 4)
        = Measure.map e4 (Measure.map e4.symm ((stdGauss 2).prod (stdGauss 2))) := by rw [hinv]
      _ = Measure.map (e4 ∘ e4.symm) ((stdGauss 2).prod (stdGauss 2)) :=
          Measure.map_map e4.measurable e4.symm.measurable
      _ = Measure.map id ((stdGauss 2).prod (stdGauss 2)) := by
          rw [show (e4 ∘ e4.symm) = id from funext e4.right_inv]
      _ = (stdGauss 2).prod (stdGauss 2) := Measure.map_id
  -- Now factor the integral via `hmp_e4` into `p.1 = (z 0, z 1)` and `p.2 = (z 2, z 3)`
  have hsplit : ∀ z : Fin 4 → ℝ,
      roundedSign (r * z 1 + Real.sqrt (1 - r ^ 2) * z 0) * z 1 *
        Real.exp (-s * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)) =
      (roundedSign (r * (e4 z).1 1 + Real.sqrt (1 - r ^ 2) * (e4 z).1 0) * (e4 z).1 1 *
          Real.exp (-s * (e4 z).1 1 ^ 2)) *
        Real.exp (-s * ((e4 z).2 0 ^ 2 + (e4 z).2 1 ^ 2)) := by
    intro z
    simp only [e4, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    have h0 : Fin.castAdd 2 (0 : Fin 2) = 0 := rfl
    have h1 : Fin.castAdd 2 (1 : Fin 2) = 1 := rfl
    have h2 : Fin.natAdd 2 (0 : Fin 2) = 2 := rfl
    have h3 : Fin.natAdd 2 (1 : Fin 2) = 3 := rfl
    rw [h0, h1, h2, h3]
    have hexp : -s * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) = -s * z 1 ^ 2 + -s * (z 2 ^ 2 + z 3 ^ 2) := by ring
    rw [hexp, Real.exp_add]; ring
  simp_rw [hsplit]
  rw [hmp_e4.integral_comp e4.measurableEmbedding
    (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      (roundedSign (r * p.1 1 + Real.sqrt (1 - r ^ 2) * p.1 0) * p.1 1 * Real.exp (-s * p.1 1 ^ 2)) *
      Real.exp (-s * (p.2 0 ^ 2 + p.2 1 ^ 2))),
    MeasureTheory.integral_prod_mul
      (f := fun x : Fin 2 → ℝ => roundedSign (r * x 1 + Real.sqrt (1 - r ^ 2) * x 0) * x 1 * Real.exp (-s * x 1 ^ 2))
      (g := fun y : Fin 2 → ℝ => Real.exp (-s * (y 0 ^ 2 + y 1 ^ 2)))]
  -- Evaluate the second factor `∫ (z2, z3), exp(-s (z2² + z3²)) = (1 + 2s)⁻¹`
  have hfac2 : ∫ y : Fin 2 → ℝ, Real.exp (-s * (y 0 ^ 2 + y 1 ^ 2)) ∂(stdGauss 2) = (1 + 2 * s)⁻¹ := by
    let ψ2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    have hmp2 : MeasurePreserving ψ2 (stdGauss 2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      have hinv : Measure.map ψ2.symm ((gaussianReal 0 1).prod (gaussianReal 0 1)) = stdGauss 2 := by
        unfold stdGauss
        refine (Measure.pi_eq fun t ht => ?_).symm
        rw [Measure.map_apply ψ2.symm.measurable (MeasurableSet.univ_pi ht)]
        have hpre : ψ2.symm ⁻¹' Set.univ.pi t = t 0 ×ˢ t 1 := by
          ext ⟨x, y⟩; simp [ψ2, Fin.forall_fin_two]
        rw [hpre, Measure.prod_prod, Fin.prod_univ_two]
      refine ⟨ψ2.measurable, ?_⟩
      calc Measure.map ψ2 (stdGauss 2)
          = Measure.map ψ2 (Measure.map ψ2.symm ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by rw [hinv]
        _ = Measure.map (ψ2 ∘ ψ2.symm) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
            Measure.map_map ψ2.measurable ψ2.symm.measurable
        _ = Measure.map id ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
            rw [show (ψ2 ∘ ψ2.symm) = id from funext ψ2.right_inv]
        _ = (gaussianReal 0 1).prod (gaussianReal 0 1) := Measure.map_id
    have hrew : ∀ y : Fin 2 → ℝ, Real.exp (-s * (y 0 ^ 2 + y 1 ^ 2)) =
        (fun p : ℝ × ℝ => Real.exp (-s * p.1 ^ 2) * Real.exp (-s * p.2 ^ 2)) (ψ2 y) := by
      intro y; simp only [ψ2, MeasurableEquiv.finTwoArrow_apply, ← Real.exp_add]
      congr 1; ring
    simp_rw [hrew]
    rw [hmp2.integral_comp ψ2.measurableEmbedding
      (fun p : ℝ × ℝ => Real.exp (-s * p.1 ^ 2) * Real.exp (-s * p.2 ^ 2)),
      MeasureTheory.integral_prod_mul
        (f := fun x : ℝ => Real.exp (-s * x ^ 2))
        (g := fun x : ℝ => Real.exp (-s * x ^ 2)),
      gauss1_exp_sq hs, ← Real.rpow_add h1s]
    rw [show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  -- Evaluate the first factor `∫ (z0, z1), roundedSign(r z1 + √(1-r²) z0) z1 exp(-s z1²)`
  have hfac1 : ∫ x : Fin 2 → ℝ,
      roundedSign (r * x 1 + Real.sqrt (1 - r ^ 2) * x 0) * x 1 * Real.exp (-s * x 1 ^ 2) ∂(stdGauss 2) =
      Real.sqrt (2 / Real.pi) * r * (1 + 2 * s)⁻¹ * (1 + 2 * s * (1 - r ^ 2)) ^ (-(1 / 2 : ℝ)) := by
    rw [stdGauss_eq_withDensity 2,
      integral_withDensity_eq_integral_toReal_smul
        ((stdGaussPDF_continuous 2).measurable.ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    -- Change of variables `(x 0, x 1) = (w 1, w 0 / √(1 + 2s))` on `Fin 2 → ℝ`
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; (Real.sqrt (1 + 2 * s))⁻¹, 0]
    let Dinv : Matrix (Fin 2) (Fin 2) ℝ := !![0, Real.sqrt (1 + 2 * s); 1, 0]
    have hDD : D * Dinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, hsr.ne']
    have hDinvD : Dinv * D = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, hsr.ne']
    let eD : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' D) (Matrix.toLin' Dinv)
        (by rw [← Matrix.toLin'_mul, hDD, Matrix.toLin'_one])
        (by rw [← Matrix.toLin'_mul, hDinvD, Matrix.toLin'_one])
    have hdet_symm : |(LinearMap.det (eD.symm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))| = Real.sqrt (1 + 2 * s) := by
      have h1 : LinearMap.det (eD.symm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = Dinv.det := by
        simp [eD]
      rw [h1, Matrix.det_fin_two]
      simp [Dinv, abs_of_pos hsr]
    have heD_meas : Measurable (eD : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
      eD.toContinuousLinearEquiv.continuous.measurable
    have hmp_D : Measure.map eD (volume : Measure (Fin 2 → ℝ)) =
        ENNReal.ofReal (Real.sqrt (1 + 2 * s)) • (volume : Measure (Fin 2 → ℝ)) := by
      refine Measure.ext fun A hA => ?_
      rw [Measure.map_apply heD_meas hA,
        Measure.smul_apply, smul_eq_mul,
        MeasureTheory.Measure.addHaar_preimage_linearEquiv volume eD A, hdet_symm]
    have hsub : ∫ x : Fin 2 → ℝ, (ENNReal.ofReal (stdGaussPDF 2 x)).toReal •
          (roundedSign (r * x 1 + Real.sqrt (1 - r ^ 2) * x 0) * x 1 * Real.exp (-s * x 1 ^ 2)) =
        (Real.sqrt (1 + 2 * s))⁻¹ * ∫ w : Fin 2 → ℝ,
          (ENNReal.ofReal (stdGaussPDF 2 (eD w))).toReal •
            (roundedSign (r * (eD w 1) + Real.sqrt (1 - r ^ 2) * (eD w 0)) * (eD w 1) *
              Real.exp (-s * (eD w 1) ^ 2)) := by
      have hmap := MeasureTheory.integral_map (μ := (volume : Measure (Fin 2 → ℝ))) heD_meas.aemeasurable
        (f := fun x : Fin 2 → ℝ => (ENNReal.ofReal (stdGaussPDF 2 x)).toReal •
          (roundedSign (r * x 1 + Real.sqrt (1 - r ^ 2) * x 0) * x 1 * Real.exp (-s * x 1 ^ 2)))
        (by
          refine ((stdGaussPDF_continuous 2).measurable.ennreal_ofReal.ennreal_toReal.smul ?_).aestronglyMeasurable
          exact ((roundedSign_measurable.comp (Continuous.measurable (by fun_prop))).mul
            (measurable_pi_apply 1)).mul (Continuous.measurable (by fun_prop)))
      rw [hmp_D, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hsr.le, smul_eq_mul] at hmap
      have hmul := congrArg ((Real.sqrt (1 + 2 * s))⁻¹ * ·) hmap
      simpa [← mul_assoc, inv_mul_cancel₀ hsr.ne'] using hmul
    rw [hsub]
    -- Simplify integrand under `eD w = ![w 1, w 0 / √(1 + 2s)]`
    have hsimp : ∀ w : Fin 2 → ℝ,
        (ENNReal.ofReal (stdGaussPDF 2 (eD w))).toReal •
          (roundedSign (r * (eD w 1) + Real.sqrt (1 - r ^ 2) * (eD w 0)) * (eD w 1) *
            Real.exp (-s * (eD w 1) ^ 2)) =
        (Real.sqrt (1 + 2 * s))⁻¹ *
          ((ENNReal.ofReal (stdGaussPDF 2 w)).toReal •
            (w 0 * roundedSign ((r / Real.sqrt (1 + 2 * s)) * w 0 + Real.sqrt (1 - r ^ 2) * w 1))) := by
      intro w
      have hw0 : eD w 0 = w 1 := by simp [eD, D, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hw1 : eD w 1 = (Real.sqrt (1 + 2 * s))⁻¹ * w 0 := by
        simp [eD, D, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hw0, hw1, ENNReal.toReal_ofReal (stdGaussPDF_nonneg 2 _),
        ENNReal.toReal_ofReal (stdGaussPDF_nonneg 2 _), smul_eq_mul, smul_eq_mul]
      rw [stdGaussPDF_eq_exp 2, stdGaussPDF_eq_exp 2]
      have hsq_s : (Real.sqrt (1 + 2 * s)) ^ 2 = 1 + 2 * s := Real.sq_sqrt h1s.le
      have hexp_eq : -((eD w 0) ^ 2 + (eD w 1) ^ 2) / 2 + -s * ((Real.sqrt (1 + 2 * s))⁻¹ * w 0) ^ 2 =
          -(w 0 ^ 2 + w 1 ^ 2) / 2 := by
        rw [hw0, hw1, mul_pow, inv_pow, hsq_s]; field_simp [h1s.ne']; ring
      have hsum2 : ∀ u : Fin 2 → ℝ, ∑ i : Fin 2, (u i) ^ 2 = u 0 ^ 2 + u 1 ^ 2 := fun u => by
        simp [Fin.sum_univ_two]
      rw [hsum2, hsum2, hw0, hw1]
      have harg : r * ((Real.sqrt (1 + 2 * s))⁻¹ * w 0) + Real.sqrt (1 - r ^ 2) * w 1 =
          r / Real.sqrt (1 + 2 * s) * w 0 + Real.sqrt (1 - r ^ 2) * w 1 := by ring
      rw [harg]
      calc (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
            Real.exp (-(w 1 ^ 2 + ((Real.sqrt (1 + 2 * s))⁻¹ * w 0) ^ 2) / 2) *
            (roundedSign (r / Real.sqrt (1 + 2 * s) * w 0 + Real.sqrt (1 - r ^ 2) * w 1) *
              ((Real.sqrt (1 + 2 * s))⁻¹ * w 0) * Real.exp (-s * ((Real.sqrt (1 + 2 * s))⁻¹ * w 0) ^ 2))
          = (Real.sqrt (1 + 2 * s))⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
              (Real.exp (-(w 1 ^ 2 + ((Real.sqrt (1 + 2 * s))⁻¹ * w 0) ^ 2) / 2) *
                Real.exp (-s * ((Real.sqrt (1 + 2 * s))⁻¹ * w 0) ^ 2)) *
              (w 0 * roundedSign (r / Real.sqrt (1 + 2 * s) * w 0 + Real.sqrt (1 - r ^ 2) * w 1))) := by ring
        _ = _ := by
            rw [← Real.exp_add]
            have hexp' : -(w 1 ^ 2 + ((Real.sqrt (1 + 2 * s))⁻¹ * w 0) ^ 2) / 2 +
                -s * ((Real.sqrt (1 + 2 * s))⁻¹ * w 0) ^ 2 = -(w 0 ^ 2 + w 1 ^ 2) / 2 := by
              rw [mul_pow, inv_pow, hsq_s]; field_simp [h1s.ne']; ring
            rw [hexp']
    simp_rw [hsimp]
    rw [MeasureTheory.integral_const_mul]
    have hback_g : ∫ w : Fin 2 → ℝ, (ENNReal.ofReal (stdGaussPDF 2 w)).toReal •
          (w 0 * roundedSign (r / Real.sqrt (1 + 2 * s) * w 0 + Real.sqrt (1 - r ^ 2) * w 1)) =
        ∫ w : Fin 2 → ℝ, w 0 * roundedSign (r / Real.sqrt (1 + 2 * s) * w 0 + Real.sqrt (1 - r ^ 2) * w 1)
          ∂(stdGauss 2) := by
      rw [stdGauss_eq_withDensity 2,
        integral_withDensity_eq_integral_toReal_smul
          ((stdGaussPDF_continuous 2).measurable.ennreal_ofReal)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rw [hback_g]
    have hsum_ab : (r / Real.sqrt (1 + 2 * s)) ^ 2 + (Real.sqrt (1 - r ^ 2)) ^ 2 =
        (1 + 2 * s * (1 - r ^ 2)) / (1 + 2 * s) := by
      rw [div_pow, Real.sq_sqrt h1s.le, Real.sq_sqrt (by nlinarith)]
      field_simp [h1s.ne']; ring
    have hpos_ab : 0 < (r / Real.sqrt (1 + 2 * s)) ^ 2 + (Real.sqrt (1 - r ^ 2)) ^ 2 := by
      rw [hsum_ab]
      have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
      positivity
    rw [gauss2_mul_roundedSign hpos_ab, hsum_ab]
    have h12sr : 0 < 1 + 2 * s * (1 - r ^ 2) := by
      have : 0 ≤ 1 - r ^ 2 := by nlinarith
      positivity
    rw [Real.sqrt_div h12sr.le, Real.rpow_neg h12sr.le, ← Real.sqrt_eq_rpow]
    have hsq_s : Real.sqrt (1 + 2 * s) * Real.sqrt (1 + 2 * s) = 1 + 2 * s := Real.mul_self_sqrt h1s.le
    field_simp [hsr.ne', (Real.sqrt_pos.mpr h12sr).ne', h1s.ne']
    nlinarith
  rw [hfac1, hfac2]
  have h2pow : (1 + 2 * s) ^ (-(2 : ℝ)) = (1 + 2 * s)⁻¹ * (1 + 2 * s)⁻¹ := by
    rw [Real.rpow_neg h1s.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq, mul_inv]
  rw [h2pow]; ring

/-- Axis-aligned 4D Gaussian rounding linear expectation equals `r * hIntegral (r²)` on axis `0`
    and `0` on axes `1, 2`, uniformly for all `r ∈ [0, 1]`. -/
lemma linear_gauss4_axis_eq_hIntegral {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : Fin 3) :
    ∫ z : Fin 4 → ℝ,
      roundedSign (r * z 1 + Real.sqrt (1 - r ^ 2) * z 0) *
        unitNormalize (fun j : Fin 3 => z j.succ) k ∂(stdGauss 4) =
      if k = 0 then r * hIntegral (r ^ 2) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    -- Use truncated Schwinger `ψ_R` + Fubini on `[0, R]` + Dominated Convergence `R → ∞`
    let f : ℕ → (Fin 4 → ℝ) → ℝ := fun n z =>
      roundedSign (r * z 1 + Real.sqrt (1 - r ^ 2) * z 0) * z 1 *
        schwingerTrunc (n + 1 : ℝ) (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)
    have hlim_lhs : Filter.Tendsto (fun n : ℕ => ∫ z : Fin 4 → ℝ, f n z ∂(stdGauss 4))
        Filter.atTop
        (nhds (∫ z : Fin 4 → ℝ,
          roundedSign (r * z 1 + Real.sqrt (1 - r ^ 2) * z 0) *
            unitNormalize (fun j : Fin 3 => z j.succ) 0 ∂(stdGauss 4))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
        (integrable_const 1) ?_ ?_
      · intro n
        have hschw_meas : Measurable (fun z : Fin 4 → ℝ =>
            schwingerTrunc (n + 1 : ℝ) (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)) :=
          (schwingerTrunc_continuous (by positivity)).measurable.comp (Continuous.measurable (by fun_prop))
        exact ((roundedSign_measurable.comp (Continuous.measurable (by fun_prop))).mul
          (measurable_pi_apply 1)).mul hschw_meas |>.aestronglyMeasurable
      · intro n
        have hae : ∀ᵐ z : Fin 4 → ℝ ∂(stdGauss 4), z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≠ 0 := by
          have hmp := stdGauss_measurePreserving_proj (Fin.succEmb 3)
          have h := hmp.quasiMeasurePreserving.ae stdGauss3_normSq_ne_zero_ae
          filter_upwards [h] with z hz
          simpa [Fin.sum_univ_three] using hz
        filter_upwards [hae] with z hz
        have hpos : 0 < z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
        have hst := schwingerTrunc_nonneg_and_le (R := (n + 1 : ℝ)) (by positivity) hpos
        rw [Real.norm_eq_abs, abs_mul, abs_mul, roundedSign_abs, one_mul, abs_of_nonneg hst.1]
        have hle1 : |z 1| ≤ Real.sqrt (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)])
        calc |z 1| * schwingerTrunc (n + 1 : ℝ) (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)
            ≤ |z 1| * (Real.sqrt (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_left hst.2 (abs_nonneg _)
          _ ≤ Real.sqrt (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) * (Real.sqrt (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne'
      · have hae : ∀ᵐ z : Fin 4 → ℝ ∂(stdGauss 4), z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≠ 0 := by
          have hmp := stdGauss_measurePreserving_proj (Fin.succEmb 3)
          have h := hmp.quasiMeasurePreserving.ae stdGauss3_normSq_ne_zero_ae
          filter_upwards [h] with z hz
          simpa [Fin.sum_univ_three] using hz
        filter_upwards [hae] with z hz
        have hpos : 0 < z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
        have hsum_nz : ∑ j : Fin 3, (z j.succ) ^ 2 ≠ 0 := by simpa [Fin.sum_univ_three] using hz
        rw [unitNormalize_eq_div_of_ne_zero hsum_nz 0]
        have hsum_eq : ∑ j : Fin 3, (z j.succ) ^ 2 = z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
          simp [Fin.sum_univ_three]
        rw [hsum_eq, ← mul_assoc]
        have htn : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
        exact ((tendsto_schwingerTrunc hpos).comp htn).const_mul _
    -- Evaluate `∫ f n ∂(stdGauss 4)` by Fubini + `stdGauss4_linear_tilted` + substitution `u = 2s / (1 + 2s)`
    have hval_n : ∀ n : ℕ,
        ∫ z : Fin 4 → ℝ, f n z ∂(stdGauss 4) =
          r * ((1 / Real.pi) * ∫ u in (0 : ℝ)..((2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1))),
            u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - r ^ 2 * u)) := by
      intro n
      set R : ℝ := (n : ℝ) + 1
      have hR : 0 < R := by positivity
      -- Fubini on `(Ioc 0 R) × (Fin 4 → ℝ)`
      have hjoint : Integrable (fun p : ℝ × (Fin 4 → ℝ) =>
          p.1 ^ (-(1 / 2 : ℝ)) * (roundedSign (r * p.2 1 + Real.sqrt (1 - r ^ 2) * p.2 0) * p.2 1 *
            Real.exp (-p.1 * (p.2 1 ^ 2 + p.2 2 ^ 2 + p.2 3 ^ 2))))
          ((volume.restrict (Set.Ioc 0 R)).prod (stdGauss 4)) := by
        have hint_s : Integrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (volume.restrict (Set.Ioc 0 R)) :=
          (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) (by norm_num)).1
        have hint_z1 : Integrable (fun z : Fin 4 → ℝ => |z 1|) (stdGauss 4) := by
          have hmp1 : MeasurePreserving (fun z : Fin 4 → ℝ => z 1) (stdGauss 4) (gaussianReal 0 1) := by
            have h1 := stdGauss_measurePreserving_proj (⟨fun _ : Fin 1 => (1 : Fin 4), fun _ _ _ => Subsingleton.elim _ _⟩)
            have h2 : MeasurePreserving (fun v : Fin 1 → ℝ => v 0) (stdGauss 1) (gaussianReal 0 1) := by
              unfold stdGauss; exact MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
            exact h2.comp h1
          have habs : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
            rw [gaussianReal_zero_one_eq_withDensity,
              integrable_withDensity_iff (Continuous.measurable (by unfold stdGaussPDF1; fun_prop) |>.ennreal_ofReal)
                (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
            refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2).mono'
              (((Continuous.measurable (by fun_prop)).mul
                ((Continuous.measurable (by unfold stdGaussPDF1; fun_prop)).ennreal_ofReal.ennreal_toReal)).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg x) ENNReal.toReal_nonneg),
              ENNReal.toReal_ofReal (stdGaussPDF1_pos x).le]
            unfold stdGaussPDF1
            have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [pi_bounds_d13.1]))
            have hx_le : |x| ≤ 2 * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
              have hsq : x ^ 2 ≤ 4 * Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
                nlinarith [Real.add_one_le_exp ((1 / 2 : ℝ) * x ^ 2), sq_nonneg x]
              have hsr := Real.sqrt_le_sqrt hsq
              rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num),
                show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
                show Real.sqrt (Real.exp ((1 / 2 : ℝ) * x ^ 2)) = Real.exp ((1 / 4 : ℝ) * x ^ 2) by
                  rw [← Real.exp_half]; congr 1; ring] at hsr
              exact hsr
            calc |x| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
                ≤ |x| * (1 * Real.exp (-x ^ 2 / 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le) (abs_nonneg x)
              _ ≤ 2 * Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-x ^ 2 / 2) := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
              _ = 2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
                  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          exact hmp1.integrable_comp_of_integrable habs
        refine (hint_s.mul_prod hint_z1).mono' ?_ ?_
        · exact ((measurable_fst.pow_const _).mul
            (((roundedSign_measurable.comp (Continuous.measurable (by fun_prop))).mul
              ((measurable_pi_apply 1).comp measurable_snd)).mul
              (Continuous.measurable (by fun_prop)))).aestronglyMeasurable
        · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, roundedSign_abs, one_mul,
            abs_of_nonneg (Real.rpow_nonneg hp.1.le _), abs_of_pos (Real.exp_pos _)]
          have he1 : Real.exp (-p.1 * (p.2 1 ^ 2 + p.2 2 ^ 2 + p.2 3 ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hp.1.le, sq_nonneg (p.2 1), sq_nonneg (p.2 2), sq_nonneg (p.2 3)])
          calc p.1 ^ (-(1 / 2 : ℝ)) * (|p.2 1| * Real.exp (-p.1 * (p.2 1 ^ 2 + p.2 2 ^ 2 + p.2 3 ^ 2)))
              ≤ p.1 ^ (-(1 / 2 : ℝ)) * (|p.2 1| * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 (abs_nonneg _)) (Real.rpow_nonneg hp.1.le _)
            _ = p.1 ^ (-(1 / 2 : ℝ)) * |p.2 1| := by ring
      have hswap : ∫ z : Fin 4 → ℝ, f n z ∂(stdGauss 4) =
          (Real.sqrt Real.pi)⁻¹ * ∫ s in (0 : ℝ)..R, s ^ (-(1 / 2 : ℝ)) *
            (Real.sqrt (2 / Real.pi) * r * (1 + 2 * s) ^ (-(2 : ℝ)) *
              (1 + 2 * s * (1 - r ^ 2)) ^ (-(1 / 2 : ℝ))) := by
        have hf_eq : ∀ z : Fin 4 → ℝ, f n z =
            (Real.sqrt Real.pi)⁻¹ * ∫ s in Set.Ioc (0 : ℝ) R,
              s ^ (-(1 / 2 : ℝ)) * (roundedSign (r * z 1 + Real.sqrt (1 - r ^ 2) * z 0) * z 1 *
                Real.exp (-s * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2))) := fun z => by
          dsimp only [f]; unfold schwingerTrunc
          rw [intervalIntegral.integral_of_le hR.le, mul_left_comm, ← MeasureTheory.integral_const_mul]
          congr 1; refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ => by ring
        simp_rw [hf_eq]
        have hjoint_swap : Integrable (Function.uncurry fun (z : Fin 4 → ℝ) (s : ℝ) =>
            s ^ (-(1 / 2 : ℝ)) * (roundedSign (r * z 1 + Real.sqrt (1 - r ^ 2) * z 0) * z 1 *
              Real.exp (-s * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2))))
            ((stdGauss 4).prod (volume.restrict (Set.Ioc 0 R))) := hjoint.swap
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_integral_swap hjoint_swap]
        congr 1
        rw [intervalIntegral.integral_of_le hR.le]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [MeasureTheory.integral_const_mul, stdGauss4_linear_tilted hr0 hr1 hs.1.le]
      rw [hswap]
      -- Substitute `u = 2s / (1 + 2s)` (`s = u / (2 (1 - u))`) on `(0, u_R)`
      set uR : ℝ := 2 * R / (1 + 2 * R)
      have huR_pos : 0 < uR := by dsimp only [uR]; positivity
      have huR_lt1 : uR < 1 := by
        dsimp only [uR]; rw [div_lt_one (by linarith)]; linarith
      have hsub_u : ∀ ε : ℝ, 0 < ε → ε < uR →
          ∫ s in (ε / (2 * (1 - ε)))..R,
            s ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 / Real.pi) * r * (1 + 2 * s) ^ (-(2 : ℝ)) *
              (1 + 2 * s * (1 - r ^ 2)) ^ (-(1 / 2 : ℝ))) =
          (Real.sqrt Real.pi) * (r * ((1 / Real.pi) *
            ∫ u in ε..uR, u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - r ^ 2 * u))) := by
        intro ε hε0 hεu
        have hR_eq : uR / (2 * (1 - uR)) = R := by
          dsimp only [uR]; field_simp [show (1 + 2 * R : ℝ) ≠ 0 by linarith]; ring
        rw [← hR_eq]
        have hd : ∀ u ∈ Set.uIcc ε uR,
            HasDerivAt (fun x : ℝ => x / (2 * (1 - x))) (1 / (2 * (1 - u) ^ 2)) u := by
          intro u hu
          rw [Set.uIcc_of_le hεu.le] at hu
          have h1u : 1 - u ≠ 0 := by linarith [hu.2, huR_lt1]
          have hden : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) u := by
            have h := ((hasDerivAt_id' u).const_sub 1).const_mul 2
            convert h using 1; ring
          have hq := (hasDerivAt_id' u).div hden (mul_ne_zero two_ne_zero h1u)
          convert hq using 1; field_simp [h1u]; ring
        have hcont_d : ContinuousOn (fun u : ℝ => 1 / (2 * (1 - u) ^ 2)) (Set.uIcc ε uR) := by
          intro u hu; rw [Set.uIcc_of_le hεu.le] at hu
          have h1u : 1 - u ≠ 0 := by linarith [hu.2, huR_lt1]
          exact (continuousAt_const.div (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))
            (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1u))).continuousWithinAt
        have hcont_g : ContinuousOn (fun s : ℝ =>
            s ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 / Real.pi) * r * (1 + 2 * s) ^ (-(2 : ℝ)) *
              (1 + 2 * s * (1 - r ^ 2)) ^ (-(1 / 2 : ℝ))))
            ((fun x : ℝ => x / (2 * (1 - x))) '' Set.uIcc ε uR) := by
          rintro s ⟨u, hu, rfl⟩
          rw [Set.uIcc_of_le hεu.le] at hu
          have hs_pos : 0 < u / (2 * (1 - u)) := div_pos (lt_of_lt_of_le hε0 hu.1) (by linarith [hu.2, huR_lt1])
          have h1 : 0 < 1 + 2 * (u / (2 * (1 - u))) := by linarith
          have h2 : 0 < 1 + 2 * (u / (2 * (1 - u))) * (1 - r ^ 2) := by
            have : 0 ≤ 1 - r ^ 2 := by nlinarith
            positivity
          refine ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hs_pos.ne')).mul ?_).continuousWithinAt
          refine (continuousAt_const.mul ?_).mul ?_
          · exact ContinuousAt.rpow (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
              continuousAt_const (Or.inl h1.ne')
          · exact ContinuousAt.rpow (continuousAt_const.add
              ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
              continuousAt_const (Or.inl h2.ne')
        have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := ε) (b := uR)
          (f := fun x : ℝ => x / (2 * (1 - x))) (f' := fun u => 1 / (2 * (1 - u) ^ 2))
          hd hcont_d hcont_g
        rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hεu.le] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hε0 hu.1
        have h1u : 0 < 1 - u := by linarith [hu.2, huR_lt1]
        have h1r2u : 0 < 1 - r ^ 2 * u := by
          have : r ^ 2 * u ≤ 1 * u := mul_le_mul_of_nonneg_right (by nlinarith) hu_pos.le
          linarith
        have hs1 : 1 + 2 * (u / (2 * (1 - u))) = (1 - u)⁻¹ := by field_simp [h1u.ne']; ring
        have hs2 : 1 + 2 * (u / (2 * (1 - u))) * (1 - r ^ 2) = (1 - r ^ 2 * u) / (1 - u) := by
          field_simp [h1u.ne']; ring
        have hrp1 : (u / (2 * (1 - u))) ^ (-(1 / 2 : ℝ)) =
            u ^ (-(1 / 2 : ℝ)) * Real.sqrt 2 * Real.sqrt (1 - u) := by
          rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div hu_pos.le,
            Real.sqrt_mul (by norm_num), inv_div, Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow]
          ring
        have hrp2 : ((1 - u)⁻¹) ^ (-(2 : ℝ)) = (1 - u) ^ 2 := by
          rw [Real.rpow_neg (inv_nonneg.mpr h1u.le), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, inv_pow, inv_inv]
        have hrp3 : ((1 - r ^ 2 * u) / (1 - u)) ^ (-(1 / 2 : ℝ)) =
            Real.sqrt (1 - u) / Real.sqrt (1 - r ^ 2 * u) := by
          rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div h1r2u.le, inv_div]
        dsimp only [Function.comp_apply]
        rw [hs1, hs2, hrp1, hrp2, hrp3, Real.sqrt_div (by norm_num)]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hsq1u : Real.sqrt (1 - u) * Real.sqrt (1 - u) = 1 - u := Real.mul_self_sqrt h1u.le
        have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
        field_simp [h1u.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.pi_ne_zero,
          (Real.sqrt_pos.mpr h1r2u).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt h1u.le, Real.sq_sqrt Real.pi_pos.le]
        ring
      -- Pass `ε → 0⁺` in `hsub_u`
      have hint_s : IntervalIntegrable (fun s : ℝ =>
          s ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 / Real.pi) * r * (1 + 2 * s) ^ (-(2 : ℝ)) *
            (1 + 2 * s * (1 - r ^ 2)) ^ (-(1 / 2 : ℝ)))) volume 0 R := by
        refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_continuousOn ?_
        intro s hs; rw [Set.uIcc_of_le hR.le] at hs
        have hs0 : 0 ≤ s := hs.1
        have h1 : 0 < 1 + 2 * s := by linarith
        have h2 : 0 < 1 + 2 * s * (1 - r ^ 2) := by
          have : 0 ≤ 1 - r ^ 2 := by nlinarith
          positivity
        exact ((continuousAt_const.mul (ContinuousAt.rpow
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) continuousAt_const (Or.inl h1.ne'))).mul
          (ContinuousAt.rpow (continuousAt_const.add
            ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)) continuousAt_const (Or.inl h2.ne'))).continuousWithinAt
      have hint_u : IntervalIntegrable (fun u : ℝ =>
          u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - r ^ 2 * u)) volume 0 uR := by
        have hrew : (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - r ^ 2 * u)) =
            fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * ((1 - u) / Real.sqrt (1 - r ^ 2 * u)) := by funext u; ring
        rw [hrew]
        refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_continuousOn ?_
        intro u hu; rw [Set.uIcc_of_le huR_pos.le] at hu
        have hpos : 0 < 1 - r ^ 2 * u := by
          have : r ^ 2 * u ≤ 1 * u := mul_le_mul_of_nonneg_right (by nlinarith) hu.1
          linarith [hu.2, huR_lt1]
        exact ((continuousAt_const.sub continuousAt_id).div
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sqrt)
          (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
      have ht_l : Filter.Tendsto (fun ε : ℝ => ∫ s in (ε / (2 * (1 - ε)))..R,
            s ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 / Real.pi) * r * (1 + 2 * s) ^ (-(2 : ℝ)) *
              (1 + 2 * s * (1 - r ^ 2)) ^ (-(1 / 2 : ℝ))))
          (nhdsWithin 0 (Set.Ioo 0 uR))
          (nhds (∫ s in (0 : ℝ)..R,
            s ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 / Real.pi) * r * (1 + 2 * s) ^ (-(2 : ℝ)) *
              (1 + 2 * s * (1 - r ^ 2)) ^ (-(1 / 2 : ℝ))))) := by
        have hcont : ContinuousOn (fun a : ℝ => ∫ s in a..R,
            s ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 / Real.pi) * r * (1 + 2 * s) ^ (-(2 : ℝ)) *
              (1 + 2 * s * (1 - r ^ 2)) ^ (-(1 / 2 : ℝ)))) (Set.Icc 0 R) := by
          have h := intervalIntegral.continuousOn_primitive_interval' hint_s Set.right_mem_uIcc
          rw [Set.uIcc_of_le hR.le] at h
          have hfun : (fun a : ℝ => ∫ s in a..R,
              s ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 / Real.pi) * r * (1 + 2 * s) ^ (-(2 : ℝ)) *
                (1 + 2 * s * (1 - r ^ 2)) ^ (-(1 / 2 : ℝ)))) =
              fun a => -(∫ s in R..a,
              s ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 / Real.pi) * r * (1 + 2 * s) ^ (-(2 : ℝ)) *
                (1 + 2 * s * (1 - r ^ 2)) ^ (-(1 / 2 : ℝ)))) := by
            funext a; rw [intervalIntegral.integral_symm]
          rw [hfun]; exact h.neg
        have hmap : Filter.Tendsto (fun ε : ℝ => ε / (2 * (1 - ε)))
            (nhdsWithin 0 (Set.Ioo 0 uR)) (nhdsWithin 0 (Set.Icc 0 R)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by
              have hc : ContinuousAt (fun ε : ℝ => ε / (2 * (1 - ε))) 0 :=
                continuousAt_id.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by norm_num)
              simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
            (by
              filter_upwards [self_mem_nhdsWithin] with ε hε
              have hε0 : 0 < ε := hε.1
              have h1ε : 0 < 1 - ε := by linarith [hε.2, huR_lt1]
              refine ⟨by positivity, ?_⟩
              rw [div_le_iff₀ (by positivity)]
              have hR_eq : uR = 2 * R * (1 - uR) := by
                dsimp only [uR]; field_simp [show (1 + 2 * R : ℝ) ≠ 0 by linarith]; ring
              nlinarith [hε.2, hR_eq])
        exact (hcont 0 ⟨le_rfl, hR.le⟩).tendsto.comp hmap
      have ht_r : Filter.Tendsto (fun ε : ℝ => (Real.sqrt Real.pi) * (r * ((1 / Real.pi) *
            ∫ u in ε..uR, u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - r ^ 2 * u))))
          (nhdsWithin 0 (Set.Ioo 0 uR))
          (nhds ((Real.sqrt Real.pi) * (r * ((1 / Real.pi) *
            ∫ u in (0 : ℝ)..uR, u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - r ^ 2 * u))))) := by
        have hcont : ContinuousOn (fun ε : ℝ => ∫ u in ε..uR,
            u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - r ^ 2 * u)) (Set.Icc 0 uR) := by
          have h := intervalIntegral.continuousOn_primitive_interval' hint_u Set.right_mem_uIcc
          rw [Set.uIcc_of_le huR_pos.le] at h
          have hfun : (fun ε : ℝ => ∫ u in ε..uR,
              u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - r ^ 2 * u)) =
              fun ε => -(∫ u in uR..ε,
              u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - r ^ 2 * u)) := by
            funext ε; rw [intervalIntegral.integral_symm]
          rw [hfun]; exact h.neg
        exact (((hcont 0 ⟨le_rfl, huR_pos.le⟩).mono_left
          (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)).const_mul _).const_mul _ |>.const_mul _
      have hne : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 uR)) := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        exact closure_Ioo huR_pos.ne ▸ ⟨le_rfl, huR_pos.le⟩
      have heq := tendsto_nhds_unique ht_l (ht_r.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hsub_u ε hε.1 hε.2).symm))
      rw [heq, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', one_mul]
    -- Pass `n → ∞` in `hval_n`
    have hint_full : IntervalIntegrable (fun u : ℝ =>
        u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - r ^ 2 * u)) volume 0 1 := by
      have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
      have hr2_1 : r ^ 2 ≤ 1 := by nlinarith
      have hdom : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      refine hdom.mono' ?_ ?_
      · refine (((measurable_id.pow_const _).mul (measurable_const.sub measurable_id)).div
          (Continuous.measurable (by fun_prop))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have h1u : 0 < 1 - u := by linarith [hu.2]
        have h1r : 1 - u ≤ 1 - r ^ 2 * u := by nlinarith [hu.1]
        have hpos : 0 < 1 - r ^ 2 * u := lt_of_lt_of_le h1u h1r
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) h1u.le)
          (Real.sqrt_nonneg _)), mul_div_assoc]
        have hfrac : (1 - u) / Real.sqrt (1 - r ^ 2 * u) ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr hpos)]
          calc 1 - u ≤ Real.sqrt (1 - u) := by
                have hle : (1 - u) ^ 2 ≤ 1 - u := by nlinarith [hu.1, hu.2]
                simpa [Real.sqrt_sq h1u.le] using Real.sqrt_le_sqrt hle
            _ ≤ Real.sqrt (1 - r ^ 2 * u) := Real.sqrt_le_sqrt h1r
        exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _) hfrac
    have hcont_prim : ContinuousOn (fun b : ℝ => ∫ u in (0 : ℝ)..b,
        u ^ (-(1 / 2 : ℝ)) * (1 - u) / Real.sqrt (1 - r ^ 2 * u)) (Set.Icc 0 1) := by
      simpa [Set.uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' hint_full Set.left_mem_uIcc
    have ht_uR : Filter.Tendsto (fun n : ℕ => (2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1)))
        Filter.atTop (nhdsWithin 1 (Set.Icc 0 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hrew : (fun n : ℕ => (2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1))) =
              fun n : ℕ => 1 - (1 + 2 * ((n : ℝ) + 1))⁻¹ := by
            funext n; have hpos : (1 + 2 * ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
            field_simp [hpos]; ring
          rw [hrew]
          have ht0 : Filter.Tendsto (fun n : ℕ => (1 + 2 * ((n : ℝ) + 1))⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (Filter.tendsto_atTop_add_const_left Filter.atTop 1
                (Filter.Tendsto.const_mul_atTop (by norm_num)
                  (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)))
          simpa using tendsto_const_nhds.sub ht0)
        (Filter.Eventually.of_forall fun n => ⟨by positivity, by
          rw [div_le_one (by positivity)]; linarith⟩)
    have hlim_rhs : Filter.Tendsto (fun n : ℕ => ∫ z : Fin 4 → ℝ, f n z ∂(stdGauss 4))
        Filter.atTop (nhds (r * hIntegral (r ^ 2))) := by
      unfold hIntegral
      have ht := (((hcont_prim 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp ht_uR).const_mul (1 / Real.pi)).const_mul r
      exact ht.congr fun n => (hval_n n).symm
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  · -- `k = 1` or `k = 2`: sign-flip symmetry negates the integrand while preserving `stdGauss 4`
    simp only [hk, ↓reduceIte]
    let S : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i => if i = k.succ then -1 else 1
    have hS : Sᵀ * S = 1 := by
      have hSt : Sᵀ = S := by
        ext i j; simp only [Matrix.transpose_apply, S, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h; rfl
        · simp [h, Ne.symm h]
      rw [hSt]; dsimp only [S]; rw [Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; split_ifs <;> ring
      · simp [hij]
    have hcomp := stdGauss_integral_comp_orth hS (fun z : Fin 4 → ℝ =>
      roundedSign (r * z 1 + Real.sqrt (1 - r ^ 2) * z 0) *
        unitNormalize (fun j : Fin 3 => z j.succ) k)
    have hneg' : ∀ z : Fin 4 → ℝ,
        roundedSign (r * S.mulVec z 1 + Real.sqrt (1 - r ^ 2) * S.mulVec z 0) *
          unitNormalize (fun j : Fin 3 => S.mulVec z j.succ) k =
        -(roundedSign (r * z 1 + Real.sqrt (1 - r ^ 2) * z 0) *
          unitNormalize (fun j : Fin 3 => z j.succ) k) := by
      intro z
      have hS_app : ∀ i : Fin 4, S.mulVec z i = (if i = k.succ then -1 else 1) * z i := fun i => by
        simp [S, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      have h0 : S.mulVec z 0 = z 0 := by rw [hS_app]; simp [(Fin.succ_ne_zero k).symm]
      have h1 : S.mulVec z 1 = z 1 := by
        rw [hS_app]
        have hne : (1 : Fin 4) ≠ k.succ := fun h => hk (Fin.succ_inj.mp h.symm)
        simp [hne]
      rw [h0, h1]
      have hsq_eq : ∑ j : Fin 3, (S.mulVec z j.succ) ^ 2 = ∑ j : Fin 3, (z j.succ) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hS_app]; split_ifs <;> ring
      have huk : unitNormalize (fun j : Fin 3 => S.mulVec z j.succ) k =
          -unitNormalize (fun j : Fin 3 => z j.succ) k := by
        unfold unitNormalize
        simp only [hsq_eq]
        split_ifs with hr
        · simp [hk]
        · dsimp only; rw [hS_app]; simp; ring
      rw [huk]; ring
    simp_rw [hneg'] at hcomp
    rw [MeasureTheory.integral_neg] at hcomp
    linarith

/-- General 4D Gaussian linear moment for ANY `a ∈ ℝ^3` with `|a| ≤ 1`:
    `𝔼[sign(a · x + √(1 - |a|²) z₀) * (x / ‖x‖)_k] = h(|a|²) a_k`. -/
lemma linear_gauss4_eq_hIntegral {a : Fin 3 → ℝ} (ha : ∑ j : Fin 3, (a j) ^ 2 ≤ 1) (k : Fin 3) :
    ∫ z : Fin 4 → ℝ,
      roundedSign (a ⬝ᵥ (fun j : Fin 3 => z j.succ) +
        Real.sqrt (1 - ∑ j : Fin 3, (a j) ^ 2) * z 0) *
        unitNormalize (fun j : Fin 3 => z j.succ) k ∂(stdGauss 4) =
      hIntegral (∑ j : Fin 3, (a j) ^ 2) * a k := by
  set r : ℝ := Real.sqrt (∑ j : Fin 3, (a j) ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr ha
  have hr_sq : r ^ 2 = ∑ j : Fin 3, (a j) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Pick `Q ∈ SO(3)` with `Q.mulVec ![r, 0, 0] = a`
  have hex_Q : ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, IsSO3 Q ∧ Q.mulVec ![r, 0, 0] = a := by
    by_cases hr_zero : r = 0
    · refine ⟨1, IsSO3.one, ?_⟩
      have hsum0 : ∑ i : Fin 3, (a i) ^ 2 = 0 := by rw [← hr_sq, hr_zero]; ring
      have haj : ∀ j : Fin 3, a j = 0 := fun j => sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 j (Finset.mem_univ j))
      funext j
      fin_cases j <;> simp [hr_zero, haj]
    · let u : Fin 3 → ℝ := fun j => a j / r
      have hu : ∑ j : Fin 3, (u j) ^ 2 = 1 := by
        simp only [u, div_pow, ← Finset.sum_div, ← hr_sq, div_self (pow_ne_zero 2 hr_zero)]
      have hp := perpUnit3_spec hu
      have hc := cross3_orthonormal_so3 hu hp.1 hp.2
      refine ⟨Matrix.of fun i c => ![u, perpUnit3 u, cross3 u (perpUnit3 u)] c i, hc.2.2.2, ?_⟩
      funext j
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, u]
      field_simp [hr_zero]
  obtain ⟨Q, hQ, hQa⟩ := hex_Q
  -- Lift `Q` to `Q4 ∈ O(4)` acting as `id` on `z 0` and `Q` on `z 1, z 2, z 3`
  let Q4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => Q i' j') j) i
  have hQ4 : Q4ᵀ * Q4 = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q4, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.cases_zero, Fin.cases_succ, mul_one, mul_zero, Finset.sum_const_zero, add_zero, ↓reduceIte]
    · simp only [Fin.cases_zero, Fin.cases_succ, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
        (Fin.succ_ne_zero j').symm, ↓reduceIte]
    · simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
        Fin.succ_ne_zero, ↓reduceIte]
    · simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, Fin.succ_inj]
      have h := congrFun (congrFun hQ.1 i') j'
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three, add_assoc] using h
  rw [← stdGauss_integral_comp_orth hQ4 (fun z : Fin 4 → ℝ =>
    roundedSign (a ⬝ᵥ (fun j : Fin 3 => z j.succ) +
      Real.sqrt (1 - ∑ j : Fin 3, (a j) ^ 2) * z 0) *
      unitNormalize (fun j : Fin 3 => z j.succ) k)]
  have hQ4_0 : ∀ z : Fin 4 → ℝ, Q4.mulVec z 0 = z 0 := fun z => by
    simp [Q4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hQ4_s : ∀ z : Fin 4 → ℝ, (fun j : Fin 3 => Q4.mulVec z j.succ) = Q.mulVec (fun j : Fin 3 => z j.succ) := by
    intro z; funext j; simp [Q4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hdot : ∀ z : Fin 4 → ℝ, a ⬝ᵥ Q.mulVec (fun j : Fin 3 => z j.succ) = r * z 1 := fun z => by
    calc a ⬝ᵥ Q.mulVec (fun j : Fin 3 => z j.succ)
        = (Q.mulVec ![r, 0, 0]) ⬝ᵥ Q.mulVec (fun j : Fin 3 => z j.succ) := by rw [hQa]
      _ = (![r, 0, 0] ᵥ* Qᵀ) ⬝ᵥ Q.mulVec (fun j : Fin 3 => z j.succ) := by rw [Matrix.vecMul_transpose]
      _ = ![r, 0, 0] ⬝ᵥ (Qᵀ * Q).mulVec (fun j : Fin 3 => z j.succ) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = r * z 1 := by rw [hQ.1, Matrix.one_mulVec]; simp [dotProduct, Fin.sum_univ_three]
  have hae : ∀ᵐ z : Fin 4 → ℝ ∂(stdGauss 4), ∑ j : Fin 3, (z j.succ) ^ 2 ≠ 0 :=
    (stdGauss_measurePreserving_proj (Fin.succEmb 3)).quasiMeasurePreserving.ae stdGauss3_normSq_ne_zero_ae
  have hcongr : ∫ z : Fin 4 → ℝ,
      roundedSign (a ⬝ᵥ (fun j : Fin 3 => Q4.mulVec z j.succ) +
        Real.sqrt (1 - ∑ j : Fin 3, (a j) ^ 2) * Q4.mulVec z 0) *
        unitNormalize (fun j : Fin 3 => Q4.mulVec z j.succ) k ∂(stdGauss 4) =
      ∫ z : Fin 4 → ℝ, ∑ l : Fin 3, Q k l *
        (roundedSign (r * z 1 + Real.sqrt (1 - r ^ 2) * z 0) *
          unitNormalize (fun j : Fin 3 => z j.succ) l) ∂(stdGauss 4) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hQ4_0, hQ4_s, hdot, ← hr_sq, unitNormalize_mulVec_orth hQ.1 hz]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hcongr, MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul, linear_gauss4_axis_eq_hIntegral hr0 hr1]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hQk0 : Q k 0 * r = a k := by
      have h := congrFun hQa k
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    rw [hr_sq, ← mul_assoc, hQk0]; ring
  · intro l _
    refine (Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun z => ?_)).const_mul _
    · exact ((roundedSign_measurable.comp (Continuous.measurable (by fun_prop))).mul
        ((measurable_pi_apply l).comp (unitNormalize_measurable.comp
          (measurable_pi_iff.mpr fun j => measurable_pi_apply j.succ)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, roundedSign_abs, one_mul]
      exact unitNormalize_abs_le_one _ l

/-- 6D tilted correlation expectation at fixed Schwinger parameters `r, l ≥ 0` and `t ∈ [-1, 1]³`. -/
lemma stdGauss6_quad_tilted {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1)
    {r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) (a : Fin 3) :
    let X : (Fin 6 → ℝ) → Fin 3 → ℝ := fun z k => z (Fin.castAdd 3 k)
    let Y : (Fin 6 → ℝ) → Fin 3 → ℝ := fun z k =>
      t k * z (Fin.castAdd 3 k) + Real.sqrt (1 - (t k) ^ 2) * z (Fin.natAdd 3 k)
    let L : Fin 3 → ℝ := fun k => (1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2
    ∫ z : Fin 6 → ℝ, X z a * Y z a *
      Real.exp (-r * ∑ k : Fin 3, (X z k) ^ 2 - l * ∑ k : Fin 3, (Y z k) ^ 2) ∂(stdGauss 6) =
      (∏ k : Fin 3, (L k) ^ (-(1 / 2 : ℝ))) * (t a / L a) := by
  dsimp only
  let μ2 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  -- Split `stdGauss 6` into 3 independent `μ2` pairs `((x_0, y_0), (x_1, y_1), (x_2, y_2))`
  let e6 : (Fin 6 → ℝ) ≃ᵐ (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { toFun := fun z => ((z 0, z 3), ((z 1, z 4), (z 2, z 5)))
      invFun := fun p => ![p.1.1, p.2.1.1, p.2.2.1, p.1.2, p.2.1.2, p.2.2.2]
      left_inv := fun z => by funext i; fin_cases i <;> rfl
      right_inv := fun p => by rcases p with ⟨⟨a0, b0⟩, ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩⟩; rfl
      measurable_toFun :=
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 3)).prodMk
          (((measurable_pi_apply 1).prodMk (measurable_pi_apply 4)).prodMk
            ((measurable_pi_apply 2).prodMk (measurable_pi_apply 5)))
      measurable_invFun := measurable_pi_iff.mpr fun i => by
        fin_cases i
        · exact measurable_fst.comp measurable_fst
        · exact measurable_fst.comp (measurable_fst.comp measurable_snd)
        · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
        · exact measurable_snd.comp measurable_fst
        · exact measurable_snd.comp (measurable_fst.comp measurable_snd)
        · exact measurable_snd.comp (measurable_snd.comp measurable_snd) }
  have hmp6 : MeasurePreserving e6 (stdGauss 6) (μ2.prod (μ2.prod μ2)) := by
    have hinv : Measure.map e6.symm (μ2.prod (μ2.prod μ2)) = stdGauss 6 := by
      unfold stdGauss
      refine (Measure.pi_eq fun s hs => ?_).symm
      rw [Measure.map_apply e6.symm.measurable (MeasurableSet.univ_pi hs)]
      have hpre : e6.symm ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 3) ×ˢ ((s 1 ×ˢ s 4) ×ˢ (s 2 ×ˢ s 5)) := by
        ext ⟨⟨a0, b0⟩, ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
          Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
        change (a0 ∈ s 0 ∧ a1 ∈ s 1 ∧ a2 ∈ s 2 ∧ b0 ∈ s 3 ∧ b1 ∈ s 4 ∧ b2 ∈ s 5 ∧ ∀ i : Fin 0, _) ↔
          (a0 ∈ s 0 ∧ b0 ∈ s 3) ∧ (a1 ∈ s 1 ∧ b1 ∈ s 4) ∧ a2 ∈ s 2 ∧ b2 ∈ s 5
        exact ⟨fun ⟨h0, h1, h2, h3, h4, h5, _⟩ => ⟨⟨h0, h3⟩, ⟨h1, h4⟩, h2, h5⟩,
          fun ⟨⟨h0, h3⟩, ⟨h1, h4⟩, h2, h5⟩ => ⟨h0, h1, h2, h3, h4, h5, fun i => i.elim0⟩⟩
      rw [hpre, Measure.prod_prod, Measure.prod_prod]
      dsimp only [μ2]
      rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_six]
      ring
    refine ⟨e6.measurable, ?_⟩
    calc Measure.map e6 (stdGauss 6)
        = Measure.map e6 (Measure.map e6.symm (μ2.prod (μ2.prod μ2))) := by rw [hinv]
      _ = Measure.map (e6 ∘ e6.symm) (μ2.prod (μ2.prod μ2)) :=
          Measure.map_map e6.measurable e6.symm.measurable
      _ = Measure.map id (μ2.prod (μ2.prod μ2)) := by
          rw [show (e6 ∘ e6.symm) = id from funext e6.right_inv]
      _ = μ2.prod (μ2.prod μ2) := Measure.map_id
  let f0 : Fin 3 → (ℝ × ℝ) → ℝ := fun k p =>
    Real.exp (-r * p.1 ^ 2 - l * (t k * p.1 + Real.sqrt (1 - (t k) ^ 2) * p.2) ^ 2)
  let f1 : Fin 3 → (ℝ × ℝ) → ℝ := fun k p =>
    p.1 * (t k * p.1 + Real.sqrt (1 - (t k) ^ 2) * p.2) * f0 k p
  have hpair := fun k : Fin 3 => gauss2_tilted_pair hr hl (ht k)
  have hLpos : ∀ k : Fin 3, 0 < (1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2 := fun k => by
    have ht2 : (t k) ^ 2 ≤ 1 := by have := abs_le.mp (ht k); nlinarith
    have : 4 * r * l * (t k) ^ 2 ≤ 4 * r * l := mul_le_of_le_one_right (by positivity) ht2
    nlinarith
  have h32_eq : ∀ k : Fin 3,
      t k * ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2) ^ (-(3 / 2 : ℝ)) =
      ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) *
        (t k / ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2)) := fun k => by
    have hL := hLpos k
    rw [show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) + -1 by norm_num, Real.rpow_add hL, Real.rpow_neg_one]
    ring
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> simp) with rfl | rfl | rfl
  · have hrew : ∀ z : Fin 6 → ℝ,
        z (Fin.castAdd 3 (0 : Fin 3)) * (t 0 * z (Fin.castAdd 3 (0 : Fin 3)) + Real.sqrt (1 - (t 0) ^ 2) * z (Fin.natAdd 3 (0 : Fin 3))) *
          Real.exp (-r * ∑ k : Fin 3, (z (Fin.castAdd 3 k)) ^ 2 -
            l * ∑ k : Fin 3, (t k * z (Fin.castAdd 3 k) + Real.sqrt (1 - (t k) ^ 2) * z (Fin.natAdd 3 k)) ^ 2) =
        (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => f1 0 q.1 * (f0 1 q.2.1 * f0 2 q.2.2)) (e6 z) := by
      intro z
      simp only [e6, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, f1, f0, Fin.sum_univ_three]
      have h0 : Fin.castAdd 3 (0 : Fin 3) = 0 := rfl
      have h1 : Fin.castAdd 3 (1 : Fin 3) = 1 := rfl
      have h2 : Fin.castAdd 3 (2 : Fin 3) = 2 := rfl
      have h3 : Fin.natAdd 3 (0 : Fin 3) = 3 := rfl
      have h4 : Fin.natAdd 3 (1 : Fin 3) = 4 := rfl
      have h5 : Fin.natAdd 3 (2 : Fin 3) = 5 := rfl
      rw [h0, h1, h2, h3, h4, h5]
      calc _ = (z 0 * (t 0 * z 0 + Real.sqrt (1 - t 0 ^ 2) * z 3)) *
            (Real.exp (-r * z 0 ^ 2 - l * (t 0 * z 0 + Real.sqrt (1 - t 0 ^ 2) * z 3) ^ 2) *
              (Real.exp (-r * z 1 ^ 2 - l * (t 1 * z 1 + Real.sqrt (1 - t 1 ^ 2) * z 4) ^ 2) *
                Real.exp (-r * z 2 ^ 2 - l * (t 2 * z 2 + Real.sqrt (1 - t 2 ^ 2) * z 5) ^ 2))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ = _ := by ring
    simp_rw [hrew]
    rw [hmp6.integral_comp e6.measurableEmbedding
        (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => f1 0 q.1 * (f0 1 q.2.1 * f0 2 q.2.2)),
      MeasureTheory.integral_prod_mul
        (f := f1 0) (g := fun p : (ℝ × ℝ) × (ℝ × ℝ) => f0 1 p.1 * f0 2 p.2),
      MeasureTheory.integral_prod_mul (f := f0 1) (g := f0 2),
      (hpair 0).2, (hpair 1).1, (hpair 2).1, h32_eq 0, Fin.prod_univ_three]
    ring
  · have hrew : ∀ z : Fin 6 → ℝ,
        z (Fin.castAdd 3 (1 : Fin 3)) * (t 1 * z (Fin.castAdd 3 (1 : Fin 3)) + Real.sqrt (1 - (t 1) ^ 2) * z (Fin.natAdd 3 (1 : Fin 3))) *
          Real.exp (-r * ∑ k : Fin 3, (z (Fin.castAdd 3 k)) ^ 2 -
            l * ∑ k : Fin 3, (t k * z (Fin.castAdd 3 k) + Real.sqrt (1 - (t k) ^ 2) * z (Fin.natAdd 3 k)) ^ 2) =
        (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => f0 0 q.1 * (f1 1 q.2.1 * f0 2 q.2.2)) (e6 z) := by
      intro z
      simp only [e6, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, f1, f0, Fin.sum_univ_three]
      have h0 : Fin.castAdd 3 (0 : Fin 3) = 0 := rfl
      have h1 : Fin.castAdd 3 (1 : Fin 3) = 1 := rfl
      have h2 : Fin.castAdd 3 (2 : Fin 3) = 2 := rfl
      have h3 : Fin.natAdd 3 (0 : Fin 3) = 3 := rfl
      have h4 : Fin.natAdd 3 (1 : Fin 3) = 4 := rfl
      have h5 : Fin.natAdd 3 (2 : Fin 3) = 5 := rfl
      rw [h0, h1, h2, h3, h4, h5]
      calc _ = (z 1 * (t 1 * z 1 + Real.sqrt (1 - t 1 ^ 2) * z 4)) *
            (Real.exp (-r * z 0 ^ 2 - l * (t 0 * z 0 + Real.sqrt (1 - t 0 ^ 2) * z 3) ^ 2) *
              (Real.exp (-r * z 1 ^ 2 - l * (t 1 * z 1 + Real.sqrt (1 - t 1 ^ 2) * z 4) ^ 2) *
                Real.exp (-r * z 2 ^ 2 - l * (t 2 * z 2 + Real.sqrt (1 - t 2 ^ 2) * z 5) ^ 2))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ = _ := by ring
    simp_rw [hrew]
    rw [hmp6.integral_comp e6.measurableEmbedding
        (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => f0 0 q.1 * (f1 1 q.2.1 * f0 2 q.2.2)),
      MeasureTheory.integral_prod_mul
        (f := f0 0) (g := fun p : (ℝ × ℝ) × (ℝ × ℝ) => f1 1 p.1 * f0 2 p.2),
      MeasureTheory.integral_prod_mul (f := f1 1) (g := f0 2),
      (hpair 0).1, (hpair 1).2, (hpair 2).1, h32_eq 1, Fin.prod_univ_three]
    ring
  · have hrew : ∀ z : Fin 6 → ℝ,
        z (Fin.castAdd 3 (2 : Fin 3)) * (t 2 * z (Fin.castAdd 3 (2 : Fin 3)) + Real.sqrt (1 - (t 2) ^ 2) * z (Fin.natAdd 3 (2 : Fin 3))) *
          Real.exp (-r * ∑ k : Fin 3, (z (Fin.castAdd 3 k)) ^ 2 -
            l * ∑ k : Fin 3, (t k * z (Fin.castAdd 3 k) + Real.sqrt (1 - (t k) ^ 2) * z (Fin.natAdd 3 k)) ^ 2) =
        (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => f0 0 q.1 * (f0 1 q.2.1 * f1 2 q.2.2)) (e6 z) := by
      intro z
      simp only [e6, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, f1, f0, Fin.sum_univ_three]
      have h0 : Fin.castAdd 3 (0 : Fin 3) = 0 := rfl
      have h1 : Fin.castAdd 3 (1 : Fin 3) = 1 := rfl
      have h2 : Fin.castAdd 3 (2 : Fin 3) = 2 := rfl
      have h3 : Fin.natAdd 3 (0 : Fin 3) = 3 := rfl
      have h4 : Fin.natAdd 3 (1 : Fin 3) = 4 := rfl
      have h5 : Fin.natAdd 3 (2 : Fin 3) = 5 := rfl
      rw [h0, h1, h2, h3, h4, h5]
      calc _ = (z 2 * (t 2 * z 2 + Real.sqrt (1 - t 2 ^ 2) * z 5)) *
            (Real.exp (-r * z 0 ^ 2 - l * (t 0 * z 0 + Real.sqrt (1 - t 0 ^ 2) * z 3) ^ 2) *
              (Real.exp (-r * z 1 ^ 2 - l * (t 1 * z 1 + Real.sqrt (1 - t 1 ^ 2) * z 4) ^ 2) *
                Real.exp (-r * z 2 ^ 2 - l * (t 2 * z 2 + Real.sqrt (1 - t 2 ^ 2) * z 5) ^ 2))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ = _ := by ring
    simp_rw [hrew]
    rw [hmp6.integral_comp e6.measurableEmbedding
        (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => f0 0 q.1 * (f0 1 q.2.1 * f1 2 q.2.2)),
      MeasureTheory.integral_prod_mul
        (f := f0 0) (g := fun p : (ℝ × ℝ) × (ℝ × ℝ) => f0 1 p.1 * f1 2 p.2),
      MeasureTheory.integral_prod_mul (f := f0 1) (g := f1 2),
      (hpair 0).1, (hpair 1).1, (hpair 2).2, h32_eq 2, Fin.prod_univ_three]
    ring

set_option maxHeartbeats 800000 in
/-- Direct Schwinger proof of the quadratic Gaussian rounding identity `T_* = diag(qIntegral t)`
    on `stdGauss 6`, uniformly for all `t ∈ [-1, 1]³` (including `|t_k| = 1`). -/
lemma quad_gauss6_eq_qIntegral {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1) (a b : Fin 3) :
    let X : (Fin 6 → ℝ) → Fin 3 → ℝ := fun z k => z (Fin.castAdd 3 k)
    let Y : (Fin 6 → ℝ) → Fin 3 → ℝ := fun z k =>
      t k * z (Fin.castAdd 3 k) + Real.sqrt (1 - (t k) ^ 2) * z (Fin.natAdd 3 k)
    ∫ z : Fin 6 → ℝ, unitNormalize (X z) a * unitNormalize (Y z) b ∂(stdGauss 6) =
      if a = b then qIntegral t a else 0 := by
  dsimp only
  let X : (Fin 6 → ℝ) → Fin 3 → ℝ := fun z k => z (Fin.castAdd 3 k)
  let Y : (Fin 6 → ℝ) → Fin 3 → ℝ := fun z k =>
    t k * z (Fin.castAdd 3 k) + Real.sqrt (1 - (t k) ^ 2) * z (Fin.natAdd 3 k)
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    -- `X` and `Y` each have law `stdGauss 3`, hence `‖X‖ ≠ 0` and `‖Y‖ ≠ 0` a.e.
    have hae_X : ∀ᵐ z : Fin 6 → ℝ ∂(stdGauss 6), ∑ k : Fin 3, (X z k) ^ 2 ≠ 0 :=
      (stdGauss_measurePreserving_proj (Fin.castAddEmb 3)).quasiMeasurePreserving.ae stdGauss3_normSq_ne_zero_ae
    have hae_Y : ∀ᵐ z : Fin 6 → ℝ ∂(stdGauss 6), ∑ k : Fin 3, (Y z k) ^ 2 ≠ 0 := by
      let AY : Matrix (Fin 3) (Fin 6) ℝ := Matrix.of fun k j =>
        if j = Fin.castAdd 3 k then t k
        else if j = Fin.natAdd 3 k then Real.sqrt (1 - (t k) ^ 2)
        else 0
      have hAY : AY * AYᵀ = 1 := by
        have hsq : ∀ k : Fin 3, (Real.sqrt (1 - (t k) ^ 2)) ^ 2 = 1 - (t k) ^ 2 := fun k =>
          Real.sq_sqrt (by have := abs_le.mp (ht k); nlinarith)
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [AY, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six]
        · nlinarith [hsq 0]
        · nlinarith [hsq 1]
        · nlinarith [hsq 2]
      have hAY_eq : (fun z : Fin 6 → ℝ => AY.mulVec z) = Y := by
        funext z k
        simp only [Matrix.mulVec, dotProduct, AY, Matrix.of_apply, Y, Fin.sum_univ_six]
        fin_cases k <;> simp
      have hmpY : MeasurePreserving Y (stdGauss 6) (stdGauss 3) := by
        rw [← hAY_eq]; exact stdGauss_measurePreserving_orthonormal_rows hAY
      exact hmpY.quasiMeasurePreserving.ae stdGauss3_normSq_ne_zero_ae
    -- Truncated Schwinger approximation `f n z = X_a Y_a ψ_{n+1}(‖X‖²) ψ_{n+1}(‖Y‖²)`
    let f : ℕ → (Fin 6 → ℝ) → ℝ := fun n z =>
      X z a * Y z a * schwingerTrunc (n + 1 : ℝ) (∑ k : Fin 3, (X z k) ^ 2) *
        schwingerTrunc (n + 1 : ℝ) (∑ k : Fin 3, (Y z k) ^ 2)
    have hschw_meas : ∀ R : ℝ, 0 ≤ R → Measurable (fun A : ℝ => schwingerTrunc R A) :=
      fun R hR => (schwingerTrunc_continuous hR).measurable
    have hlim_lhs : Filter.Tendsto (fun n : ℕ => ∫ z : Fin 6 → ℝ, f n z ∂(stdGauss 6))
        Filter.atTop (nhds (∫ z : Fin 6 → ℝ, unitNormalize (X z) a * unitNormalize (Y z) a ∂(stdGauss 6))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
        (integrable_const 1) ?_ ?_
      · intro n
        exact ((((Continuous.measurable (by unfold X; fun_prop)).mul
          (Continuous.measurable (by unfold Y; fun_prop))).mul
          ((hschw_meas (n + 1 : ℝ) (by positivity)).comp (Continuous.measurable (by unfold X; fun_prop)))).mul
          ((hschw_meas (n + 1 : ℝ) (by positivity)).comp (Continuous.measurable (by unfold Y; fun_prop)))).aestronglyMeasurable
      · intro n
        filter_upwards [hae_X, hae_Y] with z hX hY
        have hXp : 0 < ∑ k : Fin 3, (X z k) ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hX)
        have hYp : 0 < ∑ k : Fin 3, (Y z k) ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hY)
        have hsX := schwingerTrunc_nonneg_and_le (R := (n + 1 : ℝ)) (by positivity) hXp
        have hsY := schwingerTrunc_nonneg_and_le (R := (n + 1 : ℝ)) (by positivity) hYp
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hsX.1, abs_of_nonneg hsY.1]
        have hXa : |X z a| ≤ Real.sqrt (∑ k : Fin 3, (X z k) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ a))
        have hYa : |Y z a| ≤ Real.sqrt (∑ k : Fin 3, (Y z k) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ a))
        have h1 : |X z a| * schwingerTrunc (n + 1 : ℝ) (∑ k : Fin 3, (X z k) ^ 2) ≤ 1 := by
          calc |X z a| * schwingerTrunc (n + 1 : ℝ) (∑ k : Fin 3, (X z k) ^ 2)
              ≤ Real.sqrt (∑ k : Fin 3, (X z k) ^ 2) * (Real.sqrt (∑ k : Fin 3, (X z k) ^ 2))⁻¹ :=
                mul_le_mul hXa hsX.2 hsX.1 (Real.sqrt_nonneg _)
            _ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hXp).ne'
        have h2 : |Y z a| * schwingerTrunc (n + 1 : ℝ) (∑ k : Fin 3, (Y z k) ^ 2) ≤ 1 := by
          calc |Y z a| * schwingerTrunc (n + 1 : ℝ) (∑ k : Fin 3, (Y z k) ^ 2)
              ≤ Real.sqrt (∑ k : Fin 3, (Y z k) ^ 2) * (Real.sqrt (∑ k : Fin 3, (Y z k) ^ 2))⁻¹ :=
                mul_le_mul hYa hsY.2 hsY.1 (Real.sqrt_nonneg _)
            _ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hYp).ne'
        calc |X z a| * |Y z a| * schwingerTrunc (n + 1 : ℝ) (∑ k : Fin 3, (X z k) ^ 2) *
              schwingerTrunc (n + 1 : ℝ) (∑ k : Fin 3, (Y z k) ^ 2)
            = (|X z a| * schwingerTrunc (n + 1 : ℝ) (∑ k : Fin 3, (X z k) ^ 2)) *
              (|Y z a| * schwingerTrunc (n + 1 : ℝ) (∑ k : Fin 3, (Y z k) ^ 2)) := by ring
          _ ≤ 1 * 1 := mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) hsY.1) zero_le_one
          _ = 1 := one_mul 1
      · filter_upwards [hae_X, hae_Y] with z hX hY
        have hXp : 0 < ∑ k : Fin 3, (X z k) ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hX)
        have hYp : 0 < ∑ k : Fin 3, (Y z k) ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hY)
        rw [unitNormalize_eq_div_of_ne_zero hX a, unitNormalize_eq_div_of_ne_zero hY a]
        have htn : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
        have ht1 := (tendsto_schwingerTrunc hXp).comp htn
        have ht2 := (tendsto_schwingerTrunc hYp).comp htn
        have hprod := (ht1.const_mul (X z a * Y z a)).mul ht2
        have htarget : X z a * Y z a * (Real.sqrt (∑ k : Fin 3, (X z k) ^ 2))⁻¹ *
            (Real.sqrt (∑ k : Fin 3, (Y z k) ^ 2))⁻¹ =
            X z a * (Real.sqrt (∑ k : Fin 3, (X z k) ^ 2))⁻¹ *
            (Y z a * (Real.sqrt (∑ k : Fin 3, (Y z k) ^ 2))⁻¹) := by ring
        rwa [htarget] at hprod
    -- Evaluate `∫ f n` via Fubini + `stdGauss6_quad_tilted` + change of variables `u = 2r/(1+2r), v = 2l/(1+2l)`
    have hval_n : ∀ n : ℕ,
        let uR := (2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1))
        ∫ z : Fin 6 → ℝ, f n z ∂(stdGauss 6) =
          cConst * ∫ u in (0 : ℝ)..uR, betaDensity u *
            ∫ v in (0 : ℝ)..uR, betaDensity v *
              (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
              (t a / (1 - u * v * (t a) ^ 2)) := by
      intro n
      dsimp only
      set R : ℝ := (n : ℝ) + 1
      set uR : ℝ := 2 * R / (1 + 2 * R)
      have hR : 0 < R := by positivity
      have huR_pos : 0 < uR := by dsimp only [uR]; positivity
      have huR_lt1 : uR < 1 := by dsimp only [uR]; rw [div_lt_one (by linarith)]; linarith
      -- Integrability of `|X_a Y_a|` on `stdGauss 6`
      have hXY_int : Integrable (fun z : Fin 6 → ℝ => |X z a * Y z a|) (stdGauss 6) := by
        have hsq1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
          rw [gaussianReal_zero_one_eq_withDensity,
            integrable_withDensity_iff (Continuous.measurable (by unfold stdGaussPDF1; fun_prop) |>.ennreal_ofReal)
              (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
          refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4).mono'
            (((Continuous.measurable (by fun_prop)).mul
              ((Continuous.measurable (by unfold stdGaussPDF1; fun_prop)).ennreal_ofReal.ennreal_toReal)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) ENNReal.toReal_nonneg),
            ENNReal.toReal_ofReal (stdGaussPDF1_pos x).le]
          unfold stdGaussPDF1
          have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [pi_bounds_d13.1]))
          have hx2 : x ^ 2 ≤ 4 * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
            nlinarith [Real.add_one_le_exp ((1 / 4 : ℝ) * x ^ 2), sq_nonneg x]
          calc x ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
              ≤ x ^ 2 * (1 * Real.exp (-x ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le) (sq_nonneg x)
            _ ≤ 4 * Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-x ^ 2 / 2) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_right hx2 (Real.exp_pos _).le
            _ = 4 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have hcoord : ∀ idx : Fin 6, Integrable (fun z : Fin 6 → ℝ => (z idx) ^ 2) (stdGauss 6) := fun idx => by
          have hmp : MeasurePreserving (fun z : Fin 6 → ℝ => z idx) (stdGauss 6) (gaussianReal 0 1) := by
            have h1 := stdGauss_measurePreserving_proj (⟨fun _ : Fin 1 => idx, fun _ _ _ => Subsingleton.elim _ _⟩)
            have h2 : MeasurePreserving (fun v : Fin 1 → ℝ => v 0) (stdGauss 1) (gaussianReal 0 1) := by
              unfold stdGauss; exact MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
            exact h2.comp h1
          exact hmp.integrable_comp_of_integrable hsq1
        have hdom : Integrable (fun z : Fin 6 → ℝ =>
            2 * ((z (Fin.castAdd 3 a)) ^ 2 + (z (Fin.natAdd 3 a)) ^ 2)) (stdGauss 6) :=
          ((hcoord (Fin.castAdd 3 a)).add (hcoord (Fin.natAdd 3 a))).const_mul 2
        refine hdom.mono' (by unfold X Y; fun_prop) (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_abs]
        have hta : |t a| ≤ 1 := ht a
        have hsa : |Real.sqrt (1 - (t a) ^ 2)| ≤ 1 := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_one.mpr (by have := abs_le.mp hta; nlinarith)
        dsimp only [X, Y]
        calc |z (Fin.castAdd 3 a) * (t a * z (Fin.castAdd 3 a) + Real.sqrt (1 - (t a) ^ 2) * z (Fin.natAdd 3 a))|
            = |z (Fin.castAdd 3 a)| * |t a * z (Fin.castAdd 3 a) + Real.sqrt (1 - (t a) ^ 2) * z (Fin.natAdd 3 a)| :=
              abs_mul _ _
          _ ≤ |z (Fin.castAdd 3 a)| * (|t a| * |z (Fin.castAdd 3 a)| + |Real.sqrt (1 - (t a) ^ 2)| * |z (Fin.natAdd 3 a)|) :=
              mul_le_mul_of_nonneg_left
                (by simpa [abs_mul] using abs_add_le (t a * z (Fin.castAdd 3 a)) (Real.sqrt (1 - (t a) ^ 2) * z (Fin.natAdd 3 a)))
                (abs_nonneg _)
          _ ≤ |z (Fin.castAdd 3 a)| * (1 * |z (Fin.castAdd 3 a)| + 1 * |z (Fin.natAdd 3 a)|) :=
              mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_right hta (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hsa (abs_nonneg _))) (abs_nonneg _)
          _ ≤ 2 * (z (Fin.castAdd 3 a) ^ 2 + z (Fin.natAdd 3 a) ^ 2) := by
              nlinarith [sq_abs (z (Fin.castAdd 3 a)), sq_abs (z (Fin.natAdd 3 a)),
                sq_nonneg (|z (Fin.castAdd 3 a)| - |z (Fin.natAdd 3 a)|)]
      -- Fubini on `(Ioc 0 R × Ioc 0 R) × (Fin 6 → ℝ)`
      let μR : Measure ℝ := volume.restrict (Set.Ioc 0 R)
      have hint_r : Integrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) μR :=
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) (by norm_num)).1
      have hjoint : Integrable (fun q : (ℝ × ℝ) × (Fin 6 → ℝ) =>
          (q.1.1 ^ (-(1 / 2 : ℝ)) * q.1.2 ^ (-(1 / 2 : ℝ))) *
          (X q.2 a * Y q.2 a *
            Real.exp (-q.1.1 * ∑ k : Fin 3, (X q.2 k) ^ 2 - q.1.2 * ∑ k : Fin 3, (Y q.2 k) ^ 2)))
          ((μR.prod μR).prod (stdGauss 6)) := by
        refine ((hint_r.mul_prod hint_r).mul_prod hXY_int).mono' ?_ ?_
        · have hXm : Measurable (fun z : Fin 6 → ℝ => X z a) :=
            Continuous.measurable (by dsimp only [X]; fun_prop)
          have hYm : Measurable (fun z : Fin 6 → ℝ => Y z a) :=
            Continuous.measurable (by dsimp only [Y]; fun_prop)
          have hEm : Measurable (fun q : (ℝ × ℝ) × (Fin 6 → ℝ) =>
              Real.exp (-q.1.1 * ∑ k : Fin 3, (X q.2 k) ^ 2 - q.1.2 * ∑ k : Fin 3, (Y q.2 k) ^ 2)) :=
            Continuous.measurable (by dsimp only [X, Y]; fun_prop)
          exact ((((measurable_fst.comp measurable_fst).pow_const _).mul
            ((measurable_snd.comp measurable_fst).pow_const _)).mul
            (((hXm.comp measurable_snd).mul (hYm.comp measurable_snd)).mul hEm)).aestronglyMeasurable
        · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
              (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)),
            Measure.quasiMeasurePreserving_fst.ae
              (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))] with q hq1 hq2
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg hq1.1.le _),
            abs_of_nonneg (Real.rpow_nonneg hq2.1.le _),
            abs_of_pos (Real.exp_pos _)]
          have he1 : Real.exp (-q.1.1 * ∑ k : Fin 3, (X q.2 k) ^ 2 - q.1.2 * ∑ k : Fin 3, (Y q.2 k) ^ 2) ≤ 1 := by
            refine Real.exp_le_one_iff.mpr ?_
            have hxnn : 0 ≤ ∑ k : Fin 3, (X q.2 k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hynn : 0 ≤ ∑ k : Fin 3, (Y q.2 k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            nlinarith [hq1.1.le, hq2.1.le]
          calc q.1.1 ^ (-(1 / 2 : ℝ)) * q.1.2 ^ (-(1 / 2 : ℝ)) *
                (|X q.2 a * Y q.2 a| * Real.exp (-q.1.1 * ∑ k : Fin 3, (X q.2 k) ^ 2 - q.1.2 * ∑ k : Fin 3, (Y q.2 k) ^ 2))
              ≤ q.1.1 ^ (-(1 / 2 : ℝ)) * q.1.2 ^ (-(1 / 2 : ℝ)) * (|X q.2 a * Y q.2 a| * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 (abs_nonneg _))
                  (mul_nonneg (Real.rpow_nonneg hq1.1.le _) (Real.rpow_nonneg hq2.1.le _))
            _ = q.1.1 ^ (-(1 / 2 : ℝ)) * q.1.2 ^ (-(1 / 2 : ℝ)) * |X q.2 a * Y q.2 a| := by ring
      have hswap : ∫ z : Fin 6 → ℝ, f n z ∂(stdGauss 6) =
          (1 / Real.pi) * ∫ r in (0 : ℝ)..R, r ^ (-(1 / 2 : ℝ)) *
            ∫ l in (0 : ℝ)..R, l ^ (-(1 / 2 : ℝ)) *
              ((∏ k : Fin 3, ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
                (t a / ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t a) ^ 2))) := by
        have hf_eq : ∀ z : Fin 6 → ℝ, f n z =
            (1 / Real.pi) * ∫ rl : ℝ × ℝ,
              (rl.1 ^ (-(1 / 2 : ℝ)) * rl.2 ^ (-(1 / 2 : ℝ))) *
              (X z a * Y z a * Real.exp (-rl.1 * ∑ k : Fin 3, (X z k) ^ 2 - rl.2 * ∑ k : Fin 3, (Y z k) ^ 2))
              ∂(μR.prod μR) := fun z => by
          dsimp only [f]; unfold schwingerTrunc
          rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
          have hpi_sq : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹ = 1 / Real.pi := by
            rw [← mul_inv, Real.mul_self_sqrt Real.pi_pos.le, one_div]
          have hprod_int : (∫ r, r ^ (-(1 / 2 : ℝ)) * Real.exp (-r * ∑ k : Fin 3, (X z k) ^ 2) ∂μR) *
              (∫ l, l ^ (-(1 / 2 : ℝ)) * Real.exp (-l * ∑ k : Fin 3, (Y z k) ^ 2) ∂μR) =
              ∫ rl : ℝ × ℝ, (rl.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-rl.1 * ∑ k : Fin 3, (X z k) ^ 2)) *
                (rl.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-rl.2 * ∑ k : Fin 3, (Y z k) ^ 2)) ∂(μR.prod μR) :=
            (MeasureTheory.integral_prod_mul _ _).symm
          calc X z a * Y z a *
                ((Real.sqrt Real.pi)⁻¹ * ∫ s, s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * ∑ k : Fin 3, (X z k) ^ 2) ∂μR) *
                ((Real.sqrt Real.pi)⁻¹ * ∫ s, s ^ (-(1 / 2 : ℝ)) * Real.exp (-s * ∑ k : Fin 3, (Y z k) ^ 2) ∂μR)
              = (1 / Real.pi) * (X z a * Y z a *
                  ((∫ r, r ^ (-(1 / 2 : ℝ)) * Real.exp (-r * ∑ k : Fin 3, (X z k) ^ 2) ∂μR) *
                   (∫ l, l ^ (-(1 / 2 : ℝ)) * Real.exp (-l * ∑ k : Fin 3, (Y z k) ^ 2) ∂μR))) := by
                rw [← hpi_sq]; ring
            _ = (1 / Real.pi) * ∫ rl : ℝ × ℝ,
                  X z a * Y z a *
                    ((rl.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-rl.1 * ∑ k : Fin 3, (X z k) ^ 2)) *
                     (rl.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-rl.2 * ∑ k : Fin 3, (Y z k) ^ 2))) ∂(μR.prod μR) := by
                rw [hprod_int, ← MeasureTheory.integral_const_mul]
            _ = _ := by
                congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun rl => ?_)
                have hexp : Real.exp (-rl.1 * ∑ k : Fin 3, (X z k) ^ 2) *
                    Real.exp (-rl.2 * ∑ k : Fin 3, (Y z k) ^ 2) =
                    Real.exp (-rl.1 * ∑ k : Fin 3, (X z k) ^ 2 - rl.2 * ∑ k : Fin 3, (Y z k) ^ 2) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc X z a * Y z a *
                      ((rl.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-rl.1 * ∑ k : Fin 3, (X z k) ^ 2)) *
                       (rl.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-rl.2 * ∑ k : Fin 3, (Y z k) ^ 2)))
                    = (rl.1 ^ (-(1 / 2 : ℝ)) * rl.2 ^ (-(1 / 2 : ℝ))) *
                        (X z a * Y z a * (Real.exp (-rl.1 * ∑ k : Fin 3, (X z k) ^ 2) *
                          Real.exp (-rl.2 * ∑ k : Fin 3, (Y z k) ^ 2))) := by ring
                  _ = _ := by rw [hexp]
        simp_rw [hf_eq]
        have hjoint_swap : Integrable (Function.uncurry fun (z : Fin 6 → ℝ) (rl : ℝ × ℝ) =>
            (rl.1 ^ (-(1 / 2 : ℝ)) * rl.2 ^ (-(1 / 2 : ℝ))) *
            (X z a * Y z a * Real.exp (-rl.1 * ∑ k : Fin 3, (X z k) ^ 2 - rl.2 * ∑ k : Fin 3, (Y z k) ^ 2)))
            ((stdGauss 6).prod (μR.prod μR)) := hjoint.swap
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_integral_swap hjoint_swap]
        congr 1
        have hint_rl : Integrable (fun rl : ℝ × ℝ => ∫ z : Fin 6 → ℝ,
            (rl.1 ^ (-(1 / 2 : ℝ)) * rl.2 ^ (-(1 / 2 : ℝ))) *
            (X z a * Y z a * Real.exp (-rl.1 * ∑ k : Fin 3, (X z k) ^ 2 - rl.2 * ∑ k : Fin 3, (Y z k) ^ 2))
            ∂(stdGauss 6)) (μR.prod μR) := hjoint.integral_prod_left
        rw [MeasureTheory.integral_prod _ hint_rl, intervalIntegral.integral_of_le hR.le]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
        rw [intervalIntegral.integral_of_le hR.le, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun l hl => ?_
        rw [MeasureTheory.integral_const_mul, stdGauss6_quad_tilted ht hr.1.le hl.1.le a]; ring
      rw [hswap]
      -- Double change of variables `u = 2r/(1+2r)` and `v = 2l/(1+2l)` on `[0, R]` ↔ `[0, uR]`
      have hchg_1d : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc 0 R) →
          ∫ s in (0 : ℝ)..R, s ^ (-(1 / 2 : ℝ)) * g s =
          ∫ u in (0 : ℝ)..uR, (Real.sqrt 2 / 2) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) *
            g (u / (2 * (1 - u))) := by
        intro g hg
        have hsub : ∀ ε : ℝ, 0 < ε → ε < uR →
            ∫ s in (ε / (2 * (1 - ε)))..R, s ^ (-(1 / 2 : ℝ)) * g s =
            ∫ u in ε..uR, (Real.sqrt 2 / 2) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) *
              g (u / (2 * (1 - u))) := by
          intro ε hε0 hεu
          have hR_eq : uR / (2 * (1 - uR)) = R := by
            dsimp only [uR]; field_simp [show (1 + 2 * R : ℝ) ≠ 0 by linarith]; ring
          rw [← hR_eq]
          have hd : ∀ u ∈ Set.uIcc ε uR,
              HasDerivAt (fun x : ℝ => x / (2 * (1 - x))) (1 / (2 * (1 - u) ^ 2)) u := by
            intro u hu; rw [Set.uIcc_of_le hεu.le] at hu
            have h1u : 1 - u ≠ 0 := by linarith [hu.2, huR_lt1]
            have hden : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) u := by
              have h := ((hasDerivAt_id' u).const_sub 1).const_mul 2; convert h using 1; ring
            have hq := (hasDerivAt_id' u).div hden (mul_ne_zero two_ne_zero h1u)
            convert hq using 1; field_simp [h1u]; ring
          have hcont_d : ContinuousOn (fun u : ℝ => 1 / (2 * (1 - u) ^ 2)) (Set.uIcc ε uR) := by
            intro u hu; rw [Set.uIcc_of_le hεu.le] at hu
            have h1u : 1 - u ≠ 0 := by linarith [hu.2, huR_lt1]
            exact (continuousAt_const.div (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))
              (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1u))).continuousWithinAt
          have himg : (fun x : ℝ => x / (2 * (1 - x))) '' Set.uIcc ε uR ⊆ Set.Icc 0 R := by
            rintro s ⟨u, hu, rfl⟩; rw [Set.uIcc_of_le hεu.le] at hu
            have h1u : 0 < 1 - u := by linarith [hu.2, huR_lt1]
            refine ⟨div_nonneg (le_trans hε0.le hu.1) (by positivity), ?_⟩
            rw [div_le_iff₀ (by positivity)]
            have hR_eq' : uR = 2 * R * (1 - uR) := by
              dsimp only [uR]; field_simp [show (1 + 2 * R : ℝ) ≠ 0 by linarith]; ring
            nlinarith [hu.2, hR_eq']
          have hcont_f : ContinuousOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * g s)
              ((fun x : ℝ => x / (2 * (1 - x))) '' Set.uIcc ε uR) := by
            refine ContinuousOn.mul ?_ (hg.mono himg)
            rintro s ⟨u, hu, rfl⟩; rw [Set.uIcc_of_le hεu.le] at hu
            have hs_pos : 0 < u / (2 * (1 - u)) := div_pos (lt_of_lt_of_le hε0 hu.1) (by linarith [hu.2, huR_lt1])
            exact (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hs_pos.ne')).continuousWithinAt
          have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := ε) (b := uR) hd hcont_d hcont_f
          rw [← hcomp]
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le hεu.le] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hε0 hu.1
          have h1u : 0 < 1 - u := by linarith [hu.2, huR_lt1]
          have hrp1 : (u / (2 * (1 - u))) ^ (-(1 / 2 : ℝ)) =
              u ^ (-(1 / 2 : ℝ)) * Real.sqrt 2 * Real.sqrt (1 - u) := by
            rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div hu_pos.le,
              Real.sqrt_mul (by norm_num), inv_div, Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow]
            ring
          have hrp32 : (1 - u) ^ (-(3 / 2 : ℝ)) = Real.sqrt (1 - u) / (1 - u) ^ 2 := by
            rw [Real.rpow_neg h1u.le, show (3 / 2 : ℝ) = ((2 : ℕ) : ℝ) - 1 / 2 by norm_num, Real.rpow_sub h1u,
              Real.rpow_natCast, ← Real.sqrt_eq_rpow, inv_div]
          dsimp only [Function.comp_apply]
          rw [hrp1, hrp32]
          field_simp [h1u.ne']
        have hint_l : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * g s) volume 0 R :=
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_continuousOn
            (by rwa [Set.uIcc_of_le hR.le])
        have hint_r : IntervalIntegrable (fun u : ℝ =>
            (Real.sqrt 2 / 2) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) * g (u / (2 * (1 - u))))
            volume 0 uR := by
          have hrew : (fun u : ℝ => (Real.sqrt 2 / 2) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) *
                g (u / (2 * (1 - u)))) =
              fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * ((Real.sqrt 2 / 2) * (1 - u) ^ (-(3 / 2 : ℝ)) *
                g (u / (2 * (1 - u)))) := by funext u; ring
          rw [hrew]
          refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_continuousOn ?_
          rw [Set.uIcc_of_le huR_pos.le]
          refine ContinuousOn.mul (continuousOn_const.mul ?_) ?_
          · intro u hu
            have h1u : 0 < 1 - u := by linarith [hu.2, huR_lt1]
            exact (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id)
              continuousAt_const (Or.inl h1u.ne')).continuousWithinAt
          · refine hg.comp (fun u hu => ?_) (fun u hu => ?_)
            · have h1u : 0 < 1 - u := by linarith [hu.2, huR_lt1]
              exact (continuousAt_id.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
                (mul_ne_zero two_ne_zero h1u.ne')).continuousWithinAt
            · have h1u : 0 < 1 - u := by linarith [hu.2, huR_lt1]
              refine ⟨div_nonneg hu.1 (by positivity), ?_⟩
              rw [div_le_iff₀ (by positivity)]
              have hR_eq' : uR = 2 * R * (1 - uR) := by
                dsimp only [uR]; field_simp [show (1 + 2 * R : ℝ) ≠ 0 by linarith]; ring
              nlinarith [hu.2, hR_eq']
        have ht_l : Filter.Tendsto (fun ε : ℝ => ∫ s in (ε / (2 * (1 - ε)))..R, s ^ (-(1 / 2 : ℝ)) * g s)
            (nhdsWithin 0 (Set.Ioo 0 uR)) (nhds (∫ s in (0 : ℝ)..R, s ^ (-(1 / 2 : ℝ)) * g s)) := by
          have hcont : ContinuousOn (fun a : ℝ => ∫ s in a..R, s ^ (-(1 / 2 : ℝ)) * g s) (Set.Icc 0 R) := by
            have h := intervalIntegral.continuousOn_primitive_interval' hint_l Set.right_mem_uIcc
            rw [Set.uIcc_of_le hR.le] at h
            have hfun : (fun a : ℝ => ∫ s in a..R, s ^ (-(1 / 2 : ℝ)) * g s) =
                fun a => -(∫ s in R..a, s ^ (-(1 / 2 : ℝ)) * g s) := by
              funext a; rw [intervalIntegral.integral_symm]
            rw [hfun]; exact h.neg
          have hmap : Filter.Tendsto (fun ε : ℝ => ε / (2 * (1 - ε)))
              (nhdsWithin 0 (Set.Ioo 0 uR)) (nhdsWithin 0 (Set.Icc 0 R)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by
                have hc : ContinuousAt (fun ε : ℝ => ε / (2 * (1 - ε))) 0 :=
                  continuousAt_id.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by norm_num)
                simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
              (by
                filter_upwards [self_mem_nhdsWithin] with ε hε
                have hε0 : 0 < ε := hε.1
                have h1ε : 0 < 1 - ε := by linarith [hε.2, huR_lt1]
                refine ⟨by positivity, ?_⟩
                rw [div_le_iff₀ (by positivity)]
                have hR_eq' : uR = 2 * R * (1 - uR) := by
                  dsimp only [uR]; field_simp [show (1 + 2 * R : ℝ) ≠ 0 by linarith]; ring
                nlinarith [hε.2, hR_eq'])
          exact (hcont 0 ⟨le_rfl, hR.le⟩).tendsto.comp hmap
        have ht_r : Filter.Tendsto (fun ε : ℝ => ∫ u in ε..uR,
              (Real.sqrt 2 / 2) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) * g (u / (2 * (1 - u))))
            (nhdsWithin 0 (Set.Ioo 0 uR))
            (nhds (∫ u in (0 : ℝ)..uR,
              (Real.sqrt 2 / 2) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) * g (u / (2 * (1 - u))))) := by
          have hcont : ContinuousOn (fun ε : ℝ => ∫ u in ε..uR,
              (Real.sqrt 2 / 2) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) * g (u / (2 * (1 - u))))
              (Set.Icc 0 uR) := by
            have h := intervalIntegral.continuousOn_primitive_interval' hint_r Set.right_mem_uIcc
            rw [Set.uIcc_of_le huR_pos.le] at h
            have hfun : (fun ε : ℝ => ∫ u in ε..uR,
                (Real.sqrt 2 / 2) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) * g (u / (2 * (1 - u)))) =
                fun ε => -(∫ u in uR..ε,
                (Real.sqrt 2 / 2) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) * g (u / (2 * (1 - u)))) := by
              funext ε; rw [intervalIntegral.integral_symm]
            rw [hfun]; exact h.neg
          exact (hcont 0 ⟨le_rfl, huR_pos.le⟩).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
        have hne : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 uR)) := by
          rw [← mem_closure_iff_nhdsWithin_neBot]
          exact closure_Ioo huR_pos.ne ▸ ⟨le_rfl, huR_pos.le⟩
        exact tendsto_nhds_unique ht_l (ht_r.congr' (by
          filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hsub ε hε.1 hε.2).symm))
      -- Inner change of variables for each `r ∈ [0, R]`
      have hinner_cont : ∀ r ∈ Set.Icc (0 : ℝ) R, ContinuousOn (fun l : ℝ =>
          (∏ k : Fin 3, ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (t a / ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t a) ^ 2))) (Set.Icc 0 R) := by
        intro r hr l hl
        have hLpos : ∀ k : Fin 3, 0 < (1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2 := fun k => by
          have ht2 : (t k) ^ 2 ≤ 1 := by have := abs_le.mp (ht k); nlinarith
          have : 4 * r * l * (t k) ^ 2 ≤ 4 * r * l := mul_le_of_le_one_right (by nlinarith [hr.1, hl.1]) ht2
          nlinarith [hr.1, hl.1]
        have hfac : ∀ k : Fin 3, ContinuousAt (fun x : ℝ =>
            ((1 + 2 * r) * (1 + 2 * x) - 4 * r * x * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) l := fun k =>
          ContinuousAt.rpow
            ((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).sub
              ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
            continuousAt_const (Or.inl (hLpos k).ne')
        have hprod_c : ContinuousAt (fun x : ℝ =>
            ∏ k : Fin 3, ((1 + 2 * r) * (1 + 2 * x) - 4 * r * x * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) l := by
          simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
        have hdiv_c : ContinuousAt (fun x : ℝ =>
            t a / ((1 + 2 * r) * (1 + 2 * x) - 4 * r * x * (t a) ^ 2)) l :=
          continuousAt_const.div
            ((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).sub
              ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
            (hLpos a).ne'
        exact (hprod_c.mul hdiv_c).continuousWithinAt
      have houter_cont : ContinuousOn (fun r : ℝ => ∫ l in (0 : ℝ)..R, l ^ (-(1 / 2 : ℝ)) *
          ((∏ k : Fin 3, ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (t a / ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t a) ^ 2)))) (Set.Icc 0 R) := by
        intro r₀ hr₀
        simp_rw [intervalIntegral.integral_of_le hR.le]
        refine (MeasureTheory.continuousWithinAt_of_dominated
          (bound := fun l => l ^ (-(1 / 2 : ℝ))) ?_ ?_ ?_ ?_)
        · exact Filter.Eventually.of_forall fun r =>
            ((measurable_id.pow_const _).mul
              ((Finset.measurable_prod _ fun k _ =>
                (Continuous.measurable (by fun_prop)).pow_const _).mul
                (measurable_const.div (Continuous.measurable (by fun_prop))))).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with r hr
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
          have hLge : ∀ k : Fin 3, 1 ≤ (1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2 := fun k => by
            have ht2 : (t k) ^ 2 ≤ 1 := by have := abs_le.mp (ht k); nlinarith
            have : 4 * r * l * (t k) ^ 2 ≤ 4 * r * l := mul_le_of_le_one_right (by nlinarith [hr.1, hl.1]) ht2
            nlinarith [hr.1, hl.1]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hl.1.le _)]
          have hbd : |(∏ k : Fin 3, ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
              (t a / ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t a) ^ 2))| ≤ 1 := by
            rw [abs_mul, abs_div,
              abs_of_nonneg (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (by linarith [hLge k]) _),
              abs_of_pos (show 0 < (1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t a) ^ 2 by linarith [hLge a])]
            have hp_le : ∏ k : Fin 3, ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
              have hk : ∀ k : Fin 3,
                  0 ≤ ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) ∧
                  ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := fun k =>
                ⟨Real.rpow_nonneg (by linarith [hLge k]) _,
                  Real.rpow_le_one_of_one_le_of_nonpos (hLge k) (by norm_num)⟩
              rw [Fin.prod_univ_three]
              calc _ ≤ (1 * 1) * 1 :=
                    mul_le_mul (mul_le_mul (hk 0).2 (hk 1).2 (hk 1).1 zero_le_one) (hk 2).2 (hk 2).1 (by norm_num)
                _ = 1 := by norm_num
            have hd_le : |t a| / ((1 + 2 * r) * (1 + 2 * l) - 4 * r * l * (t a) ^ 2) ≤ 1 :=
              div_le_one_of_le₀ (le_trans (ht a) (hLge a)) (by linarith [hLge a])
            calc _ ≤ 1 * 1 := mul_le_mul hp_le hd_le (div_nonneg (abs_nonneg _) (by linarith [hLge a])) zero_le_one
              _ = 1 := one_mul 1
          exact mul_le_of_le_one_right (Real.rpow_nonneg hl.1.le _) hbd
        · exact (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) (by norm_num)).1
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
          have hLpos : ∀ k : Fin 3, 0 < (1 + 2 * r₀) * (1 + 2 * l) - 4 * r₀ * l * (t k) ^ 2 := fun k => by
            have ht2 : (t k) ^ 2 ≤ 1 := by have := abs_le.mp (ht k); nlinarith
            have : 4 * r₀ * l * (t k) ^ 2 ≤ 4 * r₀ * l := mul_le_of_le_one_right (by nlinarith [hr₀.1, hl.1]) ht2
            nlinarith [hr₀.1, hl.1]
          have hfac : ∀ k : Fin 3, ContinuousAt (fun x : ℝ =>
              ((1 + 2 * x) * (1 + 2 * l) - 4 * x * l * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) r₀ := fun k =>
            ContinuousAt.rpow
              (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul continuousAt_const).sub
                (((continuousAt_const.mul continuousAt_id).mul continuousAt_const).mul continuousAt_const))
              continuousAt_const (Or.inl (hLpos k).ne')
          have hprod_c : ContinuousAt (fun x : ℝ =>
              ∏ k : Fin 3, ((1 + 2 * x) * (1 + 2 * l) - 4 * x * l * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) r₀ := by
            simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
          have hdiv_c : ContinuousAt (fun x : ℝ =>
              t a / ((1 + 2 * x) * (1 + 2 * l) - 4 * x * l * (t a) ^ 2)) r₀ :=
            continuousAt_const.div
              (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul continuousAt_const).sub
                (((continuousAt_const.mul continuousAt_id).mul continuousAt_const).mul continuousAt_const))
              (hLpos a).ne'
          exact (continuousAt_const.mul (hprod_c.mul hdiv_c)).continuousWithinAt
      rw [hchg_1d _ houter_cont, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le huR_pos.le] at hu
      have h1u : 0 < 1 - u := by linarith [hu.2, huR_lt1]
      have hr_mem : u / (2 * (1 - u)) ∈ Set.Icc (0 : ℝ) R := by
        refine ⟨div_nonneg hu.1 (by positivity), ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hR_eq' : uR = 2 * R * (1 - uR) := by
          dsimp only [uR]; field_simp [show (1 + 2 * R : ℝ) ≠ 0 by linarith]; ring
        nlinarith [hu.2, hR_eq']
      rw [hchg_1d _ (hinner_cont _ hr_mem), ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      conv_rhs => rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le huR_pos.le] at hv
      have h1v : 0 < 1 - v := by linarith [hv.2, huR_lt1]
      have hL_uv : ∀ k : Fin 3,
          (1 + 2 * (u / (2 * (1 - u)))) * (1 + 2 * (v / (2 * (1 - v)))) -
            4 * (u / (2 * (1 - u))) * (v / (2 * (1 - v))) * (t k) ^ 2 =
          (1 - u * v * (t k) ^ 2) / ((1 - u) * (1 - v)) := fun k => by
        field_simp [h1u.ne', h1v.ne']; ring
      have hpos_uv : ∀ k : Fin 3, 0 < 1 - u * v * (t k) ^ 2 := fun k => by
        have ht2 : (t k) ^ 2 ≤ 1 := by have := abs_le.mp (ht k); nlinarith
        have h1 : u * v * (t k) ^ 2 ≤ u * v := mul_le_of_le_one_right (mul_nonneg hu.1 hv.1) ht2
        have h2 : u * v < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2, huR_lt1]
        linarith
      have hrp_k : ∀ k : Fin 3,
          ((1 - u * v * (t k) ^ 2) / ((1 - u) * (1 - v))) ^ (-(1 / 2 : ℝ)) =
          ((1 - u) * (1 - v)) ^ (1 / 2 : ℝ) * (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) := fun k => by
        rw [Real.div_rpow (hpos_uv k).le (mul_pos h1u h1v).le, div_eq_mul_inv,
          ← Real.rpow_neg (mul_pos h1u h1v).le, neg_neg, mul_comm]
      simp_rw [hL_uv, hrp_k]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_natCast, ← Real.rpow_mul (mul_pos h1u h1v).le,
        show (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 by norm_num,
        Real.mul_rpow h1u.le h1v.le]
      have hpow_u : (1 - u) ^ (-(3 / 2 : ℝ)) * (1 - u) ^ (3 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add h1u]; norm_num
      have hpow_v : (1 - v) ^ (-(3 / 2 : ℝ)) * (1 - v) ^ (3 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add h1v]; norm_num
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      unfold cConst betaDensity
      calc (1 / Real.pi) * ((Real.sqrt 2 / 2) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) *
            ((Real.sqrt 2 / 2) * v ^ (-(1 / 2 : ℝ)) * (1 - v) ^ (-(3 / 2 : ℝ)) *
              ((1 - u) ^ (3 / 2 : ℝ) * (1 - v) ^ (3 / 2 : ℝ) *
                (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
                (t a / ((1 - u * v * (t a) ^ 2) / ((1 - u) * (1 - v)))))))
          = (1 / (4 * Real.pi)) * (Real.sqrt 2 * Real.sqrt 2) *
              ((1 - u) ^ (-(3 / 2 : ℝ)) * (1 - u) ^ (3 / 2 : ℝ)) *
              ((1 - v) ^ (-(3 / 2 : ℝ)) * (1 - v) ^ (3 / 2 : ℝ)) *
              (u ^ (-(1 / 2 : ℝ)) * (1 - u)) * (v ^ (-(1 / 2 : ℝ)) * (1 - v)) *
              ((∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
                (t a / (1 - u * v * (t a) ^ 2))) := by
            rw [div_div_eq_mul_div]; ring
        _ = _ := by rw [hsq2, hpow_u, hpow_v]; ring
    -- Pass `n → ∞` (`uR → 1`) on the RHS via Dominated Convergence!
    have hlim_rhs : Filter.Tendsto (fun n : ℕ => ∫ z : Fin 6 → ℝ, f n z ∂(stdGauss 6))
        Filter.atTop (nhds (qIntegral t a)) := by
      unfold qIntegral
      have houter := qIntegral_outer_integrable ht a
      have houter_dom : IntegrableOn (fun u : ℝ => betaDensity u *
          ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) (Set.Ioo 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          (double_beta_inv_rpow_integrable (a := (5 / 2 : ℝ)) (by norm_num) summable_five_halves_beta)
      have ht_uR : Filter.Tendsto (fun n : ℕ => (2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1)))
          Filter.atTop (nhds 1) := by
        have hrew : (fun n : ℕ => (2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1))) =
            fun n : ℕ => 1 - (1 + 2 * ((n : ℝ) + 1))⁻¹ := by
          funext n; have hpos : (1 + 2 * ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
          field_simp [hpos]; ring
        rw [hrew]
        have ht0 : Filter.Tendsto (fun n : ℕ => (1 + 2 * ((n : ℝ) + 1))⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.tendsto_atTop_add_const_left Filter.atTop 1
              (Filter.Tendsto.const_mul_atTop (by norm_num)
                (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)))
        simpa using tendsto_const_nhds.sub ht0
      have ht_int : Filter.Tendsto (fun n : ℕ =>
          let uR := (2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1))
          ∫ u in Set.Ioo (0 : ℝ) 1,
            (if u < uR then
              betaDensity u * ∫ v in (0 : ℝ)..uR, betaDensity v *
                (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
                (t a / (1 - u * v * (t a) ^ 2))
             else 0))
          Filter.atTop
          (nhds (∫ u in Set.Ioo (0 : ℝ) 1, betaDensity u *
            ∫ v in (0 : ℝ)..1, betaDensity v *
              (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
              (t a / (1 - u * v * (t a) ^ 2)))) := by
        have hinner_int_all : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            IntervalIntegrable (fun v : ℝ => betaDensity v *
              (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
              (t a / (1 - u * v * (t a) ^ 2))) volume 0 1 := by
          intro u hu
          have hrew : (fun v : ℝ => betaDensity v *
              (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
              (t a / (1 - u * v * (t a) ^ 2))) =
              fun v : ℝ => betaDensity v * ((∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
                (t a / (1 - u * v * (t a) ^ 2))) := by funext v; ring
          rw [hrew]
          refine betaDensity_intervalIntegrable.mul_continuousOn fun v hv => ?_
          rw [Set.uIcc_of_le zero_le_one] at hv
          have ht2 : ∀ k, (t k) ^ 2 ≤ 1 := fun k => by have := abs_le.mp (ht k); nlinarith
          have hpos_k : ∀ k, 0 < 1 - u * v * (t k) ^ 2 := fun k =>
            one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1 hv.2 (ht2 k)
          have hfac : ∀ k : Fin 3, ContinuousAt (fun z : ℝ => (1 - u * z * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) v := fun k => by
            have heq : (fun z : ℝ => (1 - u * z * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) =
                fun z : ℝ => (1 - (u * (t k) ^ 2) * z) ^ (-(1 / 2 : ℝ)) := by funext z; ring_nf
            rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith [hpos_k k])
          have hprod_c : ContinuousAt (fun z : ℝ => ∏ k : Fin 3, (1 - u * z * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) v := by
            simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
          have hdiv_c : ContinuousAt (fun z : ℝ => t a / (1 - u * z * (t a) ^ 2)) v :=
            continuousAt_const.div
              (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
              (hpos_k a).ne'
          exact (hprod_c.mul hdiv_c).continuousWithinAt
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun u => betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ)))
          ?_ houter_dom ?_ ?_
        · intro n
          set uR := (2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1))
          have huR0 : 0 < uR := by positivity
          have hbeta_m : Measurable betaDensity := by
            unfold betaDensity
            exact (measurable_const.mul (measurable_id.pow_const _)).mul (measurable_const.sub measurable_id)
          have hjoint_m : Measurable (fun p : ℝ × ℝ => betaDensity p.2 *
              (∏ k : Fin 3, (1 - p.1 * p.2 * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
              (t a / (1 - p.1 * p.2 * (t a) ^ 2))) := by
            exact ((hbeta_m.comp measurable_snd).mul
              (Finset.measurable_prod _ fun k _ =>
                (Continuous.measurable (by fun_prop)).pow_const _)).mul
              (measurable_const.div (Continuous.measurable (by fun_prop)))
          have hint_sm : StronglyMeasurable (fun u : ℝ => ∫ v in (0 : ℝ)..uR, betaDensity v *
              (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
              (t a / (1 - u * v * (t a) ^ 2))) := by
            simp_rw [intervalIntegral.integral_of_le huR0.le]
            exact hjoint_m.stronglyMeasurable.integral_prod_right'
          refine (Measurable.ite (measurableSet_lt measurable_id measurable_const)
            (hbeta_m.mul hint_sm.measurable) measurable_const).aestronglyMeasurable
        · intro n
          set uR := (2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1))
          have huR0 : 0 < uR := by positivity
          have huR1 : uR < 1 := by dsimp only [uR]; rw [div_lt_one (by positivity)]; linarith
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          split_ifs with hlt
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (betaDensity_nonneg hu.1.le hu.2.le)]
            refine mul_le_mul_of_nonneg_left ?_ (betaDensity_nonneg hu.1.le hu.2.le)
            rw [intervalIntegral.integral_of_le huR0.le, intervalIntegral.integral_of_le zero_le_one]
            have hdom_1 : IntervalIntegrable (fun v : ℝ => betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) volume 0 1 :=
              betaDensity_intervalIntegrable.mul_continuousOn fun v hv => by
                rw [Set.uIcc_of_le zero_le_one] at hv
                exact (continuousAt_one_sub_mul_rpow (by nlinarith [hu.1, hu.2, hv.1, hv.2])).continuousWithinAt
            have hsub_uIcc : Set.uIcc (0 : ℝ) uR ⊆ Set.uIcc (0 : ℝ) 1 := by
              rw [Set.uIcc_of_le huR0.le, Set.uIcc_of_le zero_le_one]
              exact Set.Icc_subset_Icc_right huR1.le
            calc |∫ v in Set.Ioc (0 : ℝ) uR, betaDensity v *
                    (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
                    (t a / (1 - u * v * (t a) ^ 2))|
                ≤ ∫ v in Set.Ioc (0 : ℝ) uR, |betaDensity v *
                    (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
                    (t a / (1 - u * v * (t a) ^ 2))| := MeasureTheory.abs_integral_le_integral_abs
              _ ≤ ∫ v in Set.Ioc (0 : ℝ) uR, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ)) := by
                  refine MeasureTheory.setIntegral_mono_on
                    (((hinner_int_all u hu).mono_set hsub_uIcc).1.abs)
                    ((hdom_1.mono_set hsub_uIcc).1)
                    measurableSet_Ioc fun v hv => ?_
                  have h1muv : 0 < 1 - u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2, huR1]
                  have ht2 : ∀ k, (t k) ^ 2 ≤ 1 := fun k => by have := abs_le.mp (ht k); nlinarith
                  have hpos_k : ∀ k, 0 < 1 - u * v * (t k) ^ 2 := fun k =>
                    one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1.le (le_trans hv.2 huR1.le) (ht2 k)
                  rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (betaDensity_nonneg hv.1.le (le_trans hv.2 huR1.le)),
                    abs_of_nonneg (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hpos_k k).le _),
                    abs_of_pos (hpos_k a)]
                  have hprod_le : ∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤
                      (1 - u * v) ^ (-(3 / 2 : ℝ)) := by
                    have hk : ∀ k : Fin 3,
                        0 ≤ (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) ∧
                        (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - u * v) ^ (-(1 / 2 : ℝ)) := fun k =>
                      ⟨Real.rpow_nonneg (hpos_k k).le _,
                        Real.rpow_le_rpow_of_nonpos h1muv
                          (one_sub_mul_le_one_sub_mul_sq hu.1.le hv.1.le (ht2 k)) (by norm_num)⟩
                    calc ∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))
                        ≤ ∏ _k : Fin 3, (1 - u * v) ^ (-(1 / 2 : ℝ)) := by
                          rw [Fin.prod_univ_three, Fin.prod_univ_three]
                          exact mul_le_mul
                            (mul_le_mul (hk 0).2 (hk 1).2 (hk 1).1 (Real.rpow_nonneg h1muv.le _))
                            (hk 2).2 (hk 2).1 (mul_nonneg (Real.rpow_nonneg h1muv.le _) (Real.rpow_nonneg h1muv.le _))
                      _ = (1 - u * v) ^ (-(3 / 2 : ℝ)) := by
                          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
                            ← Real.rpow_mul h1muv.le]; congr 1; norm_num
                  have hdiv_le : |t a| / (1 - u * v * (t a) ^ 2) ≤ (1 - u * v) ^ (-(1 : ℝ)) := by
                    rw [Real.rpow_neg_one, div_eq_mul_inv]
                    calc |t a| * (1 - u * v * (t a) ^ 2)⁻¹
                        ≤ 1 * (1 - u * v)⁻¹ :=
                          mul_le_mul (ht a) (inv_anti₀ h1muv (one_sub_mul_le_one_sub_mul_sq hu.1.le hv.1.le (ht2 a)))
                            (inv_nonneg.mpr (hpos_k a).le) zero_le_one
                      _ = (1 - u * v)⁻¹ := one_mul _
                  have h52 : (1 - u * v) ^ (-(3 / 2 : ℝ)) * (1 - u * v) ^ (-(1 : ℝ)) =
                      (1 - u * v) ^ (-(5 / 2 : ℝ)) := by
                    rw [← Real.rpow_add h1muv]; congr 1; norm_num
                  calc betaDensity v * (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
                        (|t a| / (1 - u * v * (t a) ^ 2))
                      ≤ betaDensity v * (1 - u * v) ^ (-(3 / 2 : ℝ)) * (1 - u * v) ^ (-(1 : ℝ)) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (betaDensity_nonneg hv.1.le (le_trans hv.2 huR1.le)))
                          hdiv_le (div_nonneg (abs_nonneg _) (hpos_k a).le)
                          (mul_nonneg (betaDensity_nonneg hv.1.le (le_trans hv.2 huR1.le)) (Real.rpow_nonneg h1muv.le _))
                    _ = betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ)) := by rw [mul_assoc, h52]
              _ ≤ ∫ v in Set.Ioc (0 : ℝ) 1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ)) := by
                  refine MeasureTheory.setIntegral_mono_set hdom_1.1 ?_
                    (Filter.Eventually.of_forall fun v hv => ⟨hv.1, le_trans hv.2 huR1.le⟩)
                  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
                  exact mul_nonneg (betaDensity_nonneg hv.1.le hv.2)
                    (Real.rpow_nonneg (by nlinarith [hu.1, hu.2, hv.1, hv.2]) _)
          · rw [Real.norm_eq_abs, abs_zero]
            exact mul_nonneg (betaDensity_nonneg hu.1.le hu.2.le)
              (intervalIntegral.integral_nonneg zero_le_one fun v hv =>
                mul_nonneg (betaDensity_nonneg hv.1 hv.2) (Real.rpow_nonneg (by nlinarith [hu.1, hu.2, hv.1, hv.2]) _))
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hev : ∀ᶠ n : ℕ in Filter.atTop, u < (2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1)) :=
            ht_uR.eventually (Ioi_mem_nhds hu.2)
          have hcont_v : ContinuousOn (fun b : ℝ => ∫ v in (0 : ℝ)..b, betaDensity v *
              (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
              (t a / (1 - u * v * (t a) ^ 2))) (Set.Icc 0 1) := by
            simpa [Set.uIcc_of_le zero_le_one] using
              intervalIntegral.continuousOn_primitive_interval' (hinner_int_all u hu) Set.left_mem_uIcc
          have ht_in : Filter.Tendsto (fun n : ℕ => (2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1)))
              Filter.atTop (nhdsWithin 1 (Set.Icc 0 1)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_uR
              (Filter.Eventually.of_forall fun n => ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩)
          have ht_val := ((hcont_v 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp ht_in).const_mul (betaDensity u)
          refine ht_val.congr' ?_
          filter_upwards [hev] with n hn
          simp [hn]
      have hrewrite_n : ∀ n : ℕ,
          let uR := (2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1))
          ∫ u in (0 : ℝ)..uR, betaDensity u *
            ∫ v in (0 : ℝ)..uR, betaDensity v *
              (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
              (t a / (1 - u * v * (t a) ^ 2)) =
          ∫ u in Set.Ioo (0 : ℝ) 1,
            (if u < uR then
              betaDensity u * ∫ v in (0 : ℝ)..uR, betaDensity v *
                (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
                (t a / (1 - u * v * (t a) ^ 2))
             else 0) := by
        intro n
        dsimp only
        set uR := (2 * ((n : ℝ) + 1)) / (1 + 2 * ((n : ℝ) + 1))
        have huR0 : 0 < uR := by positivity
        have huR1 : uR < 1 := by dsimp only [uR]; rw [div_lt_one (by positivity)]; linarith
        rw [intervalIntegral.integral_of_le huR0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
          ← MeasureTheory.integral_indicator measurableSet_Ioo]
        congr 1; funext u
        by_cases h1 : u ∈ Set.Ioo 0 uR
        · have h2 : u ∈ Set.Ioo 0 1 := ⟨h1.1, lt_trans h1.2 huR1⟩
          simp [h1, h2, h1.2]
        · by_cases h2 : u ∈ Set.Ioo 0 1
          · have hnot : ¬u < uR := fun hlt => h1 ⟨h2.1, hlt⟩
            simp [h1, h2, hnot]
          · simp [h1, h2]
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact (ht_int.const_mul cConst).congr fun n => by
        rw [hval_n n, hrewrite_n n]
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  · -- Off-diagonal `a ≠ b`: flip `(z (castAdd 3 a), z (natAdd 3 a))` to negate `X_a` and keep `Y_b` fixed!
    simp only [hab, ↓reduceIte]
    let S : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal fun i =>
      if i = Fin.castAdd 3 a ∨ i = Fin.natAdd 3 a then -1 else 1
    have hS : Sᵀ * S = 1 := by
      have hSt : Sᵀ = S := by
        ext i j; simp only [Matrix.transpose_apply, S, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h; rfl
        · simp [h, Ne.symm h]
      rw [hSt]; dsimp only [S]; rw [Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; split_ifs <;> ring
      · simp [hij]
    have hcomp := stdGauss_integral_comp_orth hS (fun z : Fin 6 → ℝ => unitNormalize (X z) a * unitNormalize (Y z) b)
    have hneg : ∀ᵐ z : Fin 6 → ℝ ∂(stdGauss 6),
        unitNormalize (X (S.mulVec z)) a * unitNormalize (Y (S.mulVec z)) b =
        -(unitNormalize (X z) a * unitNormalize (Y z) b) := by
      have hae_X : ∀ᵐ z : Fin 6 → ℝ ∂(stdGauss 6), ∑ k : Fin 3, (X z k) ^ 2 ≠ 0 :=
        (stdGauss_measurePreserving_proj (Fin.castAddEmb 3)).quasiMeasurePreserving.ae stdGauss3_normSq_ne_zero_ae
      filter_upwards [hae_X] with z hX
      have hS_app : ∀ i : Fin 6, S.mulVec z i = (if i = Fin.castAdd 3 a ∨ i = Fin.natAdd 3 a then -1 else 1) * z i :=
        fun i => by simp [S, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      have hX_s : ∀ k : Fin 3, X (S.mulVec z) k = (if k = a then -1 else 1) * X z k := fun k => by
        dsimp only [X]
        fin_cases k <;> fin_cases a <;> simp [hS_app]
      have hY_s : ∀ k : Fin 3, Y (S.mulVec z) k = (if k = a then -1 else 1) * Y z k := fun k => by
        dsimp only [Y]
        fin_cases k <;> fin_cases a <;> (simp [hS_app]; try ring)
      have hX_norm : ∑ k : Fin 3, (X (S.mulVec z) k) ^ 2 = ∑ k : Fin 3, (X z k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rw [hX_s]; split_ifs <;> ring
      have hY_norm : ∑ k : Fin 3, (Y (S.mulVec z) k) ^ 2 = ∑ k : Fin 3, (Y z k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rw [hY_s]; split_ifs <;> ring
      have huX : unitNormalize (X (S.mulVec z)) a = -unitNormalize (X z) a := by
        rw [unitNormalize_eq_div_of_ne_zero (hX_norm ▸ hX) a, unitNormalize_eq_div_of_ne_zero hX a,
          hX_norm, hX_s a]; simp
      have huY : unitNormalize (Y (S.mulVec z)) b = unitNormalize (Y z) b := by
        unfold unitNormalize
        simp only [hY_norm]
        split_ifs with hr
        · rfl
        · dsimp only; rw [hY_s b]; simp [Ne.symm hab]
      rw [huX, huY]; ring
    have hneg_int : ∫ z : Fin 6 → ℝ, unitNormalize (X (S.mulVec z)) a * unitNormalize (Y (S.mulVec z)) b ∂(stdGauss 6) =
        -(∫ z : Fin 6 → ℝ, unitNormalize (X z) a * unitNormalize (Y z) b ∂(stdGauss 6)) := by
      rw [MeasureTheory.integral_congr_ae hneg, MeasureTheory.integral_neg]
    linarith

/-! ## 7. Master Edge Reduction Theorem (Equation `(1)`) -/

/-- Master Section 1 theorem: for ANY SDP-feasible `(M, ρ)` on `edges`, ANY Gram factorization
    `L : Matrix (SDPIdx n) (Fin m) ℝ` with `L * Lᵀ = M`, and ANY edge `idx : Fin edges.length`,
    there exist a two-qubit unitary `W` (constructed as `U_q ⊗ V_q` in the proof), vectors
    `a', b' : Fin 3 → ℝ` and diagonal correlations
    `t : Fin 3 → ℝ` (`|t_k| ≤ 1`) such that:
    - `W` preserves state, projector, rank, strict quadraticity, and trace pairing;
    - `Wᴴ ρ_e W = pauliState a' b' (Matrix.diagonal t)`;
    - `expectedEdgeValue L e` equals the exact Schwinger trace pairing
      `(Wᴴ P_e W * pauliState (h(|a'|²) • a') (h(|b'|²) • b') (Matrix.diagonal (qIntegral t))).trace.re`. -/
theorem expectedEdgeValue_eq_rotated_schwinger {n m : ℕ} {edges : List (WeightedEdge n)}
    {M : Matrix (SDPIdx n) (SDPIdx n) ℝ}
    {ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hfeas : IsSDPFeasible edges M ρ)
    {L : Matrix (SDPIdx n) (Fin m) ℝ} (hL : L * Lᵀ = M) (idx : Fin edges.length) :
    let e := edges[idx]
    ∃ (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a' b' t : Fin 3 → ℝ),
      (Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
      (∀ k : Fin 3, |t k| ≤ 1) ∧
      IsTwoQubitState (Wᴴ * ρ idx * W) ∧
      IsTwoQubitProjector (Wᴴ * e.proj * W) ∧
      (Wᴴ * e.proj * W).rank = e.proj.rank ∧
      (IsStrictlyQuadratic e.proj → IsStrictlyQuadratic (Wᴴ * e.proj * W)) ∧
      Wᴴ * ρ idx * W = pauliState a' b' (Matrix.diagonal t) ∧
      (Wᴴ * e.proj * W * (Wᴴ * ρ idx * W)).trace.re = (e.proj * ρ idx).trace.re ∧
      expectedEdgeValue L e =
        (Wᴴ * e.proj * W *
          pauliState (hIntegral (∑ k : Fin 3, (a' k) ^ 2) • a')
            (hIntegral (∑ k : Fin 3, (b' k) ^ 2) • b')
            (Matrix.diagonal (qIntegral t))).trace.re := by
  dsimp only
  set e := edges[idx]
  obtain ⟨_hM_psd, hM00, hM_site, hM_edges⟩ := hfeas
  obtain ⟨hρ_state, hMa, hMb, hMT⟩ := hM_edges idx
  -- Extract raw Pauli data `(a, b, T)` of `ρ idx`
  let a : Fin 3 → ℝ := fun k => M none (some (e.site1, k))
  let b : Fin 3 → ℝ := fun k => M none (some (e.site2, k))
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k l => M (some (e.site1, k)) (some (e.site2, l))
  have hρ_pauli : ρ idx = pauliState a b T := by
    have h1 := twoQubitState_eq_pauliState hρ_state
    rw [h1]
    congr 1 <;> [funext k; funext k; (ext k l)]
    · exact (hMa k).symm
    · exact (hMb k).symm
    · exact (hMT k l).symm
  -- Signed SVD `Uᵀ * T * V = diag(t)` with `U, V ∈ SO(3)`, implemented by single-qubit unitaries `Uq, Vq`
  obtain ⟨U, V, t, hU, hV, hUTV⟩ := exists_signed_svd_fin3 T
  obtain ⟨Uq, hUq, hU_fwd, hU_bwd⟩ := exists_su2_of_so3 hU
  obtain ⟨Vq, hVq, hV_fwd, hV_bwd⟩ := exists_su2_of_so3 hV
  let W := twoQubitKron Uq Vq
  have hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := twoQubitKron_unitary hUq hVq
  let a' : Fin 3 → ℝ := Uᵀ.mulVec a
  let b' : Fin 3 → ℝ := Vᵀ.mulVec b
  have hρ'_eq : Wᴴ * ρ idx * W = pauliState a' b' (Matrix.diagonal t) := by
    rw [hρ_pauli, pauliState_conj_local_so3 hUq hVq hU_bwd hV_bwd, hUTV]
  have hρ'_state : IsTwoQubitState (Wᴴ * ρ idx * W) := unitary_conj_preserves_state hW hρ_state
  have ht_abs : ∀ k : Fin 3, |t k| ≤ 1 := by
    -- From `Wᴴ * ρ idx * W = pauliState a' b' (diag t)` PSD, Bell diagonal masses are ≥ 0
    have hbell_psd : (bellUᴴ * pauliState a' b' (Matrix.diagonal t) * bellU).PosSemidef :=
      hρ'_eq ▸ hρ'_state.1.conjTranspose_mul_mul_same bellU
    rw [bellU_conj_pauliState_diag] at hbell_psd
    have hskew : IsSkew4 (skewFromXY ![b' 2 / 4, b' 0 / 4, -b' 1 / 4] ![a' 2 / 4, a' 0 / 4, a' 1 / 4]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [skewFromXY]
    have hnn := bell_psd_diag_nonneg (hA := hskew) hbell_psd
    intro k
    have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
    simp [Fin.sum_univ_three, bellSign] at h0 h1 h2 h3
    rw [abs_le]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl <;>
      (constructor <;> linarith)
  -- Extract Gram rows `w, LX, LY` from `L` and rotate `LX' = Uᵀ * LX`, `LY' = Vᵀ * LY`
  let w : Fin m → ℝ := fun r => L none r
  let LX : Matrix (Fin 3) (Fin m) ℝ := Matrix.of fun k r => L (some (e.site1, k)) r
  let LY : Matrix (Fin 3) (Fin m) ℝ := Matrix.of fun k r => L (some (e.site2, k)) r
  have hw_norm : ∑ r : Fin m, (w r) ^ 2 = 1 := by
    have h := congrFun (congrFun hL none) none
    simpa [Matrix.mul_apply, Matrix.transpose_apply, w, sq, hM00] using h
  have hLX_orth : LX * LXᵀ = 1 := by
    ext p q
    have h := congrFun (congrFun hL (some (e.site1, p))) (some (e.site1, q))
    simpa [Matrix.mul_apply, Matrix.transpose_apply, LX, Matrix.one_apply, hM_site] using h
  have hLY_orth : LY * LYᵀ = 1 := by
    ext p q
    have h := congrFun (congrFun hL (some (e.site2, p))) (some (e.site2, q))
    simpa [Matrix.mul_apply, Matrix.transpose_apply, LY, Matrix.one_apply, hM_site] using h
  have hLX_w : LX.mulVec w = a := by
    funext p
    have hsym := congrFun (congrFun hL (some (e.site1, p))) none
    -- `M` is symmetric because `L * Lᵀ = M`!
    have hM_sym : M (some (e.site1, p)) none = M none (some (e.site1, p)) := by
      rw [← hL]; simp [Matrix.mul_apply, mul_comm]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, LX, w, a, hM_sym] using hsym
  have hLY_w : LY.mulVec w = b := by
    funext p
    have hsym := congrFun (congrFun hL (some (e.site2, p))) none
    have hM_sym : M (some (e.site2, p)) none = M none (some (e.site2, p)) := by
      rw [← hL]; simp [Matrix.mul_apply, mul_comm]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, LY, w, b, hM_sym] using hsym
  have hLXY : LX * LYᵀ = T := by
    ext p q
    have h := congrFun (congrFun hL (some (e.site1, p))) (some (e.site2, q))
    simpa [Matrix.mul_apply, Matrix.transpose_apply, LX, LY, T] using h
  let LX' : Matrix (Fin 3) (Fin m) ℝ := Uᵀ * LX
  let LY' : Matrix (Fin 3) (Fin m) ℝ := Vᵀ * LY
  have hLX'_orth : LX' * LX'ᵀ = 1 := by
    dsimp only [LX']
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc LX LXᵀ U, hLX_orth, Matrix.one_mul, hU.1]
  have hLY'_orth : LY' * LY'ᵀ = 1 := by
    dsimp only [LY']
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc LY LYᵀ V, hLY_orth, Matrix.one_mul, hV.1]
  have hLXY' : LX' * LY'ᵀ = Matrix.diagonal t := by
    dsimp only [LX', LY']
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc LX LYᵀ V, hLXY, ← Matrix.mul_assoc, hUTV]
  have hLX'_w : LX'.mulVec w = a' := by
    dsimp only [LX', a']; rw [← Matrix.mulVec_mulVec, hLX_w]
  have hLY'_w : LY'.mulVec w = b' := by
    dsimp only [LY', b']; rw [← Matrix.mulVec_mulVec, hLY_w]
  have ha'_sq : ∑ k : Fin 3, (a' k) ^ 2 ≤ 1 :=
    (pauliState_diag_marginal_normSq_le_one (hρ'_eq ▸ hρ'_state.1)).1
  have hb'_sq : ∑ k : Fin 3, (b' k) ^ 2 ≤ 1 :=
    (pauliState_diag_marginal_normSq_le_one (hρ'_eq ▸ hρ'_state.1)).2
  -- Evaluate the rotated Gaussian rounding expectations in one clean step!
  have ha_star : ∀ k : Fin 3,
      ∫ g : Fin m → ℝ, roundedSign (w ⬝ᵥ g) * unitNormalize (LX'.mulVec g) k ∂(stdGauss m) =
        hIntegral (∑ j : Fin 3, (a' j) ^ 2) * a' k := by
    intro k
    have hlaw := stdGauss_linear_4d_law hw_norm hLX'_orth
    rw [hLX'_w] at hlaw
    let F : ℝ × (Fin 3 → ℝ) → ℝ := fun p => roundedSign p.1 * unitNormalize p.2 k
    have hF_meas : Measurable F :=
      (roundedSign_measurable.comp measurable_fst).mul
        ((measurable_pi_apply k).comp (unitNormalize_measurable.comp measurable_snd))
    have hm1 : Measurable (fun g : Fin m → ℝ => (w ⬝ᵥ g, LX'.mulVec g)) :=
      Continuous.measurable (by fun_prop)
    have hm2 : Measurable (fun z : Fin 4 → ℝ =>
        (a' ⬝ᵥ (fun j : Fin 3 => z j.succ) + Real.sqrt (1 - ∑ j : Fin 3, (a' j) ^ 2) * z 0,
         fun j : Fin 3 => z j.succ)) := Continuous.measurable (by fun_prop)
    have h1 := MeasureTheory.integral_map (μ := stdGauss m) hm1.aemeasurable (f := F) hF_meas.aestronglyMeasurable
    have h2 := MeasureTheory.integral_map (μ := stdGauss 4) hm2.aemeasurable (f := F) hF_meas.aestronglyMeasurable
    calc ∫ g : Fin m → ℝ, roundedSign (w ⬝ᵥ g) * unitNormalize (LX'.mulVec g) k ∂(stdGauss m)
        = ∫ p, F p ∂(Measure.map (fun g => (w ⬝ᵥ g, LX'.mulVec g)) (stdGauss m)) := h1.symm
      _ = ∫ p, F p ∂(Measure.map (fun z : Fin 4 → ℝ =>
            (a' ⬝ᵥ (fun j : Fin 3 => z j.succ) + Real.sqrt (1 - ∑ j : Fin 3, (a' j) ^ 2) * z 0,
             fun j : Fin 3 => z j.succ)) (stdGauss 4)) := by rw [hlaw]
      _ = ∫ z : Fin 4 → ℝ, roundedSign (a' ⬝ᵥ (fun j : Fin 3 => z j.succ) +
            Real.sqrt (1 - ∑ j : Fin 3, (a' j) ^ 2) * z 0) *
            unitNormalize (fun j : Fin 3 => z j.succ) k ∂(stdGauss 4) := h2
      _ = hIntegral (∑ j : Fin 3, (a' j) ^ 2) * a' k := linear_gauss4_eq_hIntegral ha'_sq k
  have hb_star : ∀ k : Fin 3,
      ∫ g : Fin m → ℝ, roundedSign (w ⬝ᵥ g) * unitNormalize (LY'.mulVec g) k ∂(stdGauss m) =
        hIntegral (∑ j : Fin 3, (b' j) ^ 2) * b' k := by
    intro k
    have hlaw := stdGauss_linear_4d_law hw_norm hLY'_orth
    rw [hLY'_w] at hlaw
    let F : ℝ × (Fin 3 → ℝ) → ℝ := fun p => roundedSign p.1 * unitNormalize p.2 k
    have hF_meas : Measurable F :=
      (roundedSign_measurable.comp measurable_fst).mul
        ((measurable_pi_apply k).comp (unitNormalize_measurable.comp measurable_snd))
    have hm1 : Measurable (fun g : Fin m → ℝ => (w ⬝ᵥ g, LY'.mulVec g)) :=
      Continuous.measurable (by fun_prop)
    have hm2 : Measurable (fun z : Fin 4 → ℝ =>
        (b' ⬝ᵥ (fun j : Fin 3 => z j.succ) + Real.sqrt (1 - ∑ j : Fin 3, (b' j) ^ 2) * z 0,
         fun j : Fin 3 => z j.succ)) := Continuous.measurable (by fun_prop)
    have h1 := MeasureTheory.integral_map (μ := stdGauss m) hm1.aemeasurable (f := F) hF_meas.aestronglyMeasurable
    have h2 := MeasureTheory.integral_map (μ := stdGauss 4) hm2.aemeasurable (f := F) hF_meas.aestronglyMeasurable
    calc ∫ g : Fin m → ℝ, roundedSign (w ⬝ᵥ g) * unitNormalize (LY'.mulVec g) k ∂(stdGauss m)
        = ∫ p, F p ∂(Measure.map (fun g => (w ⬝ᵥ g, LY'.mulVec g)) (stdGauss m)) := h1.symm
      _ = ∫ p, F p ∂(Measure.map (fun z : Fin 4 → ℝ =>
            (b' ⬝ᵥ (fun j : Fin 3 => z j.succ) + Real.sqrt (1 - ∑ j : Fin 3, (b' j) ^ 2) * z 0,
             fun j : Fin 3 => z j.succ)) (stdGauss 4)) := by rw [hlaw]
      _ = ∫ z : Fin 4 → ℝ, roundedSign (b' ⬝ᵥ (fun j : Fin 3 => z j.succ) +
            Real.sqrt (1 - ∑ j : Fin 3, (b' j) ^ 2) * z 0) *
            unitNormalize (fun j : Fin 3 => z j.succ) k ∂(stdGauss 4) := h2
      _ = hIntegral (∑ j : Fin 3, (b' j) ^ 2) * b' k := linear_gauss4_eq_hIntegral hb'_sq k
  have hT_star : ∀ p q : Fin 3,
      ∫ g : Fin m → ℝ, unitNormalize (LX'.mulVec g) p * unitNormalize (LY'.mulVec g) q ∂(stdGauss m) =
        Matrix.diagonal (qIntegral t) p q := by
    intro p q
    have hlaw := stdGauss_quad_6d_law hLX'_orth hLY'_orth hLXY'
    let F : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun xy => unitNormalize xy.1 p * unitNormalize xy.2 q
    have hF_meas : Measurable F :=
      ((measurable_pi_apply p).comp (unitNormalize_measurable.comp measurable_fst)).mul
        ((measurable_pi_apply q).comp (unitNormalize_measurable.comp measurable_snd))
    have hm1 : Measurable (fun g : Fin m → ℝ => (LX'.mulVec g, LY'.mulVec g)) :=
      Continuous.measurable (by fun_prop)
    have hm2 : Measurable (fun z : Fin 6 → ℝ =>
        (fun k : Fin 3 => z (Fin.castAdd 3 k),
         fun k : Fin 3 => t k * z (Fin.castAdd 3 k) + Real.sqrt (1 - (t k) ^ 2) * z (Fin.natAdd 3 k))) :=
      Continuous.measurable (by fun_prop)
    have h1 := MeasureTheory.integral_map (μ := stdGauss m) hm1.aemeasurable (f := F) hF_meas.aestronglyMeasurable
    have h2 := MeasureTheory.integral_map (μ := stdGauss 6) hm2.aemeasurable (f := F) hF_meas.aestronglyMeasurable
    calc ∫ g : Fin m → ℝ, unitNormalize (LX'.mulVec g) p * unitNormalize (LY'.mulVec g) q ∂(stdGauss m)
        = ∫ xy, F xy ∂(Measure.map (fun g => (LX'.mulVec g, LY'.mulVec g)) (stdGauss m)) := h1.symm
      _ = ∫ xy, F xy ∂(Measure.map (fun z : Fin 6 → ℝ =>
            (fun k : Fin 3 => z (Fin.castAdd 3 k),
             fun k : Fin 3 => t k * z (Fin.castAdd 3 k) +
               Real.sqrt (1 - (t k) ^ 2) * z (Fin.natAdd 3 k))) (stdGauss 6)) := by rw [hlaw]
      _ = if p = q then qIntegral t p else 0 := by rw [h2]; exact quad_gauss6_eq_qIntegral ht_abs p q
      _ = Matrix.diagonal (qIntegral t) p q := by simp [Matrix.diagonal_apply]
  -- Connect `expectedEdgeValue L e` to the rotated Pauli trace pairing!
  refine ⟨W, a', b', t, hW, ht_abs, hρ'_state, unitary_conj_preserves_projector hW e.isProjector,
    unitary_conj_preserves_rank hW,
    fun hsq => local_so3_conj_preserves_strictlyQuadratic hUq hVq hU_fwd hV_fwd hsq,
    hρ'_eq, by rw [unitary_conj_preserves_trace_mul hW], ?_⟩
  set P' := Wᴴ * e.proj * W
  -- For a.e. `g`, `unitNormalize (LX g) = U.mulVec (unitNormalize (LX' g))` and `unitNormalize (LY g) = V.mulVec (unitNormalize (LY' g))`
  have hae_LX' : ∀ᵐ g : Fin m → ℝ ∂(stdGauss m), ∑ k : Fin 3, (LX'.mulVec g k) ^ 2 ≠ 0 :=
    (stdGauss_measurePreserving_orthonormal_rows hLX'_orth).quasiMeasurePreserving.ae stdGauss3_normSq_ne_zero_ae
  have hae_LY' : ∀ᵐ g : Fin m → ℝ ∂(stdGauss m), ∑ k : Fin 3, (LY'.mulVec g k) ^ 2 ≠ 0 :=
    (stdGauss_measurePreserving_orthonormal_rows hLY'_orth).quasiMeasurePreserving.ae stdGauss3_normSq_ne_zero_ae
  have hpoint_ae : ∀ᵐ g : Fin m → ℝ ∂(stdGauss m),
      (embedTwoQubit e.site1 e.site2 e.proj * roundedState L g).trace.re =
        (1 / 4 : ℝ) * (P'.trace.re +
          ∑ p : Fin 3, (P' * twoQubitKron (pauli p) 1).trace.re *
            (roundedSign (w ⬝ᵥ g) * unitNormalize (LX'.mulVec g) p) +
          ∑ q : Fin 3, (P' * twoQubitKron 1 (pauli q)).trace.re *
            (roundedSign (w ⬝ᵥ g) * unitNormalize (LY'.mulVec g) q) +
          ∑ p : Fin 3, ∑ q : Fin 3, (P' * twoQubitKron (pauli p) (pauli q)).trace.re *
            (unitNormalize (LX'.mulVec g) p * unitNormalize (LY'.mulVec g) q)) := by
    filter_upwards [hae_LX', hae_LY'] with g hX' hY'
    have hUX : LX.mulVec g = U.mulVec (LX'.mulVec g) := by
      dsimp only [LX']; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU.mul_transpose, Matrix.one_mul]
    have hVY : LY.mulVec g = V.mulVec (LY'.mulVec g) := by
      dsimp only [LY']; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hV.mul_transpose, Matrix.one_mul]
    have hnormX : unitNormalize (gaussX L e.site1 g) = U.mulVec (unitNormalize (LX'.mulVec g)) := by
      change unitNormalize (LX.mulVec g) = _
      rw [hUX]; exact unitNormalize_mulVec_orth hU.1 hX'
    have hnormY : unitNormalize (gaussX L e.site2 g) = V.mulVec (unitNormalize (LY'.mulVec g)) := by
      change unitNormalize (LY.mulVec g) = _
      rw [hVY]; exact unitNormalize_mulVec_orth hV.1 hY'
    have hdirX : roundedDir L e.site1 g = U.mulVec (fun p => roundedSign (w ⬝ᵥ g) * unitNormalize (LX'.mulVec g) p) := by
      funext k
      change roundedSign (w ⬝ᵥ g) * unitNormalize (gaussX L e.site1 g) k = _
      rw [hnormX]; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    have hdirY : roundedDir L e.site2 g = V.mulVec (fun q => roundedSign (w ⬝ᵥ g) * unitNormalize (LY'.mulVec g) q) := by
      funext k
      change roundedSign (w ⬝ᵥ g) * unitNormalize (gaussX L e.site2 g) k = _
      rw [hnormY]; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    let θX' : Fin 3 → ℝ := fun p => roundedSign (w ⬝ᵥ g) * unitNormalize (LX'.mulVec g) p
    let θY' : Fin 3 → ℝ := fun q => roundedSign (w ⬝ᵥ g) * unitNormalize (LY'.mulVec g) q
    have hkron_eq : twoQubitKron (blochMat (roundedDir L e.site1 g)) (blochMat (roundedDir L e.site2 g)) =
        W * pauliState θX' θY' (Matrix.of fun p q => unitNormalize (LX'.mulVec g) p * unitNormalize (LY'.mulVec g) q) * Wᴴ := by
      have h1 : twoQubitKron (blochMat (roundedDir L e.site1 g)) (blochMat (roundedDir L e.site2 g)) =
          pauliState (U.mulVec θX') (V.mulVec θY') (Matrix.of fun p q => U.mulVec θX' p * V.mulVec θY' q) := by
        rw [hdirX, hdirY]
        ext ⟨i1, i2⟩ ⟨j1, j2⟩
        have h1_eq : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i1, i2) (j1, j2) =
            (1 : Matrix (Fin 2) (Fin 2) ℂ) i1 j1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i2 j2 := by
          rw [← twoQubitKron_one_one]; rfl
        simp only [twoQubitKron, blochMat, pauliState, Matrix.smul_apply, Matrix.add_apply,
          Matrix.of_apply, smul_eq_mul, Complex.ofReal_mul, h1_eq, Fin.sum_univ_three]
        ring
      have h2 := pauliState_conj_local_so3 hUq hVq hU_bwd hV_bwd (U.mulVec θX') (V.mulVec θY')
        (Matrix.of fun p q => U.mulVec θX' p * V.mulVec θY' q)
      have hUt : Uᵀ.mulVec (U.mulVec θX') = θX' := by rw [Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec]
      have hVt : Vᵀ.mulVec (V.mulVec θY') = θY' := by rw [Matrix.mulVec_mulVec, hV.1, Matrix.one_mulVec]
      have hUtV : Uᵀ * (Matrix.of fun p q => U.mulVec θX' p * V.mulVec θY' q) * V =
          Matrix.of fun p q => unitNormalize (LX'.mulVec g) p * unitNormalize (LY'.mulVec g) q := by
        ext p q
        calc (Uᵀ * (Matrix.of fun r s => U.mulVec θX' r * V.mulVec θY' s) * V) p q
            = (Uᵀ.mulVec (U.mulVec θX') p) * (Vᵀ.mulVec (V.mulVec θY') q) := by
                simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec,
                  dotProduct, Fin.sum_univ_three]
                ring
          _ = θX' p * θY' q := by rw [hUt, hVt]
          _ = unitNormalize (LX'.mulVec g) p * unitNormalize (LY'.mulVec g) q := by
                dsimp only [θX', θY']
                calc (roundedSign (w ⬝ᵥ g) * unitNormalize (LX'.mulVec g) p) *
                      (roundedSign (w ⬝ᵥ g) * unitNormalize (LY'.mulVec g) q)
                    = (roundedSign (w ⬝ᵥ g) * roundedSign (w ⬝ᵥ g)) *
                        (unitNormalize (LX'.mulVec g) p * unitNormalize (LY'.mulVec g) q) := by ring
                  _ = _ := by rw [roundedSign_mul_self, one_mul]
      dsimp only at h2
      rw [hUt, hVt, hUtV] at h2
      rw [h1, ← h2]
      calc pauliState (U.mulVec θX') (V.mulVec θY') (Matrix.of fun p q => U.mulVec θX' p * V.mulVec θY' q)
          = (W * Wᴴ) * pauliState (U.mulVec θX') (V.mulVec θY') (Matrix.of fun p q => U.mulVec θX' p * V.mulVec θY' q) * (W * Wᴴ) := by
              rw [hW.2, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by dsimp only [W]; simp [Matrix.mul_assoc]
    have htr_red : (embedTwoQubit e.site1 e.site2 e.proj * roundedState L g).trace =
        (P' * pauliState θX' θY' (Matrix.of fun p q => unitNormalize (LX'.mulVec g) p * unitNormalize (LY'.mulVec g) q)).trace := by
      unfold roundedState
      rw [embedTwoQubit_mul_productState_trace e.distinct, hkron_eq]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp only [P', Matrix.mul_assoc]
    rw [htr_red]
    have hexp := twoQubit_trace_pauli_expansion P'
      (pauliState θX' θY' (Matrix.of fun p q => unitNormalize (LX'.mulVec g) p * unitNormalize (LY'.mulVec g) q))
    have hm := pauliState_moments θX' θY' (Matrix.of fun p q => unitNormalize (LX'.mulVec g) p * unitNormalize (LY'.mulVec g) q)
    rw [hm.1] at hexp
    simp_rw [hm.2.1, hm.2.2.1, hm.2.2.2, Matrix.of_apply] at hexp
    have hre := congrArg Complex.re hexp
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num] at hre
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.re_sum,
      mul_zero, sub_zero, mul_one] at hre
    linarith
  -- Integrate `hpoint_ae` term-by-term over `stdGauss m`
  have hint_lin_X : ∀ p : Fin 3, Integrable (fun g : Fin m → ℝ =>
      roundedSign (w ⬝ᵥ g) * unitNormalize (LX'.mulVec g) p) (stdGauss m) := fun p =>
    Integrable.of_bound
      (((roundedSign_measurable.comp (Continuous.measurable (by fun_prop))).mul
        ((measurable_pi_apply p).comp (unitNormalize_measurable.comp (Continuous.measurable (by fun_prop)))))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul, roundedSign_abs, one_mul]; exact unitNormalize_abs_le_one _ p)
  have hint_lin_Y : ∀ q : Fin 3, Integrable (fun g : Fin m → ℝ =>
      roundedSign (w ⬝ᵥ g) * unitNormalize (LY'.mulVec g) q) (stdGauss m) := fun q =>
    Integrable.of_bound
      (((roundedSign_measurable.comp (Continuous.measurable (by fun_prop))).mul
        ((measurable_pi_apply q).comp (unitNormalize_measurable.comp (Continuous.measurable (by fun_prop)))))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul, roundedSign_abs, one_mul]; exact unitNormalize_abs_le_one _ q)
  have hint_quad : ∀ p q : Fin 3, Integrable (fun g : Fin m → ℝ =>
      unitNormalize (LX'.mulVec g) p * unitNormalize (LY'.mulVec g) q) (stdGauss m) := fun p q =>
    Integrable.of_bound
      ((((measurable_pi_apply p).comp (unitNormalize_measurable.comp (Continuous.measurable (by fun_prop)))).mul
        ((measurable_pi_apply q).comp (unitNormalize_measurable.comp (Continuous.measurable (by fun_prop)))))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |unitNormalize (LX'.mulVec g) p| * |unitNormalize (LY'.mulVec g) q|
            ≤ 1 * 1 := mul_le_mul (unitNormalize_abs_le_one _ p) (unitNormalize_abs_le_one _ q) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  have h1_int : Integrable (fun _ : Fin m → ℝ => P'.trace.re) (stdGauss m) := integrable_const _
  have h2_int : Integrable (fun g : Fin m → ℝ =>
      ∑ p : Fin 3, (P' * twoQubitKron (pauli p) 1).trace.re *
        (roundedSign (w ⬝ᵥ g) * unitNormalize (LX'.mulVec g) p)) (stdGauss m) :=
    MeasureTheory.integrable_finsetSum _ fun p _ => (hint_lin_X p).const_mul _
  have h3_int : Integrable (fun g : Fin m → ℝ =>
      ∑ q : Fin 3, (P' * twoQubitKron 1 (pauli q)).trace.re *
        (roundedSign (w ⬝ᵥ g) * unitNormalize (LY'.mulVec g) q)) (stdGauss m) :=
    MeasureTheory.integrable_finsetSum _ fun q _ => (hint_lin_Y q).const_mul _
  have h4_int : Integrable (fun g : Fin m → ℝ =>
      ∑ p : Fin 3, ∑ q : Fin 3, (P' * twoQubitKron (pauli p) (pauli q)).trace.re *
        (unitNormalize (LX'.mulVec g) p * unitNormalize (LY'.mulVec g) q)) (stdGauss m) :=
    MeasureTheory.integrable_finsetSum _ fun p _ =>
      MeasureTheory.integrable_finsetSum _ fun q _ => (hint_quad p q).const_mul _
  have h12_int : Integrable (fun g : Fin m → ℝ =>
      P'.trace.re + ∑ p : Fin 3, (P' * twoQubitKron (pauli p) 1).trace.re *
        (roundedSign (w ⬝ᵥ g) * unitNormalize (LX'.mulVec g) p)) (stdGauss m) := h1_int.add h2_int
  have h123_int : Integrable (fun g : Fin m → ℝ =>
      P'.trace.re + ∑ p : Fin 3, (P' * twoQubitKron (pauli p) 1).trace.re *
        (roundedSign (w ⬝ᵥ g) * unitNormalize (LX'.mulVec g) p) +
      ∑ q : Fin 3, (P' * twoQubitKron 1 (pauli q)).trace.re *
        (roundedSign (w ⬝ᵥ g) * unitNormalize (LY'.mulVec g) q)) (stdGauss m) := h12_int.add h3_int
  unfold expectedEdgeValue
  rw [MeasureTheory.integral_congr_ae hpoint_ae, MeasureTheory.integral_const_mul,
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
  -- Match with `twoQubit_trace_pauli_expansion P' Rstar'`
  have hexp_R := twoQubit_trace_pauli_expansion P'
    (pauliState (hIntegral (∑ k : Fin 3, (a' k) ^ 2) • a')
      (hIntegral (∑ k : Fin 3, (b' k) ^ 2) • b')
      (Matrix.diagonal (qIntegral t)))
  have hRm := pauliState_moments (hIntegral (∑ k : Fin 3, (a' k) ^ 2) • a')
    (hIntegral (∑ k : Fin 3, (b' k) ^ 2) • b')
    (Matrix.diagonal (qIntegral t))
  rw [hRm.1] at hexp_R
  simp_rw [hRm.2.1, hRm.2.2.1, hRm.2.2.2] at hexp_R
  have hre_R := congrArg Complex.re hexp_R
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num] at hre_R
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.re_sum,
    mul_zero, sub_zero, mul_one, Pi.smul_apply, smul_eq_mul] at hre_R
  linarith

end QuantumGaussianRounding



