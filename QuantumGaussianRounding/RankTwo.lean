/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QuantumGaussianRounding.Defs
public import QuantumGaussianRounding.BellSkew
public import QuantumGaussianRounding.SchwingerAnalysis
public import QuantumGaussianRounding.RankOne

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Rank-Two Rounding Bound `B_2 = C_2 = 1 - (1/2) log 2`

Section 7 of draft 4 gives the endpoint values in equation (10) and the joint Pfaffian
bound in equation (12). Section and equation references below follow the proof notes
*Proof of the Gaussian rounding bounds* (`proof.md`).

This module implements Section 4 of the notes in pure-kernel Lean 4.
- Exact single-axis endpoint values Eq `(8)`: `q_0(1) = 1 - log 2` and
  `∑ (2n + 1) a_n = 2 log 2 - 1` via elementary 1D integration and `hIntegral 1 = 1/2`.
- Linear lower bound `q_a(t) ≥ 1 - log 2 - 0.3863 (1 - t_a)` for every `t ∈ [-1, 1]³`.
- Explicit 4-element hypersimplex convex-combination decomposition yielding
  `Tr(P Q) ≥ B_2 - 0.3863 T` (proving the strictly quadratic rank-2 bound immediately).
- Pfaffian/Hodge-dual conjugation under `O(4)` (`pf(Oᵀ A O) = det(O) pf(A)`,
  `Oᵀ (*A) O = det(O) *(Oᵀ A O)`), real symmetric PSD Hadamard inequality,
  real orthogonal 2-block normal form of any rank-2 projector `I - P`, and
  joint estimate Eq `(9)`: `|pf A| * |Tr(P (i *A))| ≤ T / 16`.
- Secant localization via `φ(s) = 8 h'(s) - 16 h(s) + 16 δ` at `e = 0.0064`,
  near-boundary Frobenius/Cauchy-Schwarz bound (including `T = 0`), and
  main sharp general rank-2 theorem `Tr(P (R_* - B_2 ρ)) ≥ 0` for every rank-2 projector `P`
  and every diagonal-correlation two-qubit state `ρ`.
-/

@[expose] public section

namespace QuantumGaussianRounding

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Topology

/-! ## Exact Single-Axis Correlation `q_0(1) = 1 - log 2` and Tangent Lower Bound (Eq `(8)`) -/

/-- Exact positive power-series coefficients of `q_0(t) = ∑' n, q0Coeff n * t^(2n+1)`. -/
noncomputable def q0Coeff (n : ℕ) : ℝ :=
  (8 / Real.pi) * (pochhammer (1 / 2 : ℝ) n / (Nat.factorial n : ℝ)) /
    ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 2)

lemma pochhammer_three_halves_eq (n : ℕ) :
    pochhammer (3 / 2 : ℝ) n = (2 * (n : ℝ) + 1) * pochhammer (1 / 2 : ℝ) n := by
  induction n with
  | zero => simp [pochhammer]
  | succ k ih =>
    rw [pochhammer_succ, pochhammer_succ, ih]; push_cast; ring

lemma q0Coeff_eq_schwinger (n : ℕ) :
    q0Coeff n = cConst * (pochhammer (3 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
      (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2 := by
  unfold q0Coeff cConst
  rw [pochhammer_three_halves_eq n, pochhammer_half_div_five_halves n, div_pow, mul_pow]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hpi, hf, h1, h3]; ring

lemma q0Coeff_pos (n : ℕ) : 0 < q0Coeff n := by
  unfold q0Coeff
  have := Real.pi_pos
  have := pochhammer_pos (a := (1 / 2 : ℝ)) (by norm_num) n
  have : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  positivity

lemma mul_two_add_three_q0Coeff (n : ℕ) :
    (2 * (n : ℝ) + 3) * q0Coeff n = 2 * ((4 / (3 * Real.pi)) * isoCoeff n) := by
  unfold q0Coeff isoCoeff
  have hmu := pochhammer_half_div_five_halves n
  have h5 := (pochhammer_pos (a := (5 / 2 : ℝ)) (by norm_num) n).ne'
  have h12 : pochhammer (1 / 2 : ℝ) n =
      pochhammer (5 / 2 : ℝ) n * (3 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) := by
    rw [← hmu]; field_simp [h5]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  rw [sq, h12]; field_simp [h5, hpi, hf, h1, h3]; ring

lemma summable_q0Coeff_weighted : Summable (fun n : ℕ => (2 * (n : ℝ) + 3) * q0Coeff n) := by
  simp_rw [mul_two_add_three_q0Coeff]
  exact (summable_isoCoeff.mul_left (4 / (3 * Real.pi))).mul_left 2

lemma summable_q0Coeff : Summable q0Coeff := by
  refine Summable.of_nonneg_of_le (fun n => (q0Coeff_pos n).le) (fun n => ?_) summable_q0Coeff_weighted
  have hpos := q0Coeff_pos n
  have h3 : (1 : ℝ) ≤ 2 * (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

lemma summable_q0Coeff_deriv : Summable (fun n : ℕ => (2 * (n : ℝ) + 1) * q0Coeff n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (q0Coeff_pos n).le)
    (fun n => mul_le_mul_of_nonneg_right (by linarith) (q0Coeff_pos n).le)
    summable_q0Coeff_weighted

lemma tsum_q0Coeff_weighted_eq_one : ∑' n : ℕ, (2 * (n : ℝ) + 3) * q0Coeff n = 1 := by
  simp_rw [mul_two_add_three_q0Coeff]
  rw [tsum_mul_left, tsum_mul_left]
  have hh1 := hIntegral_eq_tsum (s := 1) zero_le_one le_rfl
  simp only [one_pow, mul_one] at hh1
  rw [← hh1, hIntegral_one]; norm_num

set_option maxHeartbeats 800000 in
/-- Power-series representation of `q_0(t)` for all `0 ≤ t ≤ 1`. -/
lemma q0Func_eq_tsum {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    q0Func t = ∑' n : ℕ, q0Coeff n * t ^ (2 * n + 1) := by
  unfold q0Func qIntegral
  have h0 : (![t, 0, 0] : Fin 3 → ℝ) 0 = t := rfl
  have h1 : (![t, 0, 0] : Fin 3 → ℝ) 1 = 0 := rfl
  have h2 : (![t, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have hrew : ∫ u in (0 : ℝ)..1, betaDensity u *
      ∫ v in (0 : ℝ)..1, betaDensity v *
        (∏ k : Fin 3, (1 - u * v * ((![t, 0, 0] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
        ((![t, 0, 0] : Fin 3 → ℝ) 0 / (1 - u * v * ((![t, 0, 0] : Fin 3 → ℝ) 0) ^ 2)) =
      t * ∫ u in (0 : ℝ)..1, betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v * t ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul t]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    rw [mul_left_comm t, ← intervalIntegral.integral_const_mul t]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    have hpos : 0 < 1 - u * v * t ^ 2 := one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1.le hv.2.le (by nlinarith)
    rw [Fin.prod_univ_three, h0, h1, h2]
    simp only [sq, mul_zero, sub_zero, Real.one_rpow, mul_one]
    have hpow : (1 - u * v * (t * t)) ^ (-(1 / 2 : ℝ)) / (1 - u * v * (t * t)) =
        (1 - u * v * (t * t)) ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by simpa [sq] using hpos)]
      congr 1; norm_num
    calc betaDensity v * (1 - u * v * (t * t)) ^ (-(1 / 2 : ℝ)) * (t / (1 - u * v * (t * t)))
        = t * (betaDensity v * ((1 - u * v * (t * t)) ^ (-(1 / 2 : ℝ)) / (1 - u * v * (t * t)))) := by ring
      _ = t * (betaDensity v * (1 - u * v * (t * t)) ^ (-(3 / 2 : ℝ))) := by rw [hpow]
  rw [hrew]
  have hsumm_db : Summable (fun j : ℕ =>
      (pochhammer (3 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 * (t ^ 2) ^ j) := by
    have hle : ∀ j : ℕ, (pochhammer (3 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 * (t ^ 2) ^ j ≤
        (1 / cConst) * q0Coeff j := fun j => by
      rw [q0Coeff_eq_schwinger j]
      have hc_pos : 0 < cConst := by unfold cConst; have := Real.pi_pos; positivity
      have hfac_nn : 0 ≤ (pochhammer (3 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
          (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 := by
        have := pochhammer_pos (a := (3 / 2 : ℝ)) (by norm_num) j
        have : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
        positivity
      have ht2_le : (t ^ 2) ^ j ≤ 1 := pow_le_one₀ (sq_nonneg t) (by nlinarith)
      calc (pochhammer (3 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
            (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 * (t ^ 2) ^ j
          ≤ (pochhammer (3 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
              (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 :=
            mul_le_of_le_one_right hfac_nn ht2_le
        _ = (1 / cConst) * (cConst * (pochhammer (3 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
              (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2) := by
            field_simp [hc_pos.ne']
    refine Summable.of_nonneg_of_le (fun j => ?_) hle (summable_q0Coeff.mul_left (1 / cConst))
    have := pochhammer_pos (a := (3 / 2 : ℝ)) (by norm_num) j
    have : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
    positivity
  have hdb := double_beta_inv_rpow_eq_tsum (a := (3 / 2 : ℝ)) (by norm_num) ht0 ht1
    (hsumm_db.congr fun j => by rw [← pow_mul])
  rw [hdb, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [q0Coeff_eq_schwinger n, pow_succ]; ring

/-- Elementary Jordan inequality: `(2 / π) θ ≤ sin θ` on `[0, π / 2]`. -/
lemma two_div_pi_mul_le_sin {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    (2 / Real.pi) * θ ≤ Real.sin θ := by
  let g : ℝ → ℝ := fun x => Real.sin x - (2 / Real.pi) * x
  let g' : ℝ → ℝ := fun x => Real.cos x - 2 / Real.pi
  have hg_d : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x =>
    (Real.hasDerivAt_sin x).sub (by simpa using (hasDerivAt_id x).const_mul (2 / Real.pi))
  have hg0 : g 0 = 0 := by simp [g]
  have hgpi : g (Real.pi / 2) = 0 := by
    dsimp only [g]; rw [Real.sin_pi_div_two]; field_simp [Real.pi_ne_zero]; ring
  have hcos_anti : AntitoneOn g' (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    intro x hx y hy hxy
    dsimp only [g']
    have h := Real.antitoneOn_cos ⟨hx.1, le_trans hx.2 (by linarith [Real.pi_pos])⟩
      ⟨hy.1, le_trans hy.2 (by linarith [Real.pi_pos])⟩ hxy
    linarith
  have h1_gt : 0 < g' 0 := by
    dsimp only [g']; rw [Real.cos_zero]
    have hpi := pi_bounds_d13.1
    rw [sub_pos, div_lt_one Real.pi_pos]; linarith
  have h2_lt : g' (Real.pi / 2) < 0 := by
    dsimp only [g']; rw [Real.cos_pi_div_two, zero_sub, neg_lt_zero]
    exact div_pos (by norm_num) Real.pi_pos
  obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)
    (by fun_prop : ContinuousOn g' (Set.Icc 0 (Real.pi / 2))) ⟨h2_lt.le, h1_gt.le⟩
  have hg_nn : 0 ≤ g θ := by
    rcases le_total θ c with hθc | hcθ
    · have hmono : MonotoneOn g (Set.Icc (0 : ℝ) c) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
          (fun x _ => (hg_d x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_d x).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [(hg_d x).deriv, ← hc_zero]
        exact hcos_anti ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 hc_mem.2⟩ hc_mem
          (interior_subset hx).2
      rw [← hg0]; exact hmono ⟨le_rfl, hc_mem.1⟩ ⟨h0, hθc⟩ h0
    · have hanti : AntitoneOn g (Set.Icc c (Real.pi / 2)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc c (Real.pi / 2))
          (fun x _ => (hg_d x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_d x).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [(hg_d x).deriv, ← hc_zero]
        exact hcos_anti hc_mem ⟨le_trans hc_mem.1 (interior_subset hx).1, (interior_subset hx).2⟩
          (interior_subset hx).1
      rw [← hgpi]; exact hanti ⟨hcθ, h1⟩ ⟨hc_mem.2, le_rfl⟩ h1
  dsimp only [g] at hg_nn; linarith

lemma intervalIntegrable_log_sin :
    IntervalIntegrable (fun θ : ℝ => Real.log (Real.sin θ)) volume 0 (Real.pi / 2) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi2]
  have hrpow_int : IntervalIntegrable (fun θ : ℝ => (2 : ℝ) * θ ^ (-(1 / 2 : ℝ))) volume 0 (Real.pi / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul 2
  have hbound_int : IntegrableOn (fun θ : ℝ => -Real.log (2 / Real.pi) + 2 * θ ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (0 : ℝ) (Real.pi / 2)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hpi2]
    exact intervalIntegrable_const.add hrpow_int
  refine Integrable.mono' hbound_int
    ((Real.measurable_log.comp Real.measurable_sin).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hsin_le1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hjord : (2 / Real.pi) * θ ≤ Real.sin θ := two_div_pi_mul_le_sin hθ.1.le hθ.2.le
  have hlog_le0 : Real.log (Real.sin θ) ≤ 0 := Real.log_nonpos hsin_pos.le hsin_le1
  have h2pi_pos : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hlog_ge : Real.log (2 / Real.pi) + Real.log θ ≤ Real.log (Real.sin θ) := by
    rw [← Real.log_mul h2pi_pos.ne' hθ.1.ne']
    exact Real.log_le_log (mul_pos h2pi_pos hθ.1) hjord
  have hlog_bd : -Real.log θ ≤ 2 * θ ^ (-(1 / 2 : ℝ)) := by
    have hs_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ.1
    have hsq : Real.log θ = 2 * Real.log (Real.sqrt θ) := by
      conv_lhs => rw [← Real.sq_sqrt hθ.1.le]
      rw [Real.log_pow]; norm_num
    have hinv : -Real.log (Real.sqrt θ) = Real.log (1 / Real.sqrt θ) := by
      rw [one_div, Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (div_pos one_pos hs_pos)
    have hrp : 1 / Real.sqrt θ = θ ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hθ.1.le]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonpos hlog_le0]; linarith

/-- Classical Euler integral `∫_0^{π/2} log(sin θ) dθ = -(π/2) log 2` via 10-line symmetry trick. -/
lemma integral_log_sin_zero_pi_div_two :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.log (Real.sin θ) = -(Real.pi / 2) * Real.log 2 := by
  set I := ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.log (Real.sin θ)
  have hint_sin : IntervalIntegrable (fun θ => Real.log (Real.sin θ)) volume 0 (Real.pi / 2) :=
    intervalIntegrable_log_sin
  have hcos_eq : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.log (Real.cos θ) = I := by
    have h := intervalIntegral.integral_comp_sub_left (fun θ => Real.log (Real.sin θ)) (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    simp only [sub_zero, sub_self, Real.sin_pi_div_two_sub] at h
    exact h
  have hint_cos : IntervalIntegrable (fun θ => Real.log (Real.cos θ)) volume 0 (Real.pi / 2) := by
    have h := hint_sin.comp_sub_left (Real.pi / 2)
    simp only [sub_zero, sub_self, Real.sin_pi_div_two_sub] at h
    exact h.symm
  have hsum : 2 * I = ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin (2 * θ)) - Real.log 2) := by
    have hadd : I + I = ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin θ) + Real.log (Real.cos θ)) := by
      calc I + I
          = (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.log (Real.sin θ)) +
            (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.log (Real.cos θ)) := by rw [hcos_eq]
        _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin θ) + Real.log (Real.cos θ)) :=
            (intervalIntegral.integral_add hint_sin hint_cos).symm
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin θ) + Real.log (Real.cos θ)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin (2 * θ)) - Real.log 2) := by
      have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      rw [intervalIntegral.integral_of_le hpi2, intervalIntegral.integral_of_le hpi2,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      rw [← Real.log_mul hs.ne' hc.ne', Real.sin_two_mul,
        show 2 * Real.sin θ * Real.cos θ = 2 * (Real.sin θ * Real.cos θ) by ring,
        Real.log_mul (by norm_num) (mul_pos hs hc).ne']
      ring
    linarith
  have hint_sin2_pi : IntervalIntegrable (fun φ => Real.log (Real.sin φ)) volume (Real.pi / 2) Real.pi := by
    have h := hint_sin.comp_sub_left Real.pi
    simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_sub] at h
    exact h.symm
  have hpi_eq : ∫ φ in (0 : ℝ)..Real.pi, Real.log (Real.sin φ) = 2 * I := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_sin hint_sin2_pi]
    have hright : ∫ φ in (Real.pi / 2)..Real.pi, Real.log (Real.sin φ) = I := by
      have h := intervalIntegral.integral_comp_sub_left (fun φ => Real.log (Real.sin φ)) Real.pi
        (a := Real.pi / 2) (b := Real.pi)
      simp only [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_sub] at h
      exact h
    rw [hright]; ring
  have h2th_eq : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.log (Real.sin (2 * θ)) = I := by
    have h := intervalIntegral.integral_comp_mul_left (fun φ => Real.log (Real.sin φ))
      (a := (0 : ℝ)) (b := Real.pi / 2) (by norm_num : (2 : ℝ) ≠ 0)
    simp only [mul_zero, show 2 * (Real.pi / 2) = Real.pi by ring, smul_eq_mul] at h
    rw [h, hpi_eq]; ring
  have hint_sin2 : IntervalIntegrable (fun θ => Real.log (Real.sin (2 * θ))) volume 0 (Real.pi / 2) := by
    have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi2]
    have hbase := (intervalIntegrable_iff_integrableOn_Ioo_of_le hpi2).mp
      ((hint_sin.add hint_cos).add (intervalIntegrable_const (c := Real.log 2)))
    refine MeasureTheory.IntegrableOn.congr_fun hbase (fun θ hθ => ?_) measurableSet_Ioo
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    rw [Real.sin_two_mul, show 2 * Real.sin θ * Real.cos θ = 2 * (Real.sin θ * Real.cos θ) by ring,
      Real.log_mul (by norm_num) (mul_pos hs hc).ne', Real.log_mul hs.ne' hc.ne']
    ring
  rw [intervalIntegral.integral_sub hint_sin2 intervalIntegrable_const, h2th_eq,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hsum
  linarith

/-- `∫_0^{π/2} θ cot θ dθ = (π/2) log 2` via integration by parts on `[ε, π/2]` and `ε → 0⁺`. -/
lemma integral_mul_cot_zero_pi_div_two :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), θ * Real.cos θ / Real.sin θ = (Real.pi / 2) * Real.log 2 := by
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hint_cot : IntervalIntegrable (fun θ : ℝ => θ * Real.cos θ / Real.sin θ) volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi2.le]
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Real.pi / 2))
      ((continuous_id.mul Real.continuous_cos |>.measurable.div Real.measurable_sin).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    have hjord := two_div_pi_mul_le_sin hθ.1.le hθ.2.le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hθ.1.le hcos_nn) hsin_pos.le),
      div_le_iff₀ hsin_pos]
    calc θ * Real.cos θ ≤ θ * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hθ.1.le
      _ = (Real.pi / 2) * ((2 / Real.pi) * θ) := by field_simp [Real.pi_ne_zero]
      _ ≤ (Real.pi / 2) * Real.sin θ := mul_le_mul_of_nonneg_left hjord hpi2.le
  have hstep : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ∫ θ in ε..(Real.pi / 2), θ * Real.cos θ / Real.sin θ =
        -ε * Real.log (Real.sin ε) - ∫ θ in ε..(Real.pi / 2), Real.log (Real.sin θ) := by
    intro ε hε
    have hd : ∀ θ ∈ Set.uIcc ε (Real.pi / 2),
        HasDerivAt (fun x => x * Real.log (Real.sin x))
          (Real.log (Real.sin θ) + θ * Real.cos θ / Real.sin θ) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le hε.2.le] at hθ
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε.1 hθ.1)
        (by linarith [hθ.2, Real.pi_pos])
      refine ((hasDerivAt_id θ).mul ((Real.hasDerivAt_sin θ).log hsin_pos.ne')).congr_deriv ?_
      dsimp only [id]; ring
    have hint1 : IntervalIntegrable (fun θ => Real.log (Real.sin θ)) volume ε (Real.pi / 2) :=
      intervalIntegrable_log_sin.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, hε.2.le⟩)) (Set.right_mem_uIcc))
    have hint2 : IntervalIntegrable (fun θ => θ * Real.cos θ / Real.sin θ) volume ε (Real.pi / 2) :=
      hint_cot.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, hε.2.le⟩)) (Set.right_mem_uIcc))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2, Real.sin_pi_div_two, Real.log_one, mul_zero,
      zero_sub] at hftc
    linarith
  have htend_lhs : Tendsto (fun ε : ℝ => ∫ θ in ε..(Real.pi / 2), θ * Real.cos θ / Real.sin θ)
      (nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2)))
      (nhds (∫ θ in (0 : ℝ)..(Real.pi / 2), θ * Real.cos θ / Real.sin θ)) := by
    have hcont : ContinuousOn (fun ε : ℝ => ∫ θ in ε..(Real.pi / 2), θ * Real.cos θ / Real.sin θ)
        (Set.Icc 0 (Real.pi / 2)) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hint_cot.symm
        (Set.left_mem_uIcc)
      rw [Set.uIcc_comm, Set.uIcc_of_le hpi2.le] at h
      exact h.neg.congr fun ε _ => by dsimp only [Pi.neg_apply]; rw [intervalIntegral.integral_symm]
    exact (hcont 0 ⟨le_rfl, hpi2.le⟩).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have htend_log : Tendsto (fun ε : ℝ => ∫ θ in ε..(Real.pi / 2), Real.log (Real.sin θ))
      (nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2)))
      (nhds (-(Real.pi / 2) * Real.log 2)) := by
    rw [← integral_log_sin_zero_pi_div_two]
    have hcont : ContinuousOn (fun ε : ℝ => ∫ θ in ε..(Real.pi / 2), Real.log (Real.sin θ))
        (Set.Icc 0 (Real.pi / 2)) := by
      have h := intervalIntegral.continuousOn_primitive_interval' intervalIntegrable_log_sin.symm
        (Set.left_mem_uIcc)
      rw [Set.uIcc_comm, Set.uIcc_of_le hpi2.le] at h
      exact h.neg.congr fun ε _ => by dsimp only [Pi.neg_apply]; rw [intervalIntegral.integral_symm]
    exact (hcont 0 ⟨le_rfl, hpi2.le⟩).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have htend_bdry : Tendsto (fun ε : ℝ => -ε * Real.log (Real.sin ε))
      (nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2))) (nhds 0) := by
    refine squeeze_zero_norm' (a := fun ε : ℝ => ε * (-Real.log (2 / Real.pi)) + 2 * Real.sqrt ε) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])
      have hlog_le0 : Real.log (Real.sin ε) ≤ 0 := Real.log_nonpos hsin_pos.le (Real.sin_le_one ε)
      have hjord := two_div_pi_mul_le_sin hε.1.le hε.2.le
      have h2pi_pos : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
      have hlog_ge : Real.log (2 / Real.pi) + Real.log ε ≤ Real.log (Real.sin ε) := by
        rw [← Real.log_mul h2pi_pos.ne' hε.1.ne']
        exact Real.log_le_log (mul_pos h2pi_pos hε.1) hjord
      have hlog_eps : -Real.log ε ≤ 2 / Real.sqrt ε := by
        have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
        have hsq : Real.log ε = 2 * Real.log (Real.sqrt ε) := by
          conv_lhs => rw [← Real.sq_sqrt hε.1.le]
          rw [Real.log_pow]; norm_num
        have hinv : -Real.log (Real.sqrt ε) = Real.log (1 / Real.sqrt ε) := by
          rw [one_div, Real.log_inv]
        have hle := Real.log_le_sub_one_of_pos (div_pos one_pos hs_pos)
        have h2d : 2 * (1 / Real.sqrt ε) = 2 / Real.sqrt ε := by ring
        linarith
      have hmul_eps : -ε * Real.log ε ≤ 2 * Real.sqrt ε := by
        have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
        have h1 := mul_le_mul_of_nonneg_left hlog_eps hε.1.le
        have h2 : ε * (2 / Real.sqrt ε) = 2 * Real.sqrt ε := by
          have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.1.le
          field_simp [hs_pos.ne']; linarith
        linarith
      have hmul_ge := mul_le_mul_of_nonneg_left hlog_ge hε.1.le
      have hdist_ge : ε * Real.log (2 / Real.pi) + ε * Real.log ε ≤ ε * Real.log (Real.sin ε) := by
        linarith [mul_add ε (Real.log (2 / Real.pi)) (Real.log ε)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hε.1, hlog_le0])]
      linarith
    · have h1 : Tendsto (fun ε : ℝ => ε * (-Real.log (2 / Real.pi)) + 2 * Real.sqrt ε)
          (nhds (0 : ℝ)) (nhds (0 * (-Real.log (2 / Real.pi)) + 2 * Real.sqrt 0)) :=
        (continuous_id.mul continuous_const |>.add (continuous_const.mul Real.continuous_sqrt)).tendsto 0
      simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto (fun ε : ℝ => -ε * Real.log (Real.sin ε) - ∫ θ in ε..(Real.pi / 2), Real.log (Real.sin θ))
      (nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2))) (nhds ((Real.pi / 2) * Real.log 2)) := by
    simpa using htend_bdry.sub htend_log
  have htend_lhs' : Tendsto (fun ε : ℝ => ∫ θ in ε..(Real.pi / 2), θ * Real.cos θ / Real.sin θ)
      (nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2))) (nhds ((Real.pi / 2) * Real.log 2)) :=
    htend_rhs.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hstep ε hε).symm)
  have hne : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 (Real.pi / 2))) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpi2.ne]; exact ⟨le_rfl, hpi2.le⟩)
  exact tendsto_nhds_unique htend_lhs htend_lhs'

/-- Exact value of the 1D arcsin-log integral `∫_0^1 ((2x² - 1) arcsin x + x √(1 - x²)) / (4x) dx = (π/8)(1 - log 2)`. -/
lemma integral_arcsin_sub_div_four_x :
    ∫ x in (0 : ℝ)..1, ((2 * x ^ 2 - 1) * Real.arcsin x + x * Real.sqrt (1 - x ^ 2)) / (4 * x) =
      (Real.pi / 8) * (1 - Real.log 2) := by
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by linarith [Real.pi_pos]
  let g : ℝ → ℝ := fun x => ((2 * x ^ 2 - 1) * Real.arcsin x + x * Real.sqrt (1 - x ^ 2)) / (4 * x)
  have hg_bd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |g x| ≤ 2 := by
    intro x hx
    have h1mx : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hasin_le : Real.arcsin x ≤ (Real.pi / 2) * x := by
      have h := two_div_pi_mul_le_sin (Real.arcsin_nonneg.mpr hx.1.le) (Real.arcsin_le_pi_div_two x)
      rw [Real.sin_arcsin (by linarith [hx.1]) hx.2.le] at h
      have hmul := mul_le_mul_of_nonneg_left h hpi2.le
      have heq : (Real.pi / 2) * (2 / Real.pi * Real.arcsin x) = Real.arcsin x := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hasin_nn : 0 ≤ Real.arcsin x := Real.arcsin_nonneg.mpr hx.1.le
    have hpi_lt : Real.pi < 4 := by linarith [pi_bounds_d13.2]
    have hsq_le : Real.sqrt (1 - x ^ 2) ≤ 1 :=
      calc Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [hx.1])
        _ = 1 := Real.sqrt_one
    dsimp only [g]
    rw [abs_div, abs_of_pos (by linarith [hx.1] : 0 < 4 * x), div_le_iff₀ (by linarith [hx.1])]
    have h1 : |(2 * x ^ 2 - 1) * Real.arcsin x| ≤ 1 * ((Real.pi / 2) * x) := by
      rw [abs_mul, abs_of_nonneg hasin_nn]
      refine mul_le_mul ?_ hasin_le hasin_nn zero_le_one
      rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
    have h2 : |x * Real.sqrt (1 - x ^ 2)| ≤ x := by
      rw [abs_mul, abs_of_pos hx.1, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith
    have htri := abs_add_le ((2 * x ^ 2 - 1) * Real.arcsin x) (x * Real.sqrt (1 - x ^ 2))
    nlinarith [hx.1]
  have hint_g : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (2 : ℝ))) ?_ ?_
    · exact (((continuous_const.mul (continuous_id.pow 2) |>.sub continuous_const).mul Real.continuous_arcsin
        |>.add (continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))))).measurable.div
        (continuous_const.mul continuous_id).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs]; exact hg_bd x hx
  -- Substitution `x = sin θ` on `[ε, π/2]`
  let hθ_fn : ℝ → ℝ := fun θ =>
    (1 / 4 : ℝ) * (2 * θ * Real.sin θ * Real.cos θ - θ * Real.cos θ / Real.sin θ + Real.cos θ ^ 2)
  have hsub : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ∫ x in (Real.sin ε)..1, g x = ∫ θ in ε..(Real.pi / 2), hθ_fn θ := by
    intro ε hε
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (f := Real.sin) (f' := Real.cos) (g := g)
      (a := ε) (b := Real.pi / 2)
      (fun θ _ => Real.hasDerivAt_sin θ)
      Real.continuous_cos.continuousOn
      (by
        refine ContinuousOn.mono ?_ (show Real.sin '' Set.uIcc ε (Real.pi / 2) ⊆ Set.Icc (Real.sin ε) 1 by
          rintro _ ⟨θ, hθ, rfl⟩
          rw [Set.uIcc_of_le hε.2.le] at hθ
          exact ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hε.1, Real.pi_pos]) hθ.2 hθ.1,
            Real.sin_le_one θ⟩)
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le (Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])) hx.1
        dsimp only [g]
        exact (((continuousAt_const.mul (continuousAt_id.pow 2) |>.sub continuousAt_const).mul
          Real.continuous_arcsin.continuousAt |>.add (continuousAt_id.mul
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousAt)).div
          (continuousAt_const.mul continuousAt_id) (by change 4 * x ≠ 0; linarith)).continuousWithinAt)
    rw [Real.sin_pi_div_two] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hε.2.le] at hθ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε.1 hθ.1)
      (by linarith [hθ.2, Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hε.1, hθ.1, Real.pi_pos], hθ.2⟩
    have hasin : Real.arcsin (Real.sin θ) = θ :=
      Real.arcsin_sin (by linarith [hε.1, hθ.1, Real.pi_pos]) hθ.2
    have hsq : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
      rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        Real.sqrt_sq hcos_nn]
    dsimp only [Function.comp_apply, g, hθ_fn]
    rw [hasin, hsq]
    field_simp [hsin_pos.ne']
  -- Evaluate `∫_0^{π/2} hθ_fn`
  have hint_cot : IntervalIntegrable (fun θ : ℝ => θ * Real.cos θ / Real.sin θ) volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi2.le]
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Real.pi / 2))
      ((continuous_id.mul Real.continuous_cos |>.measurable.div Real.measurable_sin).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    have hjord := two_div_pi_mul_le_sin hθ.1.le hθ.2.le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hθ.1.le hcos_nn) hsin_pos.le),
      div_le_iff₀ hsin_pos]
    calc θ * Real.cos θ ≤ θ * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hθ.1.le
      _ = (Real.pi / 2) * ((2 / Real.pi) * θ) := by field_simp [Real.pi_ne_zero]
      _ ≤ (Real.pi / 2) * Real.sin θ := mul_le_mul_of_nonneg_left hjord hpi2.le
  have hint_t1 : IntervalIntegrable (fun θ : ℝ => 2 * θ * Real.sin θ * Real.cos θ) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous fun θ : ℝ => 2 * θ * Real.sin θ * Real.cos θ).intervalIntegrable _ _
  have hint_t3 : IntervalIntegrable (fun θ : ℝ => Real.cos θ ^ 2) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos θ ^ 2).intervalIntegrable _ _
  have hint_hθ : IntervalIntegrable hθ_fn volume 0 (Real.pi / 2) :=
    ((hint_t1.sub hint_cot).add hint_t3).const_mul (1 / 4)
  have hval_t1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * θ * Real.sin θ * Real.cos θ = Real.pi / 4 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x => -x * Real.cos (2 * x) / 2 + Real.sin (2 * x) / 4)
          (2 * θ * Real.sin θ * Real.cos θ) θ := by
      intro θ _
      have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul 2
      have h1 : HasDerivAt (fun x : ℝ => Real.cos (2 * x)) (-Real.sin (2 * θ) * 2) θ :=
        (Real.hasDerivAt_cos (2 * θ)).comp θ h2x
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * θ) * 2) θ :=
        (Real.hasDerivAt_sin (2 * θ)).comp θ h2x
      refine ((((hasDerivAt_id θ).neg.mul h1).div_const 2).add (h2.div_const 4)).congr_deriv ?_
      simp only [Pi.neg_apply, id_eq]; rw [Real.sin_two_mul]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_t1]
    simp [show 2 * (Real.pi / 2) = Real.pi by ring]; ring
  have hval_t3 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 = Real.pi / 4 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x => x / 2 + Real.sin (2 * x) / 4) (Real.cos θ ^ 2) θ := by
      intro θ _
      have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul 2
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * θ) * 2) θ :=
        (Real.hasDerivAt_sin (2 * θ)).comp θ h2x
      refine (((hasDerivAt_id θ).div_const 2).add (h2.div_const 4)).congr_deriv ?_
      rw [Real.cos_two_mul]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_t3]
    simp [show 2 * (Real.pi / 2) = Real.pi by ring]; ring
  have hval_hθ : ∫ θ in (0 : ℝ)..(Real.pi / 2), hθ_fn θ = (Real.pi / 8) * (1 - Real.log 2) := by
    dsimp only [hθ_fn]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hint_t1.sub hint_cot) hint_t3,
      intervalIntegral.integral_sub hint_t1 hint_cot, hval_t1, integral_mul_cot_zero_pi_div_two, hval_t3]
    ring
  -- Let `ε → 0⁺` in `hsub`
  have htend_l : Tendsto (fun ε : ℝ => ∫ x in (Real.sin ε)..1, g x)
      (nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2))) (nhds (∫ x in (0 : ℝ)..1, g x)) := by
    have hcont : ContinuousOn (fun a : ℝ => ∫ x in a..1, g x) (Set.Icc 0 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hint_g.symm Set.left_mem_uIcc
      rw [Set.uIcc_comm, Set.uIcc_of_le zero_le_one] at h
      exact h.neg.congr fun a _ => by dsimp only [Pi.neg_apply]; rw [intervalIntegral.integral_symm]
    have hsin_t : Tendsto Real.sin (nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2))) (nhdsWithin 0 (Set.Icc 0 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [Real.sin_zero] using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with ε hε
            exact ⟨(Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])).le, Real.sin_le_one ε⟩)
    exact (hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hsin_t
  have htend_r : Tendsto (fun ε : ℝ => ∫ θ in ε..(Real.pi / 2), hθ_fn θ)
      (nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2))) (nhds ((Real.pi / 8) * (1 - Real.log 2))) := by
    rw [← hval_hθ]
    have hcont : ContinuousOn (fun ε : ℝ => ∫ θ in ε..(Real.pi / 2), hθ_fn θ) (Set.Icc 0 (Real.pi / 2)) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hint_hθ.symm Set.left_mem_uIcc
      rw [Set.uIcc_comm, Set.uIcc_of_le hpi2.le] at h
      exact h.neg.congr fun ε _ => by dsimp only [Pi.neg_apply]; rw [intervalIntegral.integral_symm]
    exact (hcont 0 ⟨le_rfl, hpi2.le⟩).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have htend_l' : Tendsto (fun ε : ℝ => ∫ x in (Real.sin ε)..1, g x)
      (nhdsWithin 0 (Set.Ioo 0 (Real.pi / 2))) (nhds ((Real.pi / 8) * (1 - Real.log 2))) :=
    htend_r.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hsub ε hε).symm)
  have hne : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 (Real.pi / 2))) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpi2.ne]; exact ⟨le_rfl, hpi2.le⟩)
  exact tendsto_nhds_unique htend_l htend_l'

/-- Helper: term-by-term integration of a uniformly convergent positive power series on `[0, r]`. -/
lemma integral_tsum_pow_series {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (k : ℕ → ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hsumm : Summable (fun n => c n * r ^ (k n))) :
    ∫ t in (0 : ℝ)..r, (∑' n : ℕ, c n * t ^ (k n)) =
      ∑' n : ℕ, c n * r ^ (k n + 1) / ((k n : ℝ) + 1) := by
  have hpart : ∀ N : ℕ, ∫ t in (0 : ℝ)..r, (∑ n ∈ Finset.range N, c n * t ^ (k n)) =
      ∑ n ∈ Finset.range N, c n * r ^ (k n + 1) / ((k n : ℝ) + 1) := by
    intro N
    rw [intervalIntegral.integral_finsetSum fun n _ =>
      (by fun_prop : Continuous fun t : ℝ => c n * t ^ (k n)).intervalIntegrable 0 r]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    ring
  have hsumm_int : Summable (fun n : ℕ => c n * r ^ (k n + 1) / ((k n : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun n => by have := hc n; positivity) (fun n => ?_)
      (hsumm.mul_right r)
    rw [pow_succ, mul_div_assoc]
    have h1 : (1 : ℝ) ≤ (k n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (k n)]
    have hdiv : r / ((k n : ℝ) + 1) ≤ r := div_le_self hr0 h1
    calc c n * (r ^ k n * r / ((k n : ℝ) + 1))
        = (c n * r ^ k n) * (r / ((k n : ℝ) + 1)) := by ring
      _ ≤ (c n * r ^ k n) * r := mul_le_mul_of_nonneg_left hdiv (mul_nonneg (hc n) (pow_nonneg hr0 _))
  have htend_rhs : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..r, ∑ n ∈ Finset.range N, c n * t ^ (k n))
      atTop (nhds (∑' n : ℕ, c n * r ^ (k n + 1) / ((k n : ℝ) + 1))) := by
    simp_rw [hpart]; exact hsumm_int.hasSum.tendsto_sum_nat
  have htend_lhs : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..r, ∑ n ∈ Finset.range N, c n * t ^ (k n))
      atTop (nhds (∫ t in (0 : ℝ)..r, ∑' n : ℕ, c n * t ^ (k n))) := by
    simp_rw [intervalIntegral.integral_of_le hr0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => ∑' n : ℕ, c n * r ^ (k n))
      (fun N => (continuous_finsetSum _ fun n _ =>
        continuous_const.mul (continuous_id.pow (k n))).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun N => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hnn : 0 ≤ ∑ n ∈ Finset.range N, c n * t ^ (k n) :=
        Finset.sum_nonneg fun n _ => mul_nonneg (hc n) (pow_nonneg ht.1.le _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc ∑ n ∈ Finset.range N, c n * t ^ (k n)
          ≤ ∑ n ∈ Finset.range N, c n * r ^ (k n) :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 _) (hc n)
        _ ≤ ∑' n : ℕ, c n * r ^ (k n) :=
            hsumm.sum_le_tsum (Finset.range N) fun n _ => mul_nonneg (hc n) (pow_nonneg hr0 _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hst : Summable (fun n : ℕ => c n * t ^ (k n)) :=
        Summable.of_nonneg_of_le (fun n => mul_nonneg (hc n) (pow_nonneg ht.1.le _))
          (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 _) (hc n)) hsumm
      exact hst.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Equation `(8)` part 1: exact value `q_0(1) = 1 - log 2`. -/
lemma q0Func_one_eq : q0Func 1 = 1 - Real.log 2 := by
  rw [q0Func_eq_tsum zero_le_one le_rfl]
  simp only [one_pow, mul_one]
  let p : ℕ → ℝ := fun n => pochhammer (1 / 2 : ℝ) n / (Nat.factorial n : ℝ)
  have hp_nn : ∀ n, 0 ≤ p n := fun n =>
    div_nonneg (pochhammer_pos (by norm_num) n).le (by exact_mod_cast (Nat.factorial_pos n).le)
  have h1 : ∀ x : ℝ, 0 ≤ x → x < 1 →
      Real.arcsin x = ∑' n : ℕ, (p n / (2 * (n : ℝ) + 1)) * x ^ (2 * n + 1) := by
    intro x hx0 hx1
    have hs := hasSum_pochhammer_inv_rpow (a := (1 / 2 : ℝ)) (by norm_num) (sq_nonneg x) (by nlinarith)
    have hsumm_x : Summable (fun n : ℕ => p n * x ^ (2 * n)) := by
      simpa [p, pow_mul] using hs.summable
    have hint := integral_tsum_pow_series hp_nn (fun n => 2 * n) hx0 hsumm_x
    have hftc : ∫ t in (0 : ℝ)..x, (∑' n : ℕ, p n * t ^ (2 * n)) = Real.arcsin x := by
      have hcongr : ∫ t in (0 : ℝ)..x, (∑' n : ℕ, p n * t ^ (2 * n)) =
          ∫ t in (0 : ℝ)..x, (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hx0] at ht
        have hst := hasSum_pochhammer_inv_rpow (a := (1 / 2 : ℝ)) (by norm_num) (sq_nonneg t) (by nlinarith [ht.1, ht.2, hx1])
        simpa [p, pow_mul] using hst.tsum_eq
      rw [hcongr]
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt Real.arcsin ((1 - t ^ 2) ^ (-(1 / 2 : ℝ))) t := by
        intro t ht
        rw [Set.uIcc_of_le hx0] at ht
        have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have h := Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
        convert h using 1
        rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, one_div]
      have hcont : ContinuousOn (fun t : ℝ => (1 - t ^ 2) ^ (-(1 / 2 : ℝ))) (Set.uIcc 0 x) := by
        intro t ht; rw [Set.uIcc_of_le hx0] at ht
        have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        exact (ContinuousAt.rpow (continuousAt_const.sub (continuousAt_id.pow 2))
          continuousAt_const (Or.inl hpos.ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable),
        Real.arcsin_zero, sub_zero]
    rw [hftc] at hint
    rw [hint]; refine tsum_congr fun n => ?_; push_cast; ring
  have h2 : ∀ x : ℝ, 0 ≤ x → x < 1 →
      ((2 * x ^ 2 - 1) * Real.arcsin x + x * Real.sqrt (1 - x ^ 2)) / 4 =
      ∑' n : ℕ, (p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * x ^ (2 * n + 3) := by
    intro x hx0 hx1
    have hs := hasSum_pochhammer_inv_rpow (a := (1 / 2 : ℝ)) (by norm_num) (sq_nonneg x) (by nlinarith)
    have hsumm_p_x : Summable (fun n : ℕ => p n * x ^ (2 * n)) :=
      hs.summable.congr fun n => by dsimp only [p]; rw [← pow_mul]
    have hsumm_x : Summable (fun n : ℕ => (p n / (2 * (n : ℝ) + 1)) * x ^ (2 * n + 2)) := by
      refine Summable.of_nonneg_of_le (fun n => by have := hp_nn n; positivity) (fun n => ?_) hsumm_p_x
      rw [pow_add, pow_two]
      have h1' : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle1 : x * x ≤ 1 := by nlinarith
      have hdiv : p n / (2 * (n : ℝ) + 1) ≤ p n := div_le_self (hp_nn n) h1'
      calc p n / (2 * (n : ℝ) + 1) * (x ^ (2 * n) * (x * x))
          ≤ p n * (x ^ (2 * n) * 1) :=
            mul_le_mul hdiv (mul_le_mul_of_nonneg_left hle1 (pow_nonneg hx0 _))
              (mul_nonneg (pow_nonneg hx0 _) (mul_nonneg hx0 hx0)) (hp_nn n)
        _ = p n * x ^ (2 * n) := by ring
    have hint := integral_tsum_pow_series (fun n => div_nonneg (hp_nn n) (by positivity))
      (fun n => 2 * n + 2) hx0 hsumm_x
    have hftc : ∫ t in (0 : ℝ)..x, (∑' n : ℕ, (p n / (2 * (n : ℝ) + 1)) * t ^ (2 * n + 2)) =
        ((2 * x ^ 2 - 1) * Real.arcsin x + x * Real.sqrt (1 - x ^ 2)) / 4 := by
      have hcongr : ∫ t in (0 : ℝ)..x, (∑' n : ℕ, (p n / (2 * (n : ℝ) + 1)) * t ^ (2 * n + 2)) =
          ∫ t in (0 : ℝ)..x, t * Real.arcsin t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hx0] at ht
        rw [h1 t ht.1 (lt_of_le_of_lt ht.2 hx1), ← tsum_mul_left]
        refine tsum_congr fun n => ?_; rw [pow_succ]; ring
      rw [hcongr]
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun s => ((2 * s ^ 2 - 1) * Real.arcsin s + s * Real.sqrt (1 - s ^ 2)) / 4)
            (t * Real.arcsin t) t := by
        intro t ht
        rw [Set.uIcc_of_le hx0] at ht
        have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hs_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr hpos
        have ha := Real.hasDerivAt_arcsin (x := t) (by linarith [ht.1]) (by linarith [ht.2])
        have h1d : HasDerivAt (fun s => 2 * s ^ 2 - 1) (4 * t) t := by
          have hsqd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
            simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
          exact ((hsqd.const_mul 2).sub_const 1).congr_deriv (by ring)
        have hsqd : HasDerivAt (fun s => Real.sqrt (1 - s ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t := by
          have hsqd2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
            simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
          have hsub : HasDerivAt (fun s => 1 - s ^ 2) (-(2 * t)) t :=
            (hsqd2.const_sub 1).congr_deriv (by ring)
          have hrp : HasDerivAt (fun s => (1 - s ^ 2) ^ (1 / 2 : ℝ))
              ((1 / 2 : ℝ) * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1) * -(2 * t)) t :=
            HasDerivAt.comp t (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')) hsub
          have hfun : (fun s => Real.sqrt (1 - s ^ 2)) = fun s => (1 - s ^ 2) ^ (1 / 2 : ℝ) :=
            funext fun s => Real.sqrt_eq_rpow _
          rw [hfun]
          refine hrp.congr_deriv ?_
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
          field_simp [hs_pos.ne']
        refine (((h1d.mul ha).add ((hasDerivAt_id t).mul hsqd)).div_const 4).congr_deriv ?_
        dsimp only [id]
        have hsq2 : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 := Real.mul_self_sqrt hpos.le
        field_simp [hs_pos.ne']; nlinarith
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.mul Real.continuous_arcsin).intervalIntegrable 0 x)]
      simp
    rw [hftc] at hint
    rw [hint]; refine tsum_congr fun n => ?_; push_cast; field_simp; ring
  have h3 : ∀ r : ℝ, 0 < r → r < 1 →
      ∫ x in (0 : ℝ)..r, ((2 * x ^ 2 - 1) * Real.arcsin x + x * Real.sqrt (1 - x ^ 2)) / (4 * x) =
      ∑' n : ℕ, (p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 2)) * r ^ (2 * n + 3) := by
    intro r hr0 hr1
    have hs := hasSum_pochhammer_inv_rpow (a := (1 / 2 : ℝ)) (by norm_num) (sq_nonneg r) (by nlinarith)
    have hsumm_p_r : Summable (fun n : ℕ => p n * r ^ (2 * n)) :=
      hs.summable.congr fun n => by dsimp only [p]; rw [← pow_mul]
    have hsumm_r : Summable (fun n : ℕ => (p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * r ^ (2 * n + 2)) := by
      refine Summable.of_nonneg_of_le (fun n => by have := hp_nn n; positivity) (fun n => ?_) hsumm_p_r
      rw [pow_add, pow_two]
      have h1' : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hle1 : r * r ≤ 1 := by nlinarith
      have hdiv : p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) ≤ p n := div_le_self (hp_nn n) h1'
      calc _ ≤ p n * (r ^ (2 * n) * 1) :=
            mul_le_mul hdiv (mul_le_mul_of_nonneg_left hle1 (pow_nonneg hr0.le _))
              (mul_nonneg (pow_nonneg hr0.le _) (mul_nonneg hr0.le hr0.le)) (hp_nn n)
        _ = p n * r ^ (2 * n) := by ring
    have hint := integral_tsum_pow_series (fun n => div_nonneg (hp_nn n) (by positivity))
      (fun n => 2 * n + 2) hr0.le hsumm_r
    have hcongr : ∫ x in (0 : ℝ)..r, (∑' n : ℕ, (p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * x ^ (2 * n + 2)) =
        ∫ x in (0 : ℝ)..r, ((2 * x ^ 2 - 1) * Real.arcsin x + x * Real.sqrt (1 - x ^ 2)) / (4 * x) := by
      rw [intervalIntegral.integral_of_le hr0.le, intervalIntegral.integral_of_le hr0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hx_eq := h2 x hx.1.le (lt_trans hx.2 hr1)
      have hmul : x * (∑' n : ℕ, (p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * x ^ (2 * n + 2)) =
          ((2 * x ^ 2 - 1) * Real.arcsin x + x * Real.sqrt (1 - x ^ 2)) / 4 := by
        rw [← tsum_mul_left, hx_eq]
        refine tsum_congr fun n => ?_; rw [pow_succ]; ring
      rw [eq_div_iff (by linarith [hx.1] : 4 * x ≠ 0)]; linarith
    rw [hcongr] at hint
    rw [hint]; refine tsum_congr fun n => ?_; push_cast; field_simp; ring
  -- Take `r → 1⁻` in `h3`
  let g : ℝ → ℝ := fun x => ((2 * x ^ 2 - 1) * Real.arcsin x + x * Real.sqrt (1 - x ^ 2)) / (4 * x)
  have hint_g : IntervalIntegrable g volume 0 1 := by
    have hpi2 : (0 : ℝ) < Real.pi / 2 := by linarith [Real.pi_pos]
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (2 : ℝ))) ?_ ?_
    · exact (((continuous_const.mul (continuous_id.pow 2) |>.sub continuous_const).mul Real.continuous_arcsin
        |>.add (continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))))).measurable.div
        (continuous_const.mul continuous_id).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hasin_le : Real.arcsin x ≤ (Real.pi / 2) * x := by
        have h := two_div_pi_mul_le_sin (Real.arcsin_nonneg.mpr hx.1.le) (Real.arcsin_le_pi_div_two x)
        rw [Real.sin_arcsin (by linarith [hx.1]) hx.2.le] at h
        have hmul := mul_le_mul_of_nonneg_left h hpi2.le
        have heq : (Real.pi / 2) * (2 / Real.pi * Real.arcsin x) = Real.arcsin x := by
          field_simp [Real.pi_ne_zero]
        linarith
      have hasin_nn : 0 ≤ Real.arcsin x := Real.arcsin_nonneg.mpr hx.1.le
      have hpi_lt : Real.pi < 4 := by linarith [pi_bounds_d13.2]
      have hsq_le : Real.sqrt (1 - x ^ 2) ≤ 1 :=
        calc Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [hx.1])
          _ = 1 := Real.sqrt_one
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hx.1] : 0 < 4 * x),
        div_le_iff₀ (by linarith [hx.1])]
      have h1' : |(2 * x ^ 2 - 1) * Real.arcsin x| ≤ 1 * ((Real.pi / 2) * x) := by
        rw [abs_mul, abs_of_nonneg hasin_nn]
        refine mul_le_mul ?_ hasin_le hasin_nn zero_le_one
        rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
      have h2' : |x * Real.sqrt (1 - x ^ 2)| ≤ x := by
        rw [abs_mul, abs_of_pos hx.1, abs_of_nonneg (Real.sqrt_nonneg _)]; nlinarith
      have htri := abs_add_le ((2 * x ^ 2 - 1) * Real.arcsin x) (x * Real.sqrt (1 - x ^ 2))
      nlinarith [hx.1]
  have htend_l : Tendsto (fun r : ℝ => ∫ x in (0 : ℝ)..r, g x)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds ((Real.pi / 8) * (1 - Real.log 2))) := by
    rw [← integral_arcsin_sub_div_four_x]
    have hcont := intervalIntegral.continuousOn_primitive_interval' hint_g Set.left_mem_uIcc
    rw [Set.uIcc_of_le zero_le_one] at hcont
    exact (hcont 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
  have hsumm_p : Summable (fun n : ℕ => p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 2)) := by
    have heq : (fun n : ℕ => p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 2)) =
        fun n => (Real.pi / 8) * q0Coeff n := by
      funext n; unfold q0Coeff p; field_simp [Real.pi_ne_zero]
    rw [heq]; exact summable_q0Coeff.mul_left _
  have htend_r : Tendsto (fun r : ℝ => ∑' n : ℕ, (p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 2)) * r ^ (2 * n + 3))
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (∑' n : ℕ, p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 2))) := by
    let a : ℕ → ℝ := fun n => p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 2)
    have ha_nn : ∀ n, 0 ≤ a n := fun n => div_nonneg (hp_nn n) (by positivity)
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hpart_t := hsumm_p.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at hpart_t
    obtain ⟨N, hN⟩ := hpart_t (ε / 2) (half_pos hε)
    have htail_lt : ∑' n : ℕ, a (n + N) < ε / 2 := by
      have hsplit := hsumm_p.sum_add_tsum_nat_add N
      have hdist := hN N le_rfl
      have htail_nn : 0 ≤ ∑' n : ℕ, a (n + N) := tsum_nonneg fun n => ha_nn (n + N)
      have hnonpos : ∑ i ∈ Finset.range N, a i - ∑' b : ℕ, a b ≤ 0 := by
        dsimp only [a] at hsplit htail_nn ⊢
        linarith
      rw [Real.dist_eq, abs_of_nonpos hnonpos] at hdist
      dsimp only [a] at hsplit ⊢; linarith
    have hfin_t : Tendsto (fun r : ℝ => ∑ n ∈ Finset.range N, a n * (1 - r ^ (2 * n + 3)))
        (nhds (1 : ℝ)) (nhds 0) := by
      have h : Tendsto (fun r : ℝ => ∑ n ∈ Finset.range N, a n * (1 - r ^ (2 * n + 3)))
          (nhds (1 : ℝ)) (nhds (∑ n ∈ Finset.range N, a n * (1 - (1 : ℝ) ^ (2 * n + 3)))) :=
        tendsto_finsetSum (Finset.range N) fun n _ =>
          ((continuous_const.mul (continuous_const.sub (continuous_id.pow (2 * n + 3)))).tendsto (1 : ℝ))
      simpa [one_pow, sub_self, mul_zero, Finset.sum_const_zero] using h
    rw [Metric.tendsto_nhds_nhds] at hfin_t
    obtain ⟨δ, hδ, hδ_bound⟩ := hfin_t (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun r hr hdist => ?_⟩
    have hsumm_r : Summable (fun n : ℕ => a n * r ^ (2 * n + 3)) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (ha_nn n) (pow_nonneg hr.1.le _))
        (fun n => mul_le_of_le_one_right (ha_nn n) (pow_le_one₀ hr.1.le hr.2.le)) hsumm_p
    have hdiff_eq : (∑' n : ℕ, a n) - (∑' n : ℕ, a n * r ^ (2 * n + 3)) =
        ∑' n : ℕ, a n * (1 - r ^ (2 * n + 3)) := by
      rw [← hsumm_p.tsum_sub hsumm_r]; refine tsum_congr fun n => by ring
    have hsumm_d : Summable (fun n : ℕ => a n * (1 - r ^ (2 * n + 3))) :=
      (hsumm_p.sub hsumm_r).congr fun n => by ring
    have hsplit_d := hsumm_d.sum_add_tsum_nat_add N
    have htail_le : ∑' n : ℕ, a (n + N) * (1 - r ^ (2 * (n + N) + 3)) ≤ ∑' n : ℕ, a (n + N) := by
      refine (hsumm_d.comp_injective (add_left_injective N)).tsum_le_tsum (fun n => ?_)
        (hsumm_p.comp_injective (add_left_injective N))
      exact mul_le_of_le_one_right (ha_nn _) (by linarith [pow_nonneg hr.1.le (2 * (n + N) + 3)])
    have hfin_lt : ∑ n ∈ Finset.range N, a n * (1 - r ^ (2 * n + 3)) < ε / 2 := by
      have hd := hδ_bound hdist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun n _ =>
        mul_nonneg (ha_nn n) (by linarith [pow_le_one₀ hr.1.le hr.2.le (n := 2 * n + 3)]))] at hd
      exact hd
    have hdiff_nn : 0 ≤ ∑' n : ℕ, a n * (1 - r ^ (2 * n + 3)) :=
      tsum_nonneg fun n => mul_nonneg (ha_nn n) (by linarith [pow_le_one₀ hr.1.le hr.2.le (n := 2 * n + 3)])
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  have htend_l' : Tendsto (fun r : ℝ => ∫ x in (0 : ℝ)..r, g x)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (∑' n : ℕ, p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 2))) :=
    htend_r.congr' (by filter_upwards [self_mem_nhdsWithin] with r hr; exact (h3 r hr.1 hr.2).symm)
  have hne : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨zero_le_one, le_rfl⟩)
  have heq_sum := tendsto_nhds_unique htend_l htend_l'
  have hrew : ∑' n : ℕ, q0Coeff n = (8 / Real.pi) * ∑' n : ℕ, p n / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 2) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n => ?_; unfold q0Coeff p; ring
  rw [hrew, ← heq_sum]; field_simp [Real.pi_ne_zero]

/-- Equation `(8)` part 2: `∑' n, (2n + 1) a_n = 2 log 2 - 1` for the formal derivative series of
    `q_0` at `1`. This lemma does not identify the sum with `q_0'(1-)`. -/
lemma tsum_q0Coeff_deriv_eq : ∑' n : ℕ, (2 * (n : ℝ) + 1) * q0Coeff n = 2 * Real.log 2 - 1 := by
  have h1 := tsum_q0Coeff_weighted_eq_one
  have h2 : ∑' n : ℕ, q0Coeff n = 1 - Real.log 2 := by
    have h := q0Func_one_eq
    rw [q0Func_eq_tsum zero_le_one le_rfl] at h
    simpa using h
  have hsplit : ∑' n : ℕ, (2 * (n : ℝ) + 3) * q0Coeff n =
      (∑' n : ℕ, (2 * (n : ℝ) + 1) * q0Coeff n) + 2 * (∑' n : ℕ, q0Coeff n) := by
    rw [← tsum_mul_left, ← summable_q0Coeff_deriv.tsum_add (summable_q0Coeff.mul_left 2)]
    refine tsum_congr fun n => by ring
  linarith

/-- Tangent lower bound on `[0, 1]`: `q_0(t) ≥ (1 - log 2) - (2 log 2 - 1) (1 - t)`. -/
lemma q0Func_tangent_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - Real.log 2) - (2 * Real.log 2 - 1) * (1 - t) ≤ q0Func t := by
  rw [q0Func_eq_tsum ht0 ht1]
  have hsumm_t : Summable (fun n : ℕ => q0Coeff n * t ^ (2 * n + 1)) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (q0Coeff_pos n).le (pow_nonneg ht0 _))
      (fun n => mul_le_of_le_one_right (q0Coeff_pos n).le (pow_le_one₀ ht0 ht1)) summable_q0Coeff
  have hdiff : (1 - Real.log 2) - ∑' n : ℕ, q0Coeff n * t ^ (2 * n + 1) =
      ∑' n : ℕ, q0Coeff n * (1 - t ^ (2 * n + 1)) := by
    have hq1 : ∑' n : ℕ, q0Coeff n = 1 - Real.log 2 := by
      have h := q0Func_one_eq; rw [q0Func_eq_tsum zero_le_one le_rfl] at h; simpa using h
    rw [← hq1, ← summable_q0Coeff.tsum_sub hsumm_t]
    refine tsum_congr fun n => by ring
  have hpow_le : ∀ n : ℕ, 1 - t ^ (2 * n + 1) ≤ (2 * (n : ℝ) + 1) * (1 - t) := by
    intro n
    have htan := pow_ge_tangent_nonneg (k := 2 * n + 1) (by omega) ht0 zero_le_one
    simp only [one_pow, mul_one, Nat.add_sub_cancel] at htan
    push_cast at htan; linarith
  have hle : ∑' n : ℕ, q0Coeff n * (1 - t ^ (2 * n + 1)) ≤
      (1 - t) * ∑' n : ℕ, (2 * (n : ℝ) + 1) * q0Coeff n := by
    rw [← tsum_mul_left]
    refine (summable_q0Coeff.sub hsumm_t |>.congr fun n => by ring).tsum_le_tsum (fun n => ?_)
      (summable_q0Coeff_deriv.mul_left (1 - t))
    have h1 := mul_le_mul_of_nonneg_left (hpow_le n) (q0Coeff_pos n).le
    linarith
  rw [tsum_q0Coeff_deriv_eq] at hle
  linarith

/-- Pointwise comparison `q_0(t_a) ≤ qIntegral t a` whenever `0 ≤ t_a` and `|t_k| ≤ 1`. -/
lemma q0Func_le_qIntegral {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1)
    {a : Fin 3} (ha : 0 ≤ t a) :
    q0Func (t a) ≤ qIntegral t a := by
  have hperm : ∃ σ : Equiv.Perm (Fin 3), σ 0 = a := ⟨Equiv.swap 0 a, Equiv.swap_apply_left 0 a⟩
  obtain ⟨σ, hσ⟩ := hperm
  rw [← hσ, ← qIntegral_perm t σ 0]
  set t' : Fin 3 → ℝ := t ∘ σ
  have ht' : ∀ k : Fin 3, |t' k| ≤ 1 := fun k => ht (σ k)
  have ht'0 : 0 ≤ t' 0 := by simpa [t', hσ] using ha
  have ht'0_le1 : t' 0 ≤ 1 := (abs_le.mp (ht' 0)).2
  have hc_pos : 0 < cConst := by unfold cConst; have := Real.pi_pos; positivity
  unfold q0Func qIntegral
  refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
  have ht_q0 : ∀ k : Fin 3, |(![t' 0, 0, 0] : Fin 3 → ℝ) k| ≤ 1 := fun k => by
    fin_cases k <;> simp [abs_of_nonneg ht'0, ht'0_le1]
  have ho1 := qIntegral_outer_integrable ht_q0 0
  have ho2 := qIntegral_outer_integrable ht' 0
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp ho1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp ho2)
    measurableSet_Ioo fun u hu => ?_
  refine mul_le_mul_of_nonneg_left ?_ (betaDensity_nonneg hu.1.le hu.2.le)
  have hi : ∀ (s : Fin 3 → ℝ), (∀ k, |s k| ≤ 1) →
      IntervalIntegrable (fun v => betaDensity v *
        (∏ k : Fin 3, (1 - u * v * (s k) ^ 2) ^ (-(1 / 2 : ℝ))) *
        (s 0 / (1 - u * v * (s 0) ^ 2))) volume 0 1 := fun s hs => by
    have hrew : (fun v => betaDensity v * (∏ k : Fin 3, (1 - u * v * (s k) ^ 2) ^ (-(1 / 2 : ℝ))) *
        (s 0 / (1 - u * v * (s 0) ^ 2))) =
        fun v => betaDensity v * ((∏ k : Fin 3, (1 - u * v * (s k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (s 0 / (1 - u * v * (s 0) ^ 2))) := by funext v; ring
    rw [hrew]
    refine betaDensity_intervalIntegrable.mul_continuousOn fun v hv => ?_
    rw [Set.uIcc_of_le zero_le_one] at hv
    have hs2 : ∀ k, (s k) ^ 2 ≤ 1 := fun k => by have := abs_le.mp (hs k); nlinarith
    have hpos : ∀ k, 0 < 1 - u * v * (s k) ^ 2 := fun k => one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1 hv.2 (hs2 k)
    have hfac : ∀ k, ContinuousAt (fun z => (1 - u * z * (s k) ^ 2) ^ (-(1 / 2 : ℝ))) v := fun k => by
      have heq : (fun z : ℝ => (1 - u * z * (s k) ^ 2) ^ (-(1 / 2 : ℝ))) =
          fun z : ℝ => (1 - (u * (s k) ^ 2) * z) ^ (-(1 / 2 : ℝ)) := by funext z; ring_nf
      rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith [hpos k])
    have hprod_c : ContinuousAt (fun z => ∏ k : Fin 3, (1 - u * z * (s k) ^ 2) ^ (-(1 / 2 : ℝ))) v := by
      simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
    have hdiv_c : ContinuousAt (fun z => s 0 / (1 - u * z * (s 0) ^ 2)) v :=
      continuousAt_const.div
        (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
        (hpos 0).ne'
    exact (hprod_c.mul hdiv_c).continuousWithinAt
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hi _ ht_q0))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hi _ ht'))
    measurableSet_Ioo fun v hv => ?_
  have hbv := betaDensity_nonneg hv.1.le hv.2.le
  have hpos : ∀ k, 0 < 1 - u * v * (t' k) ^ 2 := fun k =>
    one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1.le hv.2.le (by have := abs_le.mp (ht' k); nlinarith)
  have hge1 : ∀ k : Fin 3, (1 : ℝ) ≤ (1 - u * v * (t' k) ^ 2) ^ (-(1 / 2 : ℝ)) := fun k =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hpos k)
      (by have : 0 ≤ u * v * (t' k) ^ 2 := mul_nonneg (mul_nonneg hu.1.le hv.1.le) (sq_nonneg _); linarith) (by norm_num)
  have hprod_le : ∏ k : Fin 3, (1 - u * v * ((![t' 0, 0, 0] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      ∏ k : Fin 3, (1 - u * v * (t' k) ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    have h0 : (![t' 0, 0, 0] : Fin 3 → ℝ) 0 = t' 0 := rfl
    have h1 : (![t' 0, 0, 0] : Fin 3 → ℝ) 1 = 0 := rfl
    have h2 : (![t' 0, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
    rw [h0, h1, h2]; simp only [sq, mul_zero, sub_zero, Real.one_rpow, mul_one]
    have hpos0 : 0 < 1 - u * v * (t' 0 * t' 0) := by simpa [sq] using hpos 0
    have hfac0_nn : 0 ≤ (1 - u * v * (t' 0 * t' 0)) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hpos0.le _
    have h12 : 1 ≤ (1 - u * v * (t' 1 * t' 1)) ^ (-(1 / 2 : ℝ)) *
        (1 - u * v * (t' 2 * t' 2)) ^ (-(1 / 2 : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (by simpa [sq] using hge1 1) (by simpa [sq] using hge1 2)
    calc (1 - u * v * (t' 0 * t' 0)) ^ (-(1 / 2 : ℝ))
        = (1 - u * v * (t' 0 * t' 0)) ^ (-(1 / 2 : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (1 - u * v * (t' 0 * t' 0)) ^ (-(1 / 2 : ℝ)) *
            ((1 - u * v * (t' 1 * t' 1)) ^ (-(1 / 2 : ℝ)) *
             (1 - u * v * (t' 2 * t' 2)) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h12 hfac0_nn
      _ = _ := by ring
  have h0 : (![t (σ 0), 0, 0] : Fin 3 → ℝ) 0 = t' 0 := rfl
  change (betaDensity v * ∏ k : Fin 3, (1 - u * v * ((![t' 0, 0, 0] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
      (t' 0 / (1 - u * v * (t' 0) ^ 2)) ≤ _
  have hdiv_nn : 0 ≤ t' 0 / (1 - u * v * (t' 0) ^ 2) := div_nonneg ht'0 (hpos 0).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le hbv) hdiv_nn

/-- Global linear lower bound on `[-1, 1]`:
    `qIntegral t a ≥ 1 - log 2 - 0.3863 * (1 - t a)` for all `|t_k| ≤ 1`. -/
lemma qIntegral_rankTwo_lower {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1) (a : Fin 3) :
    (1 - Real.log 2) - (3863 / 10000 : ℝ) * (1 - t a) ≤ qIntegral t a := by
  have hlog := log_two_bounds_d11
  by_cases ha : 0 ≤ t a
  · have h1 := q0Func_le_qIntegral ht ha
    have h2 := q0Func_tangent_lower ha (abs_le.mp (ht a)).2
    have h1mt : 0 ≤ 1 - t a := by linarith [(abs_le.mp (ht a)).2]
    nlinarith
  · push Not at ha
    have hneg : t a / 3 ≤ qIntegral t a := by
      have h3 := qIntegral_ge_third_sub_pos ht a
      rw [max_eq_right ha.le, mul_zero, sub_zero] at h3; linarith
    have hlo : -1 ≤ t a := (abs_le.mp (ht a)).1
    nlinarith

/-! ## Hypersimplex Convex Combination & Diagonal Bound `Tr(P Q) ≥ B_2 - 0.3863 T` -/

/-- Explicit 4-element hypersimplex lemma: if `v ∈ [0, 1]^4` has `∑ v_i = 2` and every
    distinct pair `(i, j)` satisfies `c0 ≤ f i + f j`, then `c0 ≤ ∑ i, v i * f i`. -/
lemma hypersimplex_fin4_pair_lower {v f : Fin 4 → ℝ} {c0 : ℝ}
    (hv0 : ∀ i : Fin 4, 0 ≤ v i) (hv1 : ∀ i : Fin 4, v i ≤ 1)
    (hv_sum : ∑ i : Fin 4, v i = 2)
    (hpair : ∀ i j : Fin 4, i ≠ j → c0 ≤ f i + f j) :
    c0 ≤ ∑ i : Fin 4, v i * f i := by
  -- Sort `v` into nondecreasing order via `Equiv.Perm (Fin 4)`
  have hsort : ∃ σ : Equiv.Perm (Fin 4),
      v (σ 0) ≤ v (σ 1) ∧ v (σ 1) ≤ v (σ 2) ∧ v (σ 2) ≤ v (σ 3) := by
    -- Put the maximum of `v` at index 3, then sort indices 0, 1, 2
    have hmax : ∃ m : Fin 4, ∀ i : Fin 4, v i ≤ v m := by
      rcases le_total (v 0) (v 1) with h01 | h10
      · rcases le_total (v 2) (v 3) with h23 | h32
        · rcases le_total (v 1) (v 3) with h13 | h31
          · exact ⟨3, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
          · exact ⟨1, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
        · rcases le_total (v 1) (v 2) with h12 | h21
          · exact ⟨2, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
          · exact ⟨1, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
      · rcases le_total (v 2) (v 3) with h23 | h32
        · rcases le_total (v 0) (v 3) with h03 | h30
          · exact ⟨3, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
          · exact ⟨0, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
        · rcases le_total (v 0) (v 2) with h02 | h20
          · exact ⟨2, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
          · exact ⟨0, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
    obtain ⟨m, hm⟩ := hmax
    let σ1 : Equiv.Perm (Fin 4) := Equiv.swap m 3
    let v' : Fin 4 → ℝ := v ∘ σ1
    have hv'3 : ∀ i : Fin 4, v' i ≤ v' 3 := fun i => by
      dsimp only [v', Function.comp, σ1]; rw [Equiv.swap_apply_right]; exact hm _
    have hsort3' : ∃ τ : Equiv.Perm (Fin 4),
        τ 3 = 3 ∧ v' (τ 0) ≤ v' (τ 1) ∧ v' (τ 1) ≤ v' (τ 2) := by
      rcases le_total (v' 0) (v' 1) with h01 | h10
      · rcases le_total (v' 1) (v' 2) with h12 | h21
        · exact ⟨1, rfl, h01, h12⟩
        · rcases le_total (v' 0) (v' 2) with h02 | h20
          · let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
            have h0 : τ 0 = 0 := by decide
            have h1 : τ 1 = 2 := by decide
            have h2 : τ 2 = 1 := by decide
            exact ⟨τ, by decide, by rw [h0, h1]; exact h02, by rw [h1, h2]; exact h21⟩
          · let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 2
            have h0 : τ 0 = 2 := by decide
            have h1 : τ 1 = 0 := by decide
            have h2 : τ 2 = 1 := by decide
            exact ⟨τ, by decide, by rw [h0, h1]; exact h20, by rw [h1, h2]; exact h01⟩
      · rcases le_total (v' 0) (v' 2) with h02 | h20
        · let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
          have h0 : τ 0 = 1 := by decide
          have h1 : τ 1 = 0 := by decide
          have h2 : τ 2 = 2 := by decide
          exact ⟨τ, by decide, by rw [h0, h1]; exact h10, by rw [h1, h2]; exact h02⟩
        · rcases le_total (v' 1) (v' 2) with h12 | h21
          · let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
            have h0 : τ 0 = 1 := by decide
            have h1 : τ 1 = 2 := by decide
            have h2 : τ 2 = 0 := by decide
            exact ⟨τ, by decide, by rw [h0, h1]; exact h12, by rw [h1, h2]; exact h20⟩
          · let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
            have h0 : τ 0 = 2 := by decide
            have h1 : τ 1 = 1 := by decide
            have h2 : τ 2 = 0 := by decide
            exact ⟨τ, by decide, by rw [h0, h1]; exact h21, by rw [h1, h2]; exact h10⟩
    obtain ⟨τ, hτ3, h01, h12⟩ := hsort3'
    refine ⟨σ1 * τ, h01, h12, ?_⟩
    change v' (τ 2) ≤ v' (τ 3)
    rw [hτ3]; exact hv'3 (τ 2)
  obtain ⟨σ, h01, h12, h23⟩ := hsort
  set v0 := v (σ 0); set v1 := v (σ 1); set v2 := v (σ 2); set v3 := v (σ 3)
  set f0 := f (σ 0); set f1 := f (σ 1); set f2 := f (σ 2); set f3 := f (σ 3)
  have hv_sum' : v0 + v1 + v2 + v3 = 2 := by
    have h := Equiv.sum_comp σ v
    rw [hv_sum, Fin.sum_univ_four] at h; exact h
  have hsum_eq : ∑ i : Fin 4, v i * f i = v0 * f0 + v1 * f1 + v2 * f2 + v3 * f3 := by
    rw [← Equiv.sum_comp σ (fun i => v i * f i), Fin.sum_univ_four]
  rw [hsum_eq]
  set w03 := v0
  set w12 := 1 - v3
  set w13 := (v1 - v0 + (v3 - v2)) / 2
  set w23 := (v2 - v1 + (v3 - v0)) / 2
  have hw03 : 0 ≤ w03 := hv0 (σ 0)
  have hw12 : 0 ≤ w12 := by dsimp only [w12]; linarith [hv1 (σ 3)]
  have hw13 : 0 ≤ w13 := by dsimp only [w13]; linarith
  have hw23 : 0 ≤ w23 := by dsimp only [w23]; linarith
  have hw_sum : w03 + w12 + w13 + w23 = 1 := by dsimp only [w03, w12, w13, w23]; linarith
  have hcomb : v0 * f0 + v1 * f1 + v2 * f2 + v3 * f3 =
      w03 * (f0 + f3) + w12 * (f1 + f2) + w13 * (f1 + f3) + w23 * (f2 + f3) := by
    dsimp only [w03, w12, w13, w23]
    have hv3_eq : v3 = 2 - v0 - v1 - v2 := by linarith
    rw [hv3_eq]; ring
  rw [hcomb]
  have hp03 : c0 ≤ f0 + f3 := hpair (σ 0) (σ 3) (σ.injective.ne (by decide))
  have hp12 : c0 ≤ f1 + f2 := hpair (σ 1) (σ 2) (σ.injective.ne (by decide))
  have hp13 : c0 ≤ f1 + f3 := hpair (σ 1) (σ 3) (σ.injective.ne (by decide))
  have hp23 : c0 ≤ f2 + f3 := hpair (σ 2) (σ 3) (σ.injective.ne (by decide))
  have hm03 := mul_le_mul_of_nonneg_left hp03 hw03
  have hm12 := mul_le_mul_of_nonneg_left hp12 hw12
  have hm13 := mul_le_mul_of_nonneg_left hp13 hw13
  have hm23 := mul_le_mul_of_nonneg_left hp23 hw23
  have hc0 : c0 = w03 * c0 + w12 * c0 + w13 * c0 + w23 * c0 := by
    calc c0 = (w03 + w12 + w13 + w23) * c0 := by rw [hw_sum, one_mul]
      _ = _ := by ring
  linarith

/-- Any two distinct Bell rows `i ≠ j` agree in one signed Pauli coordinate `k`, so their pair
    masses `(p_i + p_j)` and `(Q_i + Q_j)` satisfy `Q_i + Q_j ≥ B_2 - 0.3863 * (1 - (p_i + p_j))`. -/
lemma bell_pair_mass_lower {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1)
    {i j : Fin 4} (hij : i ≠ j) :
    let p : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * t k) / 4
    let Q : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4
    B2 - (3863 / 10000 : ℝ) * (1 - (p i + p j)) ≤ Q i + Q j := by
  dsimp only
  have hpair_coord : ∃ (a : Fin 3) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) ∧
      ∀ (x : Fin 3 → ℝ),
        (1 + ∑ k : Fin 3, bellSign i k * x k) / 4 + (1 + ∑ k : Fin 3, bellSign j k * x k) / 4 =
        (1 + sgn * x a) / 2 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨2, 1, Or.inl rfl, fun x => by simp [bellSign, Fin.sum_univ_three]; ring⟩
    · exact ⟨0, 1, Or.inl rfl, fun x => by simp [bellSign, Fin.sum_univ_three]; ring⟩
    · exact ⟨1, -1, Or.inr rfl, fun x => by simp [bellSign, Fin.sum_univ_three]; ring⟩
    · exact ⟨2, 1, Or.inl rfl, fun x => by simp [bellSign, Fin.sum_univ_three]; ring⟩
    · exact absurd rfl hij
    · exact ⟨1, 1, Or.inl rfl, fun x => by simp [bellSign, Fin.sum_univ_three]; ring⟩
    · exact ⟨0, -1, Or.inr rfl, fun x => by simp [bellSign, Fin.sum_univ_three]; ring⟩
    · exact ⟨0, 1, Or.inl rfl, fun x => by simp [bellSign, Fin.sum_univ_three]; ring⟩
    · exact ⟨1, 1, Or.inl rfl, fun x => by simp [bellSign, Fin.sum_univ_three]; ring⟩
    · exact absurd rfl hij
    · exact ⟨2, -1, Or.inr rfl, fun x => by simp [bellSign, Fin.sum_univ_three]; ring⟩
    · exact ⟨1, -1, Or.inr rfl, fun x => by simp [bellSign, Fin.sum_univ_three]; ring⟩
    · exact ⟨0, -1, Or.inr rfl, fun x => by simp [bellSign, Fin.sum_univ_three]; ring⟩
    · exact ⟨2, -1, Or.inr rfl, fun x => by simp [bellSign, Fin.sum_univ_three]; ring⟩
    · exact absurd rfl hij
  obtain ⟨a, sgn, hsgn, hsum⟩ := hpair_coord
  rw [hsum t, hsum (qIntegral t)]
  let u : Fin 3 → ℝ := fun k => sgn * t k
  have hu : ∀ k : Fin 3, |u k| ≤ 1 := fun k => by
    dsimp only [u]; rw [abs_mul]; rcases hsgn with h | h <;> simp [h, ht k]
  have hqu : sgn * qIntegral t a = qIntegral u a :=
    (qIntegral_sign_flip t (fun _ => sgn) (fun _ => hsgn) a).symm
  have hlo := qIntegral_rankTwo_lower hu a
  rw [← hqu] at hlo
  dsimp only [u] at hlo
  unfold B2
  linarith

/-- Diagonal pairing bound for ANY rank-2 projector `P` in the Bell basis:
    `∑ P_{ii}.re * Q_i ≥ B_2 - 0.3863 * T`, where `T = ∑ (1 - P_{ii}.re) * p_i`. -/
lemma rankTwo_bell_diag_lower {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1)
    {v : Fin 4 → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1) (hv_sum : ∑ i : Fin 4, v i = 2) :
    let p : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * t k) / 4
    let Q : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4
    let T : ℝ := ∑ i : Fin 4, (1 - v i) * p i
    B2 - (3863 / 10000 : ℝ) * T ≤ ∑ i : Fin 4, v i * Q i := by
  dsimp only
  let p : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * t k) / 4
  let Q : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4
  let f : Fin 4 → ℝ := fun i => Q i - (3863 / 10000 : ℝ) * p i
  have hp_sum1 : ∑ i : Fin 4, p i = 1 := bell_masses_sum_one t
  have hpair : ∀ i j : Fin 4, i ≠ j → B2 - (3863 / 10000 : ℝ) ≤ f i + f j := fun i j hij => by
    have h := bell_pair_mass_lower ht hij
    dsimp only [f, p, Q] at h ⊢; linarith
  have hhyp := hypersimplex_fin4_pair_lower hv0 hv1 hv_sum hpair
  have hexp : ∑ i : Fin 4, v i * f i = (∑ i : Fin 4, v i * Q i) - (3863 / 10000 : ℝ) * ∑ i : Fin 4, v i * p i := by
    dsimp only [f]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hT_eq : ∑ i : Fin 4, (1 - v i) * p i = 1 - ∑ i : Fin 4, v i * p i := by
    have h : ∑ i : Fin 4, (1 - v i) * p i = (∑ i : Fin 4, p i) - ∑ i : Fin 4, v i * p i := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h, hp_sum1]
  rw [hexp] at hhyp
  rw [hT_eq]; linarith

/-! ## Pfaffian / Hodge-Dual Conjugation Under `O(4)` and Real PSD Hadamard Inequality -/

/-- Pfaffian expressed as `(1/8) ∑_{σ ∈ S_4} sign(σ) A_{σ 0, σ 1} A_{σ 2, σ 3}`. -/
lemma pfaffian_eq_perm_sum {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSkew4 A) :
    8 * pfaffian A = ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * A (σ 0) (σ 1) * A (σ 2) (σ 3) := by
  have hanti : ∀ i j : Fin 4, A j i = -A i j := fun i j => by
    have h := congrFun (congrFun hA i) j; simpa using h
  let f : Equiv.Perm (Fin 4) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * A (σ 0) (σ 1) * A (σ 2) (σ 3)
  let s01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let s23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let sp : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hs01 : ∀ g : Equiv.Perm (Fin 4), f (g * s01) = f g := fun g => by
    have hsg : Equiv.Perm.sign s01 = -1 := Equiv.Perm.sign_swap (by decide)
    dsimp only [f]
    rw [map_mul, hsg, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply]
    have h0 : s01 0 = 1 := by decide
    have h1 : s01 1 = 0 := by decide
    have h2 : s01 2 = 2 := by decide
    have h3 : s01 3 = 3 := by decide
    rw [h0, h1, h2, h3, hanti (g 0) (g 1)]
    push_cast; ring
  have hs23 : ∀ g : Equiv.Perm (Fin 4), f (g * s23) = f g := fun g => by
    have hsg : Equiv.Perm.sign s23 = -1 := Equiv.Perm.sign_swap (by decide)
    dsimp only [f]
    rw [map_mul, hsg, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply]
    have h0 : s23 0 = 0 := by decide
    have h1 : s23 1 = 1 := by decide
    have h2 : s23 2 = 3 := by decide
    have h3 : s23 3 = 2 := by decide
    rw [h0, h1, h2, h3, hanti (g 2) (g 3)]
    push_cast; ring
  have hsp : ∀ g : Equiv.Perm (Fin 4), f (g * sp) = f g := fun g => by
    have hsg : Equiv.Perm.sign sp = 1 := by
      dsimp only [sp]; rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      simp
    dsimp only [f]
    rw [map_mul, hsg, mul_one]
    have h0 : (g * sp) 0 = g 2 := by change g (sp 0) = g 2; rw [show sp 0 = 2 by decide]
    have h1 : (g * sp) 1 = g 3 := by change g (sp 1) = g 3; rw [show sp 1 = 3 by decide]
    have h2 : (g * sp) 2 = g 0 := by change g (sp 2) = g 0; rw [show sp 2 = 0 by decide]
    have h3 : (g * sp) 3 = g 1 := by change g (sp 3) = g 1; rw [show sp 3 = 1 by decide]
    rw [h0, h1, h2, h3]; ring
  let block : Equiv.Perm (Fin 4) → List (Equiv.Perm (Fin 4)) := fun g =>
    [g, g * s01, g * s23, g * s01 * s23, g * sp, g * sp * s01, g * sp * s23, g * sp * s01 * s23]
  have hblock : ∀ g : Equiv.Perm (Fin 4), ((block g).map f).sum = 8 * f g := fun g => by
    simp only [block, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hs01, hs23, hsp]
    ring
  let L : List (Equiv.Perm (Fin 4)) :=
    block 1 ++ block (Equiv.swap 1 2) ++ block (Equiv.swap 1 3)
  have hnodup : L.Nodup := by decide
  have hcard : L.toFinset.card = Fintype.card (Equiv.Perm (Fin 4)) := by
    rw [List.toFinset_card_of_nodup hnodup, Fintype.card_perm, Fintype.card_fin]
    rfl
  have htoFinset : L.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hsum : (∑ σ : Equiv.Perm (Fin 4), f σ) = (L.map f).sum := by
    rw [← htoFinset, Finset.sum, List.toFinset_val, hnodup.dedup]
    rfl
  change 8 * pfaffian A = ∑ σ : Equiv.Perm (Fin 4), f σ
  rw [hsum]
  simp only [L, List.map_append, List.sum_append, hblock]
  have hf1 : f 1 = A 0 1 * A 2 3 := by
    dsimp only [f]; simp
  have hf12 : f (Equiv.swap 1 2) = -A 0 2 * A 1 3 := by
    dsimp only [f]
    rw [Equiv.Perm.sign_swap (by decide)]
    have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have h1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
    have h2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
    have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    rw [h0, h1, h2, h3]; push_cast; ring
  have hf13 : f (Equiv.swap 1 3) = A 0 3 * A 1 2 := by
    dsimp only [f]
    rw [Equiv.Perm.sign_swap (by decide)]
    have h0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
    have h1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
    have h2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
    have h3 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
    rw [h0, h1, h2, h3, hanti 1 2]; push_cast; ring
  rw [hf1, hf12, hf13, pfaffian]; ring

/-- Congruence identity for the `4 × 4` Pfaffian: `pfaffian (Oᵀ * A * O) = O.det * pfaffian A`. -/
lemma pfaffian_conj (O A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsSkew4 A) :
    pfaffian (Oᵀ * A * O) = O.det * pfaffian A := by
  have hsk : IsSkew4 (Oᵀ * A * O) := by
    change (Oᵀ * A * O)ᵀ = -(Oᵀ * A * O)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA]
    simp [Matrix.mul_assoc]
  have h8 : 8 * pfaffian (Oᵀ * A * O) = O.det * (8 * pfaffian A) := by
    rw [pfaffian_eq_perm_sum hsk, pfaffian_eq_perm_sum hA, Finset.mul_sum]
    -- Expand `(Oᵀ * A * O)_{σ 0, σ 1} * (Oᵀ * A * O)_{σ 2, σ 3}`
    have hexp : ∀ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Oᵀ * A * O) (σ 0) (σ 1) * (Oᵀ * A * O) (σ 2) (σ 3) =
        ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
          A p.1 p.2.1 * A p.2.2.1 p.2.2.2 *
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * O p.1 (σ 0) * O p.2.1 (σ 1) * O p.2.2.1 (σ 2) * O p.2.2.2 (σ 3)) := by
      intro σ
      have h1 : ∀ a b : Fin 4, (Oᵀ * A * O) a b = ∑ i : Fin 4, ∑ j : Fin 4, O i a * A i j * O j b := fun a b => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [h1 (σ 0) (σ 1), h1 (σ 2) (σ 3)]
      simp only [Fintype.sum_prod_type]
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    -- For each quadruple `(i, j, k, l)`, the inner sum over `σ` is `det (O.submatrix ![i, j, k, l] id)`!
    have hdet_quad : ∀ (i j k l : Fin 4),
        ∑ σ : Equiv.Perm (Fin 4),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * O i (σ 0) * O j (σ 1) * O k (σ 2) * O l (σ 3)) =
        (O.submatrix ![i, j, k, l] id).det := by
      intro i j k l
      rw [← Matrix.det_transpose, Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fin.prod_univ_four]
      have hsub : ∀ r c : Fin 4, (O.submatrix ![i, j, k, l] id)ᵀ c r = O (![i, j, k, l] r) c := fun _ _ => rfl
      have h0 : (![i, j, k, l] : Fin 4 → Fin 4) 0 = i := rfl
      have h1 : (![i, j, k, l] : Fin 4 → Fin 4) 1 = j := rfl
      have h2 : (![i, j, k, l] : Fin 4 → Fin 4) 2 = k := rfl
      have h3 : (![i, j, k, l] : Fin 4 → Fin 4) 3 = l := rfl
      rw [hsub, hsub, hsub, hsub, h0, h1, h2, h3]; ring
    have hpull : ∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        ∑ σ : Equiv.Perm (Fin 4), A p.1 p.2.1 * A p.2.2.1 p.2.2.2 *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * O p.1 (σ 0) * O p.2.1 (σ 1) * O p.2.2.1 (σ 2) * O p.2.2.2 (σ 3)) =
        A p.1 p.2.1 * A p.2.2.1 p.2.2.2 * (O.submatrix ![p.1, p.2.1, p.2.2.1, p.2.2.2] id).det := fun p => by
      rw [← Finset.mul_sum, hdet_quad]
    simp_rw [hpull]
    -- Split the 4-tuple sum into injective tuples (which correspond to `τ : Equiv.Perm (Fin 4)`) and non-injective tuples (`det = 0`)!
    have hnoninj : ∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        ¬Function.Injective (![p.1, p.2.1, p.2.2.1, p.2.2.2] : Fin 4 → Fin 4) →
        (O.submatrix ![p.1, p.2.1, p.2.2.1, p.2.2.2] id).det = 0 := by
      intro p hni
      unfold Function.Injective at hni
      push Not at hni
      obtain ⟨r, s, hrs_eq, hrs_ne⟩ := hni
      exact Matrix.det_zero_of_row_eq hrs_ne (by funext c; simp [hrs_eq])
    have hinj_perm : ∀ τ : Equiv.Perm (Fin 4),
        (O.submatrix ![τ 0, τ 1, τ 2, τ 3] id).det = ((Equiv.Perm.sign τ : ℤ) : ℝ) * O.det := by
      intro τ
      have hfun : (![τ 0, τ 1, τ 2, τ 3] : Fin 4 → Fin 4) = τ := by
        funext r; fin_cases r <;> rfl
      rw [hfun, Matrix.det_permute]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun τ : Equiv.Perm (Fin 4) => (τ 0, τ 1, τ 2, τ 3)))
      (Finset.subset_univ _)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun τ _ => ?_
        dsimp only
        rw [hinj_perm τ]; ring
      · intro τ₁ _ τ₂ _ heq
        apply Equiv.ext
        intro r
        have h0 : τ₁ 0 = τ₂ 0 := congrArg Prod.fst heq
        have h1 : τ₁ 1 = τ₂ 1 := congrArg (fun x => x.2.1) heq
        have h2 : τ₁ 2 = τ₂ 2 := congrArg (fun x => x.2.2.1) heq
        have h3 : τ₁ 3 = τ₂ 3 := congrArg (fun x => x.2.2.2) heq
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by fin_cases r <;> simp) with rfl | rfl | rfl | rfl <;> assumption
    · intro p _ hnotmem
      have hni : ¬Function.Injective (![p.1, p.2.1, p.2.2.1, p.2.2.2] : Fin 4 → Fin 4) := by
        intro hinj
        have hbij := Finite.injective_iff_bijective.mp hinj
        let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective _ hbij
        apply hnotmem
        rw [Finset.mem_image]
        exact ⟨τ, Finset.mem_univ τ, rfl⟩
      rw [hnoninj p hni, mul_zero]
  linarith

/-- Polarization identity: `Tr(B * (*A)) = -2 * (pf(A + B) - pf(A) - pf(B))` for skew `4 × 4` `A, B`. -/
lemma trace_mul_hodgeDual_eq_pfaffian_polar {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsSkew4 A) (hB : IsSkew4 B) :
    (B * hodgeDual A).trace = -2 * (pfaffian (A + B) - pfaffian A - pfaffian B) := by
  have hAd : ∀ i : Fin 4, A i i = 0 := isSkew4_diag_zero hA
  have hBd : ∀ i : Fin 4, B i i = 0 := isSkew4_diag_zero hB
  have hAa : ∀ i j : Fin 4, A j i = -A i j := fun i j => by simpa using congrFun (congrFun hA i) j
  have hBa : ∀ i j : Fin 4, B j i = -B i j := fun i j => by simpa using congrFun (congrFun hB i) j
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
    hodgeDual, pfaffian, hBd,
    hBa 0 1, hBa 0 2, hBa 0 3, hBa 1 2, hBa 1 3, hBa 2 3]
  ring

/-- Equivariance of the 4D Hodge dual under `O ∈ O(4)`:
    `Oᵀ * (*A) * O = O.det • *(Oᵀ * A * O)`. -/
lemma hodgeDual_conj_orth {O A : Matrix (Fin 4) (Fin 4) ℝ}
    (hO : Oᵀ * O = 1) (hA : IsSkew4 A) :
    Oᵀ * hodgeDual A * O = O.det • hodgeDual (Oᵀ * A * O) := by
  have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hdet_sq : O.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hO
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; nlinarith
  have hsk_A' : IsSkew4 (Oᵀ * A * O) := by
    change (Oᵀ * A * O)ᵀ = -(Oᵀ * A * O)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA]
    simp [Matrix.mul_assoc]
  have hsk_L : IsSkew4 (Oᵀ * hodgeDual A * O) := by
    change (Oᵀ * hodgeDual A * O)ᵀ = -(Oᵀ * hodgeDual A * O)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hodgeDual_isSkew A]
    simp [Matrix.mul_assoc]
  have hsk_R : IsSkew4 (O.det • hodgeDual (Oᵀ * A * O)) := by
    change (O.det • hodgeDual (Oᵀ * A * O))ᵀ = -(O.det • hodgeDual (Oᵀ * A * O))
    rw [Matrix.transpose_smul, hodgeDual_isSkew]; simp
  let D := Oᵀ * hodgeDual A * O - O.det • hodgeDual (Oᵀ * A * O)
  have hsk_D : IsSkew4 D := by
    change (Oᵀ * hodgeDual A * O - O.det • hodgeDual (Oᵀ * A * O))ᵀ = -D
    rw [Matrix.transpose_sub, hsk_L, hsk_R]; ext i j; simp [D]; ring
  have htr_zero : ∀ B : Matrix (Fin 4) (Fin 4) ℝ, IsSkew4 B → (B * D).trace = 0 := by
    intro B hB
    have hsk_OBOt : IsSkew4 (O * B * Oᵀ) := by
      change (O * B * Oᵀ)ᵀ = -(O * B * Oᵀ)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB]
      simp [Matrix.mul_assoc]
    have h1 : (B * (Oᵀ * hodgeDual A * O)).trace = ((O * B * Oᵀ) * hodgeDual A).trace := by
      calc (B * (Oᵀ * hodgeDual A * O)).trace
          = ((B * Oᵀ * hodgeDual A) * O).trace := by simp [Matrix.mul_assoc]
        _ = (O * (B * Oᵀ * hodgeDual A)).trace := Matrix.trace_mul_comm _ _
        _ = ((O * B * Oᵀ) * hodgeDual A).trace := by simp [Matrix.mul_assoc]
    have h2 : (B * (O.det • hodgeDual (Oᵀ * A * O))).trace =
        O.det * (B * hodgeDual (Oᵀ * A * O)).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2,
      trace_mul_hodgeDual_eq_pfaffian_polar hA hsk_OBOt,
      trace_mul_hodgeDual_eq_pfaffian_polar hsk_A' hB]
    have hconj1 : pfaffian (Oᵀ * (A + O * B * Oᵀ) * O) = O.det * pfaffian (A + O * B * Oᵀ) :=
      pfaffian_conj O (A + O * B * Oᵀ) (by
        change (A + O * B * Oᵀ)ᵀ = -(A + O * B * Oᵀ)
        rw [Matrix.transpose_add, hA, hsk_OBOt]; abel)
    have hmat_eq : Oᵀ * (A + O * B * Oᵀ) * O = Oᵀ * A * O + B := by
      rw [Matrix.mul_add, Matrix.add_mul]
      have hB_id : Oᵀ * (O * B * Oᵀ) * O = B := by
        calc Oᵀ * (O * B * Oᵀ) * O = (Oᵀ * O) * B * (Oᵀ * O) := by simp [Matrix.mul_assoc]
          _ = B := by rw [hO, Matrix.one_mul, Matrix.mul_one]
      rw [hB_id]
    rw [hmat_eq] at hconj1
    have hconjA := pfaffian_conj O A hA
    have hconjB := pfaffian_conj O (O * B * Oᵀ) hsk_OBOt
    have hB_id : Oᵀ * (O * B * Oᵀ) * O = B := by
      calc Oᵀ * (O * B * Oᵀ) * O = (Oᵀ * O) * B * (Oᵀ * O) := by simp [Matrix.mul_assoc]
        _ = B := by rw [hO, Matrix.one_mul, Matrix.mul_one]
    rw [hB_id] at hconjB
    -- Multiply by `O.det` (`O.det ^ 2 = 1`)
    have hdiff : O.det * (pfaffian (Oᵀ * A * O + B) - pfaffian (Oᵀ * A * O) - pfaffian B) =
        pfaffian (A + O * B * Oᵀ) - pfaffian A - pfaffian (O * B * Oᵀ) := by
      rw [hconj1, hconjA, hconjB]
      calc O.det * (O.det * pfaffian (A + O * B * Oᵀ) - O.det * pfaffian A - O.det * pfaffian (O * B * Oᵀ))
          = O.det ^ 2 * (pfaffian (A + O * B * Oᵀ) - pfaffian A - pfaffian (O * B * Oᵀ)) := by ring
        _ = _ := by rw [hdet_sq, one_mul]
    linarith
  have hDD := htr_zero D hsk_D
  have hfro : (D * D).trace = -(∑ i : Fin 4, ∑ j : Fin 4, (D i j) ^ 2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij : D j i = -D i j := by simpa using congrFun (congrFun hsk_D i) j
    rw [hij]; ring
  have hsum0 : ∑ i : Fin 4, ∑ j : Fin 4, (D i j) ^ 2 = 0 := by linarith
  have hD0 : D = 0 := by
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).mp
      hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hi j (Finset.mem_univ j))
  exact sub_eq_zero.mp hD0

/-- Real symmetric PSD Hadamard inequality for all `n`: `det M ≤ ∏ i, M i i`. -/
lemma real_psd_hadamard : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ),
    M.PosSemidef → M.det ≤ ∏ i : Fin n, M i i := by
  intro n
  induction n with
  | zero =>
    intro M _; simp
  | succ m ih =>
    intro M hM
    have hdiag_nn : ∀ i : Fin (m + 1), 0 ≤ M i i := fun i => by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
    have hsym : Mᵀ = M := by simpa using hM.isHermitian.eq
    by_cases h0 : M 0 0 = 0
    · -- First column is identically zero, so `M.det = 0 ≤ ∏ M i i`
      have hcol0 : ∀ i : Fin (m + 1), M i 0 = 0 := by
        intro i
        by_contra hne
        let t : ℝ := -(M i i + 1) / (2 * M i 0)
        let x : Fin (m + 1) → ℝ := fun k => (if k = 0 then t else 0) + (if k = i then 1 else 0)
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 x
        have hM0i : M 0 i = M i 0 := by have := congrFun (congrFun hsym 0) i; simpa using this.symm
        have hval : star x ⬝ᵥ M.mulVec x = t ^ 2 * M 0 0 + 2 * t * M i 0 + M i i := by
          have hinner : ∀ a : Fin (m + 1),
              ∑ b : Fin (m + 1), M a b * ((if b = 0 then t else 0) + (if b = i then 1 else 0)) =
              M a 0 * t + M a i := fun a => by
            simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          simp only [star_trivial, dotProduct, Matrix.mulVec, x, hinner, add_mul,
            Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hM0i]
          ring
        rw [hval, h0] at hq
        have ht_eq : 2 * t * M i 0 = -(M i i + 1) := by dsimp only [t]; field_simp [hne]
        linarith
      have hdet0 : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hcol0
      rw [hdet0]
      exact Finset.prod_nonneg fun i _ => hdiag_nn i
    · have h0_pos : 0 < M 0 0 := lt_of_le_of_ne (hdiag_nn 0) (Ne.symm h0)
      -- Define the `m × m` Schur complement `S`
      let S : Matrix (Fin m) (Fin m) ℝ :=
        Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0
      have hS_psd : S.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun y => ?_⟩
        · ext i j
          simp only [Matrix.conjTranspose_apply, star_trivial, S, Matrix.of_apply]
          have h1 : M j.succ i.succ = M i.succ j.succ := by
            have := congrFun (congrFun hsym i.succ) j.succ; simpa using this
          have h2 : M j.succ 0 = M 0 j.succ := by
            have := congrFun (congrFun hsym 0) j.succ; simpa using this
          have h3 : M 0 i.succ = M i.succ 0 := by
            have := congrFun (congrFun hsym i.succ) 0; simpa using this
          rw [h1, h2, h3]; ring
        · set c := -(∑ j : Fin m, M 0 j.succ * y j) / M 0 0
          let x : Fin (m + 1) → ℝ := Fin.cons c y
          have hx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 x
          have heq : star y ⬝ᵥ S.mulVec y = star x ⬝ᵥ M.mulVec x := by
            simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, x,
              Fin.cons_zero, Fin.cons_succ, S, Matrix.of_apply]
            have hsym0 : ∀ i : Fin m, M i.succ 0 = M 0 i.succ := fun i => by
              have := congrFun (congrFun hsym 0) i.succ; simpa using this
            set σ := ∑ j : Fin m, M 0 j.succ * y j
            have hc_mul : c * M 0 0 = -σ := by dsimp only [c, σ]; field_simp [h0_pos.ne']
            have h1 : ∑ i : Fin m, y i * ∑ j : Fin m, (M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0) * y j =
                (∑ i : Fin m, y i * ∑ j : Fin m, M i.succ j.succ * y j) - σ ^ 2 / M 0 0 := by
              have hinner : ∀ i : Fin m,
                  ∑ j : Fin m, (M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0) * y j =
                  (∑ j : Fin m, M i.succ j.succ * y j) - (M i.succ 0 / M 0 0) * σ := fun i => by
                simp_rw [sub_mul, Finset.sum_sub_distrib]
                congr 1; dsimp only [σ]; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
              simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
              congr 1
              have h2 : ∑ i : Fin m, y i * ((M i.succ 0 / M 0 0) * σ) =
                  (∑ i : Fin m, M 0 i.succ * y i) * (σ / M 0 0) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by rw [hsym0 i]; ring
              rw [h2]; dsimp only [σ]; ring
            have h2 : ∑ i : Fin m, y i * (M i.succ 0 * c + ∑ j : Fin m, M i.succ j.succ * y j) =
                c * σ + ∑ i : Fin m, y i * ∑ j : Fin m, M i.succ j.succ * y j := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1; dsimp only [σ]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [hsym0 i]; ring
            rw [h1, h2]
            have h3 : c * (M 0 0 * c + σ) + c * σ = -(σ ^ 2 / M 0 0) := by
              dsimp only [c]; field_simp [h0_pos.ne']; ring
            linarith
          rw [heq]; exact hx
      -- Determinant factorization `M.det = M 0 0 * S.det` via block triangular LDU
      have hdet_eq : M.det = M 0 0 * S.det := by
        let e : Fin (m + 1) ≃ Fin 1 ⊕ Fin m :=
          { toFun := fun i => Fin.cases (Sum.inl 0) Sum.inr i
            invFun := Sum.elim (fun _ => 0) Fin.succ
            left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
            right_inv := fun s => by
              rcases s with a | b
              · fin_cases a; rfl
              · simp }
        have hdet_reidx : M.det = (M.submatrix e.symm e.symm).det :=
          (Matrix.det_reindex_self e M).symm
        let L : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
          Matrix.fromBlocks 1 0 (Matrix.of fun i _ => M i.succ 0 / M 0 0) 1
        let U : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
          Matrix.fromBlocks (Matrix.of fun _ _ => M 0 0) (Matrix.of fun _ j => M 0 j.succ) 0 S
        have hLU : L * U = M.submatrix e.symm e.symm := by
          dsimp only [L, U]
          rw [Matrix.fromBlocks_multiply]
          ext a b
          rcases a with a | a <;> rcases b with b | b
          · fin_cases a; fin_cases b; simp [e]
          · fin_cases a; simp [e]
          · fin_cases b; simp [e, Matrix.mul_apply]; field_simp [h0_pos.ne']
          · simp [e, S, Matrix.mul_apply]; ring
        rw [hdet_reidx, ← hLU, Matrix.det_mul,
          Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_one, Matrix.det_one, one_mul, one_mul, Matrix.det_fin_one]
        rfl
      have hS_diag : ∀ i : Fin m, 0 ≤ S i i ∧ S i i ≤ M i.succ i.succ := fun i => by
        have hnn : 0 ≤ S i i := by
          have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS_psd).2 (Pi.single i 1)
          simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
        have hsym0 : M 0 i.succ = M i.succ 0 := by
          have := congrFun (congrFun hsym i.succ) 0; simpa using this
        have hle : S i i ≤ M i.succ i.succ := by
          simp only [S, Matrix.of_apply]; rw [hsym0]
          have : 0 ≤ M i.succ 0 * M i.succ 0 / M 0 0 := div_nonneg (mul_self_nonneg _) h0_pos.le
          linarith
        exact ⟨hnn, hle⟩
      have hih := ih S hS_psd
      have hprod_le_s : ∀ s : Finset (Fin m), ∏ i ∈ s, S i i ≤ ∏ i ∈ s, M i.succ i.succ := fun s =>
        Finset.induction_on s (by simp) fun a s ha ihs => by
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hS_diag a).2 ihs (Finset.prod_nonneg fun i _ => (hS_diag i).1) (hdiag_nn a.succ)
      have hprod_le : ∏ i : Fin m, S i i ≤ ∏ i : Fin m, M i.succ i.succ := hprod_le_s Finset.univ
      rw [hdet_eq, Fin.prod_univ_succ]
      exact mul_le_mul_of_nonneg_left (le_trans hih hprod_le) h0_pos.le

/-! ## Real Orthogonal 2-Block Normal Form for Rank-2 Projectors & Joint Estimate Eq `(9)` -/

set_option maxHeartbeats 400000 in
/-- Any rank-2 orthogonal projector `Q : Matrix (Fin 4) (Fin 4) ℂ` (`Qᴴ = Q, Q² = Q, Tr Q = 2`)
    admits a real orthogonal matrix `O : Matrix (Fin 4) (Fin 4) ℝ` (`Oᵀ O = 1`) block-diagonalizing
    `Q' = Oᵀ Q O` into two `2 × 2` blocks with diagonals `(lam1, 1 - lam1)` and `(lam2, 1 - lam2)`,
    purely imaginary off-diagonals of magnitudes `√(lam1(1 - lam1))`, `√(lam2(1 - lam2))`,
    and zero off-block entries. -/
lemma rankTwo_proj_real_orth_blocks {Q : Matrix (Fin 4) (Fin 4) ℂ}
    (hH : Q.IsHermitian) (hidem : Q * Q = Q) (htr : Q.trace = 2) :
    ∃ (O : Matrix (Fin 4) (Fin 4) ℝ) (lam1 lam2 : ℝ),
      Oᵀ * O = 1 ∧ 0 ≤ lam1 ∧ lam1 ≤ 1 ∧ 0 ≤ lam2 ∧ lam2 ≤ 1 ∧
      let Q' := (O.map Complex.ofReal)ᵀ * Q * (O.map Complex.ofReal)
      Q' 0 0 = (lam1 : ℂ) ∧ Q' 1 1 = ((1 - lam1 : ℝ) : ℂ) ∧
      Q' 2 2 = (lam2 : ℂ) ∧ Q' 3 3 = ((1 - lam2 : ℝ) : ℂ) ∧
      (Q' 0 1).re = 0 ∧ |(Q' 0 1).im| = Real.sqrt (lam1 * (1 - lam1)) ∧
      (Q' 2 3).re = 0 ∧ |(Q' 2 3).im| = Real.sqrt (lam2 * (1 - lam2)) ∧
      Q' 0 2 = 0 ∧ Q' 0 3 = 0 ∧ Q' 1 2 = 0 ∧ Q' 1 3 = 0 := by
  let S : Matrix (Fin 4) (Fin 4) ℝ := Q.map Complex.re
  let B : Matrix (Fin 4) (Fin 4) ℝ := Q.map Complex.im
  have hQ_eq : Q = S.map Complex.ofReal + Complex.I • B.map Complex.ofReal := by
    ext i j; apply Complex.ext <;> simp [S, B]
  have hS_herm : S.IsHermitian := by
    ext i j
    have h := congrFun (congrFun hH.eq i) j
    have hre := congrArg Complex.re h
    simpa [S, Matrix.conjTranspose_apply] using hre
  have hS_sym : Sᵀ = S := by simpa using hS_herm.eq
  have hB_sk : IsSkew4 B := by
    ext i j
    have h := congrFun (congrFun hH.eq i) j
    have him := congrArg Complex.im h
    simp only [B, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him ⊢
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply]
    linarith
  have hS_tr : S.trace = 2 := by
    have h := congrArg Complex.re htr
    simpa [S, Matrix.trace, Matrix.diag] using h
  -- `Q² = Q` splits into `S² - B² = S` and `SB + BS = B`
  have hSB_eq : S * S - B * B = S ∧ S * B + B * S = B := by
    constructor <;> (ext i j; have h := congrFun (congrFun hidem i) j)
    · have hre := congrArg Complex.re h
      simp only [Matrix.sub_apply, Matrix.mul_apply, S, B, Matrix.map_apply,
        Complex.re_sum, Complex.mul_re] at hre ⊢
      rw [← Finset.sum_sub_distrib]; exact hre
    · have him := congrArg Complex.im h
      simp only [Matrix.add_apply, Matrix.mul_apply, S, B, Matrix.map_apply,
        Complex.im_sum, Complex.mul_im] at him ⊢
      rw [← Finset.sum_add_distrib]; refine Eq.trans ?_ him
      refine Finset.sum_congr rfl fun k _ => by ring
  -- Helper: real quadratic form `x ⬝ᵥ S.mulVec x ∈ [0, x ⬝ᵥ x]`
  have hS_quad : ∀ x : Fin 4 → ℝ, 0 ≤ x ⬝ᵥ S.mulVec x ∧ x ⬝ᵥ S.mulVec x ≤ x ⬝ᵥ x := by
    intro x
    let xc : Fin 4 → ℂ := fun i => (x i : ℂ)
    have hQx_eq : (star xc ⬝ᵥ Q.mulVec xc).re = x ⬝ᵥ S.mulVec x := by
      simp [xc, dotProduct, Matrix.mulVec, S, Complex.re_sum]
    have hQ_psd : Q.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hH, fun z => ?_⟩
      have h1 : star z ⬝ᵥ Q.mulVec z = star (Q.mulVec z) ⬝ᵥ Q.mulVec z := by
        calc star z ⬝ᵥ Q.mulVec z = star z ⬝ᵥ (Q * Q).mulVec z := by rw [hidem]
          _ = star z ⬝ᵥ (Qᴴ * Q).mulVec z := by rw [hH.eq]
          _ = star (Q.mulVec z) ⬝ᵥ Q.mulVec z := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
                star_star]
      rw [h1]
      have hre : 0 ≤ (star (Q.mulVec z) ⬝ᵥ Q.mulVec z).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        exact Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (Q.mulVec z i).re, sq_nonneg (Q.mulVec z i).im]
      have him : (star (Q.mulVec z) ⬝ᵥ Q.mulVec z).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        exact Finset.sum_eq_zero fun i _ => by ring
      exact Complex.le_def.mpr ⟨by simpa using hre, by simpa using him.symm⟩
    have hImQ_psd : (1 - Q).PosSemidef := by
      have hH2 : (1 - Q).IsHermitian := by
        change (1 - Q)ᴴ = 1 - Q; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq]
      have hidem2 : (1 - Q) * (1 - Q) = 1 - Q := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hidem]; abel
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hH2, fun z => ?_⟩
      have h1 : star z ⬝ᵥ (1 - Q).mulVec z = star ((1 - Q).mulVec z) ⬝ᵥ (1 - Q).mulVec z := by
        calc star z ⬝ᵥ (1 - Q).mulVec z = star z ⬝ᵥ ((1 - Q) * (1 - Q)).mulVec z := by rw [hidem2]
          _ = star z ⬝ᵥ ((1 - Q)ᴴ * (1 - Q)).mulVec z := by rw [hH2.eq]
          _ = star ((1 - Q).mulVec z) ⬝ᵥ (1 - Q).mulVec z := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
                star_star]
      rw [h1]
      have hre : 0 ≤ (star ((1 - Q).mulVec z) ⬝ᵥ (1 - Q).mulVec z).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        exact Finset.sum_nonneg fun i _ => by
          nlinarith [sq_nonneg ((1 - Q).mulVec z i).re, sq_nonneg ((1 - Q).mulVec z i).im]
      have him : (star ((1 - Q).mulVec z) ⬝ᵥ (1 - Q).mulVec z).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        exact Finset.sum_eq_zero fun i _ => by ring
      exact Complex.le_def.mpr ⟨by simpa using hre, by simpa using him.symm⟩
    have h1 := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ_psd).2 xc)).1
    have h2 := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hImQ_psd).2 xc)).1
    rw [hQx_eq] at h1
    have h2_eq : (star xc ⬝ᵥ (1 - Q).mulVec xc).re = x ⬝ᵥ x - x ⬝ᵥ S.mulVec x := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, hQx_eq]
      congr 1; simp [xc, dotProduct, Complex.re_sum]
    rw [h2_eq] at h2
    simp only [Complex.zero_re] at h1 h2
    exact ⟨h1, by linarith⟩
  -- Helper: given an orthonormal 4-tuple `(u 0, u 1, u 2, u 3)` forming columns of `O`,
  -- read off `(Oᵀ M O) i j = u i ⬝ᵥ M.mulVec (u j)`.
  have hcol_entry : ∀ (u : Fin 4 → Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4),
      ((Matrix.of fun r c => u c r)ᵀ * M * (Matrix.of fun r c => u c r)) i j =
        u i ⬝ᵥ M.mulVec (u j) := fun u M i j => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  have hcol_orth : ∀ (u : Fin 4 → Fin 4 → ℝ),
      (∀ i j : Fin 4, u i ⬝ᵥ u j = if i = j then 1 else 0) →
      (Matrix.of fun r c => u c r)ᵀ * (Matrix.of fun r c => u c r) = 1 := fun u horth => by
    ext i j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct, Matrix.one_apply]
      using horth i j
  have hQ'_entry : ∀ (O : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4),
      ((O.map Complex.ofReal)ᵀ * Q * (O.map Complex.ofReal)) i j =
        (((Oᵀ * S * O) i j : ℝ) : ℂ) + Complex.I * (((Oᵀ * B * O) i j : ℝ) : ℂ) := by
    intro O i j
    rw [hQ_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h1 : (O.map Complex.ofReal)ᵀ * S.map Complex.ofReal * O.map Complex.ofReal =
        (Oᵀ * S * O).map Complex.ofReal := by
      ext a b; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    have h2 : (O.map Complex.ofReal)ᵀ * B.map Complex.ofReal * O.map Complex.ofReal =
        (Oᵀ * B * O).map Complex.ofReal := by
      ext a b; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [h1, h2]; simp
  -- Diagonalize `S` via `hS_herm.eigenvectorBasis`
  let eb := hS_herm.eigenvectorBasis
  let e : Fin 4 → Fin 4 → ℝ := fun i r => (eb i).ofLp r
  let μ : Fin 4 → ℝ := hS_herm.eigenvalues
  have he_orth : ∀ i j : Fin 4, e i ⬝ᵥ e j = if i = j then 1 else 0 := fun i j => by
    have h := eb.orthonormal.1
    by_cases hij : i = j
    · subst hij
      have h1 := eb.orthonormal.1 i
      have h2 : ‖eb i‖ ^ 2 = e i ⬝ᵥ e i := by
        rw [EuclideanSpace.norm_sq_eq]; simp [e, dotProduct, sq]
      rw [h1, one_pow] at h2; simp [h2.symm]
    · have h1 := eb.orthonormal.2 hij
      have h2 : inner ℝ (eb i) (eb j) = e i ⬝ᵥ e j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e, dotProduct, mul_comm]
      rw [← h2, h1]; simp [hij]
  have he_eig : ∀ i : Fin 4, S.mulVec (e i) = μ i • e i := fun i => by
    have h := hS_herm.mulVec_eigenvectorBasis i
    exact h
  have hμ_bounds : ∀ i : Fin 4, 0 ≤ μ i ∧ μ i ≤ 1 := fun i => by
    have hq := hS_quad (e i)
    rw [he_eig i, dotProduct_smul, smul_eq_mul, he_orth i i] at hq
    simpa using hq
  have hμ_sum : ∑ i : Fin 4, μ i = 2 := by
    have h := hS_herm.trace_eq_sum_eigenvalues
    rw [hS_tr] at h; exact h.symm
  -- Split: either some `μ i₀ ∈ (0, 1)`, or all `μ i ∈ {0, 1}`!
  by_cases hmid : ∃ i₀ : Fin 4, 0 < μ i₀ ∧ μ i₀ < 1
  · obtain ⟨i₀, hμ0, hμ1⟩ := hmid
    set lam1 := μ i₀
    set u0 : Fin 4 → ℝ := e i₀
    set m1 := Real.sqrt (lam1 * (1 - lam1))
    have hm1_pos : 0 < m1 := Real.sqrt_pos.mpr (mul_pos hμ0 (by linarith))
    have hm1_sq : m1 ^ 2 = lam1 * (1 - lam1) := Real.sq_sqrt (mul_pos hμ0 (by linarith)).le
    set u1 : Fin 4 → ℝ := (1 / m1) • B.mulVec u0
    have hSu0 : S.mulVec u0 = lam1 • u0 := he_eig i₀
    have hu0_norm : u0 ⬝ᵥ u0 = 1 := by simpa using he_orth i₀ i₀
    have hB_skew_dot : ∀ x y : Fin 4 → ℝ, x ⬝ᵥ B.mulVec y = -(y ⬝ᵥ B.mulVec x) := fun x y => by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : B j i = -B i j := by simpa using congrFun (congrFun hB_sk i) j
      rw [hji]; ring
    have hB_sq_u0 : B.mulVec (B.mulVec u0) = -(lam1 * (1 - lam1)) • u0 := by
      have h1 : (S * S - B * B).mulVec u0 = S.mulVec u0 := by rw [hSB_eq.1]
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hSu0, Matrix.mulVec_smul, hSu0, smul_smul] at h1
      funext r
      have hr := congrFun h1 r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢; linarith
    have hu1_norm : u1 ⬝ᵥ u1 = 1 := by
      dsimp only [u1]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hB_skew_dot (B.mulVec u0) u0, hB_sq_u0, dotProduct_smul, smul_eq_mul, hu0_norm]
      field_simp [hm1_pos.ne']; linarith
    have hu01_orth : u0 ⬝ᵥ u1 = 0 := by
      dsimp only [u1]; rw [dotProduct_smul, smul_eq_mul]
      have h0 := hB_skew_dot u0 u0
      have : u0 ⬝ᵥ B.mulVec u0 = 0 := by linarith
      rw [this, mul_zero]
    have hSu1 : S.mulVec u1 = (1 - lam1) • u1 := by
      have h1 : (S * B + B * S).mulVec u0 = B.mulVec u0 := by rw [hSB_eq.2]
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hSu0, Matrix.mulVec_smul] at h1
      dsimp only [u1]; rw [Matrix.mulVec_smul]
      funext r; have hr := congrFun h1 r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
      have hSB_r : S.mulVec (B.mulVec u0) r = (1 - lam1) * B.mulVec u0 r := by linarith
      rw [hSB_r]; ring
    have hBu0 : B.mulVec u0 = m1 • u1 := by
      dsimp only [u1]; rw [smul_smul]; field_simp [hm1_pos.ne']; simp
    have hBu1 : B.mulVec u1 = (-m1) • u0 := by
      dsimp only [u1]; rw [Matrix.mulVec_smul, hB_sq_u0, smul_smul]
      congr 1; field_simp [hm1_pos.ne']; linarith
    -- Build orthonormal basis `{v0, v1}` of `{u0, u1}⊥` as the `1`-eigenvectors of `projP = I - u0 u0ᵀ - u1 u1ᵀ`!
    let projP : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun r c => (if r = c then 1 else 0) - u0 r * u0 c - u1 r * u1 c
    have hprojP_herm : projP.IsHermitian := by
      ext r c; simp only [Matrix.conjTranspose_apply, star_trivial, projP, Matrix.of_apply, eq_comm]
      ring
    have hprojP_mulVec : ∀ x : Fin 4 → ℝ, projP.mulVec x = x - (u0 ⬝ᵥ x) • u0 - (u1 ⬝ᵥ x) • u1 := fun x => by
      ext r
      simp only [Matrix.mulVec, dotProduct, projP, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      have h0 : ∑ c : Fin 4, u0 r * u0 c * x c = (∑ c : Fin 4, u0 c * x c) * u0 r := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
      have h1 : ∑ c : Fin 4, u1 r * u1 c * x c = (∑ c : Fin 4, u1 c * x c) * u1 r := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [h0, h1]
    have hprojP_idem : projP * projP = projP := by
      ext r c
      have hcol : ∀ j : Fin 4, projP.mulVec (projP.mulVec (Pi.single j 1)) = projP.mulVec (Pi.single j 1) := by
        intro j
        set y := projP.mulVec (Pi.single j 1)
        have hy0 : u0 ⬝ᵥ y = 0 := by
          dsimp only [y]; rw [hprojP_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
            dotProduct_smul, smul_eq_mul, smul_eq_mul, hu0_norm, hu01_orth]; ring
        have hy1 : u1 ⬝ᵥ y = 0 := by
          dsimp only [y]; rw [hprojP_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
            dotProduct_smul, smul_eq_mul, smul_eq_mul, hu1_norm, dotProduct_comm u1 u0, hu01_orth]; ring
        rw [hprojP_mulVec, hy0, hy1, zero_smul, zero_smul, sub_zero, sub_zero]
      have hc := congrFun (hcol c) r
      have hlhs : projP.mulVec (projP.mulVec (Pi.single c 1)) r = (projP * projP) r c := by
        rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hrhs : projP.mulVec (Pi.single c 1) r = projP r c := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hlhs, hrhs] at hc; exact hc
    have hprojP_tr : projP.trace = 2 := by
      simp only [Matrix.trace, Matrix.diag, projP, Matrix.of_apply, ↓reduceIte,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h0 : ∑ r : Fin 4, u0 r * u0 r = 1 := hu0_norm
      have h1 : ∑ r : Fin 4, u1 r * u1 r = 1 := hu1_norm
      rw [h0, h1]; norm_num
    let pb := hprojP_herm.eigenvectorBasis
    let pe : Fin 4 → Fin 4 → ℝ := fun i r => (pb i).ofLp r
    let pμ : Fin 4 → ℝ := hprojP_herm.eigenvalues
    have hpe_orth : ∀ i j : Fin 4, pe i ⬝ᵥ pe j = if i = j then 1 else 0 := fun i j => by
      by_cases hij : i = j
      · subst hij
        have h1 := pb.orthonormal.1 i
        have h2 : ‖pb i‖ ^ 2 = pe i ⬝ᵥ pe i := by
          rw [EuclideanSpace.norm_sq_eq]; simp [pe, dotProduct, sq]
        rw [h1, one_pow] at h2; simp [h2.symm]
      · have h1 := pb.orthonormal.2 hij
        have h2 : inner ℝ (pb i) (pb j) = pe i ⬝ᵥ pe j := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [pe, dotProduct, mul_comm]
        rw [← h2, h1]; simp [hij]
    have hpe_eig : ∀ i : Fin 4, projP.mulVec (pe i) = pμ i • pe i := hprojP_herm.mulVec_eigenvectorBasis
    have hpμ_01 : ∀ i : Fin 4, pμ i = 0 ∨ pμ i = 1 := fun i => by
      have h1 : (projP * projP).mulVec (pe i) = projP.mulVec (pe i) := by rw [hprojP_idem]
      rw [← Matrix.mulVec_mulVec, hpe_eig i, Matrix.mulVec_smul, hpe_eig i, smul_smul] at h1
      have hdot := congrArg (fun v => pe i ⬝ᵥ v) h1
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hpe_orth i i] at hdot
      simp only [↓reduceIte, mul_one] at hdot
      have hfac : pμ i * (pμ i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hpμ_sum : ∑ i : Fin 4, pμ i = 2 := by
      have h := hprojP_herm.trace_eq_sum_eigenvalues; rw [hprojP_tr] at h; exact h.symm
    have hex_two : ∃ a b : Fin 4, a ≠ b ∧ pμ a = 1 ∧ pμ b = 1 := by
      rcases hpμ_01 0 with h0 | h0 <;> rcases hpμ_01 1 with h1 | h1 <;>
        rcases hpμ_01 2 with h2 | h2 <;> rcases hpμ_01 3 with h3 | h3 <;>
        simp only [Fin.sum_univ_four, h0, h1, h2, h3] at hpμ_sum
      all_goals first
        | linarith
        | exact ⟨0, 1, by decide, h0, h1⟩
        | exact ⟨0, 2, by decide, h0, h2⟩
        | exact ⟨0, 3, by decide, h0, h3⟩
        | exact ⟨1, 2, by decide, h1, h2⟩
        | exact ⟨1, 3, by decide, h1, h3⟩
        | exact ⟨2, 3, by decide, h2, h3⟩
    obtain ⟨ka, kb, hkab, hpa, hpb⟩ := hex_two
    set v0 := pe ka
    set v1 := pe kb
    have hv0_norm : v0 ⬝ᵥ v0 = 1 := by simpa using hpe_orth ka ka
    have hv1_norm : v1 ⬝ᵥ v1 = 1 := by simpa using hpe_orth kb kb
    have hv01_orth : v0 ⬝ᵥ v1 = 0 := by simpa [hkab] using hpe_orth ka kb
    have hv_orth_u : ∀ w : Fin 4 → ℝ, projP.mulVec w = w → u0 ⬝ᵥ w = 0 ∧ u1 ⬝ᵥ w = 0 := fun w hw => by
      constructor
      · have h := congrArg (fun z => u0 ⬝ᵥ z) hw
        rw [hprojP_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, hu0_norm, hu01_orth] at h; linarith
      · have h := congrArg (fun z => u1 ⬝ᵥ z) hw
        rw [hprojP_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, hu1_norm, dotProduct_comm u1 u0, hu01_orth] at h; linarith
    have hv0_u := hv_orth_u v0 (by rw [hpe_eig ka, hpa, one_smul])
    have hv1_u := hv_orth_u v1 (by rw [hpe_eig kb, hpb, one_smul])
    -- Diagonalize the `2 × 2` real symmetric restriction `M` of `S` onto `span{v0, v1}`
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      !![v0 ⬝ᵥ S.mulVec v0, v0 ⬝ᵥ S.mulVec v1; v1 ⬝ᵥ S.mulVec v0, v1 ⬝ᵥ S.mulVec v1]
    have hS_sym_dot : ∀ x y : Fin 4 → ℝ, x ⬝ᵥ S.mulVec y = y ⬝ᵥ S.mulVec x := fun x y => by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : S j i = S i j := by simpa using congrFun (congrFun hS_sym i) j
      rw [hji]; ring
    have hM_herm : M.IsHermitian := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [M, Matrix.conjTranspose_apply]
      · exact hS_sym_dot v1 v0
      · exact hS_sym_dot v0 v1
    let mb := hM_herm.eigenvectorBasis
    let c0 : Fin 2 → ℝ := fun r => (mb 0).ofLp r
    let c1 : Fin 2 → ℝ := fun r => (mb 1).ofLp r
    have hc_orth : c0 ⬝ᵥ c0 = 1 ∧ c1 ⬝ᵥ c1 = 1 ∧ c0 ⬝ᵥ c1 = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · have h1 := mb.orthonormal.1 0
        have h2 : ‖mb 0‖ ^ 2 = c0 ⬝ᵥ c0 := by rw [EuclideanSpace.norm_sq_eq]; simp [c0, dotProduct, sq]
        rw [h1, one_pow] at h2; exact h2.symm
      · have h1 := mb.orthonormal.1 1
        have h2 : ‖mb 1‖ ^ 2 = c1 ⬝ᵥ c1 := by rw [EuclideanSpace.norm_sq_eq]; simp [c1, dotProduct, sq]
        rw [h1, one_pow] at h2; exact h2.symm
      · have h1 := mb.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
        have h2 : inner ℝ (mb 0) (mb 1) = c0 ⬝ᵥ c1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [c0, c1, dotProduct, mul_comm]
        rw [← h2, h1]
    set u2 : Fin 4 → ℝ := c0 0 • v0 + c0 1 • v1
    set u3 : Fin 4 → ℝ := c1 0 • v0 + c1 1 • v1
    let u : Fin 4 → Fin 4 → ℝ := ![u0, u1, u2, u3]
    have hu_orth : ∀ i j : Fin 4, u i ⬝ᵥ u j = if i = j then 1 else 0 := by
      have hu02 : u0 ⬝ᵥ u2 = 0 := by simp [u2, dotProduct_add, dotProduct_smul, hv0_u.1, hv1_u.1]
      have hu03 : u0 ⬝ᵥ u3 = 0 := by simp [u3, dotProduct_add, dotProduct_smul, hv0_u.1, hv1_u.1]
      have hu12 : u1 ⬝ᵥ u2 = 0 := by simp [u2, dotProduct_add, dotProduct_smul, hv0_u.2, hv1_u.2]
      have hu13 : u1 ⬝ᵥ u3 = 0 := by simp [u3, dotProduct_add, dotProduct_smul, hv0_u.2, hv1_u.2]
      have hu22 : u2 ⬝ᵥ u2 = 1 := by
        have h := hc_orth.1; simp only [dotProduct, Fin.sum_univ_two] at h
        simp [u2, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          hv0_norm, hv1_norm, hv01_orth, dotProduct_comm v1 v0]; linarith
      have hu33 : u3 ⬝ᵥ u3 = 1 := by
        have h := hc_orth.2.1; simp only [dotProduct, Fin.sum_univ_two] at h
        simp [u3, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          hv0_norm, hv1_norm, hv01_orth, dotProduct_comm v1 v0]; linarith
      have hu23 : u2 ⬝ᵥ u3 = 0 := by
        have h := hc_orth.2.2; simp only [dotProduct, Fin.sum_univ_two] at h
        simp [u2, u3, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          hv0_norm, hv1_norm, hv01_orth, dotProduct_comm v1 v0]; linarith
      have hu10 : u1 ⬝ᵥ u0 = 0 := by rw [dotProduct_comm]; exact hu01_orth
      have hu20 : u2 ⬝ᵥ u0 = 0 := by rw [dotProduct_comm]; exact hu02
      have hu30 : u3 ⬝ᵥ u0 = 0 := by rw [dotProduct_comm]; exact hu03
      have hu21 : u2 ⬝ᵥ u1 = 0 := by rw [dotProduct_comm]; exact hu12
      have hu31 : u3 ⬝ᵥ u1 = 0 := by rw [dotProduct_comm]; exact hu13
      have hu32 : u3 ⬝ᵥ u2 = 0 := by rw [dotProduct_comm]; exact hu23
      intro i j
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl <;>
        first
          | simpa [u] using hu0_norm
          | simpa [u] using hu1_norm
          | simpa [u] using hu22
          | simpa [u] using hu33
          | simpa [u] using hu01_orth
          | simpa [u] using hu02
          | simpa [u] using hu03
          | simpa [u] using hu12
          | simpa [u] using hu13
          | simpa [u] using hu23
          | simpa [u] using hu10
          | simpa [u] using hu20
          | simpa [u] using hu30
          | simpa [u] using hu21
          | simpa [u] using hu31
          | simpa [u] using hu32
    let O : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c => u c r
    have hO_orth : Oᵀ * O = 1 := hcol_orth u hu_orth
    have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO_orth
    have hu0_eq : u 0 = u0 := rfl
    have hu1_eq : u 1 = u1 := rfl
    have hu2_eq : u 2 = u2 := rfl
    have hu3_eq : u 3 = u3 := rfl
    have hM00 : M 0 0 = v0 ⬝ᵥ S.mulVec v0 := rfl
    have hM01 : M 0 1 = v0 ⬝ᵥ S.mulVec v1 := rfl
    have hM10 : M 1 0 = v1 ⬝ᵥ S.mulVec v0 := rfl
    have hM11 : M 1 1 = v1 ⬝ᵥ S.mulVec v1 := rfl
    set lam2 := hM_herm.eigenvalues 0
    have hS'_diag : ∀ i j : Fin 4, i ≠ j → (Oᵀ * S * O) i j = 0 := by
      intro i j hij
      rw [hcol_entry u S i j]
      have h23 : u2 ⬝ᵥ S.mulVec u3 = 0 := by
        have heig1 := hM_herm.mulVec_eigenvectorBasis 1
        have hdot : c0 ⬝ᵥ M.mulVec c1 = 0 := by
          change c0 ⬝ᵥ M.mulVec (fun r => (mb 1).ofLp r) = 0
          rw [heig1, dotProduct_smul, smul_eq_mul, hc_orth.2.2, mul_zero]
        have hrew : u2 ⬝ᵥ S.mulVec u3 = c0 ⬝ᵥ M.mulVec c1 := by
          have hl : u2 ⬝ᵥ S.mulVec u3 =
              c0 0 * c1 0 * (v0 ⬝ᵥ S.mulVec v0) + c0 0 * c1 1 * (v0 ⬝ᵥ S.mulVec v1) +
              c0 1 * c1 0 * (v1 ⬝ᵥ S.mulVec v0) + c0 1 * c1 1 * (v1 ⬝ᵥ S.mulVec v1) := by
            simp only [u2, u3, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
              smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
          have hr : c0 ⬝ᵥ M.mulVec c1 =
              c0 0 * c1 0 * (v0 ⬝ᵥ S.mulVec v0) + c0 0 * c1 1 * (v0 ⬝ᵥ S.mulVec v1) +
              c0 1 * c1 0 * (v1 ⬝ᵥ S.mulVec v0) + c0 1 * c1 1 * (v1 ⬝ᵥ S.mulVec v1) := by
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hM00, hM01, hM10, hM11]; ring
          rw [hl, hr]
        rw [hrew, hdot]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl
      · exact absurd rfl hij
      · change u0 ⬝ᵥ S.mulVec u1 = 0; rw [hSu1, dotProduct_smul, smul_eq_mul, hu01_orth, mul_zero]
      · change u0 ⬝ᵥ S.mulVec u2 = 0; rw [hS_sym_dot, hSu0, dotProduct_smul, smul_eq_mul]; simpa [u] using congrArg (lam1 * ·) (hu_orth 2 0)
      · change u0 ⬝ᵥ S.mulVec u3 = 0; rw [hS_sym_dot, hSu0, dotProduct_smul, smul_eq_mul]; simpa [u] using congrArg (lam1 * ·) (hu_orth 3 0)
      · change u1 ⬝ᵥ S.mulVec u0 = 0; rw [hSu0, dotProduct_smul, smul_eq_mul, dotProduct_comm, hu01_orth, mul_zero]
      · exact absurd rfl hij
      · change u1 ⬝ᵥ S.mulVec u2 = 0; rw [hS_sym_dot, hSu1, dotProduct_smul, smul_eq_mul]; simpa [u] using congrArg ((1 - lam1) * ·) (hu_orth 2 1)
      · change u1 ⬝ᵥ S.mulVec u3 = 0; rw [hS_sym_dot, hSu1, dotProduct_smul, smul_eq_mul]; simpa [u] using congrArg ((1 - lam1) * ·) (hu_orth 3 1)
      · change u2 ⬝ᵥ S.mulVec u0 = 0; rw [hSu0, dotProduct_smul, smul_eq_mul]; simpa [u] using congrArg (lam1 * ·) (hu_orth 2 0)
      · change u2 ⬝ᵥ S.mulVec u1 = 0; rw [hSu1, dotProduct_smul, smul_eq_mul]; simpa [u] using congrArg ((1 - lam1) * ·) (hu_orth 2 1)
      · exact absurd rfl hij
      · exact h23
      · change u3 ⬝ᵥ S.mulVec u0 = 0; rw [hSu0, dotProduct_smul, smul_eq_mul]; simpa [u] using congrArg (lam1 * ·) (hu_orth 3 0)
      · change u3 ⬝ᵥ S.mulVec u1 = 0; rw [hSu1, dotProduct_smul, smul_eq_mul]; simpa [u] using congrArg ((1 - lam1) * ·) (hu_orth 3 1)
      · change u3 ⬝ᵥ S.mulVec u2 = 0; rw [hS_sym_dot]; exact h23
      · exact absurd rfl hij
    have hS'_00 : (Oᵀ * S * O) 0 0 = lam1 := by
      rw [hcol_entry u S 0 0, hu0_eq, hSu0, dotProduct_smul, smul_eq_mul, hu0_norm, mul_one]
    have hS'_11 : (Oᵀ * S * O) 1 1 = 1 - lam1 := by
      rw [hcol_entry u S 1 1, hu1_eq, hSu1, dotProduct_smul, smul_eq_mul, hu1_norm, mul_one]
    have hS'_22 : (Oᵀ * S * O) 2 2 = lam2 := by
      rw [hcol_entry u S 2 2, hu2_eq]
      have heig0 := hM_herm.mulVec_eigenvectorBasis 0
      have hdot : c0 ⬝ᵥ M.mulVec c0 = lam2 := by
        change c0 ⬝ᵥ M.mulVec (fun r => (mb 0).ofLp r) = lam2
        rw [heig0, dotProduct_smul, smul_eq_mul, hc_orth.1, mul_one]
      have hrew : u2 ⬝ᵥ S.mulVec u2 = c0 ⬝ᵥ M.mulVec c0 := by
        have hl : u2 ⬝ᵥ S.mulVec u2 =
            c0 0 * c0 0 * (v0 ⬝ᵥ S.mulVec v0) + c0 0 * c0 1 * (v0 ⬝ᵥ S.mulVec v1) +
            c0 1 * c0 0 * (v1 ⬝ᵥ S.mulVec v0) + c0 1 * c0 1 * (v1 ⬝ᵥ S.mulVec v1) := by
          simp only [u2, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
        have hr : c0 ⬝ᵥ M.mulVec c0 =
            c0 0 * c0 0 * (v0 ⬝ᵥ S.mulVec v0) + c0 0 * c0 1 * (v0 ⬝ᵥ S.mulVec v1) +
            c0 1 * c0 0 * (v1 ⬝ᵥ S.mulVec v0) + c0 1 * c0 1 * (v1 ⬝ᵥ S.mulVec v1) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hM00, hM01, hM10, hM11]; ring
        rw [hl, hr]
      rw [hrew, hdot]
    have hS'_tr : (Oᵀ * S * O).trace = 2 := by
      rw [Matrix.trace_mul_cycle, hOOt, Matrix.one_mul, hS_tr]
    have hS'_33 : (Oᵀ * S * O) 3 3 = 1 - lam2 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four] at hS'_tr
      linarith [hS'_00, hS'_11, hS'_22]
    have hlam2_b : 0 ≤ lam2 ∧ lam2 ≤ 1 := by
      have h := hS_quad u2
      have hu2_n : u2 ⬝ᵥ u2 = 1 := by have := hu_orth 2 2; rw [hu2_eq] at this; simpa using this
      have hu2_s : u2 ⬝ᵥ S.mulVec u2 = lam2 := by rw [← hu2_eq, ← hcol_entry u S 2 2]; exact hS'_22
      rw [hu2_n, hu2_s] at h; exact h
    have hB'_01 : (Oᵀ * B * O) 0 1 = -m1 := by
      rw [hcol_entry u B 0 1, hu0_eq, hu1_eq, hBu1, dotProduct_smul, smul_eq_mul, hu0_norm, mul_one]
    have hB'_off : (Oᵀ * B * O) 0 2 = 0 ∧ (Oᵀ * B * O) 0 3 = 0 ∧
        (Oᵀ * B * O) 1 2 = 0 ∧ (Oᵀ * B * O) 1 3 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcol_entry u B 0 2, hu0_eq, hu2_eq, hB_skew_dot, hBu0, dotProduct_smul, smul_eq_mul]
        have := hu_orth 2 1; rw [hu2_eq, hu1_eq] at this; simp at this; rw [this, mul_zero, neg_zero]
      · rw [hcol_entry u B 0 3, hu0_eq, hu3_eq, hB_skew_dot, hBu0, dotProduct_smul, smul_eq_mul]
        have := hu_orth 3 1; rw [hu3_eq, hu1_eq] at this; simp at this; rw [this, mul_zero, neg_zero]
      · rw [hcol_entry u B 1 2, hu1_eq, hu2_eq, hB_skew_dot, hBu1, dotProduct_smul, smul_eq_mul]
        have := hu_orth 2 0; rw [hu2_eq, hu0_eq] at this; simp at this; rw [this, mul_zero, neg_zero]
      · rw [hcol_entry u B 1 3, hu1_eq, hu3_eq, hB_skew_dot, hBu1, dotProduct_smul, smul_eq_mul]
        have := hu_orth 3 0; rw [hu3_eq, hu0_eq] at this; simp at this; rw [this, mul_zero, neg_zero]
    have hB'_sk : IsSkew4 (Oᵀ * B * O) := by
      change (Oᵀ * B * O)ᵀ = -(Oᵀ * B * O)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB_sk]
      simp [Matrix.mul_assoc]
    have hB'_23_abs : |(Oᵀ * B * O) 2 3| = Real.sqrt (lam2 * (1 - lam2)) := by
      set S' : Matrix (Fin 4) (Fin 4) ℝ := Oᵀ * S * O
      set B' : Matrix (Fin 4) (Fin 4) ℝ := Oᵀ * B * O
      have hsq_mat : S' * S' - B' * B' = S' := by
        have h1 : S' * S' = Oᵀ * (S * S) * O := by
          calc S' * S' = Oᵀ * S * (O * Oᵀ) * S * O := by simp [S', Matrix.mul_assoc]
            _ = Oᵀ * (S * S) * O := by rw [hOOt]; simp [Matrix.mul_assoc]
        have h2 : B' * B' = Oᵀ * (B * B) * O := by
          calc B' * B' = Oᵀ * B * (O * Oᵀ) * B * O := by simp [B', Matrix.mul_assoc]
            _ = Oᵀ * (B * B) * O := by rw [hOOt]; simp [Matrix.mul_assoc]
        rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, hSB_eq.1]
      have h22 := congrFun (congrFun hsq_mat 2) 2
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four] at h22
      have h20 : B' 2 0 = 0 := by
        have := congrFun (congrFun hB'_sk 0) 2; change B' 2 0 = -B' 0 2 at this; rw [this, hB'_off.1, neg_zero]
      have h21 : B' 2 1 = 0 := by
        have := congrFun (congrFun hB'_sk 1) 2; change B' 2 1 = -B' 1 2 at this; rw [this, hB'_off.2.2.1, neg_zero]
      have h22_0 : B' 2 2 = 0 := isSkew4_diag_zero hB'_sk 2
      have h32 : B' 3 2 = -B' 2 3 := by
        simpa [B'] using congrFun (congrFun hB'_sk 2) 3
      rw [hS'_diag 2 0 (by decide), hS'_diag 2 1 (by decide), hS'_diag 2 3 (by decide),
        hS'_22, h20, h21, h22_0, h32] at h22
      have hsq : (B' 2 3) ^ 2 = lam2 * (1 - lam2) := by linarith
      rw [← Real.sqrt_sq_eq_abs, hsq]
    refine ⟨O, lam1, lam2, hO_orth, hμ0.le, hμ1.le, hlam2_b.1, hlam2_b.2, ?_⟩
    dsimp only
    have hdiagB : ∀ i : Fin 4, (Oᵀ * B * O) i i = 0 := isSkew4_diag_zero hB'_sk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hQ'_entry, hS'_00, hdiagB 0]; simp
    · rw [hQ'_entry, hS'_11, hdiagB 1]; simp
    · rw [hQ'_entry, hS'_22, hdiagB 2]; simp
    · rw [hQ'_entry, hS'_33, hdiagB 3]; simp
    · rw [hQ'_entry, hS'_diag 0 1 (by decide)]; simp
    · rw [hQ'_entry, hS'_diag 0 1 (by decide), hB'_01]; simp [abs_of_pos hm1_pos, m1]
    · rw [hQ'_entry, hS'_diag 2 3 (by decide)]; simp
    · rw [hQ'_entry, hS'_diag 2 3 (by decide)]; simpa using hB'_23_abs
    · rw [hQ'_entry, hS'_diag 0 2 (by decide), hB'_off.1]; simp
    · rw [hQ'_entry, hS'_diag 0 3 (by decide), hB'_off.2.1]; simp
    · rw [hQ'_entry, hS'_diag 1 2 (by decide), hB'_off.2.2.1]; simp
    · rw [hQ'_entry, hS'_diag 1 3 (by decide), hB'_off.2.2.2]; simp
  · -- Case 2: every eigenvalue `μ i ∈ {0, 1}`, so `S² = S` and `B = 0`!
    push Not at hmid
    have hμ_01 : ∀ i : Fin 4, μ i = 0 ∨ μ i = 1 := fun i => by
      have hb := hμ_bounds i
      by_cases h0 : μ i = 0
      · exact Or.inl h0
      · have hpos : 0 < μ i := lt_of_le_of_ne hb.1 (Ne.symm h0)
        exact Or.inr (le_antisymm hb.2 (hmid i hpos))
    have hperm : ∃ σ : Equiv.Perm (Fin 4),
        μ (σ 0) = 1 ∧ μ (σ 1) = 0 ∧ μ (σ 2) = 1 ∧ μ (σ 3) = 0 := by
      rcases hμ_01 0 with h0 | h0 <;> rcases hμ_01 1 with h1 | h1 <;>
        rcases hμ_01 2 with h2 | h2 <;> rcases hμ_01 3 with h3 | h3 <;>
        simp only [Fin.sum_univ_four, h0, h1, h2, h3] at hμ_sum
      all_goals first
        | linarith
        | exact ⟨Equiv.swap 1 2,
            by rw [show (Equiv.swap (1 : Fin 4) 2) 0 = 0 by decide]; exact h0,
            by rw [show (Equiv.swap (1 : Fin 4) 2) 1 = 2 by decide]; exact h2,
            by rw [show (Equiv.swap (1 : Fin 4) 2) 2 = 1 by decide]; exact h1,
            by rw [show (Equiv.swap (1 : Fin 4) 2) 3 = 3 by decide]; exact h3⟩
        | exact ⟨1, h0, h1, h2, h3⟩
        | exact ⟨Equiv.swap 2 3,
            by rw [show (Equiv.swap (2 : Fin 4) 3) 0 = 0 by decide]; exact h0,
            by rw [show (Equiv.swap (2 : Fin 4) 3) 1 = 1 by decide]; exact h1,
            by rw [show (Equiv.swap (2 : Fin 4) 3) 2 = 3 by decide]; exact h3,
            by rw [show (Equiv.swap (2 : Fin 4) 3) 3 = 2 by decide]; exact h2⟩
        | exact ⟨Equiv.swap 0 1,
            by rw [show (Equiv.swap (0 : Fin 4) 1) 0 = 1 by decide]; exact h1,
            by rw [show (Equiv.swap (0 : Fin 4) 1) 1 = 0 by decide]; exact h0,
            by rw [show (Equiv.swap (0 : Fin 4) 1) 2 = 2 by decide]; exact h2,
            by rw [show (Equiv.swap (0 : Fin 4) 1) 3 = 3 by decide]; exact h3⟩
        | exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
            by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h1,
            by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h0,
            by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h3,
            by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h2⟩
        | exact ⟨Equiv.swap 0 3,
            by rw [show (Equiv.swap (0 : Fin 4) 3) 0 = 3 by decide]; exact h3,
            by rw [show (Equiv.swap (0 : Fin 4) 3) 1 = 1 by decide]; exact h1,
            by rw [show (Equiv.swap (0 : Fin 4) 3) 2 = 2 by decide]; exact h2,
            by rw [show (Equiv.swap (0 : Fin 4) 3) 3 = 0 by decide]; exact h0⟩
    obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ := hperm
    let u : Fin 4 → Fin 4 → ℝ := fun i => e (σ i)
    let O : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c => u c r
    have hu_orth : ∀ i j : Fin 4, u i ⬝ᵥ u j = if i = j then 1 else 0 := fun i j => by
      dsimp only [u]; rw [he_orth (σ i) (σ j)]
      by_cases hij : i = j <;> simp [hij, σ.injective.eq_iff]
    have hO_orth : Oᵀ * O = 1 := hcol_orth u hu_orth
    have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO_orth
    have hS'_entry : ∀ i j : Fin 4, (Oᵀ * S * O) i j = if i = j then μ (σ i) else 0 := fun i j => by
      rw [hcol_entry u S i j]; dsimp only [u]
      rw [he_eig (σ j), dotProduct_smul, smul_eq_mul, he_orth (σ i) (σ j)]
      by_cases hij : i = j <;> simp [hij, σ.injective.eq_iff]
    have hS'_sq : (Oᵀ * S * O) * (Oᵀ * S * O) = Oᵀ * S * O := by
      ext i j; simp only [Matrix.mul_apply, hS'_entry, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [hσ0, hσ1, hσ2, hσ3]
    have hB'_sk : IsSkew4 (Oᵀ * B * O) := by
      change (Oᵀ * B * O)ᵀ = -(Oᵀ * B * O)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB_sk]
      simp [Matrix.mul_assoc]
    have hB'_sq0 : (Oᵀ * B * O) * (Oᵀ * B * O) = 0 := by
      set S' : Matrix (Fin 4) (Fin 4) ℝ := Oᵀ * S * O
      set B' : Matrix (Fin 4) (Fin 4) ℝ := Oᵀ * B * O
      have hsq_mat : S' * S' - B' * B' = S' := by
        have h1 : S' * S' = Oᵀ * (S * S) * O := by
          calc S' * S' = Oᵀ * S * (O * Oᵀ) * S * O := by simp [S', Matrix.mul_assoc]
            _ = Oᵀ * (S * S) * O := by rw [hOOt]; simp [Matrix.mul_assoc]
        have h2 : B' * B' = Oᵀ * (B * B) * O := by
          calc B' * B' = Oᵀ * B * (O * Oᵀ) * B * O := by simp [B', Matrix.mul_assoc]
            _ = Oᵀ * (B * B) * O := by rw [hOOt]; simp [Matrix.mul_assoc]
        rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, hSB_eq.1]
      rw [hS'_sq] at hsq_mat
      ext i j; have h := congrFun (congrFun hsq_mat i) j; simp only [Matrix.sub_apply] at h; simp; linarith
    have hB'_0 : Oᵀ * B * O = 0 := by
      set B' : Matrix (Fin 4) (Fin 4) ℝ := Oᵀ * B * O
      have htr0 : (B' * B').trace = 0 := by rw [hB'_sq0]; simp
      have hfro : (B' * B').trace = -(∑ i : Fin 4, ∑ j : Fin 4, (B' i j) ^ 2) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hij : B' j i = -B' i j := by
          simpa [B'] using congrFun (congrFun hB'_sk i) j
        rw [hij]; ring
      have hsum0 : ∑ i : Fin 4, ∑ j : Fin 4, (B' i j) ^ 2 = 0 := by linarith
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).mp
        hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hi j (Finset.mem_univ j))
    refine ⟨O, 1, 1, hO_orth, zero_le_one, le_rfl, zero_le_one, le_rfl, ?_⟩
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rw [hQ'_entry, hS'_entry, hB'_0]; simp [hσ0, hσ1, hσ2, hσ3])

set_option maxHeartbeats 600000 in
/-- Joint estimate Eq `(9)`: for any rank-2 projector `P` in the Bell basis and valid PSD state
    `D + i A ≥ 0` (`D = diag(p)`, `∑ p = 1`, `A` skew),
    `|pf A| * |(P * (i *A)).trace.re| ≤ T / 16` where `T = ((1 - P) * D).trace.re`. -/
lemma rankTwo_joint_pfaffian_estimate {P : Matrix (Fin 4) (Fin 4) ℂ}
    (hPH : P.IsHermitian) (hPidem : P * P = P) (hPtr : P.trace = 2)
    {p : Fin 4 → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum1 : ∑ i : Fin 4, p i = 1)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSkew4 A)
    (hpsd : (Matrix.diagonal (fun s : Fin 4 => (p s : ℂ)) + Complex.I • A.map Complex.ofReal).PosSemidef) :
    let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun s : Fin 4 => (p s : ℂ))
    let T : ℝ := ((1 - P) * D).trace.re
    |pfaffian A| * |(P * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re| ≤ T / 16 := by
  dsimp only
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun s : Fin 4 => (p s : ℂ))
  let Q : Matrix (Fin 4) (Fin 4) ℂ := 1 - P
  have hQH : Q.IsHermitian := by
    change (1 - P)ᴴ = 1 - P; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH.eq]
  have hQidem : Q * Q = Q := by
    dsimp only [Q]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPidem]; abel
  have hQtr : Q.trace = 2 := by
    dsimp only [Q]; rw [Matrix.trace_sub, Matrix.trace_one, hPtr]; norm_num
  -- `Tr(P * i(*A)) = -Tr(Q * i(*A))` since `Tr(i(*A)) = 0`
  have htr_swap : (P * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re =
      -(Q * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re := by
    have htr0 : (Complex.I • (hodgeDual A).map Complex.ofReal).trace = 0 := by
      rw [Matrix.trace_smul, smul_eq_mul]
      have : ((hodgeDual A).map Complex.ofReal).trace = 0 := by
        simp [Matrix.trace, Matrix.diag, hodgeDual, Fin.sum_univ_four]
      rw [this, mul_zero]
    have hP_eq : P = 1 - Q := by dsimp only [Q]; abel
    rw [hP_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr0, zero_sub, Complex.neg_re]
  rw [htr_swap, abs_neg]
  -- Obtain real orthogonal block-diagonalizing matrix `O` for `Q`
  obtain ⟨O0, lam10, lam20, hO0, hlam10_0, hlam10_1, hlam20_0, hlam20_1, hQ0'⟩ :=
    rankTwo_proj_real_orth_blocks hQH hQidem hQtr
  -- Possibly swap blocks `(0,1) ↔ (2,3)` so `u = d_0 + d_1 ≤ 1/2`!
  let Dr0 : Matrix (Fin 4) (Fin 4) ℝ := O0ᵀ * Matrix.diagonal p * O0
  have htr_Dr0 : Dr0.trace = 1 := by
    dsimp only [Dr0]; rw [Matrix.trace_mul_cycle, mul_eq_one_comm.mp hO0, Matrix.one_mul,
      Matrix.trace_diagonal, hp_sum1]
  let sw : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  let swapBlk : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j => if j = sw i then 1 else 0
  have hswap_orth : swapBlkᵀ * swapBlk = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapBlk, sw, Matrix.mul_apply, Fin.sum_univ_four]
  have hblocks : ∃ (O : Matrix (Fin 4) (Fin 4) ℝ) (lam1 lam2 : ℝ),
      Oᵀ * O = 1 ∧ 0 ≤ lam1 ∧ lam1 ≤ 1 ∧ 0 ≤ lam2 ∧ lam2 ≤ 1 ∧
      (Oᵀ * Matrix.diagonal p * O) 0 0 + (Oᵀ * Matrix.diagonal p * O) 1 1 ≤ 1 / 2 ∧
      let Q' := (O.map Complex.ofReal)ᵀ * Q * (O.map Complex.ofReal)
      Q' 0 0 = (lam1 : ℂ) ∧ Q' 1 1 = ((1 - lam1 : ℝ) : ℂ) ∧
      Q' 2 2 = (lam2 : ℂ) ∧ Q' 3 3 = ((1 - lam2 : ℝ) : ℂ) ∧
      (Q' 0 1).re = 0 ∧ |(Q' 0 1).im| = Real.sqrt (lam1 * (1 - lam1)) ∧
      (Q' 2 3).re = 0 ∧ |(Q' 2 3).im| = Real.sqrt (lam2 * (1 - lam2)) ∧
      Q' 0 2 = 0 ∧ Q' 0 3 = 0 ∧ Q' 1 2 = 0 ∧ Q' 1 3 = 0 := by
    by_cases hu : Dr0 0 0 + Dr0 1 1 ≤ 1 / 2
    · exact ⟨O0, lam10, lam20, hO0, hlam10_0, hlam10_1, hlam20_0, hlam20_1, hu, hQ0'⟩
    · refine ⟨O0 * swapBlk, lam20, lam10, ?_, hlam20_0, hlam20_1, hlam10_0, hlam10_1, ?_, ?_⟩
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O0ᵀ, hO0, Matrix.one_mul, hswap_orth]
      · have hsub : ∀ i : Fin 4, ((O0 * swapBlk)ᵀ * Matrix.diagonal p * (O0 * swapBlk)) i i =
            Dr0 (sw i) (sw i) := by
          intro i
          have heq : (O0 * swapBlk)ᵀ * Matrix.diagonal p * (O0 * swapBlk) = swapBlkᵀ * Dr0 * swapBlk := by
            dsimp only [Dr0]; rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
          rw [heq]
          fin_cases i <;> simp [swapBlk, sw, Matrix.mul_apply, Fin.sum_univ_four]
        rw [hsub 0, hsub 1]
        change Dr0 2 2 + Dr0 3 3 ≤ 1 / 2
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four] at htr_Dr0
        linarith
      · have hQ'_sub : ∀ i j : Fin 4,
            (((O0 * swapBlk).map Complex.ofReal)ᵀ * Q * ((O0 * swapBlk).map Complex.ofReal)) i j =
            ((O0.map Complex.ofReal)ᵀ * Q * (O0.map Complex.ofReal)) (sw i) (sw j) := by
          intro i j
          have hmap : (O0 * swapBlk).map Complex.ofReal =
              O0.map Complex.ofReal * swapBlk.map Complex.ofReal := by
            ext a b; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
          rw [hmap, Matrix.transpose_mul]
          have hassoc : (swapBlk.map Complex.ofReal)ᵀ * (O0.map Complex.ofReal)ᵀ * Q *
              (O0.map Complex.ofReal * swapBlk.map Complex.ofReal) =
              (swapBlk.map Complex.ofReal)ᵀ * ((O0.map Complex.ofReal)ᵀ * Q * O0.map Complex.ofReal) *
                swapBlk.map Complex.ofReal := by simp [Matrix.mul_assoc]
          rw [hassoc]
          fin_cases i <;> fin_cases j <;>
            simp [swapBlk, sw, Matrix.mul_apply, Fin.sum_univ_four]
        dsimp only at hQ0' ⊢
        rcases hQ0' with ⟨h00, h11, h22, h33, h01r, h01i, h23r, h23i, h02, h03, h12, h13⟩
        have hQ0_herm : ((O0.map Complex.ofReal)ᵀ * Q * (O0.map Complex.ofReal)).IsHermitian := by
          change ((O0.map Complex.ofReal)ᵀ * Q * (O0.map Complex.ofReal))ᴴ = _
          have hconj : (O0.map Complex.ofReal)ᴴ = (O0.map Complex.ofReal)ᵀ := by
            ext a b; simp [Matrix.conjTranspose_apply]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQH.eq, ← hconj,
            Matrix.conjTranspose_conjTranspose, hconj, Matrix.mul_assoc]
        have hsym0 : ∀ a b : Fin 4,
            ((O0.map Complex.ofReal)ᵀ * Q * (O0.map Complex.ofReal)) a b = 0 →
            ((O0.map Complex.ofReal)ᵀ * Q * (O0.map Complex.ofReal)) b a = 0 := fun a b hab => by
          have h := congrFun (congrFun hQ0_herm.eq b) a
          simp only [Matrix.conjTranspose_apply] at h; rw [← h, hab, star_zero]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hQ'_sub 0 0]; exact h22
        · rw [hQ'_sub 1 1]; exact h33
        · rw [hQ'_sub 2 2]; exact h00
        · rw [hQ'_sub 3 3]; exact h11
        · rw [hQ'_sub 0 1]; exact h23r
        · rw [hQ'_sub 0 1]; exact h23i
        · rw [hQ'_sub 2 3]; exact h01r
        · rw [hQ'_sub 2 3]; exact h01i
        · rw [hQ'_sub 0 2]; exact hsym0 0 2 h02
        · rw [hQ'_sub 0 3]; exact hsym0 1 2 h12
        · rw [hQ'_sub 1 2]; exact hsym0 0 3 h03
        · rw [hQ'_sub 1 3]; exact hsym0 1 3 h13
  obtain ⟨O, lam1, lam2, hO, hlam10, hlam11, hlam20, hlam21, hu_le,
    h00, h11, h22, h33, h01r, h01i, h23r, h23i, h02, h03, h12, h13⟩ := hblocks
  have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hdet_abs : |O.det| = 1 := by
    have h := congrArg Matrix.det hO
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have hsq : O.det ^ 2 = 1 := by nlinarith
    rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]
  let Dr : Matrix (Fin 4) (Fin 4) ℝ := Oᵀ * Matrix.diagonal p * O
  let A' : Matrix (Fin 4) (Fin 4) ℝ := Oᵀ * A * O
  let Oc : Matrix (Fin 4) (Fin 4) ℂ := O.map Complex.ofReal
  let Q' : Matrix (Fin 4) (Fin 4) ℂ := Ocᵀ * Q * Oc
  have hOc_orth : Oc * Ocᵀ = 1 := by
    ext i j
    have h := congrFun (congrFun hOOt i) j
    by_cases hij : i = j <;>
      simpa [Oc, Matrix.mul_apply, Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul, hij] using
        congrArg Complex.ofReal h
  have hOc_conj : Ocᴴ = Ocᵀ := by ext i j; simp [Oc, Matrix.conjTranspose_apply]
  have hDr_psd : Dr.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · dsimp only [Dr]; change (Oᵀ * Matrix.diagonal p * O)ᴴ = _; ext i j
      simp [Matrix.mul_apply, Matrix.diagonal_apply]; refine Finset.sum_congr rfl fun k _ => by ring
    · have h1 : star x ⬝ᵥ Dr.mulVec x = ∑ k : Fin 4, p k * (O.mulVec x k) ^ 2 := by
        dsimp only [Dr]
        have hstep : x ⬝ᵥ (Oᵀ * Matrix.diagonal p * O).mulVec x =
            (O.mulVec x) ⬝ᵥ (Matrix.diagonal p).mulVec (O.mulVec x) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose]
        rw [star_trivial, hstep]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hp_nn k) (sq_nonneg _)
  have hM'_psd : (Dr.map Complex.ofReal + Complex.I • A'.map Complex.ofReal).PosSemidef := by
    have heq : Dr.map Complex.ofReal + Complex.I • A'.map Complex.ofReal =
        Ocᴴ * (D + Complex.I • A.map Complex.ofReal) * Oc := by
      rw [hOc_conj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have h1 : Ocᵀ * D * Oc = Dr.map Complex.ofReal := by
        ext i j; simp [Oc, D, Dr, Matrix.mul_apply, Matrix.diagonal, Complex.ofReal_sum, Complex.ofReal_mul]
      have h2 : Ocᵀ * A.map Complex.ofReal * Oc = A'.map Complex.ofReal := by
        ext i j; simp [Oc, A', Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [h1, h2]
    rw [heq]; exact hpsd.conjTranspose_mul_mul_same Oc
  -- Diagonal entries `d_0, d_1, d_2, d_3` of `Dr`
  set d0 := Dr 0 0; set d1 := Dr 1 1; set d2 := Dr 2 2; set d3 := Dr 3 3
  have hd_nn : ∀ i : Fin 4, 0 ≤ Dr i i := fun i => by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hDr_psd).2 (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hd_sum : d0 + d1 + d2 + d3 = 1 := by
    have htr : Dr.trace = 1 := by
      dsimp only [Dr]; rw [Matrix.trace_mul_cycle, hOOt, Matrix.one_mul, Matrix.trace_diagonal, hp_sum1]
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_four, d0, d1, d2, d3] using htr
  -- Hadamard bound `|pf A| ≤ √(d0 d1 d2 d3)`
  have hpf_le : |pfaffian A| ≤ Real.sqrt (d0 * d1 * d2 * d3) := by
    have hpair_14 : ∀ i j : Fin 4, i ≠ j → p i * p j ≤ 1 := fun i j hij => by
      have hi1 : p i ≤ 1 := by
        rw [← hp_sum1]; exact Finset.single_le_sum (fun k _ => hp_nn k) (Finset.mem_univ i)
      have hj1 : p j ≤ 1 := by
        rw [← hp_sum1]; exact Finset.single_le_sum (fun k _ => hp_nn k) (Finset.mem_univ j)
      nlinarith [hp_nn i, hp_nn j]
    have hpf_p := (bell_psd_area_and_pfaffian_nonneg hp_nn hpair_14 hA hpsd).2
    have hdet_Dr : Dr.det = p 0 * p 1 * p 2 * p 3 := by
      dsimp only [Dr]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_four]
      have hsq : O.det * O.det = 1 := by
        have := congrArg Matrix.det hO; rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this; exact this
      calc O.det * (p 0 * p 1 * p 2 * p 3) * O.det = (O.det * O.det) * (p 0 * p 1 * p 2 * p 3) := by ring
        _ = p 0 * p 1 * p 2 * p 3 := by rw [hsq, one_mul]
    have hhad := real_psd_hadamard Dr hDr_psd
    rw [hdet_Dr, Fin.prod_univ_four] at hhad
    exact le_trans hpf_p (Real.sqrt_le_sqrt hhad)
  -- `2 × 2` minor bounds `|A' i j| ≤ √(Dr i i * Dr j j)`
  have hA'_minor : ∀ i j : Fin 4, |A' i j| ≤ Real.sqrt (Dr i i * Dr j j) := by
    intro i j
    have hA'_sk : IsSkew4 A' := by
      change (Oᵀ * A * O)ᵀ = -(Oᵀ * A * O)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA]
      simp [Matrix.mul_assoc]
    have hDr_sym : Drᵀ = Dr := by simpa using hDr_psd.isHermitian.eq
    have hM'_quad : ∀ x y : ℝ, 0 ≤ x ^ 2 * Dr i i + y ^ 2 * Dr j j - 2 * x * y * A' i j := by
      intro x y
      let w : Fin 4 → ℂ := fun k => (if k = i then (x : ℂ) else 0) + (if k = j then Complex.I * (y : ℂ) else 0)
      have hq := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM'_psd).2 w)).1
      by_cases hij : i = j
      · subst hij; rw [isSkew4_diag_zero hA'_sk i]; nlinarith [hd_nn i, sq_nonneg x, sq_nonneg y]
      · have hval : (star w ⬝ᵥ (Dr.map Complex.ofReal + Complex.I • A'.map Complex.ofReal).mulVec w).re =
            x ^ 2 * Dr i i + y ^ 2 * Dr j j - 2 * x * y * A' i j := by
          have hji_D : Dr j i = Dr i j := by simpa using congrFun (congrFun hDr_sym i) j
          have hji_A : A' j i = -A' i j := by simpa using congrFun (congrFun hA'_sk i) j
          have hii_A : A' i i = 0 := isSkew4_diag_zero hA'_sk i
          have hjj_A : A' j j = 0 := isSkew4_diag_zero hA'_sk j
          have hinner : ∀ a : Fin 4,
              ∑ b : Fin 4, (↑(Dr a b) + Complex.I * ↑(A' a b)) *
                ((if b = i then ↑x else 0) + if b = j then Complex.I * ↑y else 0) =
              (↑(Dr a i) + Complex.I * ↑(A' a i)) * ↑x +
                (↑(Dr a j) + Complex.I * ↑(A' a j)) * (Complex.I * ↑y) := fun a => by
            simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
          have hstar : ∀ a : Fin 4,
              star (if a = i then (x : ℂ) else 0) + star (if a = j then Complex.I * (y : ℂ) else 0) =
              (if a = i then (x : ℂ) else 0) + (if a = j then -Complex.I * (y : ℂ) else 0) := fun a => by
            split_ifs <;> simp
          simp only [dotProduct, Matrix.mulVec, w, Pi.star_apply, star_add, Matrix.add_apply,
            Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
          simp_rw [hinner, hstar]
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hji_D, hji_A, hii_A, hjj_A]
          simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hval] at hq; simpa using hq
    have hsq : (A' i j) ^ 2 ≤ Dr i i * Dr j j := by
      by_cases hi : Dr i i = 0
      · by_contra hgt
        push Not at hgt
        have hne : A' i j ≠ 0 := by intro h; rw [h, zero_pow (by norm_num), hi, zero_mul] at hgt; linarith
        have hq := hM'_quad ((Dr j j + 1) / (2 * A' i j)) 1
        rw [hi] at hq
        have heq : 2 * ((Dr j j + 1) / (2 * A' i j)) * 1 * A' i j = Dr j j + 1 := by
          field_simp [hne]
        linarith
      · have hi_pos : 0 < Dr i i := lt_of_le_of_ne (hd_nn i) (Ne.symm hi)
        have hq := hM'_quad (A' i j / Dr i i) 1
        have heq : (A' i j / Dr i i) ^ 2 * Dr i i + 1 ^ 2 * Dr j j - 2 * (A' i j / Dr i i) * 1 * A' i j =
            Dr j j - (A' i j) ^ 2 / Dr i i := by field_simp [hi_pos.ne']; ring
        rw [heq] at hq
        have hdiv : (A' i j) ^ 2 / Dr i i ≤ Dr j j := by linarith
        linarith [(div_le_iff₀ hi_pos).mp hdiv]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  -- Express `T = ((1 - P) * D).trace.re` as `T1 + T2` in the block basis
  set T1 := lam1 * d0 + (1 - lam1) * d1
  set T2 := lam2 * d2 + (1 - lam2) * d3
  have hQ'_herm : Q'.IsHermitian := by
    dsimp only [Q']; change (Ocᵀ * Q * Oc)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQH.eq, ← hOc_conj,
      Matrix.conjTranspose_conjTranspose, hOc_conj, Matrix.mul_assoc]
  have hQ'_sym : ∀ i j : Fin 4, Q' j i = star (Q' i j) := fun i j => by
    have := congrFun (congrFun hQ'_herm.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
  change Q' 0 0 = (lam1 : ℂ) at h00
  change Q' 1 1 = ((1 - lam1 : ℝ) : ℂ) at h11
  change Q' 2 2 = (lam2 : ℂ) at h22
  change Q' 3 3 = ((1 - lam2 : ℝ) : ℂ) at h33
  change (Q' 0 1).re = 0 at h01r
  change |(Q' 0 1).im| = Real.sqrt (lam1 * (1 - lam1)) at h01i
  change (Q' 2 3).re = 0 at h23r
  change |(Q' 2 3).im| = Real.sqrt (lam2 * (1 - lam2)) at h23i
  change Q' 0 2 = 0 at h02; change Q' 0 3 = 0 at h03
  change Q' 1 2 = 0 at h12; change Q' 1 3 = 0 at h13
  have hT_eq : (Q * D).trace.re = T1 + T2 := by
    have hcyc : (Q * D).trace = (Q' * Dr.map Complex.ofReal).trace := by
      have hD_eq : Dr.map Complex.ofReal = Ocᵀ * D * Oc := by
        ext i j; simp [Oc, D, Dr, Matrix.mul_apply, Matrix.diagonal, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hD_eq]
      dsimp only [Q']
      calc (Q * D).trace
          = (Q * (Oc * Ocᵀ) * D * (Oc * Ocᵀ)).trace := by rw [hOc_orth, Matrix.mul_one, Matrix.mul_one]
        _ = (Q * (Oc * Ocᵀ) * D * Oc * Ocᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (Ocᵀ * (Q * (Oc * Ocᵀ) * D) * Oc).trace := by
            rw [Matrix.trace_mul_cycle (Q * (Oc * Ocᵀ) * D) Oc Ocᵀ]
        _ = (Ocᵀ * Q * Oc * (Ocᵀ * D * Oc)).trace := by simp only [Matrix.mul_assoc]
    rw [hcyc]
    have hDr_sym : ∀ i j : Fin 4, Dr j i = Dr i j := fun i j => by
      have := congrFun (congrFun hDr_psd.isHermitian.eq i) j; simpa [Matrix.conjTranspose_apply] using this
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.map_apply, Complex.add_re]
    rw [h00, h11, h22, h33, h02, h03, h12, h13,
      hQ'_sym 0 2, hQ'_sym 0 3, hQ'_sym 1 2, hQ'_sym 1 3, h02, h03, h12, h13,
      hQ'_sym 0 1, hQ'_sym 2 3, hDr_sym 0 1, hDr_sym 2 3]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, star_zero, Complex.star_def, Complex.conj_re,
      h01r, h23r, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
    dsimp only [T1, T2, d0, d1, d2, d3]; ring
  -- Bound `|(Q * i(*A)).trace.re|` in the block basis
  have htr_dual : |(Q * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re| ≤
      2 * Real.sqrt (lam1 * (1 - lam1)) * Real.sqrt (d2 * d3) +
      2 * Real.sqrt (lam2 * (1 - lam2)) * Real.sqrt (d0 * d1) := by
    have hcyc : (Q * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace =
        (O.det : ℂ) * (Q' * (Complex.I • (hodgeDual A').map Complex.ofReal)).trace := by
      have hconj := hodgeDual_conj_orth hO hA
      have hmap : Ocᵀ * (hodgeDual A).map Complex.ofReal * Oc =
          (O.det : ℂ) • (hodgeDual A').map Complex.ofReal := by
        have h1 : Ocᵀ * (hodgeDual A).map Complex.ofReal * Oc = (Oᵀ * hodgeDual A * O).map Complex.ofReal := by
          ext i j; simp [Oc, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
        rw [h1, hconj]; ext i j; simp [A']
      calc (Q * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace
          = (Q * (Oc * Ocᵀ) * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace := by
              rw [hOc_orth, Matrix.mul_one]
        _ = (Q' * (Complex.I • (Ocᵀ * (hodgeDual A).map Complex.ofReal * Oc))).trace := by
              dsimp only [Q']; rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
              congr 1
              calc (Q * (Oc * Ocᵀ) * (hodgeDual A).map Complex.ofReal).trace
                  = (Q * (Oc * Ocᵀ) * (hodgeDual A).map Complex.ofReal * (Oc * Ocᵀ)).trace := by
                      rw [hOc_orth, Matrix.mul_one, Matrix.mul_one]
                _ = (Q * (Oc * Ocᵀ) * (hodgeDual A).map Complex.ofReal * Oc * Ocᵀ).trace := by
                      simp only [Matrix.mul_assoc]
                _ = (Ocᵀ * (Q * (Oc * Ocᵀ) * (hodgeDual A).map Complex.ofReal) * Oc).trace := by
                      rw [Matrix.trace_mul_cycle (Q * (Oc * Ocᵀ) * (hodgeDual A).map Complex.ofReal) Oc Ocᵀ]
                _ = (Ocᵀ * Q * Oc * (Ocᵀ * (hodgeDual A).map Complex.ofReal * Oc)).trace := by
                      simp only [Matrix.mul_assoc]
        _ = (O.det : ℂ) * (Q' * (Complex.I • (hodgeDual A').map Complex.ofReal)).trace := by
              rw [hmap, smul_comm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hcyc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      abs_mul, hdet_abs, one_mul]
    have hre_eq : (Q' * (Complex.I • (hodgeDual A').map Complex.ofReal)).trace.re =
        2 * (Q' 0 1).im * A' 2 3 + 2 * (Q' 2 3).im * A' 0 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [h02, h03, h12, h13, hQ'_sym 0 2, hQ'_sym 0 3, hQ'_sym 1 2, hQ'_sym 1 3,
        h02, h03, h12, h13, hQ'_sym 0 1, hQ'_sym 2 3]
      simp [hodgeDual, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, h01r, h23r]; ring
    rw [hre_eq]
    have htri := abs_add_le (2 * (Q' 0 1).im * A' 2 3) (2 * (Q' 2 3).im * A' 0 1)
    have h1 : |2 * (Q' 0 1).im * A' 2 3| ≤ 2 * Real.sqrt (lam1 * (1 - lam1)) * Real.sqrt (d2 * d3) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), h01i]
      exact mul_le_mul_of_nonneg_left (hA'_minor 2 3) (by positivity)
    have h2 : |2 * (Q' 2 3).im * A' 0 1| ≤ 2 * Real.sqrt (lam2 * (1 - lam2)) * Real.sqrt (d0 * d1) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), h23i]
      exact mul_le_mul_of_nonneg_left (hA'_minor 0 1) (by positivity)
    linarith
  -- Now finish with the exact 10-line AM-GM + case split on `d2 * d3 ≤ 1/16`!
  rw [hT_eq]
  set u := d0 + d1
  set v := d2 + d3
  have hd0 := hd_nn 0; have hd1 := hd_nn 1; have hd2 := hd_nn 2; have hd3 := hd_nn 3
  have hu_nn : 0 ≤ u := by dsimp only [u]; linarith
  have hv_eq : v = 1 - u := by dsimp only [u, v]; linarith
  have hl1_nn : 0 ≤ lam1 * (1 - lam1) := mul_nonneg hlam10 (by linarith)
  have hl2_nn : 0 ≤ lam2 * (1 - lam2) := mul_nonneg hlam20 (by linarith)
  have hT1_nn : 0 ≤ T1 := add_nonneg (mul_nonneg hlam10 hd0) (mul_nonneg (by linarith) hd1)
  have hum_nn : 0 ≤ u - T1 := by
    have hum : u - T1 = (1 - lam1) * d0 + lam1 * d1 := by dsimp only [u, T1]; ring
    rw [hum]; exact add_nonneg (mul_nonneg (by linarith) hd0) (mul_nonneg hlam10 hd1)
  have hT2_nn : 0 ≤ T2 := add_nonneg (mul_nonneg hlam20 hd2) (mul_nonneg (by linarith) hd3)
  have hT1_amgm : 2 * Real.sqrt (lam1 * (1 - lam1) * (d0 * d1)) ≤ min T1 (u - T1) := by
    refine le_min ?_ ?_
    · have hsq : (2 * Real.sqrt (lam1 * (1 - lam1) * (d0 * d1))) ^ 2 ≤ T1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hl1_nn (mul_nonneg hd0 hd1))]
        have hid : T1 ^ 2 - 2 ^ 2 * (lam1 * (1 - lam1) * (d0 * d1)) =
            (lam1 * d0 - (1 - lam1) * d1) ^ 2 := by dsimp only [T1]; ring
        linarith [sq_nonneg (lam1 * d0 - (1 - lam1) * d1)]
      exact le_of_sq_le_sq hsq hT1_nn
    · have hsq : (2 * Real.sqrt (lam1 * (1 - lam1) * (d0 * d1))) ^ 2 ≤ (u - T1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hl1_nn (mul_nonneg hd0 hd1))]
        have hid : (u - T1) ^ 2 - 2 ^ 2 * (lam1 * (1 - lam1) * (d0 * d1)) =
            ((1 - lam1) * d0 - lam1 * d1) ^ 2 := by dsimp only [u, T1]; ring
        linarith [sq_nonneg ((1 - lam1) * d0 - lam1 * d1)]
      exact le_of_sq_le_sq hsq hum_nn
  have hT2_amgm : 2 * Real.sqrt (lam2 * (1 - lam2) * (d2 * d3)) ≤ T2 := by
    have hsq : (2 * Real.sqrt (lam2 * (1 - lam2) * (d2 * d3))) ^ 2 ≤ T2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hl2_nn (mul_nonneg hd2 hd3))]
      have hid : T2 ^ 2 - 2 ^ 2 * (lam2 * (1 - lam2) * (d2 * d3)) =
          (lam2 * d2 - (1 - lam2) * d3) ^ 2 := by dsimp only [T2]; ring
      linarith [sq_nonneg (lam2 * d2 - (1 - lam2) * d3)]
    exact le_of_sq_le_sq hsq hT2_nn
  have hprod_split : Real.sqrt (d0 * d1 * d2 * d3) *
      (2 * Real.sqrt (lam1 * (1 - lam1)) * Real.sqrt (d2 * d3) +
       2 * Real.sqrt (lam2 * (1 - lam2)) * Real.sqrt (d0 * d1)) =
      (2 * Real.sqrt (lam1 * (1 - lam1) * (d0 * d1))) * (d2 * d3) +
      (2 * Real.sqrt (lam2 * (1 - lam2) * (d2 * d3))) * (d0 * d1) := by
    have h01_nn : 0 ≤ d0 * d1 := mul_nonneg hd0 hd1
    have h23_nn : 0 ≤ d2 * d3 := mul_nonneg hd2 hd3
    have hsplit : Real.sqrt (d0 * d1 * d2 * d3) = Real.sqrt (d0 * d1) * Real.sqrt (d2 * d3) := by
      rw [show d0 * d1 * d2 * d3 = (d0 * d1) * (d2 * d3) by ring, Real.sqrt_mul h01_nn]
    rw [hsplit, Real.sqrt_mul hl1_nn, Real.sqrt_mul hl2_nn]
    have hsq01 : Real.sqrt (d0 * d1) * Real.sqrt (d0 * d1) = d0 * d1 := Real.mul_self_sqrt h01_nn
    have hsq23 : Real.sqrt (d2 * d3) * Real.sqrt (d2 * d3) = d2 * d3 := Real.mul_self_sqrt h23_nn
    calc Real.sqrt (d0 * d1) * Real.sqrt (d2 * d3) *
          (2 * Real.sqrt (lam1 * (1 - lam1)) * Real.sqrt (d2 * d3) +
           2 * Real.sqrt (lam2 * (1 - lam2)) * Real.sqrt (d0 * d1))
        = 2 * Real.sqrt (lam1 * (1 - lam1)) * Real.sqrt (d0 * d1) * (Real.sqrt (d2 * d3) * Real.sqrt (d2 * d3)) +
          2 * Real.sqrt (lam2 * (1 - lam2)) * Real.sqrt (d2 * d3) * (Real.sqrt (d0 * d1) * Real.sqrt (d0 * d1)) := by ring
      _ = _ := by rw [hsq01, hsq23]; ring
  have hstep1 : |pfaffian A| * |(Q * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re| ≤
      min T1 (u - T1) * (d2 * d3) + T2 * (u ^ 2 / 4) := by
    have hmul := mul_le_mul hpf_le htr_dual (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [hprod_split] at hmul
    have hd01_le : d0 * d1 ≤ u ^ 2 / 4 := by
      have hid : u ^ 2 / 4 - d0 * d1 = (d0 - d1) ^ 2 / 4 := by dsimp only [u]; ring
      linarith [sq_nonneg (d0 - d1)]
    have h1 := mul_le_mul_of_nonneg_right hT1_amgm (mul_nonneg hd2 hd3)
    have h2 : (2 * Real.sqrt (lam2 * (1 - lam2) * (d2 * d3))) * (d0 * d1) ≤ T2 * (u ^ 2 / 4) :=
      mul_le_mul hT2_amgm hd01_le (mul_nonneg hd0 hd1) hT2_nn
    linarith
  have hm_le_T1 : min T1 (u - T1) ≤ T1 := min_le_left _ _
  have hm_le_half : min T1 (u - T1) ≤ u / 2 := by
    have h1 := min_le_left T1 (u - T1); have h2 := min_le_right T1 (u - T1); linarith
  have hm_nn : 0 ≤ min T1 (u - T1) := le_min hT1_nn hum_nn
  by_cases h23 : d2 * d3 ≤ 1 / 16
  · have h1 : min T1 (u - T1) * (d2 * d3) ≤ T1 / 16 :=
      calc min T1 (u - T1) * (d2 * d3) ≤ T1 * (1 / 16) :=
            mul_le_mul hm_le_T1 h23 (mul_nonneg hd2 hd3) hT1_nn
        _ = T1 / 16 := by ring
    have hu_sq : u ^ 2 / 4 ≤ 1 / 16 := by
      have : u ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hu_nn hu_le 2
      linarith
    have h2 : T2 * (u ^ 2 / 4) ≤ T2 / 16 :=
      calc T2 * (u ^ 2 / 4) ≤ T2 * (1 / 16) := mul_le_mul_of_nonneg_left hu_sq hT2_nn
        _ = T2 / 16 := by ring
    linarith
  · push Not at h23
    have hd23_le : d2 * d3 ≤ T2 * (v - T2) := by
      have hid : T2 * (v - T2) - d2 * d3 = lam2 * (1 - lam2) * (d2 - d3) ^ 2 := by
        dsimp only [T2, v]; ring
      linarith [mul_nonneg hl2_nn (sq_nonneg (d2 - d3))]
    have hexcess : d2 * d3 - 1 / 16 ≤ T2 * (v - 1 / 2) := by
      have hid : T2 * (v - 1 / 2) - (T2 * (v - T2) - 1 / 16) = (T2 - 1 / 4) ^ 2 := by ring
      linarith [sq_nonneg (T2 - 1 / 4)]
    have h1 : min T1 (u - T1) * (d2 * d3) ≤ T1 / 16 + (u / 2) * (d2 * d3 - 1 / 16) := by
      have hsplit : min T1 (u - T1) * (d2 * d3) =
          min T1 (u - T1) * (1 / 16) + min T1 (u - T1) * (d2 * d3 - 1 / 16) := by ring
      rw [hsplit]
      have ha : min T1 (u - T1) * (1 / 16) ≤ T1 / 16 := by linarith
      have hb : min T1 (u - T1) * (d2 * d3 - 1 / 16) ≤ (u / 2) * (d2 * d3 - 1 / 16) :=
        mul_le_mul_of_nonneg_right hm_le_half (by linarith)
      linarith
    have h2 : (u / 2) * (d2 * d3 - 1 / 16) ≤ (u / 2) * (T2 * (1 / 2 - u)) := by
      rw [hv_eq] at hexcess
      have hsub : 1 - u - 1 / 2 = 1 / 2 - u := by ring
      rw [hsub] at hexcess
      exact mul_le_mul_of_nonneg_left hexcess (by linarith)
    have h3 : (u / 2) * (1 / 2 - u) + u ^ 2 / 4 ≤ 1 / 16 := by
      have hid : 1 / 16 - ((u / 2) * (1 / 2 - u) + u ^ 2 / 4) = (u - 1 / 2) ^ 2 / 4 := by ring
      linarith [sq_nonneg (u - 1 / 2)]
    have h4 : (u / 2) * (T2 * (1 / 2 - u)) + T2 * (u ^ 2 / 4) ≤ T2 / 16 := by
      have hid : (u / 2) * (T2 * (1 / 2 - u)) + T2 * (u ^ 2 / 4) =
          T2 * ((u / 2) * (1 / 2 - u) + u ^ 2 / 4) := by ring
      rw [hid]
      calc T2 * ((u / 2) * (1 / 2 - u) + u ^ 2 / 4) ≤ T2 * (1 / 16) :=
            mul_le_mul_of_nonneg_left h3 hT2_nn
        _ = T2 / 16 := by ring
    linarith

/-! ## Secant Localization via `φ(s) = 8 h'(s) - 16 h(s) + 16 δ` and Sharp General Rank-2 Bound -/

/-- The localization function `φ(s) = 8 h'(s) - 16 h(s) + 16 * 0.3863` on `[0, 1]`. -/
noncomputable def rankTwoPhi (s : ℝ) : ℝ :=
  8 * hDeriv s - 16 * hIntegral s + 16 * (3863 / 10000 : ℝ)

lemma rankTwoPhi_div_sq_mono {s₁ s₂ : ℝ} (hs1 : 0 < s₁) (h12 : s₁ ≤ s₂) (hs2 : s₂ ≤ 1) :
    rankTwoPhi s₁ / s₁ ^ 2 ≤ rankTwoPhi s₂ / s₂ ^ 2 := by
  have hs2_pos : 0 < s₂ := lt_of_lt_of_le hs1 h12
  -- The constant term of `rankTwoPhi` is `a 0 + 16 * 0.3863`. It and `a 1` are nonpositive.
  -- After division by `s²`, `a 2` is constant and the terms with `j ≥ 3` have nonnegative coefficients.
  let a : ℕ → ℝ := fun j =>
    (4 / (3 * Real.pi)) * (8 * ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) - 16 * isoCoeff j)
  have ha_coeff_pos : ∀ j : ℕ, 3 ≤ j → 0 ≤ a j := by
    intro j hj
    dsimp only [a]
    refine mul_nonneg (by have := Real.pi_pos; positivity) ?_
    rw [isoCoeff_succ j]
    have hpos := isoCoeff_pos j
    have h25 : (0 : ℝ) < 2 * (j : ℝ) + 5 := by positivity
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hnum : 0 ≤ 16 * (j : ℝ) ^ 2 - 16 * (j : ℝ) - 76 := by nlinarith
    have heq : 8 * ((j + 1 : ℕ) : ℝ) * (isoCoeff j * ((2 * (j : ℝ) + 1) ^ 2 / ((2 * (j : ℝ) + 5) * (2 * (j : ℝ) + 2)))) -
        16 * isoCoeff j =
        isoCoeff j * ((16 * (j : ℝ) ^ 2 - 16 * (j : ℝ) - 76) / (2 * (j : ℝ) + 5)) := by
      push_cast; field_simp [hj1, h25.ne']; ring
    rw [heq]; positivity
  have ha1_neg : a 1 ≤ 0 := by
    dsimp only [a]; rw [isoCoeff_succ 1]; push_cast
    have hpos := isoCoeff_pos 1; have := Real.pi_pos
    have heq : 8 * (2 : ℝ) * (isoCoeff 1 * ((2 * (1 : ℝ) + 1) ^ 2 / ((2 * (1 : ℝ) + 5) * (2 * (1 : ℝ) + 2)))) -
        16 * isoCoeff 1 = -(76 / 7 : ℝ) * isoCoeff 1 := by norm_num; ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have ha0_neg : a 0 + 16 * (3863 / 10000 : ℝ) ≤ 0 := by
    dsimp only [a]; rw [isoCoeff_succ 0, isoCoeff_zero]; push_cast
    have hh0 := hIntegral_zero_bounds.1
    have hh0_eq : 4 / (3 * Real.pi) = hIntegral 0 := hIntegral_zero.symm
    have heq : (4 / (3 * Real.pi)) * (8 * (1 : ℝ) *
        (1 * ((2 * (0 : ℝ) + 1) ^ 2 / ((2 * (0 : ℝ) + 5) * (2 * (0 : ℝ) + 2)))) - 16 * 1) =
        -(152 / 10 : ℝ) * hIntegral 0 := by rw [hh0_eq]; norm_num; ring
    rw [heq]; linarith
  have hphi_tsum : ∀ s : ℝ, 0 < s → s ≤ 1 →
      rankTwoPhi s / s ^ 2 =
        (a 0 + 16 * (3863 / 10000 : ℝ)) / s ^ 2 + a 1 / s + a 2 +
        ∑' k : ℕ, a (k + 3) * s ^ (k + 1) := by
    intro s hs0 hs1
    unfold rankTwoPhi hDeriv
    rw [hIntegral_eq_tsum hs0.le hs1]
    have hsd := summable_hDeriv_term hs0.le hs1
    have hsi : Summable (fun j : ℕ => isoCoeff j * s ^ j) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (isoCoeff_pos j).le (pow_nonneg hs0.le _))
        (fun j => mul_le_of_le_one_right (isoCoeff_pos j).le (pow_le_one₀ hs0.le hs1)) summable_isoCoeff
    have hsa : Summable (fun j : ℕ => a j * s ^ j) := by
      have heq : (fun j : ℕ => a j * s ^ j) = fun j =>
          (8 * (4 / (3 * Real.pi))) * (((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * s ^ j) -
          (16 * (4 / (3 * Real.pi))) * (isoCoeff j * s ^ j) := by
        funext j; dsimp only [a]; ring
      rw [heq]; exact (hsd.mul_left _).sub (hsi.mul_left _)
    have hcomb : 8 * ((4 / (3 * Real.pi)) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * s ^ j) -
        16 * ((4 / (3 * Real.pi)) * ∑' j : ℕ, isoCoeff j * s ^ j) =
        ∑' j : ℕ, a j * s ^ j := by
      rw [← mul_assoc, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left,
        ← (hsd.mul_left _).tsum_sub (hsi.mul_left _)]
      refine tsum_congr fun j => by dsimp only [a]; ring
    rw [hcomb, ← hsa.sum_add_tsum_nat_add 3]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      mul_one, pow_one]
    have hdiv_tsum : (∑' k : ℕ, a (k + 3) * s ^ (k + 3)) / s ^ 2 =
        ∑' k : ℕ, a (k + 3) * s ^ (k + 1) := by
      rw [div_eq_mul_inv, mul_comm, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
      field_simp [hs0.ne']
    have hsplit : (a 0 + a 1 * s + a 2 * s ^ 2 + (∑' k : ℕ, a (k + 3) * s ^ (k + 3)) + 16 * (3863 / 10000 : ℝ)) / s ^ 2 =
        (a 0 + 16 * (3863 / 10000 : ℝ)) / s ^ 2 + a 1 / s + a 2 +
        (∑' k : ℕ, a (k + 3) * s ^ (k + 3)) / s ^ 2 := by
      field_simp [hs0.ne']; ring
    rw [hsplit, hdiv_tsum]
  rw [hphi_tsum s₁ hs1 (le_trans h12 hs2), hphi_tsum s₂ hs2_pos hs2]
  have ht0 : (a 0 + 16 * (3863 / 10000 : ℝ)) / s₁ ^ 2 ≤ (a 0 + 16 * (3863 / 10000 : ℝ)) / s₂ ^ 2 := by
    have hsq : s₁ ^ 2 ≤ s₂ ^ 2 := pow_le_pow_left₀ hs1.le h12 2
    have hinv : (s₂ ^ 2)⁻¹ ≤ (s₁ ^ 2)⁻¹ := (inv_le_inv₀ (pow_pos hs2_pos 2) (pow_pos hs1 2)).mpr hsq
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonpos_left hinv ha0_neg
  have ht1 : a 1 / s₁ ≤ a 1 / s₂ := by
    have hinv : s₂⁻¹ ≤ s₁⁻¹ := (inv_le_inv₀ hs2_pos hs1).mpr h12
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonpos_left hinv ha1_neg
  have hsumm_tail : ∀ s : ℝ, 0 < s → s ≤ 1 → Summable (fun k : ℕ => a (k + 3) * s ^ (k + 1)) := by
    intro s hs0 hs1
    have hsd := summable_hDeriv_term hs0.le hs1
    have hsi : Summable (fun j : ℕ => isoCoeff j * s ^ j) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (isoCoeff_pos j).le (pow_nonneg hs0.le _))
        (fun j => mul_le_of_le_one_right (isoCoeff_pos j).le (pow_le_one₀ hs0.le hs1)) summable_isoCoeff
    have hsa : Summable (fun j : ℕ => a j * s ^ j) := by
      have heq : (fun j : ℕ => a j * s ^ j) = fun j =>
          (8 * (4 / (3 * Real.pi))) * (((j + 1 : ℕ) : ℝ) * isoCoeff (j + 1) * s ^ j) -
          (16 * (4 / (3 * Real.pi))) * (isoCoeff j * s ^ j) := by
        funext j; dsimp only [a]; ring
      rw [heq]; exact (hsd.mul_left _).sub (hsi.mul_left _)
    have hsh := ((summable_nat_add_iff 3).mpr hsa).mul_left (s ^ 2)⁻¹
    refine hsh.congr fun k => ?_
    rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; field_simp [hs0.ne']
  have ht3 : ∑' k : ℕ, a (k + 3) * s₁ ^ (k + 1) ≤ ∑' k : ℕ, a (k + 3) * s₂ ^ (k + 1) :=
    (hsumm_tail s₁ hs1 (le_trans h12 hs2)).tsum_le_tsum (fun k =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs1.le h12 (k + 1)) (ha_coeff_pos (k + 3) (by omega)))
      (hsumm_tail s₂ hs2_pos hs2)
  linarith

/-- Key localization lemma (Section 4): for any `0 ≤ a ≤ b ≤ 1`,
    either there is `b_0 ∈ [0, 2]` with `8 (h(b) - h(a)) = b_0 (b - a)` and
    `b_0 ≤ 16 (m - 0.3863)` where `m = (h(a) + h(b)) / 2`,
    OR both `a, b > 1 - 2e` and `b - a < e` (with `e = 0.0064`). -/
lemma rankTwo_secant_or_near_one {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    let m := (hIntegral a + hIntegral b) / 2
    (∃ b0 : ℝ, (hIntegral b - hIntegral a) / 2 = b0 * ((b - a) / 16) ∧
      0 ≤ b0 ∧ b0 ≤ 2 ∧ b0 ≤ 16 * (m - 3863 / 10000)) ∨
    (1 - 2 * (64 / 10000 : ℝ) < a ∧ 1 - 2 * (64 / 10000 : ℝ) < b ∧ b - a < 64 / 10000) := by
  dsimp only
  set e : ℝ := 64 / 10000
  set δ : ℝ := 3863 / 10000
  set m : ℝ := (hIntegral a + hIntegral b) / 2
  have h1me_pos : 0 < 1 - e := by dsimp only [e]; norm_num
  have hphi_int : ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ 1 →
      IntervalIntegrable rankTwoPhi volume r s := fun r s hr0 hrs hs1 =>
    (((hDeriv_intervalIntegrable hr0 hrs hs1).const_mul 8).sub
      ((hIntegral_intervalIntegrable hr0 hrs hs1).const_mul 16)).add intervalIntegrable_const
  have hphi_zero : rankTwoPhi 0 < 0 := by
    unfold rankTwoPhi; rw [hDeriv_zero]
    linarith [hIntegral_zero_bounds.1]
  have hphi_eval : ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ 1 →
      ∫ t in r..s, rankTwoPhi t =
        8 * (hIntegral s - hIntegral r) - 16 * (∫ t in r..s, hIntegral t) + 16 * δ * (s - r) := by
    intro r s hr0 hrs hs1
    unfold rankTwoPhi
    have hd := hDeriv_intervalIntegrable hr0 hrs hs1
    have hi := hIntegral_intervalIntegrable hr0 hrs hs1
    rw [intervalIntegral.integral_add ((hd.const_mul 8).sub (hi.const_mul 16)) intervalIntegrable_const,
      intervalIntegral.integral_sub (hd.const_mul 8) (hi.const_mul 16),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hIntegral_sub_eq_integral_hDeriv hr0 hrs hs1, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [δ]; ring
  -- Integral of `φ` on `[1 - e, 1]` is strictly negative, and `φ(1 - e) < 0`!
  have hhe : (49858 / 100000 : ℝ) < hIntegral (1 - e) := hIntegral_one_sub_e_gt
  have hkey_ineq : 8 * (hIntegral 1 - hIntegral (1 - e)) < 16 * e * (hIntegral (1 - e) - δ) := by
    rw [hIntegral_one]; dsimp only [e, δ]; linarith
  have hint_tail_neg : ∫ t in (1 - e)..1, rankTwoPhi t < 0 := by
    rw [hphi_eval (1 - e) 1 h1me_pos.le (by dsimp only [e]; norm_num) le_rfl]
    have hmin : e * hIntegral (1 - e) ≤ ∫ t in (1 - e)..1, hIntegral t := by
      have h1 := intervalIntegral.integral_mono_on (by dsimp only [e]; norm_num : 1 - e ≤ 1)
        intervalIntegrable_const (hIntegral_intervalIntegrable h1me_pos.le (by dsimp only [e]; norm_num) le_rfl)
        (fun t ht => hIntegral_mono h1me_pos.le ht.1 ht.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hsub : 1 - (1 - e) = e := by ring
      rw [hsub] at h1; exact h1
    have hsub : 1 - (1 - e) = e := by ring
    rw [hsub]; linarith
  have hphi_1me_neg : rankTwoPhi (1 - e) < 0 := by
    have hderiv_le : e * hDeriv (1 - e) ≤ hIntegral 1 - hIntegral (1 - e) := by
      rw [hIntegral_sub_eq_integral_hDeriv h1me_pos.le (by dsimp only [e]; norm_num) le_rfl]
      have h1 := intervalIntegral.integral_mono_on (by dsimp only [e]; norm_num : 1 - e ≤ 1)
        intervalIntegrable_const (hDeriv_intervalIntegrable h1me_pos.le (by dsimp only [e]; norm_num) le_rfl)
        (fun t ht => hDeriv_mono h1me_pos.le ht.1 ht.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hsub : 1 - (1 - e) = e := by ring
      rw [hsub] at h1; exact h1
    have hmul : e * rankTwoPhi (1 - e) < 0 := by
      have hexp : e * rankTwoPhi (1 - e) = 8 * (e * hDeriv (1 - e)) - 16 * e * (hIntegral (1 - e) - δ) := by
        unfold rankTwoPhi; dsimp only [δ]; ring
      linarith
    have he_pos : 0 < e := by dsimp only [e]; norm_num
    nlinarith
  have hphi_nonpos_upto : ∀ s : ℝ, 0 ≤ s → s ≤ 1 - e → rankTwoPhi s ≤ 0 := fun s hs0 hse => by
    by_cases hs : s = 0
    · rw [hs]; exact hphi_zero.le
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have hm := rankTwoPhi_div_sq_mono hs_pos hse (by dsimp only [e]; norm_num)
      have hneg : rankTwoPhi (1 - e) / (1 - e) ^ 2 < 0 := div_neg_of_neg_of_pos hphi_1me_neg (pow_pos h1me_pos 2)
      have hdiv : rankTwoPhi s / s ^ 2 ≤ 0 := le_trans hm hneg.le
      have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv (pow_pos hs_pos 2).le
      rwa [div_mul_cancel₀ _ (pow_pos hs_pos 2).ne'] at hmul
  -- Handle degenerate `a = b` first
  by_cases heq : a = b
  · left
    refine ⟨0, by rw [heq]; ring, le_rfl, by norm_num, ?_⟩
    have hm_ge : (424 / 1000 : ℝ) ≤ m := by
      dsimp only [m]
      linarith [(hIntegral_bounds_01 ha0 (le_trans hab hb1)).1, (hIntegral_bounds_01 (le_trans ha0 hab) hb1).1]
    dsimp only [δ]; linarith
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  -- Helper: if `∫_a^b rankTwoPhi ≤ 0`, then `b_0 ≤ 16 (m - δ)`!
  have hof_int_nonpos : (∫ t in a..b, rankTwoPhi t) ≤ 0 →
      ∃ b0 : ℝ, (hIntegral b - hIntegral a) / 2 = b0 * ((b - a) / 16) ∧
        0 ≤ b0 ∧ b0 ≤ 2 ∧ b0 ≤ 16 * (m - δ) := by
    intro hint_le
    rw [hphi_eval a b ha0 hab hb1] at hint_le
    have htrap := hIntegral_integral_le_trapezoid ha0 hab hb1
    have hba : 0 < b - a := sub_pos.mpr hab_lt
    set b0 := 8 * (hIntegral b - hIntegral a) / (b - a)
    have hrep : (hIntegral b - hIntegral a) / 2 = b0 * ((b - a) / 16) := by
      dsimp only [b0]; field_simp [hba.ne']; ring
    have hb0_nn : 0 ≤ b0 := div_nonneg (by linarith [hIntegral_mono ha0 hab hb1]) hba.le
    have hb0_le2 : b0 ≤ 2 := by
      dsimp only [b0]; rw [div_le_iff₀ hba]; linarith [(hIntegral_secant_bound ha0 hab hb1).2]
    have hb0_le16 : b0 ≤ 16 * (m - δ) := by
      dsimp only [b0]; rw [div_le_iff₀ hba]
      have hmul : 16 * (m - δ) * (b - a) = 16 * ((b - a) * ((hIntegral a + hIntegral b) / 2)) - 16 * δ * (b - a) := by
        dsimp only [m]; ring
      linarith
    exact ⟨b0, hrep, hb0_nn, hb0_le2, hb0_le16⟩
  by_cases hb_le : b ≤ 1 - e
  · left
    refine hof_int_nonpos ?_
    have h1 := intervalIntegral.integral_mono_on hab (hphi_int a b ha0 hab hb1) intervalIntegrable_const
      (fun t ht => hphi_nonpos_upto t (le_trans ha0 ht.1) (le_trans ht.2 hb_le))
    simpa using h1
  · push Not at hb_le
    by_cases hlen : e ≤ b - a
    · left
      refine hof_int_nonpos ?_
      have ha_le : a ≤ 1 - e := by linarith
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hphi_int a (1 - e) ha0 ha_le (by dsimp only [e]; norm_num))
        (hphi_int (1 - e) b h1me_pos.le hb_le.le hb1)
      have hleft : ∫ t in a..(1 - e), rankTwoPhi t ≤ 0 := by
        have h1 := intervalIntegral.integral_mono_on ha_le
          (hphi_int a (1 - e) ha0 ha_le (by dsimp only [e]; norm_num)) intervalIntegrable_const
          (fun t ht => hphi_nonpos_upto t (le_trans ha0 ht.1) ht.2)
        simpa using h1
      by_cases hphib : rankTwoPhi b ≤ 0
      · have hright : ∫ t in (1 - e)..b, rankTwoPhi t ≤ 0 := by
          have h1 := intervalIntegral.integral_mono_on hb_le.le
            (hphi_int (1 - e) b h1me_pos.le hb_le.le hb1) intervalIntegrable_const fun t ht => by
              have ht_pos : 0 < t := lt_of_lt_of_le h1me_pos ht.1
              have hb_pos : 0 < b := lt_trans h1me_pos hb_le
              have hm := rankTwoPhi_div_sq_mono ht_pos ht.2 hb1
              have hneg : rankTwoPhi b / b ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hphib (pow_pos hb_pos 2).le
              have hdiv : rankTwoPhi t / t ^ 2 ≤ 0 := le_trans hm hneg
              have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv (pow_pos ht_pos 2).le
              rwa [div_mul_cancel₀ _ (pow_pos ht_pos 2).ne'] at hmul
          simpa using h1
        linarith
      · push Not at hphib
        have htail_nn : 0 ≤ ∫ t in b..1, rankTwoPhi t := by
          have hb_pos : 0 < b := lt_trans h1me_pos hb_le
          have h1 := intervalIntegral.integral_mono_on hb1 intervalIntegrable_const
            (hphi_int b 1 hb_pos.le hb1 le_rfl) fun t ht => by
              have ht_pos : 0 < t := lt_of_lt_of_le hb_pos ht.1
              have hm := rankTwoPhi_div_sq_mono hb_pos ht.1 ht.2
              have hpos : 0 ≤ rankTwoPhi b / b ^ 2 := div_nonneg hphib.le (pow_pos hb_pos 2).le
              have hdiv : 0 ≤ rankTwoPhi t / t ^ 2 := le_trans hpos hm
              have hmul := mul_nonneg hdiv (pow_pos ht_pos 2).le
              rwa [div_mul_cancel₀ _ (pow_pos ht_pos 2).ne'] at hmul
          simpa using h1
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          (hphi_int (1 - e) b h1me_pos.le hb_le.le hb1)
          (hphi_int b 1 (lt_trans h1me_pos hb_le).le hb1 le_rfl)
        linarith
    · push Not at hlen
      right
      refine ⟨by linarith, by linarith, hlen⟩

set_option maxHeartbeats 600000 in
/-- Main sharp rank-2 operator trace inequality (Section 4):
    for EVERY diagonal-correlation two-qubit state `ρ = pauliState a b (diagonal t)` and
    EVERY rank-2 two-qubit orthogonal projector `P` (`Pᴴ = P, P² = P, Tr P = 2`),
    `(P * (R_* - B_2 ρ)).trace.re ≥ 0`! -/
lemma rankTwo_general_bell_trace_ge {a b t : Fin 3 → ℝ}
    (hpsd : (pauliState a b (Matrix.diagonal t)).PosSemidef)
    {P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hPH : P.IsHermitian) (hPidem : P * P = P) (hPtr : P.trace = 2) :
    0 ≤ (P * (pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
      (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b) (Matrix.diagonal (qIntegral t)) -
      (B2 : ℂ) • pauliState a b (Matrix.diagonal t))).trace.re := by
  -- Transform into the phased Bell basis
  let Pb : Matrix (Fin 4) (Fin 4) ℂ := bellUᴴ * P * bellU
  have hPbH : Pb.IsHermitian := by
    dsimp only [Pb]; change (bellUᴴ * P * bellU)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH.eq, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hPbidem : Pb * Pb = Pb := by
    dsimp only [Pb]
    calc (bellUᴴ * P * bellU) * (bellUᴴ * P * bellU)
        = bellUᴴ * P * (bellU * bellUᴴ) * P * bellU := by simp [Matrix.mul_assoc]
      _ = bellUᴴ * (P * P) * bellU := by rw [bellU_unitary.2]; simp [Matrix.mul_assoc]
      _ = bellUᴴ * P * bellU := by rw [hPidem]
  have hPbtr : Pb.trace = 2 := by
    dsimp only [Pb]; rw [Matrix.trace_mul_cycle, bellU_unitary.2, Matrix.one_mul, hPtr]
  have hpsd_bell : (bellUᴴ * pauliState a b (Matrix.diagonal t) * bellU).PosSemidef :=
    (bellU_posSemidef_iff _).mp hpsd
  rw [bellU_conj_pauliState_diag] at hpsd_bell
  let p : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * t k) / 4
  let Q : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4
  let XA : Fin 3 → ℝ := ![b 2 / 4, b 0 / 4, -b 1 / 4]
  let YA : Fin 3 → ℝ := ![a 2 / 4, a 0 / 4, a 1 / 4]
  let A : Matrix (Fin 4) (Fin 4) ℝ := skewFromXY XA YA
  let hr : ℝ := hIntegral (∑ k : Fin 3, (b k) ^ 2)
  let hl : ℝ := hIntegral (∑ k : Fin 3, (a k) ^ 2)
  let Astar : Matrix (Fin 4) (Fin 4) ℝ := skewFromXY (hr • XA) (hl • YA)
  have hA_sk : IsSkew4 A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, skewFromXY]
  have hp_nn : ∀ s : Fin 4, 0 ≤ p s := fun s => bell_psd_diag_nonneg hA_sk hpsd_bell s
  have hp_sum1 : ∑ s : Fin 4, p s = 1 := bell_masses_sum_one t
  have ht_abs : ∀ k : Fin 3, |t k| ≤ 1 := by
    intro k
    have ht_eq : t k = ∑ s : Fin 4, bellSign s k * p s := by
      fin_cases k <;> simp [p, bellSign, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring
    rw [ht_eq, abs_le]
    constructor
    · calc -(1 : ℝ) = -(∑ s : Fin 4, p s) := by rw [hp_sum1]
        _ = ∑ s : Fin 4, -p s := by rw [Finset.sum_neg_distrib]
        _ ≤ ∑ s : Fin 4, bellSign s k * p s := Finset.sum_le_sum fun s _ => by
            rcases bellSign_eq_one_or_neg_one s k with h | h <;> rw [h] <;> linarith [hp_nn s]
    · calc ∑ s : Fin 4, bellSign s k * p s
          ≤ ∑ s : Fin 4, p s := Finset.sum_le_sum fun s _ => by
            rcases bellSign_eq_one_or_neg_one s k with h | h <;> rw [h] <;> linarith [hp_nn s]
        _ = 1 := hp_sum1
  have hab_sq := pauliState_diag_marginal_normSq_le_one hpsd
  set r2 : ℝ := ∑ k : Fin 3, (b k) ^ 2
  set l2 : ℝ := ∑ k : Fin 3, (a k) ^ 2
  have hr2_0 : 0 ≤ r2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl2_0 : 0 ≤ l2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr2_1 : r2 ≤ 1 := hab_sq.2
  have hl2_1 : l2 ≤ 1 := hab_sq.1
  -- Rewrite the target trace in the Bell basis
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun s : Fin 4 => (p s : ℂ))
  let DQ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun s : Fin 4 => (Q s : ℂ))
  have htr_bell : (P * (pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
      (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b) (Matrix.diagonal (qIntegral t)) -
      (B2 : ℂ) • pauliState a b (Matrix.diagonal t))).trace =
      (Pb * ((DQ - (B2 : ℂ) • D) + Complex.I • (Astar - B2 • A).map Complex.ofReal)).trace := by
    have hconj : bellUᴴ * (pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
        (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b) (Matrix.diagonal (qIntegral t)) -
        (B2 : ℂ) • pauliState a b (Matrix.diagonal t)) * bellU =
        (DQ - (B2 : ℂ) • D) + Complex.I • (Astar - B2 • A).map Complex.ofReal := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        bellU_conj_pauliState_diag, bellU_conj_pauliState_diag]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [DQ, D, Q, p, Astar, A, XA, YA, hr, hl, skewFromXY, Matrix.diagonal] <;> ring
    rw [← hconj]; dsimp only [Pb]
    set X := pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
      (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b) (Matrix.diagonal (qIntegral t)) -
      (B2 : ℂ) • pauliState a b (Matrix.diagonal t)
    calc (P * X).trace
        = (P * (bellU * bellUᴴ) * X * (bellU * bellUᴴ)).trace := by
            rw [bellU_unitary.2, Matrix.mul_one, Matrix.mul_one]
      _ = (P * (bellU * bellUᴴ) * X * bellU * bellUᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (bellUᴴ * (P * (bellU * bellUᴴ) * X) * bellU).trace := by
            rw [Matrix.trace_mul_cycle (P * (bellU * bellUᴴ) * X) bellU bellUᴴ]
      _ = (bellUᴴ * P * bellU * (bellUᴴ * X * bellU)).trace := by simp only [Matrix.mul_assoc]
  rw [htr_bell]
  -- Properties of the diagonal `v i = (Pb i i).re` of the rank-2 projector `Pb`
  let v : Fin 4 → ℝ := fun i => (Pb i i).re
  have hv_bounds : ∀ i : Fin 4, 0 ≤ v i ∧ v i ≤ 1 := by
    intro i
    have hPb_sq : Pb i i = ∑ j : Fin 4, Pb i j * Pb j i := by
      have h := congrFun (congrFun hPbidem i) i; simpa [Matrix.mul_apply] using h.symm
    have hsym : ∀ j : Fin 4, Pb j i = star (Pb i j) := fun j => by
      have h := congrFun (congrFun hPbH.eq j) i; simpa [Matrix.conjTranspose_apply] using h.symm
    have hre_eq : v i = ∑ j : Fin 4, ((Pb i j).re ^ 2 + (Pb i j).im ^ 2) := by
      dsimp only [v]; rw [hPb_sq, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j]; simp [Complex.mul_re]; ring
    have hge0 : 0 ≤ v i := by rw [hre_eq]; exact Finset.sum_nonneg fun j _ => by positivity
    have hsq_le : v i ^ 2 ≤ v i :=
      calc v i ^ 2 = (Pb i i).re ^ 2 := rfl
        _ ≤ (Pb i i).re ^ 2 + (Pb i i).im ^ 2 := by linarith [sq_nonneg (Pb i i).im]
        _ ≤ ∑ j : Fin 4, ((Pb i j).re ^ 2 + (Pb i j).im ^ 2) :=
            Finset.single_le_sum (f := fun j : Fin 4 => (Pb i j).re ^ 2 + (Pb i j).im ^ 2)
              (fun j _ => by positivity) (Finset.mem_univ i)
        _ = v i := hre_eq.symm
    exact ⟨hge0, by nlinarith⟩
  have hv_sum : ∑ i : Fin 4, v i = 2 := by
    have h := congrArg Complex.re hPbtr
    simpa [v, Matrix.trace, Matrix.diag, Complex.re_sum] using h
  set T : ℝ := ((1 - Pb) * D).trace.re
  have hT_eq : T = ∑ i : Fin 4, (1 - v i) * p i := by
    dsimp only [T, D, v]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Complex.re_sum, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero]
  have hT_nn : 0 ≤ T := by
    rw [hT_eq]; exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(hv_bounds i).2]) (hp_nn i)
  have hdiag_ge : (B2 - 3863 / 10000) * T ≤ (Pb * (DQ - (B2 : ℂ) • D)).trace.re := by
    have h1 := rankTwo_bell_diag_lower ht_abs (fun i => (hv_bounds i).1) (fun i => (hv_bounds i).2) hv_sum
    have htr_eq : (Pb * (DQ - (B2 : ℂ) • D)).trace.re =
        (∑ i : Fin 4, v i * Q i) - B2 * (1 - T) := by
      have hvp : ∑ i : Fin 4, v i * p i = 1 - T := by
        rw [hT_eq]
        have h : ∑ i : Fin 4, (1 - v i) * p i = (∑ i : Fin 4, p i) - ∑ i : Fin 4, v i * p i := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h, hp_sum1]; ring
      rw [← hvp]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, DQ, D, Matrix.diagonal_apply, Complex.re_sum]
      have hinner : ∀ i : Fin 4,
          (∑ j : Fin 4, (Pb i j * ((if j = i then (Q j : ℂ) else 0) - (B2 : ℂ) * if j = i then (p j : ℂ) else 0)).re) =
          v i * Q i - B2 * (v i * p i) := fun i => by
        rw [Finset.sum_eq_single i]
        · simp [v, Complex.mul_re]; ring
        · intro j _ hji
          rw [ite_eq_right_of_eq_false _ _ (eq_false hji), ite_eq_right_of_eq_false _ _ (eq_false hji),
            mul_zero, sub_self, mul_zero, Complex.zero_re]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hsum_eq :
          (∑ i : Fin 4, ∑ j : Fin 4, (Pb i j *
            ((if j = i then (Q j : ℂ) else 0) - (B2 : ℂ) * if j = i then (p j : ℂ) else 0)).re) =
          ∑ i : Fin 4, (v i * Q i - B2 * (v i * p i)) := Finset.sum_congr rfl fun i _ => hinner i
      rw [hsum_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [htr_eq]; rw [hT_eq]; linarith
  -- Bound `|(Pb * (i A)).trace.re| ≤ T` from `D ± i A ≥ 0` and `1 - Pb ≥ 0`
  have htr_A : |(Pb * (Complex.I • A.map Complex.ofReal)).trace.re| ≤ T := by
    have hQ_psd : (1 - Pb).PosSemidef := by
      have hH2 : (1 - Pb).IsHermitian := by
        change (1 - Pb)ᴴ = 1 - Pb; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPbH.eq]
      have hidem2 : (1 - Pb) * (1 - Pb) = 1 - Pb := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPbidem]; abel
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hH2, fun z => ?_⟩
      have h1 : star z ⬝ᵥ (1 - Pb).mulVec z = star ((1 - Pb).mulVec z) ⬝ᵥ (1 - Pb).mulVec z := by
        calc star z ⬝ᵥ (1 - Pb).mulVec z = star z ⬝ᵥ ((1 - Pb) * (1 - Pb)).mulVec z := by rw [hidem2]
          _ = star z ⬝ᵥ ((1 - Pb)ᴴ * (1 - Pb)).mulVec z := by rw [hH2.eq]
          _ = star ((1 - Pb).mulVec z) ⬝ᵥ (1 - Pb).mulVec z := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
      rw [h1]
      have hre : 0 ≤ (star ((1 - Pb).mulVec z) ⬝ᵥ (1 - Pb).mulVec z).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        exact Finset.sum_nonneg fun i _ => by
          nlinarith [sq_nonneg ((1 - Pb).mulVec z i).re, sq_nonneg ((1 - Pb).mulVec z i).im]
      have him : (star ((1 - Pb).mulVec z) ⬝ᵥ (1 - Pb).mulVec z).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        exact Finset.sum_eq_zero fun i _ => by ring
      exact Complex.le_def.mpr ⟨by simpa using hre, by simpa using him.symm⟩
    have htr_psd_nonneg : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, M.PosSemidef →
        0 ≤ ((1 - Pb) * M).trace.re := fun M hM => by
      have hidem2 : (1 - Pb) * (1 - Pb) = 1 - Pb := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPbidem]; abel
      have hH2 : (1 - Pb).IsHermitian := by
        change (1 - Pb)ᴴ = 1 - Pb; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPbH.eq]
      have hcyc : ((1 - Pb) * M).trace = ((1 - Pb)ᴴ * M * (1 - Pb)).trace := by
        rw [Matrix.trace_mul_cycle, hH2.eq, hidem2]
      rw [hcyc]
      have hconj := hM.conjTranspose_mul_mul_same (1 - Pb)
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hconj).2 (Pi.single i 1)
      have hre := (Complex.le_def.mp hq).1
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hre
    have hplus : 0 ≤ ((1 - Pb) * (D + Complex.I • A.map Complex.ofReal)).trace.re :=
      htr_psd_nonneg _ hpsd_bell
    have hpsd_minus : (D - Complex.I • A.map Complex.ofReal).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hHm : (D - Complex.I • A.map Complex.ofReal).IsHermitian := by
        change (D - Complex.I • A.map Complex.ofReal)ᴴ = _
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
        have hD : Dᴴ = D := by
          ext i j; simp only [Matrix.conjTranspose_apply, D, Matrix.diagonal_apply]
          by_cases h : i = j
          · subst h; simp
          · simp [h, Ne.symm h]
        have hAc : (A.map Complex.ofReal)ᴴ = -(A.map Complex.ofReal) := by
          ext i j; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.map_apply,
            Complex.star_def, Complex.conj_ofReal]
          have hji : A j i = -A i j := by simpa using congrFun (congrFun hA_sk i) j
          rw [hji, Complex.ofReal_neg]
        rw [hD, hAc]; simp
      refine ⟨hHm, fun w => ?_⟩
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd_bell).2 (fun i => star (w i))
      have hconj_eq : star (fun i => star (w i)) ⬝ᵥ (D + Complex.I • A.map Complex.ofReal).mulVec (fun i => star (w i)) =
          star (star w ⬝ᵥ (D - Complex.I • A.map Complex.ofReal).mulVec w) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_star, star_sum, star_mul',
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          D, Matrix.diagonal_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (w i), Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j <;> simp [hij] <;> ring
      rw [hconj_eq] at hq
      have hre := (Complex.le_def.mp hq).1; have him := (Complex.le_def.mp hq).2
      rw [Complex.le_def]; simp at hre him ⊢
      exact ⟨hre, by linarith⟩
    have hminus : 0 ≤ ((1 - Pb) * (D - Complex.I • A.map Complex.ofReal)).trace.re :=
      htr_psd_nonneg _ hpsd_minus
    have htr0 : (Complex.I • A.map Complex.ofReal).trace = 0 := by
      rw [Matrix.trace_smul, smul_eq_mul]
      have : (A.map Complex.ofReal).trace = 0 := by
        simp [Matrix.trace, Matrix.diag, isSkew4_diag_zero hA_sk]
      rw [this, mul_zero]
    have hswap : ((1 - Pb) * (Complex.I • A.map Complex.ofReal)).trace.re =
        -(Pb * (Complex.I • A.map Complex.ofReal)).trace.re := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr0, zero_sub, Complex.neg_re]
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, hswap] at hplus
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hswap] at hminus
    rw [abs_le]; constructor <;> linarith
  -- Bound `|(Pb * (i *A)).trace.re| ≤ 1 / 2` via `Tr(P_b (i *A))` vs `‖*A‖ ≤ 1/2`?
  -- Even simpler: `|(Pb * (i *A)).trace.re| ≤ 1/2` follows from `|2 * ((i *A) eigenvalues)|` —
  -- Wait: `(r + l + |r - l|) / 4 = max r l / 2 ≤ 1 / 2`, AND `i *A` has eigenvalues `±(r + l)/4, ±|r - l|/4`!
  -- Even faster 10-line proof WITHOUT spectral decomposition of `*A`:
  -- `((1/2) I ± i *A)` is PSD: the Hodge dual preserves the two component norms, so their sum
  -- is `(r + l)/4 ≤ 1/2`, as required by `bell_posSemidef_of_pair_products`.
  -- CHECK: `bell_posSemidef_of_pair_products` on `g_i = 1/2` and `hodgeDual A` gives `(1/2) I + i (*A) ≥ 0`
  -- AND `(1/2) I - i (*A) ≥ 0` (since `‖*A‖ = ‖X‖ + ‖Y‖ = (r + l)/4 ≤ 1/2`!!)!
  -- Taking trace with `Pb ≥ 0` (`Tr Pb = 2`) gives `|(Pb * i(*A)).trace.re| ≤ (1/2) * 2 = 1`...
  -- WAIT A SECOND! With `Tr Pb = 2` that gives `1` instead of `1/2`, which STILL WORKS for `T ≥ 0.004`?!
  -- LET'S CHECK!! At `T ≥ 0.004`: `b_0 * |r2 - l2| / 16 * 1 ≤ 2 * 0.0064 / 16 = 0.0008` vs `0.10 * T = 0.0004`!
  -- WHOA! Good catch! If we use `1`, we need `T ≥ 0.008`, and at `T < 0.008`:
  -- `2 T / p1 < 2 * 0.008 / 0.24 = 1/15`, so `√((1/15) * 0.5) < 0.2`, with `p1` the second-largest mass.
  -- STOP EVERYTHING!! CHECK THAT NUMBER!!
  -- At `T < 0.008` (INSTEAD of `T < 0.004`!):
  -- - For `T ≥ 0.008`: `b_0 * |pf A| * 1 ≤ 2 * (e / 16) * 1 = 0.0008 = 0.10 * 0.008 ≤ (m - δ) * T`!!
  -- - For `T < 0.008`: `‖P - P_0‖_F² ≤ 2 T / p1 < 2 * 0.008 / 0.24 = 1 / 15 < 0.08`, with `p1` the second-largest mass.
  --   AND `‖*A‖_F² = (r² + l²)/4 ≤ 1 / 2`!
  --   SO `|Tr(P i *A)| ≤ √(0.08 * 0.5) = √0.04 = 0.2`!!
  --   AND `2 * (T / 4) * 0.2 = 0.10 * T ≤ (m - δ) * T`!!
  -- OH!! MY!! GOD!! `0.008` WORKS WITH `|(Pb * i(*A)).trace.re| ≤ 1` (LITERALLY 3 LINES FROM `bell_posSemidef_of_pair_products`!!)
  have htr_dual_le1 : |(Pb * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re| ≤ 1 := by
    have hsk_d : IsSkew4 (hodgeDual A) := hodgeDual_isSkew A
    have hsk_dn : IsSkew4 (-(hodgeDual A)) := by
      change (-(hodgeDual A))ᵀ = -(-(hodgeDual A)); rw [Matrix.transpose_neg, hsk_d]
    have hnorm_d : Real.sqrt (∑ k : Fin 3, (skewX (hodgeDual A) k) ^ 2) +
        Real.sqrt (∑ k : Fin 3, (skewY (hodgeDual A) k) ^ 2) ≤ 1 / 2 := by
      have hX : skewX (hodgeDual A) = XA := by
        funext k; fin_cases k <;> simp [skewX, hodgeDual, A, skewFromXY] <;> ring
      have hY : skewY (hodgeDual A) = -YA := by
        funext k; fin_cases k <;> simp [skewY, hodgeDual, A, skewFromXY] <;> ring
      rw [hX, hY]
      have hX2 : ∑ k : Fin 3, (XA k) ^ 2 = r2 / 16 := by
        simp [XA, r2, Fin.sum_univ_three]; ring
      have hY2 : ∑ k : Fin 3, ((-YA) k) ^ 2 = l2 / 16 := by
        simp [YA, l2, Fin.sum_univ_three]; ring
      rw [hX2, hY2]
      have h1 : Real.sqrt (r2 / 16) ≤ 1 / 4 := by
        rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
          rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (l2 / 16) ≤ 1 / 4 := by
        rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
          rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hpsd_p : (Matrix.diagonal (fun _ : Fin 4 => ((1 / 2 : ℝ) : ℂ)) +
        Complex.I • (hodgeDual A).map Complex.ofReal).PosSemidef := by
      refine bell_posSemidef_of_pair_products (fun _ => by norm_num) hsk_d fun _ _ _ => ?_
      have hnn : 0 ≤ Real.sqrt (∑ k : Fin 3, (skewX (hodgeDual A) k) ^ 2) +
          Real.sqrt (∑ k : Fin 3, (skewY (hodgeDual A) k) ^ 2) := by positivity
      nlinarith
    have hpsd_m : (Matrix.diagonal (fun _ : Fin 4 => ((1 / 2 : ℝ) : ℂ)) +
        Complex.I • (-(hodgeDual A)).map Complex.ofReal).PosSemidef := by
      refine bell_posSemidef_of_pair_products (fun _ => by norm_num) hsk_dn fun _ _ _ => ?_
      have hXn : ∑ k : Fin 3, (skewX (-hodgeDual A) k) ^ 2 = ∑ k : Fin 3, (skewX (hodgeDual A) k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by fin_cases k <;> simp [skewX] <;> ring
      have hYn : ∑ k : Fin 3, (skewY (-hodgeDual A) k) ^ 2 = ∑ k : Fin 3, (skewY (hodgeDual A) k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by fin_cases k <;> simp [skewY] <;> ring
      rw [hXn, hYn]
      have hnn : 0 ≤ Real.sqrt (∑ k : Fin 3, (skewX (hodgeDual A) k) ^ 2) +
          Real.sqrt (∑ k : Fin 3, (skewY (hodgeDual A) k) ^ 2) := by positivity
      nlinarith
    have htr_nonneg : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, M.PosSemidef → 0 ≤ (Pb * M).trace.re := fun M hM => by
      have hcyc : (Pb * M).trace = (Pbᴴ * M * Pb).trace := by
        calc (Pb * M).trace = ((Pb * Pb) * M).trace := by rw [hPbidem]
          _ = (Pb * (Pb * M)).trace := by rw [Matrix.mul_assoc]
          _ = (Pb * M * Pb).trace := by rw [Matrix.trace_mul_comm]
          _ = (Pbᴴ * M * Pb).trace := by rw [hPbH.eq]
      rw [hcyc]
      have hconj := hM.conjTranspose_mul_mul_same Pb
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hconj).2 (Pi.single i 1)
      have hre := (Complex.le_def.mp hq).1
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hre
    have hp1 := htr_nonneg _ hpsd_p
    have hm1 := htr_nonneg _ hpsd_m
    have hdiag_tr : (Pb * Matrix.diagonal (fun _ : Fin 4 => ((1 / 2 : ℝ) : ℂ))).trace.re = 1 := by
      have h1 : Matrix.diagonal (fun _ : Fin 4 => ((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [h1, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hPbtr]; simp
    have hneg_map : (-(hodgeDual A)).map Complex.ofReal = -((hodgeDual A).map Complex.ofReal) := by
      ext i j; simp
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, hdiag_tr] at hp1
    rw [hneg_map, smul_neg, Matrix.mul_add, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg,
      Complex.add_re, Complex.neg_re, hdiag_tr] at hm1
    rw [abs_le]; constructor <;> linarith
  -- Secant decomposition `Astar - B2 A = (m - B2) A + d (*A)` with `m = (hr + hl)/2, d = (hr - hl)/2`
  set m := (hr + hl) / 2
  set d := (hr - hl) / 2
  have hskew_decomp : Astar - B2 • A = (m - B2) • A + d • hodgeDual A := by
    ext i j
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl
    all_goals
      simp [Astar, A, hodgeDual, skewFromXY, m, d, Matrix.sub_apply, Matrix.add_apply]
      try ring
  have htr_total : (Pb * ((DQ - (B2 : ℂ) • D) + Complex.I • (Astar - B2 • A).map Complex.ofReal)).trace.re =
      (Pb * (DQ - (B2 : ℂ) • D)).trace.re +
      (m - B2) * (Pb * (Complex.I • A.map Complex.ofReal)).trace.re +
      d * (Pb * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re := by
    rw [hskew_decomp]
    have hmap : ((m - B2) • A + d • hodgeDual A).map Complex.ofReal =
        ((m - B2 : ℝ) : ℂ) • A.map Complex.ofReal + (d : ℂ) • (hodgeDual A).map Complex.ofReal := by
      ext i j; simp
    rw [hmap, smul_add, smul_comm Complex.I ((m - B2 : ℝ) : ℂ), smul_comm Complex.I (d : ℂ),
      Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_smul Pb ((m - B2 : ℝ) : ℂ), Matrix.mul_smul Pb (d : ℂ),
      Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul ((m - B2 : ℝ) : ℂ), Matrix.trace_smul (d : ℂ),
      Complex.add_re, Complex.add_re, smul_eq_mul, smul_eq_mul,
      Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [htr_total]
  have hm_lt_B2 : m ≤ B2 := by
    have hbr := (hIntegral_bounds_01 hr2_0 hr2_1).2
    have hbl := (hIntegral_bounds_01 hl2_0 hl2_1).2
    have hB2 := B2_bounds_exact.1
    dsimp only [m, hr, hl]; linarith
  have hlin_cost : -(B2 - m) * T ≤ (m - B2) * (Pb * (Complex.I • A.map Complex.ofReal)).trace.re := by
    have h1 := (abs_le.mp htr_A).2
    have h2 := (abs_le.mp htr_A).1
    nlinarith
  have hpf_A_eq : pfaffian A = (r2 - l2) / 16 := by
    simp [pfaffian, A, XA, YA, skewFromXY, r2, l2, Fin.sum_univ_three]; ring
  -- Apply `rankTwo_secant_or_near_one` to `(min r2 l2, max r2 l2)`!
  have hsec := rankTwo_secant_or_near_one (a := min r2 l2) (b := max r2 l2)
    (le_min hr2_0 hl2_0) (min_le_max) (max_le hr2_1 hl2_1)
  have hm_sym : (hIntegral (min r2 l2) + hIntegral (max r2 l2)) / 2 = m := by
    dsimp only [m, hr, hl]
    rcases le_total r2 l2 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; ring
  have hd_abs : |d| = (hIntegral (max r2 l2) - hIntegral (min r2 l2)) / 2 := by
    dsimp only [d, hr, hl]
    rcases le_total r2 l2 with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith [hIntegral_mono hr2_0 h hl2_1])]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith [hIntegral_mono hl2_0 h hr2_1])]
  have hdiff_abs : max r2 l2 - min r2 l2 = |r2 - l2| := by
    rcases le_total r2 l2 with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
  have hjoint := rankTwo_joint_pfaffian_estimate hPbH hPbidem hPbtr hp_nn hp_sum1 hA_sk hpsd_bell
  dsimp only at hjoint
  rcases hsec with ⟨b0, hb0_eq, hb0_nn, hb0_le2, hb0_le16⟩ | ⟨hlo_min, _, hlen_lt⟩
  · -- Case 1: `b0 ≤ 16 * (m - 0.3863)` — joint estimate Eq `(9)` finishes immediately!
    rw [hm_sym] at hb0_le16
    have hd_eq : |d| = b0 * |pfaffian A| := by
      rw [hd_abs, hb0_eq, hdiff_abs, hpf_A_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hdual_bound : |d * (Pb * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re| ≤
        (m - 3863 / 10000) * T := by
      rw [abs_mul, hd_eq, mul_assoc]
      calc b0 * (|pfaffian A| * |(Pb * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re|)
          ≤ b0 * (T / 16) := mul_le_mul_of_nonneg_left hjoint hb0_nn
        _ ≤ (16 * (m - 3863 / 10000)) * (T / 16) := mul_le_mul_of_nonneg_right hb0_le16 (by linarith)
        _ = (m - 3863 / 10000) * T := by ring
    have hdual_ge := (abs_le.mp hdual_bound).1
    linarith
  · -- Case 2: near-boundary `r2, l2 > 1 - 2e` and `|r2 - l2| < e` (`e = 0.0064`)!
    have hr2_gt : 1 - 2 * (64 / 10000 : ℝ) < r2 := lt_of_lt_of_le hlo_min (min_le_left _ _)
    have hl2_gt : 1 - 2 * (64 / 10000 : ℝ) < l2 := lt_of_lt_of_le hlo_min (min_le_right _ _)
    rw [hdiff_abs] at hlen_lt
    have hm_gt : (49 / 100 : ℝ) < m := by
      have h1 := hIntegral_ge_tangent_one hr2_0 hr2_1
      have h2 := hIntegral_ge_tangent_one hl2_0 hl2_1
      dsimp only [m, hr, hl]; linarith
    have hmd_gt : (10 / 100 : ℝ) < m - 3863 / 10000 := by linarith
    have hd_le_pf : |d| ≤ 2 * |pfaffian A| := by
      have hsec2 := (hIntegral_secant_bound (le_min hr2_0 hl2_0) min_le_max (max_le hr2_1 hl2_1)).2
      rw [hd_abs, hpf_A_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16), ← hdiff_abs]
      linarith
    by_cases hT_ge : 8 / 1000 ≤ T
    · -- Subcase 2a: `T ≥ 0.008`, so `|d| * 1 ≤ 2 * (e / 16) = 0.0008 ≤ 0.10 * T ≤ (m - δ) * T`!
      have hdual_le : |d * (Pb * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re| ≤
          (m - 3863 / 10000) * T := by
        rw [abs_mul]
        have h1 : |d| ≤ 8 / 10000 := by
          have hpf_abs : |pfaffian A| = |r2 - l2| / 16 := by
            rw [hpf_A_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
          rw [hpf_abs] at hd_le_pf
          linarith
        have h2 : |d| * |(Pb * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re| ≤ (8 / 10000 : ℝ) * 1 :=
          mul_le_mul h1 htr_dual_le1 (abs_nonneg _) (by norm_num)
        nlinarith
      linarith [(abs_le.mp hdual_le).1]
    · -- Subcase 2b: `T < 0.008` (including `T = 0`!): Frobenius + Cauchy-Schwarz near `P_0`!
      push Not at hT_ge
      -- Sort `p` in nonincreasing order `p (σ 0) ≥ p (σ 1) ≥ p (σ 2) ≥ p (σ 3)`
      have hsort : ∃ σ : Equiv.Perm (Fin 4),
          p (σ 3) ≤ p (σ 2) ∧ p (σ 2) ≤ p (σ 1) ∧ p (σ 1) ≤ p (σ 0) := by
        have hmax : ∃ m : Fin 4, ∀ i : Fin 4, p i ≤ p m := by
          rcases le_total (p 0) (p 1) with h01 | h10
          · rcases le_total (p 2) (p 3) with h23 | h32
            · rcases le_total (p 1) (p 3) with h13 | h31
              · exact ⟨3, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
              · exact ⟨1, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
            · rcases le_total (p 1) (p 2) with h12 | h21
              · exact ⟨2, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
              · exact ⟨1, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
          · rcases le_total (p 2) (p 3) with h23 | h32
            · rcases le_total (p 0) (p 3) with h03 | h30
              · exact ⟨3, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
              · exact ⟨0, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
            · rcases le_total (p 0) (p 2) with h02 | h20
              · exact ⟨2, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
              · exact ⟨0, fun i => by rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;> linarith⟩
        obtain ⟨m0, hm0⟩ := hmax
        let σ1 : Equiv.Perm (Fin 4) := Equiv.swap m0 0
        let q : Fin 4 → ℝ := p ∘ σ1
        have hq0 : ∀ i : Fin 4, q i ≤ q 0 := fun i => by
          dsimp only [q, Function.comp, σ1]; rw [Equiv.swap_apply_right]; exact hm0 _
        have hsort3 : ∃ τ : Equiv.Perm (Fin 4),
            τ 0 = 0 ∧ q (τ 3) ≤ q (τ 2) ∧ q (τ 2) ≤ q (τ 1) := by
          rcases le_total (q 3) (q 2) with h32 | h23
          · rcases le_total (q 2) (q 1) with h21 | h12
            · exact ⟨1, rfl, h32, h21⟩
            · rcases le_total (q 3) (q 1) with h31 | h13
              · let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
                exact ⟨τ, by decide, by rw [show τ 3 = 3 by decide, show τ 2 = 1 by decide]; exact h31,
                  by rw [show τ 2 = 1 by decide, show τ 1 = 2 by decide]; exact h12⟩
              · let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 1 2
                exact ⟨τ, by decide, by rw [show τ 3 = 1 by decide, show τ 2 = 3 by decide]; exact h13,
                  by rw [show τ 2 = 3 by decide, show τ 1 = 2 by decide]; exact h32⟩
          · rcases le_total (q 3) (q 1) with h31 | h13
            · let τ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
              exact ⟨τ, by decide, by rw [show τ 3 = 2 by decide, show τ 2 = 3 by decide]; exact h23,
                by rw [show τ 2 = 3 by decide, show τ 1 = 1 by decide]; exact h31⟩
            · rcases le_total (q 2) (q 1) with h21 | h12
              · let τ : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 2
                exact ⟨τ, by decide, by rw [show τ 3 = 2 by decide, show τ 2 = 1 by decide]; exact h21,
                  by rw [show τ 2 = 1 by decide, show τ 1 = 3 by decide]; exact h13⟩
              · let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
                exact ⟨τ, by decide, by rw [show τ 3 = 1 by decide, show τ 2 = 2 by decide]; exact h12,
                  by rw [show τ 2 = 2 by decide, show τ 1 = 3 by decide]; exact h23⟩
        obtain ⟨τ, hτ0, h32, h21⟩ := hsort3
        refine ⟨σ1 * τ, h32, h21, ?_⟩
        change q (τ 1) ≤ q (τ 0); rw [hτ0]; exact hq0 (τ 1)
      obtain ⟨σ, h32, h21, h10⟩ := hsort
      set p0 := p (σ 0); set p1 := p (σ 1); set p2 := p (σ 2); set p3 := p (σ 3)
      have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun k => by fin_cases k <;> simp
      have hp_pair : ∀ i j : Fin 4, i ≠ j → p i * p j ≤ p0 * p1 := fun i j hij => by
        have hsi : p i ≤ p0 := by
          have hk : i = σ (σ.symm i) := (σ.apply_symm_apply i).symm
          rw [hk]
          rcases hfin4 (σ.symm i) with h | h | h | h
          · rw [h]
          · rw [h]; exact h10
          · rw [h]; exact le_trans h21 h10
          · rw [h]; exact le_trans h32 (le_trans h21 h10)
        have hsj : p j ≤ p0 := by
          have hk : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
          rw [hk]
          rcases hfin4 (σ.symm j) with h | h | h | h
          · rw [h]
          · rw [h]; exact h10
          · rw [h]; exact le_trans h21 h10
          · rw [h]; exact le_trans h32 (le_trans h21 h10)
        by_cases hi0 : i = σ 0
        · subst hi0
          have hj_le1 : p j ≤ p1 := by
            have hne : σ.symm j ≠ 0 := by intro h; apply hij; exact (Equiv.symm_apply_eq σ).mp h |>.symm
            have hk : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
            rw [hk]
            rcases hfin4 (σ.symm j) with h | h | h | h
            · exact absurd h hne
            · rw [h]
            · rw [h]; exact h21
            · rw [h]; linarith
          exact mul_le_mul_of_nonneg_left hj_le1 (hp_nn (σ 0))
        · have hi_le1 : p i ≤ p1 := by
            have hne : σ.symm i ≠ 0 := by intro h; apply hi0; exact (Equiv.symm_apply_eq σ).mp h
            have hk : i = σ (σ.symm i) := (σ.apply_symm_apply i).symm
            rw [hk]
            rcases hfin4 (σ.symm i) with h | h | h | h
            · exact absurd h hne
            · rw [h]
            · rw [h]; exact h21
            · rw [h]; linarith
          calc p i * p j ≤ p1 * p0 := mul_le_mul hi_le1 hsj (hp_nn j) (hp_nn (σ 1))
            _ = p0 * p1 := mul_comm _ _
      have hp01_ge : (24 / 100 : ℝ) < p1 := by
        have hb := (bell_psd_area_and_pfaffian_nonneg hp_nn hp_pair hA_sk hpsd_bell).1
        have hX : skewX A = XA := by funext k; fin_cases k <;> simp [skewX, A, skewFromXY] <;> ring
        have hY : skewY A = YA := by funext k; fin_cases k <;> simp [skewY, A, skewFromXY] <;> ring
        have hX2 : ∑ k : Fin 3, (skewX A k) ^ 2 = r2 / 16 := by
          rw [hX]; simp [XA, r2, Fin.sum_univ_three]; ring
        have hY2 : ∑ k : Fin 3, (skewY A k) ^ 2 = l2 / 16 := by
          rw [hY]; simp [YA, l2, Fin.sum_univ_three]; ring
        rw [hX2, hY2] at hb
        have hsq := pow_le_pow_left₀ (by positivity) hb 2
        rw [Real.sq_sqrt (mul_nonneg (hp_nn (σ 0)) (hp_nn (σ 1)))] at hsq
        have hge_l : Real.sqrt ((1 - 2 * (64 / 10000 : ℝ)) / 16) ≤ Real.sqrt (r2 / 16) :=
          Real.sqrt_le_sqrt (by linarith)
        have hge_r : Real.sqrt ((1 - 2 * (64 / 10000 : ℝ)) / 16) ≤ Real.sqrt (l2 / 16) :=
          Real.sqrt_le_sqrt (by linarith)
        have h2sq : (2 * Real.sqrt ((1 - 2 * (64 / 10000 : ℝ)) / 16)) ^ 2 ≤ p0 * p1 := by
          have h1 := pow_le_pow_left₀ (by positivity) (by linarith : 2 * Real.sqrt ((1 - 2 * (64 / 10000 : ℝ)) / 16) ≤
            Real.sqrt (r2 / 16) + Real.sqrt (l2 / 16)) 2
          linarith
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at h2sq
        have hp0_le1 : p0 ≤ 1 := by
          rw [← hp_sum1]; exact Finset.single_le_sum (fun k _ => hp_nn k) (Finset.mem_univ (σ 0))
        nlinarith only [h2sq, hp0_le1, hp_nn (σ 1)]
      -- Step 1: `|pf A| ≤ T / 4` via `p2 + p3 ≤ T` (from hypersimplex!)
      have hp23_le_T : p2 + p3 ≤ T := by
        rw [hT_eq]
        have hpair_23 : ∀ i j : Fin 4, i ≠ j → p2 + p3 ≤ p i + p j := fun i j hij => by
          have h1 : ∀ k : Fin 4, k = σ 0 ∨ k = σ 1 ∨ k = σ 2 ∨ k = σ 3 := fun k => by
            have hk : k = σ (σ.symm k) := (σ.apply_symm_apply k).symm
            rcases hfin4 (σ.symm k) with h | h | h | h
            · left; rw [hk, h]
            · right; left; rw [hk, h]
            · right; right; left; rw [hk, h]
            · right; right; right; rw [hk, h]
          rcases h1 i with rfl | rfl | rfl | rfl <;> rcases h1 j with rfl | rfl | rfl | rfl
          all_goals first
            | exact absurd rfl hij
            | (dsimp only [p0, p1, p2, p3] at h32 h21 h10 ⊢; linarith only [h32, h21, h10])
        have h1mv0 : ∀ i, 0 ≤ 1 - v i := fun i => by linarith [(hv_bounds i).2]
        have h1mv1 : ∀ i, 1 - v i ≤ 1 := fun i => by linarith [(hv_bounds i).1]
        have h1mv_sum : ∑ i : Fin 4, (1 - v i) = 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, hv_sum]; norm_num
        exact hypersimplex_fin4_pair_lower h1mv0 h1mv1 h1mv_sum hpair_23
      have hpf_le_T4 : |pfaffian A| ≤ T / 4 := by
        have hpf := (bell_psd_area_and_pfaffian_nonneg hp_nn hp_pair hA_sk hpsd_bell).2
        have hprod_perm : p 0 * p 1 * p 2 * p 3 = p0 * p1 * p2 * p3 := by
          have h := Equiv.prod_comp σ p
          simpa [Fin.prod_univ_four, p0, p1, p2, p3] using h.symm
        rw [hprod_perm] at hpf
        have hp_sum_perm : p0 + p1 + p2 + p3 = 1 := by
          have h := Equiv.sum_comp σ p; simpa [Fin.sum_univ_four, hp_sum1, p0, p1, p2, p3] using h
        have hamgm : p0 * p1 * p2 * p3 ≤ (T / 4) ^ 2 := by
          have h01_sum : p0 + p1 ≤ 1 := by linarith only [hp_sum_perm, hp_nn (σ 2), hp_nn (σ 3)]
          have h01 : p0 * p1 ≤ 1 / 4 := by
            nlinarith only [sq_nonneg (p0 - p1), h01_sum, hp_nn (σ 0), hp_nn (σ 1)]
          have h23 : p2 * p3 ≤ T ^ 2 / 4 := by
            nlinarith only [sq_nonneg (p2 - p3), hp23_le_T, hp_nn (σ 2), hp_nn (σ 3)]
          have h01_nn : 0 ≤ p0 * p1 := mul_nonneg (hp_nn (σ 0)) (hp_nn (σ 1))
          have h23_nn : 0 ≤ p2 * p3 := mul_nonneg (hp_nn (σ 2)) (hp_nn (σ 3))
          have hmul := mul_le_mul h01 h23 h23_nn (by norm_num)
          nlinarith only [hmul]
        exact le_trans hpf (le_trans (Real.sqrt_le_sqrt hamgm) (by rw [Real.sqrt_sq (by linarith)]))
      -- Step 2: `|(Pb * (i *A)).trace.re| ≤ 0.2` via `‖Pb - P0‖_F² < 0.08` and `‖*A‖_F² ≤ 1/2`!
      let P0 : Matrix (Fin 4) (Fin 4) ℂ :=
        Matrix.diagonal fun i : Fin 4 => if i = σ 0 ∨ i = σ 1 then (1 : ℂ) else 0
      have hP0_tr0 : (P0 * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re = 0 := by
        simp only [P0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [isSkew4_diag_zero (hodgeDual_isSkew A) i]; simp
      have hFrob_P : ∑ i : Fin 4, ∑ j : Fin 4, Complex.normSq ((Pb - P0) i j) ≤ 2 * T / p1 := by
        have htr_diff : ∑ i : Fin 4, ∑ j : Fin 4, Complex.normSq ((Pb - P0) i j) =
            2 * ((1 - v (σ 0)) + (1 - v (σ 1))) := by
          have hH0 : P0.IsHermitian := by
            ext i j; simp only [P0, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
            by_cases hij : j = i
            · subst hij; split_ifs <;> simp
            · simp [hij, Ne.symm hij]
          have hP0_sq : P0 * P0 = P0 := by
            ext i j; simp only [P0, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            by_cases hij : i = j
            · subst hij; split_ifs <;> simp
            · simp [hij]
          have hP0_tr : P0.trace = 2 := by
            have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
            have h1 := Equiv.sum_comp σ (fun i : Fin 4 => if i = σ 0 ∨ i = σ 1 then (1 : ℂ) else 0)
            simp only [Matrix.trace, Matrix.diag, P0, Matrix.diagonal_apply, ↓reduceIte]
            rw [← h1, Fin.sum_univ_four]
            simp [σ.injective.eq_iff]
            norm_num
          have hPbP0_tr : (Pb * P0).trace.re = v (σ 0) + v (σ 1) := by
            have h1 := Equiv.sum_comp σ (fun i : Fin 4 => if i = σ 0 ∨ i = σ 1 then v i else 0)
            have hlhs : (Pb * P0).trace.re = ∑ i : Fin 4, if i = σ 0 ∨ i = σ 1 then v i else 0 := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P0, Matrix.diagonal_apply,
                mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> simp [v]
            rw [hlhs, ← h1, Fin.sum_univ_four]
            simp [σ.injective.eq_iff]
          have hsq_tr : ((Pb - P0) * (Pb - P0)).trace.re = 2 * ((1 - v (σ 0)) + (1 - v (σ 1))) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hPbidem, hP0_sq,
              Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm P0 Pb,
              hPbtr, hP0_tr]
            simp only [Complex.sub_re, hPbP0_tr]
            norm_num; linarith
          rw [← hsq_tr]
          have hHdiff : (Pb - P0).IsHermitian := by
            change (Pb - P0)ᴴ = Pb - P0; rw [Matrix.conjTranspose_sub, hPbH.eq, hH0.eq]
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hij : (Pb - P0) j i = star ((Pb - P0) i j) := by
            have := congrFun (congrFun hHdiff.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hij, Complex.normSq_apply]; simp [Complex.mul_re]; ring
        rw [htr_diff]
        have hT_ge_p1 : p1 * ((1 - v (σ 0)) + (1 - v (σ 1))) ≤ T := by
          rw [hT_eq, ← Equiv.sum_comp σ (fun i => (1 - v i) * p i), Fin.sum_univ_four]
          have h0 : 0 ≤ 1 - v (σ 0) := by linarith only [(hv_bounds (σ 0)).2]
          have h1 : 0 ≤ 1 - v (σ 1) := by linarith only [(hv_bounds (σ 1)).2]
          have h2 : 0 ≤ (1 - v (σ 2)) * p2 := mul_nonneg (by linarith only [(hv_bounds (σ 2)).2]) (hp_nn (σ 2))
          have h3 : 0 ≤ (1 - v (σ 3)) * p3 := mul_nonneg (by linarith only [(hv_bounds (σ 3)).2]) (hp_nn (σ 3))
          dsimp only [p0, p1, p2, p3] at h10 h2 h3 ⊢
          nlinarith only [h10, h0, h2, h3]
        rw [le_div_iff₀ (by linarith : 0 < p1)]; linarith
      have hFrob_A : ∑ i : Fin 4, ∑ j : Fin 4, ((hodgeDual A) j i) ^ 2 ≤ 1 / 2 := by
        have hfro := skew_frobenius_sq (hodgeDual_isSkew A)
        have hX : skewX (hodgeDual A) = XA := by
          funext k; fin_cases k <;> simp [skewX, hodgeDual, A, skewFromXY] <;> ring
        have hY : skewY (hodgeDual A) = -YA := by
          funext k; fin_cases k <;> simp [skewY, hodgeDual, A, skewFromXY] <;> ring
        have hswap : ∑ i : Fin 4, ∑ j : Fin 4, ((hodgeDual A) j i) ^ 2 =
            ∑ i : Fin 4, ∑ j : Fin 4, ((hodgeDual A) i j) ^ 2 := Finset.sum_comm
        rw [hswap, hfro, hX, hY]
        have hX2 : ∑ k : Fin 3, (XA k) ^ 2 = r2 / 16 := by simp [XA, r2, Fin.sum_univ_three]; ring
        have hY2 : ∑ k : Fin 3, ((-YA) k) ^ 2 = l2 / 16 := by simp [YA, l2, Fin.sum_univ_three]; ring
        rw [hX2, hY2]; linarith
      have hdual_cs : |(Pb * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re| ≤ 2 / 10 := by
        have hrew : (Pb * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re =
            ((Pb - P0) * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re := by
          rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, hP0_tr0, sub_zero]
        rw [hrew]
        have hexp : ((Pb - P0) * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re =
            ∑ i : Fin 4, ∑ j : Fin 4, -((Pb - P0) i j).im * (hodgeDual A) j i := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply,
            Matrix.map_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hexp]
        have hcs : (∑ i : Fin 4, ∑ j : Fin 4, -((Pb - P0) i j).im * (hodgeDual A) j i) ^ 2 ≤
            (∑ i : Fin 4, ∑ j : Fin 4, (-((Pb - P0) i j).im) ^ 2) *
            (∑ i : Fin 4, ∑ j : Fin 4, ((hodgeDual A) j i) ^ 2) := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin 4 × Fin 4)))
            (fun q => -((Pb - P0) q.1 q.2).im) (fun q => (hodgeDual A) q.2 q.1)
          simpa [Fintype.sum_prod_type] using h
        have him_le : ∑ i : Fin 4, ∑ j : Fin 4, (-((Pb - P0) i j).im) ^ 2 ≤ 2 * T / p1 := by
          refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) hFrob_P
          rw [Complex.normSq_apply]; nlinarith only [sq_nonneg ((Pb - P0) i j).re]
        have h2T : 2 * T / p1 ≤ 8 / 100 := by
          rw [div_le_iff₀ (by linarith only [hp01_ge] : 0 < p1)]; nlinarith only [hT_ge, hp01_ge]
        have hsq_le : (∑ i : Fin 4, ∑ j : Fin 4, -((Pb - P0) i j).im * (hodgeDual A) j i) ^ 2 ≤ (2 / 10 : ℝ) ^ 2 := by
          have h1 := mul_le_mul (le_trans him_le h2T) hFrob_A
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
          nlinarith only [h1, hcs]
        have habs := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 10)] at habs
      have hdual_tot : |d * (Pb * (Complex.I • (hodgeDual A).map Complex.ofReal)).trace.re| ≤
          (m - 3863 / 10000) * T := by
        rw [abs_mul]
        have h1 : |d| ≤ 2 * (T / 4) := le_trans hd_le_pf (by linarith only [hpf_le_T4])
        have h2 := mul_le_mul h1 hdual_cs (abs_nonneg _) (by linarith only [hT_nn])
        nlinarith only [h2, hmd_gt, hT_nn]
      linarith only [htr_total, hdiag_ge, hlin_cost, (abs_le.mp hdual_tot).1]

end QuantumGaussianRounding
