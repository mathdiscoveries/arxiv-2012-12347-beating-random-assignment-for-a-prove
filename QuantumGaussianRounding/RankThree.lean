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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Rank-Three Rounding Bound `B_3 = (3 + 3 f(1/3)) / 4`

Section 8 of draft 4 gives the diagonal and skew bounds in equation (13) and the
estimate for `0 ≤ S ≤ 1` in equation (15). The secant bounds appear in Section 5,
equation (5). Section and equation references below follow the proof notes
*Proof of the Gaussian rounding bounds* (`proof.md`).

This module implements Section 5 of the notes in pure-kernel Lean 4.
- Diagonal bound `Q_s ≤ (1 - B_3) + 0.39 p_s` for `|t_k| ≤ 1` and nonnegative Bell masses. With
  `S = 1 - 4 p_s`, it uses Eq `(11)` for `0 ≤ S ≤ 1` (all coordinates nonnegative, two negative, and
  one negative with `a ≤ S`, `a > S ∧ d' < S`, `a > S ∧ d' ≥ S`) and a separate positive-part
  estimate for `S < 0`.
- Complementary-scaled skew operator norm bound Eq `(10)`:
  `‖D^{-1/2} (B_3 A - A_*) D^{-1/2}‖ ≤ B_3 - 0.39`.
- Radial continuity of `qIntegral` and `hIntegral` extends the interior bound
  `R_* - B_3 ρ ≤ (1 - B_3) I` to all two-qubit states with diagonal Pauli correlations,
  including states with zero Bell masses. In `AggregationAndSharpness`, `edge_guarantee_general`
  uses `expectedEdgeValue_eq_rotated_schwinger` to rotate to this frame and takes the trace
  against the complementary projector in the rank-three case.
-/

@[expose] public section

namespace QuantumGaussianRounding

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Topology

/-! ## Diagonal Bound: Eq `(11)` Across All Sign Patterns and `Q_s ≤ (1 - B_3) + 0.39 p_s` -/

/-- For `0 < z < 1`, convexity of `H_z(v) = -(1/2) log (1 - z v²)` on `[-1, 1]` yields
    `∏_k (1 - z u_k²)^{-1/2} ≥ (1 - z (S/3)²)^{-3/2}` whenever `|u_k| ≤ 1` and `∑ u_k = S`. -/
lemma schwinger_D_ge_iso {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    {u : Fin 3 → ℝ} (hu : ∀ k : Fin 3, |u k| ≤ 1) :
    let x := (∑ k : Fin 3, u k) / 3
    (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) ≤ ∏ k : Fin 3, (1 - z * (u k) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  dsimp only
  set x := (∑ k : Fin 3, u k) / 3
  have hx_lo : -1 ≤ x := by
    dsimp only [x]; simp only [Fin.sum_univ_three]
    linarith [(abs_le.mp (hu 0)).1, (abs_le.mp (hu 1)).1, (abs_le.mp (hu 2)).1]
  have hx_hi : x ≤ 1 := by
    dsimp only [x]; simp only [Fin.sum_univ_three]
    linarith [(abs_le.mp (hu 0)).2, (abs_le.mp (hu 1)).2, (abs_le.mp (hu 2)).2]
  have h1mz : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 - z * t ^ 2 := fun t ht => by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    nlinarith [sq_nonneg t]
  let H : ℝ → ℝ := fun t => -(1 / 2 : ℝ) * Real.log (1 - z * t ^ 2)
  let H' : ℝ → ℝ := fun t => z * t / (1 - z * t ^ 2)
  let H'' : ℝ → ℝ := fun t => z * (1 + z * t ^ 2) / (1 - z * t ^ 2) ^ 2
  have hH_d : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt H (H' t) t := by
    intro t ht
    have hden : 1 - z * t ^ 2 ≠ 0 := (h1mz t ht).ne'
    have h1 : HasDerivAt (fun s => 1 - z * s ^ 2) (-(2 * z * t)) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul z).const_sub 1
      convert hp using 1; ring
    have hlog := (h1.log hden).const_mul (-(1 / 2 : ℝ))
    convert hlog using 1; dsimp only [H']; field_simp [hden]
  have hH'_d : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt H' (H'' t) t := by
    intro t ht
    have hden : 1 - z * t ^ 2 ≠ 0 := (h1mz t ht).ne'
    have hnum : HasDerivAt (fun s => z * s) z t := by simpa using (hasDerivAt_id t).const_mul z
    have h1 : HasDerivAt (fun s => 1 - z * s ^ 2) (-(2 * z * t)) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul z).const_sub 1
      convert hp using 1; ring
    have hq := hnum.div h1 hden
    convert hq using 1; dsimp only [H'']; field_simp [hden]; ring
  have hH''_nn : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ H'' t := fun t ht => by
    dsimp only [H'']; positivity
  have hsum_dev : ∑ k : Fin 3, (u k - x) = 0 := by
    simp only [Fin.sum_univ_three, x]; ring
  have hH_sum : 3 * H x ≤ ∑ k : Fin 3, H (u k) := by
    have hpt : ∀ k : Fin 3, H x + H' x * (u k - x) ≤ H (u k) := fun k => by
      have h := quadratic_lower_of_second_deriv (by norm_num : (-1 : ℝ) ≤ 1)
        hH_d hH'_d hH''_nn ⟨hx_lo, hx_hi⟩ (abs_le.mp (hu k))
      simpa using h
    have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => hpt k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_dev, mul_zero, add_zero] at hs
    exact_mod_cast hs
  have hexp_H : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Real.exp (H t) = (1 - z * t ^ 2) ^ (-(1 / 2 : ℝ)) := by
    intro t ht; dsimp only [H]; rw [Real.rpow_def_of_pos (h1mz t ht), mul_comm]
  have hprod_eq : ∏ k : Fin 3, (1 - z * (u k) ^ 2) ^ (-(1 / 2 : ℝ)) = Real.exp (∑ k : Fin 3, H (u k)) := by
    rw [Real.exp_sum]; refine Finset.prod_congr rfl fun k _ => (hexp_H (u k) (abs_le.mp (hu k))).symm
  have hexp_3 : Real.exp (3 * H x) = (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) := by
    dsimp only [H]; rw [Real.rpow_def_of_pos (h1mz x ⟨hx_lo, hx_hi⟩)]; congr 1; ring
  rw [hprod_eq, ← hexp_3]
  exact Real.exp_le_exp.mpr hH_sum

/-- Helper integrating a pointwise lower bound `3 x (1 - z x²)^{-5/2} ≤ D_z(u) ∑ F_z(u_k)`
    into `3 f(x) ≤ ∑ q_k(u)`. -/
lemma sum_qIntegral_ge_three_fIso_of_pt {u : Fin 3 → ℝ} (hu : ∀ k : Fin 3, |u k| ≤ 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hpt : ∀ z : ℝ, 0 < z → z < 1 →
      3 * x * (1 - z * x ^ 2) ^ (-(5 / 2 : ℝ)) ≤
        (∏ j : Fin 3, (1 - z * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (∑ j : Fin 3, u j / (1 - z * (u j) ^ 2))) :
    3 * fIso x ≤ ∑ k : Fin 3, qIntegral u k := by
  have hc_pos : 0 < cConst := by unfold cConst; have := Real.pi_pos; positivity
  let gL : ℝ → ℝ → ℝ := fun u' v' => 3 * x * (1 - u' * v' * x ^ 2) ^ (-(5 / 2 : ℝ))
  let gR : ℝ → ℝ → ℝ := fun u' v' =>
    (∏ j : Fin 3, (1 - u' * v' * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
      (∑ j : Fin 3, u j / (1 - u' * v' * (u j) ^ 2))
  have hL_inner : ∀ u' ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun v' => betaDensity v' * gL u' v') volume 0 1 := by
    intro u' hu'
    refine betaDensity_intervalIntegrable.mul_continuousOn fun v' hv' => ?_
    rw [Set.uIcc_of_le zero_le_one] at hv'
    have hpos : 0 < 1 - u' * v' * x ^ 2 := one_sub_mul_mul_sq_pos hu'.1 hu'.2 hv'.1 hv'.2 (by nlinarith)
    have heq : (fun z : ℝ => (1 - u' * z * x ^ 2) ^ (-(5 / 2 : ℝ))) =
        fun z : ℝ => (1 - (u' * x ^ 2) * z) ^ (-(5 / 2 : ℝ)) := by funext z; ring_nf
    exact (continuousAt_const.mul (by rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith))).continuousWithinAt
  have hL_outer : IntervalIntegrable (fun u' => betaDensity u' *
      ∫ v' in (0 : ℝ)..1, betaDensity v' * gL u' v') volume 0 1 := by
    refine double_beta_integrable_of_bound hL_inner ?_ ⟨3 * x, by positivity, fun u' hu' v' hv' => ?_⟩
    · intro u₀ hu₀ v' hv'
      have hpos : 0 < 1 - u₀ * v' * x ^ 2 := one_sub_mul_mul_sq_pos hu₀.1 hu₀.2 hv'.1.le hv'.2.le (by nlinarith)
      have heq : (fun z : ℝ => (1 - z * v' * x ^ 2) ^ (-(5 / 2 : ℝ))) =
          fun z : ℝ => (1 - z * (v' * x ^ 2)) ^ (-(5 / 2 : ℝ)) := by funext z; ring_nf
      exact continuousAt_const.mul (by rw [heq]; exact continuousAt_one_sub_var_mul_rpow (by linarith))
    · have h1muv : 0 < 1 - u' * v' := by nlinarith [hu'.1, hu'.2, hv'.1, hv'.2]
      have hpos : 0 < 1 - u' * v' * x ^ 2 := one_sub_mul_mul_sq_pos hu'.1 hu'.2 hv'.1.le hv'.2.le (by nlinarith)
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hpos.le _))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 - u' * v' * x ^ 2) ^ (-(5 / 2 : ℝ))
          ≤ (1 - u' * v') ^ (-(5 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos h1muv (one_sub_mul_le_one_sub_mul_sq hu'.1.le hv'.1.le (by nlinarith))
              (by norm_num)
        _ ≤ (1 - u' * v') ^ (-(7 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge h1muv (by nlinarith [hu'.1, hv'.1]) (by norm_num)
  have hR_single : ∀ (k : Fin 3) (u' : ℝ), u' ∈ Set.Ioo (0 : ℝ) 1 →
      IntervalIntegrable (fun v' => betaDensity v' *
        (∏ j : Fin 3, (1 - u' * v' * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
        (u k / (1 - u' * v' * (u k) ^ 2))) volume 0 1 := by
    intro k u' hu'
    have hrew : (fun v' => betaDensity v' * (∏ j : Fin 3, (1 - u' * v' * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
        (u k / (1 - u' * v' * (u k) ^ 2))) =
        fun v' => betaDensity v' * ((∏ j : Fin 3, (1 - u' * v' * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (u k / (1 - u' * v' * (u k) ^ 2))) := by funext v'; ring
    rw [hrew]
    refine betaDensity_intervalIntegrable.mul_continuousOn fun v' hv' => ?_
    rw [Set.uIcc_of_le zero_le_one] at hv'
    have hpos : ∀ j : Fin 3, 0 < 1 - u' * v' * (u j) ^ 2 := fun j =>
      one_sub_mul_mul_sq_pos hu'.1 hu'.2 hv'.1 hv'.2 (by have := abs_le.mp (hu j); nlinarith)
    have hfac : ∀ j : Fin 3, ContinuousAt (fun z : ℝ => (1 - u' * z * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) v' := fun j => by
      have heq : (fun z : ℝ => (1 - u' * z * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) =
          fun z : ℝ => (1 - (u' * (u j) ^ 2) * z) ^ (-(1 / 2 : ℝ)) := by funext z; ring_nf
      rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith [hpos j])
    have hprod_c : ContinuousAt (fun z : ℝ => ∏ j : Fin 3, (1 - u' * z * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) v' := by
      simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
    have hdiv_c : ContinuousAt (fun z : ℝ => u k / (1 - u' * z * (u k) ^ 2)) v' :=
      continuousAt_const.div
        (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
        (hpos k).ne'
    exact (hprod_c.mul hdiv_c).continuousWithinAt
  have hR_inner : ∀ u' ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun v' => betaDensity v' * gR u' v') volume 0 1 := by
    intro u' hu'
    have hs := IntervalIntegrable.sum (s := Finset.univ) fun k _ => hR_single k u' hu'
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hs ⊢
    refine MeasureTheory.IntegrableOn.congr_fun hs (fun v' _ => ?_) measurableSet_Ioo
    dsimp only [gR]; rw [Finset.sum_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hR_outer : IntervalIntegrable (fun u' => betaDensity u' *
      ∫ v' in (0 : ℝ)..1, betaDensity v' * gR u' v') volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hsum : IntegrableOn (fun u' => ∑ k : Fin 3, betaDensity u' *
        ∫ v' in (0 : ℝ)..1, betaDensity v' * (∏ j : Fin 3, (1 - u' * v' * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (u k / (1 - u' * v' * (u k) ^ 2))) (Set.Ioo (0 : ℝ) 1) volume :=
      MeasureTheory.integrable_finsetSum Finset.univ fun k _ =>
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (qIntegral_outer_integrable hu k)
    refine MeasureTheory.IntegrableOn.congr_fun hsum (fun u' hu' => ?_) measurableSet_Ioo
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ => hR_single k u' hu']
    congr 1; refine intervalIntegral.integral_congr fun v' _ => ?_
    dsimp only [gR]; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hL_val : cConst * ∫ u' in (0 : ℝ)..1, betaDensity u' *
      ∫ v' in (0 : ℝ)..1, betaDensity v' * gL u' v' = 3 * fIso x := by
    have h1 : ∫ u' in (0 : ℝ)..1, betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * gL u' v' =
        3 * ∫ u' in (0 : ℝ)..1, betaDensity u' *
          ∫ v' in (0 : ℝ)..1, betaDensity v' * (∏ _k : Fin 3, (1 - u' * v' * x ^ 2) ^ (-(1 / 2 : ℝ))) *
            (x / (1 - u' * v' * x ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul 3, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u' hu' => ?_
      rw [mul_left_comm (3 : ℝ), ← intervalIntegral.integral_const_mul 3]
      congr 1
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v' hv' => ?_
      have hpos : 0 < 1 - u' * v' * x ^ 2 := one_sub_mul_mul_sq_pos hu'.1 hu'.2 hv'.1.le hv'.2.le (by nlinarith)
      have hprod : (∏ _k : Fin 3, (1 - u' * v' * x ^ 2) ^ (-(1 / 2 : ℝ))) / (1 - u' * v' * x ^ 2) =
          (1 - u' * v' * x ^ 2) ^ (-(5 / 2 : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul hpos.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos]
        congr 1; norm_num
      dsimp only [gL]
      calc betaDensity v' * (3 * x * (1 - u' * v' * x ^ 2) ^ (-(5 / 2 : ℝ)))
          = 3 * (betaDensity v' * (x * ((∏ _k : Fin 3, (1 - u' * v' * x ^ 2) ^ (-(1 / 2 : ℝ))) /
              (1 - u' * v' * x ^ 2)))) := by rw [hprod]; ring
        _ = 3 * (betaDensity v' * (∏ _k : Fin 3, (1 - u' * v' * x ^ 2) ^ (-(1 / 2 : ℝ))) *
              (x / (1 - u' * v' * x ^ 2))) := by ring
    rw [h1, mul_left_comm, ← qIntegral_iso hx0 hx1 0]; rfl
  have hR_val : cConst * ∫ u' in (0 : ℝ)..1, betaDensity u' *
      ∫ v' in (0 : ℝ)..1, betaDensity v' * gR u' v' = ∑ k : Fin 3, qIntegral u k := by
    have hsum_int : ∫ u' in (0 : ℝ)..1, betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * gR u' v' =
        ∑ k : Fin 3, ∫ u' in (0 : ℝ)..1, betaDensity u' *
          ∫ v' in (0 : ℝ)..1, betaDensity v' * (∏ j : Fin 3, (1 - u' * v' * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
            (u k / (1 - u' * v' * (u k) ^ 2)) := by
      rw [← intervalIntegral.integral_finsetSum fun k _ => qIntegral_outer_integrable hu k]
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u' hu' => ?_
      rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ => hR_single k u' hu']
      congr 1; refine intervalIntegral.integral_congr fun v' _ => ?_
      dsimp only [gR]; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_int, Finset.mul_sum]; rfl
  rw [← hL_val, ← hR_val]
  refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hL_outer)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hR_outer)
    measurableSet_Ioo fun u' hu' => ?_
  refine mul_le_mul_of_nonneg_left ?_ (betaDensity_nonneg hu'.1.le hu'.2.le)
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hL_inner u' hu'))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hR_inner u' hu'))
    measurableSet_Ioo fun v' hv' =>
      mul_le_mul_of_nonneg_left (hpt (u' * v') (mul_pos hu'.1 hv'.1) (by nlinarith [hu'.1, hu'.2, hv'.1, hv'.2]))
        (betaDensity_nonneg hv'.1.le hv'.2.le)

/-- Helper: `3 * fIso (S / 3) ≤ fIso S` for all `0 ≤ S ≤ 1`. -/
lemma three_fIso_div_three_le {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    3 * fIso (S / 3) ≤ fIso S := by
  unfold fIso
  have hc_pos : 0 < cConst := by unfold cConst; have := Real.pi_pos; positivity
  have htsum_le : ∑' j : ℕ, fSeriesTerm (S / 3) j ≤ ∑' j : ℕ, fSeriesTerm S j := by
    refine (summable_fSeriesTerm (by rw [abs_of_nonneg (by linarith)]; linarith)).tsum_le_tsum
      (fun j => ?_) (summable_fSeriesTerm (by rw [abs_of_nonneg hS0]; exact hS1))
    rw [fSeriesTerm_eq, fSeriesTerm_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) (2 * j)) (isoCoeff_pos j).le
  have h1 : 3 * (cConst * (S / 3) * ∑' j : ℕ, fSeriesTerm (S / 3) j) =
      (cConst * S) * ∑' j : ℕ, fSeriesTerm (S / 3) j := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left htsum_le (mul_nonneg hc_pos.le hS0)

set_option maxHeartbeats 2000000 in
/-- Equation `(11)` for sorted `u 0 ≤ u 1 ≤ u 2` with `|u_k| ≤ 1` and `0 ≤ S = ∑ u_k ≤ 1`:
    `∑_k qIntegral u k ≥ 3 f(S/3) - (7/15 - c) (1 - S) / 2`. -/
lemma rankThree_eq11_sorted {u : Fin 3 → ℝ} (hu : ∀ k : Fin 3, |u k| ≤ 1)
    (hsort01 : u 0 ≤ u 1) (hsort12 : u 1 ≤ u 2)
    (hS0 : 0 ≤ ∑ k : Fin 3, u k) (hS1 : ∑ k : Fin 3, u k ≤ 1) :
    3 * fIso ((∑ k : Fin 3, u k) / 3) - (7 / 15 - cConst) * (1 - ∑ k : Fin 3, u k) / 2 ≤
      ∑ k : Fin 3, qIntegral u k := by
  set S := ∑ k : Fin 3, u k
  have hS_eq : u 0 + u 1 + u 2 = S := by dsimp only [S]; rw [Fin.sum_univ_three]
  have hc_le : cConst ≤ 7 / 15 := by
    have h := qIntegral_divdiff_bounds (t := ![1, 0, 0]) (fun k => by fin_cases k <;> norm_num)
      (i := 0) (j := 1) (by norm_num)
    simp at h; linarith
  have hpen_nn : 0 ≤ (7 / 15 - cConst) * (1 - S) / 2 := by nlinarith
  have hS2_le : S ^ 2 ≤ 1 := by nlinarith
  have h3x_ge : ∀ (z : ℝ), 0 < z → z < 1 →
      3 * (S / 3) * (1 - z * (S / 3) ^ 2) ^ (-(5 / 2 : ℝ)) ≤
        (1 - z * (S / 3) ^ 2) ^ (-(3 / 2 : ℝ)) * (S / (1 - z * S ^ 2)) := by
    intro z hz0 hz1
    have h1mx : 0 < 1 - z * (S / 3) ^ 2 := by nlinarith [sq_nonneg S]
    have h1mS : 0 < 1 - z * S ^ 2 := by nlinarith [sq_nonneg S]
    have h52 : (1 - z * (S / 3) ^ 2) ^ (-(3 / 2 : ℝ)) * ((S / 3) / (1 - z * (S / 3) ^ 2)) =
        (S / 3) * (1 - z * (S / 3) ^ 2) ^ (-(5 / 2 : ℝ)) := by
      have hpow : (1 - z * (S / 3) ^ 2) ^ (-(3 / 2 : ℝ)) / (1 - z * (S / 3) ^ 2) =
          (1 - z * (S / 3) ^ 2) ^ (-(5 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h1mx]; congr 1; norm_num
      calc _ = (S / 3) * ((1 - z * (S / 3) ^ 2) ^ (-(3 / 2 : ℝ)) / (1 - z * (S / 3) ^ 2)) := by ring
        _ = _ := by rw [hpow]
    have hdiv_le : S / (1 - z * (S / 3) ^ 2) ≤ S / (1 - z * S ^ 2) :=
      div_le_div_of_nonneg_left hS0 h1mS (by nlinarith [sq_nonneg S])
    calc 3 * (S / 3) * (1 - z * (S / 3) ^ 2) ^ (-(5 / 2 : ℝ))
        = 3 * ((S / 3) * (1 - z * (S / 3) ^ 2) ^ (-(5 / 2 : ℝ))) := by ring
      _ = (1 - z * (S / 3) ^ 2) ^ (-(3 / 2 : ℝ)) * (S / (1 - z * (S / 3) ^ 2)) := by rw [← h52]; ring
      _ ≤ (1 - z * (S / 3) ^ 2) ^ (-(3 / 2 : ℝ)) * (S / (1 - z * S ^ 2)) :=
          mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_nonneg h1mx.le _)
  -- Case 1: All three coordinates nonnegative (`0 ≤ u 0`)
  by_cases h0 : 0 ≤ u 0
  · have hge : 3 * fIso (S / 3) ≤ ∑ k : Fin 3, qIntegral u k := by
      refine sum_qIntegral_ge_three_fIso_of_pt hu (by linarith) (by linarith) fun z hz0 hz1 => ?_
      have hj := schwinger_pointwise_strengthened_jensen hz0 hz1 le_rfl zero_le_one
        (u := u) (fun k => by rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl <;> linarith)
        (fun k => (abs_le.mp (hu k)).2)
      simpa [S] using hj
    linarith
  push Not at h0
  -- Case 2: Two negative coordinates (`u 1 < 0`, so `u 0 ≤ u 1 < 0` and `u 2 = S - u 0 - u 1 ≥ S ≥ 0`)
  by_cases h1 : u 1 < 0
  · have hge : 3 * fIso (S / 3) ≤ ∑ k : Fin 3, qIntegral u k := by
      refine sum_qIntegral_ge_three_fIso_of_pt hu (by linarith) (by linarith) fun z hz0 hz1 => ?_
      set a := -u 0
      set b := -u 1
      have ha : 0 < a := by dsimp only [a]; linarith
      have hb : 0 < b := by dsimp only [b]; linarith
      have hu2 : u 2 = S + a + b := by dsimp only [a, b]; linarith
      have hu2_le : u 2 ≤ 1 := (abs_le.mp (hu 2)).2
      have hu2_sq : (u 2) ^ 2 ≤ 1 := by nlinarith
      have ha_sq : a ^ 2 ≤ 1 := by have := (abs_le.mp (hu 0)).1; nlinarith
      have hb_sq : b ^ 2 ≤ 1 := by have := (abs_le.mp (hu 1)).1; nlinarith
      have h1mu2 : 0 < 1 - z * (u 2) ^ 2 := by nlinarith [sq_nonneg (u 2)]
      have h1ma : 0 < 1 - z * a ^ 2 := by nlinarith [sq_nonneg a]
      have h1mb : 0 < 1 - z * b ^ 2 := by nlinarith [sq_nonneg b]
      have h1mS : 0 < 1 - z * S ^ 2 := by nlinarith [sq_nonneg S]
      have hsum_F : S / (1 - z * S ^ 2) ≤ ∑ k : Fin 3, u k / (1 - z * (u k) ^ 2) := by
        rw [Fin.sum_univ_three]
        have hu0_eq : u 0 / (1 - z * (u 0) ^ 2) = -(a / (1 - z * a ^ 2)) := by
          dsimp only [a]; ring
        have hu1_eq : u 1 / (1 - z * (u 1) ^ 2) = -(b / (1 - z * b ^ 2)) := by
          dsimp only [b]; ring
        rw [hu0_eq, hu1_eq, hu2]
        have hS_sq_le : S ^ 2 ≤ (S + a + b) ^ 2 := by nlinarith
        have ha_sq_le : a ^ 2 ≤ (S + a + b) ^ 2 := by nlinarith
        have hb_sq_le : b ^ 2 ≤ (S + a + b) ^ 2 := by nlinarith
        have hS_le : S / (1 - z * S ^ 2) ≤ S / (1 - z * (S + a + b) ^ 2) :=
          div_le_div_of_nonneg_left hS0 (by rwa [← hu2]) (by nlinarith)
        have ha_le : a / (1 - z * a ^ 2) ≤ a / (1 - z * (S + a + b) ^ 2) :=
          div_le_div_of_nonneg_left ha.le (by rwa [← hu2]) (by nlinarith)
        have hb_le : b / (1 - z * b ^ 2) ≤ b / (1 - z * (S + a + b) ^ 2) :=
          div_le_div_of_nonneg_left hb.le (by rwa [← hu2]) (by nlinarith)
        have hsplit : (S + a + b) / (1 - z * (S + a + b) ^ 2) =
            S / (1 - z * (S + a + b) ^ 2) + a / (1 - z * (S + a + b) ^ 2) +
            b / (1 - z * (S + a + b) ^ 2) := by ring
        linarith
      have hD := schwinger_D_ge_iso hz0 hz1 hu
      have h1mx : 0 < 1 - z * (S / 3) ^ 2 := by nlinarith [sq_nonneg S]
      calc 3 * (S / 3) * (1 - z * (S / 3) ^ 2) ^ (-(5 / 2 : ℝ))
          ≤ (1 - z * (S / 3) ^ 2) ^ (-(3 / 2 : ℝ)) * (S / (1 - z * S ^ 2)) := h3x_ge z hz0 hz1
        _ ≤ (∏ j : Fin 3, (1 - z * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
              (∑ j : Fin 3, u j / (1 - z * (u j) ^ 2)) :=
            mul_le_mul hD hsum_F (div_nonneg hS0 h1mS.le)
              (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by
                have h := abs_le.mp (hu j); have : (u j) ^ 2 ≤ 1 := by nlinarith
                nlinarith [sq_nonneg (u j)]) _)
    linarith
  -- Case 3: Exactly one negative coordinate `u 0 = -a < 0`, two nonnegative `0 ≤ d' = u 1 ≤ b = u 2`
  push Not at h1
  set a := -u 0
  set d' := u 1
  set b := u 2
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have ha_le1 : a ≤ 1 := by dsimp only [a]; linarith [(abs_le.mp (hu 0)).1]
  have hd_nn : 0 ≤ d' := h1
  have hb_ge_d : d' ≤ b := hsort12
  have hb_le1 : b ≤ 1 := (abs_le.mp (hu 2)).2
  have hsum_abd : b + d' = S + a := by dsimp only [a, d', b]; linarith
  -- Subcase 3a: `a ≤ S`
  by_cases haS : a ≤ S
  · have hge : 3 * fIso (S / 3) ≤ ∑ k : Fin 3, qIntegral u k := by
      refine sum_qIntegral_ge_three_fIso_of_pt hu (by linarith) (by linarith) fun z hz0 hz1 => ?_
      set m := (S + a) / 2
      have hm0 : 0 ≤ m := by dsimp only [m]; linarith
      have hm1 : m ≤ 1 := by dsimp only [m]; linarith
      have hm2 : m ^ 2 ≤ 1 := by nlinarith
      have ha2 : a ^ 2 ≤ 1 := by nlinarith
      have h1mm : 0 < 1 - z * m ^ 2 := by nlinarith [sq_nonneg m]
      have h1ma : 0 < 1 - z * a ^ 2 := by nlinarith [sq_nonneg a]
      have h1mx : 0 < 1 - z * (S / 3) ^ 2 := by nlinarith [sq_nonneg S]
      -- Convexity of `F_z(v) = v / (1 - z v²)` on `[0, 1]` gives `F_z(b) + F_z(d') ≥ 2 F_z(m)`
      have hbd_conv : 2 * (m / (1 - z * m ^ 2)) ≤ b / (1 - z * b ^ 2) + d' / (1 - z * d' ^ 2) := by
        let F : ℝ → ℝ := fun t => t / (1 - z * t ^ 2)
        let F' : ℝ → ℝ := fun t => (1 + z * t ^ 2) / (1 - z * t ^ 2) ^ 2
        let F'' : ℝ → ℝ := fun t => 2 * z * t * (3 + z * t ^ 2) / (1 - z * t ^ 2) ^ 3
        have h1mt : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - z * t ^ 2 := fun t ht => by
          have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          nlinarith [sq_nonneg t]
        have hFd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' t) t := by
          intro t ht
          have hden : 1 - z * t ^ 2 ≠ 0 := (h1mt t ht).ne'
          have hsqd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
            simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
          have h1' : HasDerivAt (fun s => 1 - z * s ^ 2) (-(2 * z * t)) t :=
            ((hsqd.const_mul z).const_sub 1).congr_deriv (by ring)
          refine ((hasDerivAt_id t).div h1' hden).congr_deriv ?_
          dsimp only [F', id]; field_simp [hden]; ring
        have hF'd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F' (F'' t) t := by
          intro t ht
          have hden : 1 - z * t ^ 2 ≠ 0 := (h1mt t ht).ne'
          have hsqd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
            simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
          have hnum : HasDerivAt (fun s => 1 + z * s ^ 2) (2 * z * t) t :=
            ((hsqd.const_mul z).const_add 1).congr_deriv (by ring)
          have h1' : HasDerivAt (fun s => 1 - z * s ^ 2) (-(2 * z * t)) t :=
            ((hsqd.const_mul z).const_sub 1).congr_deriv (by ring)
          have hden_d : HasDerivAt (fun s => (1 - z * s ^ 2) ^ 2) (-4 * z * t * (1 - z * t ^ 2)) t := by
            have hmul : HasDerivAt (fun s => (1 - z * s ^ 2) * (1 - z * s ^ 2))
                (-4 * z * t * (1 - z * t ^ 2)) t := (h1'.mul h1').congr_deriv (by ring)
            have hfun : (fun s => (1 - z * s ^ 2) ^ 2) = fun s => (1 - z * s ^ 2) * (1 - z * s ^ 2) :=
              funext fun s => sq _
            rw [hfun]; exact hmul
          have hdiv := hnum.div hden_d (pow_ne_zero 2 hden)
          have halg : (2 * z * t * (1 - z * t ^ 2) ^ 2 - (1 + z * t ^ 2) * (-4 * z * t * (1 - z * t ^ 2))) /
              ((1 - z * t ^ 2) ^ 2) ^ 2 = 2 * z * t * (3 + z * t ^ 2) / (1 - z * t ^ 2) ^ 3 := by
            field_simp [hden]; ring
          exact hdiv.congr_deriv halg
        have hF''nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F'' t := fun t ht => by
          have := h1mt t ht; dsimp only [F'']; have := ht.1; positivity
        have hqb := quadratic_lower_of_second_deriv zero_le_one hFd hF'd hF''nn ⟨hm0, hm1⟩ ⟨by linarith, hb_le1⟩
        have hqd := quadratic_lower_of_second_deriv zero_le_one hFd hF'd hF''nn ⟨hm0, hm1⟩ ⟨hd_nn, by linarith⟩
        dsimp only [F] at hqb hqd
        have hmid : (b - m) + (d' - m) = 0 := by dsimp only [m]; linarith
        have hlin : F' m * (b - m) + F' m * (d' - m) = 0 := by rw [← mul_add, hmid, mul_zero]
        linarith only [hqb, hqd, hlin]
      -- Direct 2-line algebra: `2 F_z(m) - F_z(a) ≥ 2 F_z(S/2) ≥ 3 F_z(S/3)`
      have h2m_ge : S / (1 - z * (S / 3) ^ 2) ≤ 2 * (m / (1 - z * m ^ 2)) - a / (1 - z * a ^ 2) := by
        have hsplit : 2 * (m / (1 - z * m ^ 2)) = S / (1 - z * m ^ 2) + a / (1 - z * m ^ 2) := by
          dsimp only [m]; ring
        have hS3_sq : (S / 3) ^ 2 ≤ m ^ 2 := by dsimp only [m]; nlinarith
        have ha_sq_m : a ^ 2 ≤ m ^ 2 := by dsimp only [m]; nlinarith
        have hS_cmp : S / (1 - z * (S / 3) ^ 2) ≤ S / (1 - z * m ^ 2) :=
          div_le_div_of_nonneg_left hS0 h1mm (by nlinarith)
        have ha_cmp : a / (1 - z * a ^ 2) ≤ a / (1 - z * m ^ 2) :=
          div_le_div_of_nonneg_left ha_pos.le h1mm (by nlinarith)
        linarith
      have hsum_F : S / (1 - z * (S / 3) ^ 2) ≤ ∑ k : Fin 3, u k / (1 - z * (u k) ^ 2) := by
        rw [Fin.sum_univ_three]
        have hu0_eq : u 0 / (1 - z * (u 0) ^ 2) = -(a / (1 - z * a ^ 2)) := by dsimp only [a]; ring
        rw [hu0_eq]; dsimp only [d', b] at hbd_conv; linarith
      have hD := schwinger_D_ge_iso hz0 hz1 hu
      have h52 : 3 * (S / 3) * (1 - z * (S / 3) ^ 2) ^ (-(5 / 2 : ℝ)) =
          (1 - z * (S / 3) ^ 2) ^ (-(3 / 2 : ℝ)) * (S / (1 - z * (S / 3) ^ 2)) := by
        have hpow : (1 - z * (S / 3) ^ 2) ^ (-(3 / 2 : ℝ)) / (1 - z * (S / 3) ^ 2) =
            (1 - z * (S / 3) ^ 2) ^ (-(5 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h1mx]; congr 1; norm_num
        calc _ = S * ((1 - z * (S / 3) ^ 2) ^ (-(3 / 2 : ℝ)) / (1 - z * (S / 3) ^ 2)) := by rw [hpow]; ring
          _ = _ := by ring
      rw [h52]
      exact mul_le_mul hD hsum_F (div_nonneg hS0 h1mx.le)
        (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by
          have h := abs_le.mp (hu j); have : (u j) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (u j)]) _)
    linarith
  push Not at haS
  -- Subcase 3b: `a > S` and `d' < S` (hence `d' < S < a < b ≤ 1`)
  by_cases hdS : d' < S
  · have hge : 3 * fIso (S / 3) ≤ ∑ k : Fin 3, qIntegral u k := by
      refine sum_qIntegral_ge_three_fIso_of_pt hu (by linarith) (by linarith) fun z hz0 hz1 => ?_
      have hba : a < b := by linarith
      have hb2 : b ^ 2 ≤ 1 := by nlinarith
      have ha2 : a ^ 2 ≤ 1 := by nlinarith
      have hd2 : d' ^ 2 ≤ 1 := by nlinarith
      have h1mb : 0 < 1 - z * b ^ 2 := by nlinarith [sq_nonneg b]
      have h1ma : 0 < 1 - z * a ^ 2 := by nlinarith [sq_nonneg a]
      have h1mS : 0 < 1 - z * S ^ 2 := by nlinarith [sq_nonneg S]
      have h1md : 0 < 1 - z * d' ^ 2 := by nlinarith [sq_nonneg d']
      have hdd_ba : b / (1 - z * b ^ 2) - a / (1 - z * a ^ 2) =
          (b - a) * (1 + z * a * b) / ((1 - z * b ^ 2) * (1 - z * a ^ 2)) := by
        rw [div_sub_div _ _ h1mb.ne' h1ma.ne']; ring
      have hdd_Sd : S / (1 - z * S ^ 2) - d' / (1 - z * d' ^ 2) =
          (S - d') * (1 + z * d' * S) / ((1 - z * S ^ 2) * (1 - z * d' ^ 2)) := by
        rw [div_sub_div _ _ h1mS.ne' h1md.ne']; ring
      have hdiff_ge : S / (1 - z * S ^ 2) - d' / (1 - z * d' ^ 2) ≤
          b / (1 - z * b ^ 2) - a / (1 - z * a ^ 2) := by
        rw [hdd_ba, hdd_Sd, show b - a = S - d' by linarith]
        have hnum : (S - d') * (1 + z * d' * S) ≤ (S - d') * (1 + z * a * b) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have : d' * S ≤ a * b := mul_le_mul (by linarith) (by linarith) hS0 (by linarith)
          nlinarith
        have hden : (1 - z * b ^ 2) * (1 - z * a ^ 2) ≤ (1 - z * S ^ 2) * (1 - z * d' ^ 2) := by
          have hSb2 : S ^ 2 ≤ b ^ 2 := by nlinarith only [hS0, haS, hba]
          have hda2 : d' ^ 2 ≤ a ^ 2 := by nlinarith only [hd_nn, hdS, haS]
          have hzSb : z * S ^ 2 ≤ z * b ^ 2 := mul_le_mul_of_nonneg_left hSb2 hz0.le
          have hzda : z * d' ^ 2 ≤ z * a ^ 2 := mul_le_mul_of_nonneg_left hda2 hz0.le
          exact mul_le_mul (by linarith only [hzSb]) (by linarith only [hzda]) h1ma.le h1mS.le
        have hnum_nn : 0 ≤ (S - d') * (1 + z * a * b) :=
          mul_nonneg (by linarith only [hdS]) (by
            have hab_nn : 0 ≤ a * b := mul_nonneg ha_pos.le (by linarith only [ha_pos, hba])
            have := mul_nonneg hz0.le hab_nn
            linarith only [this])
        exact div_le_div₀ hnum_nn hnum (mul_pos h1mb h1ma) hden
      have hsum_F : S / (1 - z * S ^ 2) ≤ ∑ k : Fin 3, u k / (1 - z * (u k) ^ 2) := by
        rw [Fin.sum_univ_three]
        have hu0_eq : u 0 / (1 - z * (u 0) ^ 2) = -(a / (1 - z * a ^ 2)) := by dsimp only [a]; ring
        rw [hu0_eq]; dsimp only [d', b] at hdiff_ge; linarith only [hdiff_ge]
      have hD := schwinger_D_ge_iso hz0 hz1 hu
      calc 3 * (S / 3) * (1 - z * (S / 3) ^ 2) ^ (-(5 / 2 : ℝ))
          ≤ (1 - z * (S / 3) ^ 2) ^ (-(3 / 2 : ℝ)) * (S / (1 - z * S ^ 2)) := h3x_ge z hz0 hz1
        _ ≤ (∏ j : Fin 3, (1 - z * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
              (∑ j : Fin 3, u j / (1 - z * (u j) ^ 2)) :=
            mul_le_mul hD hsum_F (div_nonneg hS0 h1mS.le)
              (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by
                have hj := abs_le.mp (hu j)
                have hj2 : (u j) ^ 2 ≤ 1 := by nlinarith only [hj.1, hj.2]
                nlinarith only [hz0, hz1, hj2, sq_nonneg (u j)]) _)
    linarith
  -- Subcase 3c: `a > S` and `d' ≥ S` (so `S ≤ d' ≤ b ≤ a ≤ 1` and `a - b = d' - S ≤ (1 - S) / 2`)
  push Not at hdS
  have hab_eq : a - b = d' - S := by linarith
  have hab_le : a - b ≤ (1 - S) / 2 := by linarith
  -- Bound `qIntegral u 0 + qIntegral u 2 ≥ -(7/15) * (a - b)`
  have h02_ge : -(7 / 15 : ℝ) * (a - b) ≤ qIntegral u 0 + qIntegral u 2 := by
    let v : Fin 3 → ℝ := fun k => (if k = 0 then (-1 : ℝ) else 1) * u k
    have hv : ∀ k : Fin 3, |v k| ≤ 1 := fun k => by
      dsimp only [v]; split_ifs <;> simp [hu k]
    have hflip0 := qIntegral_sign_flip u (fun k => if k = 0 then -1 else 1) (fun k => by split_ifs <;> simp) 0
    have hflip2 := qIntegral_sign_flip u (fun k => if k = 0 then -1 else 1) (fun k => by split_ifs <;> simp) 2
    simp only [↓reduceIte, neg_one_mul, one_mul, Fin.reduceEq] at hflip0 hflip2
    have hv0 : v 0 = a := by simp [v, a]
    have hv2 : v 2 = b := by simp [v, b]
    have hdd := (qIntegral_divdiff_bounds hv (i := 0) (j := 2) (by rw [hv0, hv2]; linarith)).2
    rw [hv0, hv2] at hdd
    change qIntegral v 0 = -qIntegral u 0 at hflip0
    change qIntegral v 2 = qIntegral u 2 at hflip2
    linarith
  -- Bound `qIntegral u 1 ≥ fIso S + cConst * (d' - S)`
  have h1_ge : fIso S + cConst * (d' - S) ≤ qIntegral u 1 := by
    have hc_pos : 0 < cConst := by unfold cConst; have := Real.pi_pos; positivity
    let gL : ℝ → ℝ → ℝ := fun u' v' => S * (1 - u' * v' * S ^ 2) ^ (-(5 / 2 : ℝ)) + (d' - S)
    let gR : ℝ → ℝ → ℝ := fun u' v' =>
      (∏ k : Fin 3, (1 - u' * v' * (u k) ^ 2) ^ (-(1 / 2 : ℝ))) * (u 1 / (1 - u' * v' * (u 1) ^ 2))
    have hpt : ∀ u' ∈ Set.Ioo (0 : ℝ) 1, ∀ v' ∈ Set.Ioo (0 : ℝ) 1, gL u' v' ≤ gR u' v' := by
      intro u' hu' v' hv'
      set z := u' * v'
      have hz0 : 0 < z := mul_pos hu'.1 hv'.1
      have hz1 : z < 1 := by nlinarith only [hu'.1, hu'.2, hv'.1, hv'.2]
      have h1mS : 0 < 1 - z * S ^ 2 := by nlinarith only [hz0, hz1, hS2_le, sq_nonneg S]
      have hd2 : d' ^ 2 ≤ 1 := by nlinarith only [hd_nn, hb_ge_d, hb_le1]
      have h1md : 0 < 1 - z * d' ^ 2 := by nlinarith only [hz0, hz1, hd2, sq_nonneg d']
      have hpos : ∀ k : Fin 3, 0 < 1 - z * (u k) ^ 2 := fun k => by
        have hk := abs_le.mp (hu k)
        have hk2 : (u k) ^ 2 ≤ 1 := by nlinarith only [hk.1, hk.2]
        nlinarith only [hz0, hz1, hk2, sq_nonneg (u k)]
      have hfac_ge : ∀ k : Fin 3, (1 - z * S ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - z * (u k) ^ 2) ^ (-(1 / 2 : ℝ)) := by
        intro k
        have huk2 : S ^ 2 ≤ (u k) ^ 2 := by
          fin_cases k
          · change S ^ 2 ≤ (u 0) ^ 2
            have hSa : S ≤ -u 0 := by dsimp only [a] at haS; linarith only [haS]
            have h0 : 0 ≤ (-u 0 - S) * (-u 0 + S) :=
              mul_nonneg (by linarith only [hSa]) (by linarith only [hS0, hSa])
            have heq : (u 0) ^ 2 - S ^ 2 = (-u 0 - S) * (-u 0 + S) := by ring
            linarith only [h0, heq]
          · change S ^ 2 ≤ d' ^ 2
            have h1 : 0 ≤ (d' - S) * (d' + S) :=
              mul_nonneg (by linarith only [hdS]) (by linarith only [hS0, hdS])
            have heq : d' ^ 2 - S ^ 2 = (d' - S) * (d' + S) := by ring
            linarith only [h1, heq]
          · change S ^ 2 ≤ b ^ 2
            have h2 : 0 ≤ (b - S) * (b + S) :=
              mul_nonneg (by linarith only [hdS, hb_ge_d]) (by linarith only [hS0, hdS, hb_ge_d])
            have heq : b ^ 2 - S ^ 2 = (b - S) * (b + S) := by ring
            linarith only [h2, heq]
        have hz_cmp : z * S ^ 2 ≤ z * (u k) ^ 2 := mul_le_mul_of_nonneg_left huk2 hz0.le
        exact Real.rpow_le_rpow_of_nonpos (hpos k) (by linarith only [hz_cmp]) (by norm_num)
      have hD_ge : (1 - z * S ^ 2) ^ (-(3 / 2 : ℝ)) ≤ ∏ k : Fin 3, (1 - z * (u k) ^ 2) ^ (-(1 / 2 : ℝ)) := by
        have h32 : (1 - z * S ^ 2) ^ (-(1 / 2 : ℝ)) * (1 - z * S ^ 2) ^ (-(1 / 2 : ℝ)) *
            (1 - z * S ^ 2) ^ (-(1 / 2 : ℝ)) = (1 - z * S ^ 2) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1mS, ← Real.rpow_add h1mS]; congr 1; norm_num
        rw [Fin.prod_univ_three, ← h32]
        exact mul_le_mul
          (mul_le_mul (hfac_ge 0) (hfac_ge 1) (Real.rpow_nonneg h1mS.le _) (Real.rpow_nonneg (hpos 0).le _))
          (hfac_ge 2) (Real.rpow_nonneg h1mS.le _)
          (mul_nonneg (Real.rpow_nonneg (hpos 0).le _) (Real.rpow_nonneg (hpos 1).le _))
      have hD_ge1 : 1 ≤ (1 - z * S ^ 2) ^ (-(3 / 2 : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1mS (by nlinarith only [hz0, sq_nonneg S]) (by norm_num)
      have hF_diff : S / (1 - z * S ^ 2) + (d' - S) ≤ d' / (1 - z * d' ^ 2) := by
        have hdd : d' / (1 - z * d' ^ 2) - S / (1 - z * S ^ 2) =
            (d' - S) * (1 + z * d' * S) / ((1 - z * d' ^ 2) * (1 - z * S ^ 2)) := by
          rw [div_sub_div _ _ h1md.ne' h1mS.ne']; ring
        have h1ge : 1 ≤ (1 + z * d' * S) / ((1 - z * d' ^ 2) * (1 - z * S ^ 2)) := by
          rw [one_le_div (mul_pos h1md h1mS)]
          have hden1 : (1 - z * d' ^ 2) * (1 - z * S ^ 2) ≤ 1 := by
            have h1' : 1 - z * d' ^ 2 ≤ 1 := by nlinarith only [hz0, sq_nonneg d']
            have h2' : 1 - z * S ^ 2 ≤ 1 := by nlinarith only [hz0, sq_nonneg S]
            nlinarith only [h1', h2', h1md, h1mS]
          nlinarith only [hden1, hz0, mul_nonneg hd_nn hS0]
        have hmul := mul_le_mul_of_nonneg_left h1ge (sub_nonneg.mpr hdS)
        rw [mul_one, ← mul_div_assoc] at hmul
        linarith only [hdd, hmul]
      have h52 : (1 - z * S ^ 2) ^ (-(3 / 2 : ℝ)) * (S / (1 - z * S ^ 2)) =
          S * (1 - z * S ^ 2) ^ (-(5 / 2 : ℝ)) := by
        have hpow : (1 - z * S ^ 2) ^ (-(3 / 2 : ℝ)) / (1 - z * S ^ 2) = (1 - z * S ^ 2) ^ (-(5 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h1mS]; congr 1; norm_num
        calc _ = S * ((1 - z * S ^ 2) ^ (-(3 / 2 : ℝ)) / (1 - z * S ^ 2)) := by ring
          _ = _ := by rw [hpow]
      dsimp only [gL, gR]
      calc S * (1 - z * S ^ 2) ^ (-(5 / 2 : ℝ)) + (d' - S)
          ≤ (1 - z * S ^ 2) ^ (-(3 / 2 : ℝ)) * (S / (1 - z * S ^ 2) + (d' - S)) := by
            have hdm : d' - S ≤ (1 - z * S ^ 2) ^ (-(3 / 2 : ℝ)) * (d' - S) := by
              have := mul_le_mul_of_nonneg_right hD_ge1 (sub_nonneg.mpr hdS)
              linarith only [this]
            rw [mul_add, h52]; linarith only [hdm]
        _ ≤ (∏ k : Fin 3, (1 - z * (u k) ^ 2) ^ (-(1 / 2 : ℝ))) * (d' / (1 - z * d' ^ 2)) :=
            mul_le_mul hD_ge hF_diff (add_nonneg (div_nonneg hS0 h1mS.le) (sub_nonneg.mpr hdS))
              (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hpos k).le _)
    have hL_in1 : ∀ u' ∈ Set.Ioo (0 : ℝ) 1,
        IntervalIntegrable (fun v' => betaDensity v' * (S * (1 - u' * v' * S ^ 2) ^ (-(5 / 2 : ℝ)))) volume 0 1 := by
      intro u' hu'
      refine betaDensity_intervalIntegrable.mul_continuousOn fun v' hv' => ?_
      rw [Set.uIcc_of_le zero_le_one] at hv'
      have hpos : 0 < 1 - u' * v' * S ^ 2 := one_sub_mul_mul_sq_pos hu'.1 hu'.2 hv'.1 hv'.2 hS2_le
      have heq : (fun z : ℝ => (1 - u' * z * S ^ 2) ^ (-(5 / 2 : ℝ))) =
          fun z : ℝ => (1 - (u' * S ^ 2) * z) ^ (-(5 / 2 : ℝ)) := by funext z; ring_nf
      exact (continuousAt_const.mul (by rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith only [hpos]))).continuousWithinAt
    have hL_in : ∀ u' ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable (fun v' => betaDensity v' * gL u' v') volume 0 1 := by
      intro u' hu'
      have h := (hL_in1 u' hu').add (betaDensity_intervalIntegrable.mul_const (d' - S))
      exact ⟨h.1.congr_fun (fun v' _ => by dsimp only [gL]; ring) measurableSet_Ioc,
        h.2.congr_fun (fun v' _ => by dsimp only [gL]; ring) measurableSet_Ioc⟩
    have hL_out1 : IntervalIntegrable (fun u' => betaDensity u' *
        ∫ v' in (0 : ℝ)..1, betaDensity v' * (S * (1 - u' * v' * S ^ 2) ^ (-(5 / 2 : ℝ)))) volume 0 1 := by
      refine double_beta_integrable_of_bound hL_in1 ?_ ⟨S, hS0, fun u' hu' v' hv' => ?_⟩
      · intro u₀ hu₀ v' hv'
        have hpos : 0 < 1 - u₀ * v' * S ^ 2 := one_sub_mul_mul_sq_pos hu₀.1 hu₀.2 hv'.1.le hv'.2.le hS2_le
        have heq : (fun z : ℝ => (1 - z * v' * S ^ 2) ^ (-(5 / 2 : ℝ))) =
            fun z : ℝ => (1 - z * (v' * S ^ 2)) ^ (-(5 / 2 : ℝ)) := by funext z; ring_nf
        exact continuousAt_const.mul (by rw [heq]; exact continuousAt_one_sub_var_mul_rpow (by linarith only [hpos]))
      · have h1muv : 0 < 1 - u' * v' := by nlinarith only [hu'.1, hu'.2, hv'.1, hv'.2]
        have hpos : 0 < 1 - u' * v' * S ^ 2 := one_sub_mul_mul_sq_pos hu'.1 hu'.2 hv'.1.le hv'.2.le hS2_le
        rw [abs_of_nonneg (mul_nonneg hS0 (Real.rpow_nonneg hpos.le _))]
        refine mul_le_mul_of_nonneg_left ?_ hS0
        calc (1 - u' * v' * S ^ 2) ^ (-(5 / 2 : ℝ))
            ≤ (1 - u' * v') ^ (-(5 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos h1muv (one_sub_mul_le_one_sub_mul_sq hu'.1.le hv'.1.le hS2_le)
                (by norm_num)
          _ ≤ (1 - u' * v') ^ (-(7 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge h1muv (by nlinarith only [hu'.1, hv'.1]) (by norm_num)
    have hL_out : IntervalIntegrable (fun u' => betaDensity u' *
        ∫ v' in (0 : ℝ)..1, betaDensity v' * gL u' v') volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have h := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hL_out1).add
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (betaDensity_intervalIntegrable.mul_const (d' - S)))
      refine MeasureTheory.IntegrableOn.congr_fun h (fun u' hu' => ?_) measurableSet_Ioo
      rw [Pi.add_apply, ← mul_add]
      congr 1
      have h2 : ∫ v' in (0 : ℝ)..1, betaDensity v' * (d' - S) = d' - S := by
        rw [intervalIntegral.integral_mul_const, betaDensity_integral_one, one_mul]
      rw [← h2, ← intervalIntegral.integral_add (hL_in1 u' hu') (betaDensity_intervalIntegrable.mul_const (d' - S))]
      refine intervalIntegral.integral_congr fun v' _ => by dsimp only [gL]; ring
    have hL_val : cConst * ∫ u' in (0 : ℝ)..1, betaDensity u' *
        ∫ v' in (0 : ℝ)..1, betaDensity v' * gL u' v' = fIso S + cConst * (d' - S) := by
      have hsplit : ∫ u' in (0 : ℝ)..1, betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * gL u' v' =
          (∫ u' in (0 : ℝ)..1, betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * (S * (1 - u' * v' * S ^ 2) ^ (-(5 / 2 : ℝ)))) +
          (d' - S) := by
        have hconst : ∫ u' in (0 : ℝ)..1, betaDensity u' * (d' - S) = d' - S := by
          rw [intervalIntegral.integral_mul_const, betaDensity_integral_one, one_mul]
        rw [← hconst, ← intervalIntegral.integral_add hL_out1 (betaDensity_intervalIntegrable.mul_const (d' - S)),
          intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u' hu' => ?_
        have h2 : ∫ v' in (0 : ℝ)..1, betaDensity v' * (d' - S) = d' - S := by
          rw [intervalIntegral.integral_mul_const, betaDensity_integral_one, one_mul]
        rw [← mul_add, ← h2, ← intervalIntegral.integral_add (hL_in1 u' hu') (betaDensity_intervalIntegrable.mul_const (d' - S))]
        congr 1; refine intervalIntegral.integral_congr fun v' _ => by dsimp only [gL]; ring
      have hfS : cConst * ∫ u' in (0 : ℝ)..1, betaDensity u' *
          ∫ v' in (0 : ℝ)..1, betaDensity v' * (S * (1 - u' * v' * S ^ 2) ^ (-(5 / 2 : ℝ))) = fIso S := by
        rw [← qIntegral_iso hS0 hS1 0]; unfold qIntegral; congr 1
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u' hu' => ?_
        congr 1
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v' hv' => ?_
        have hpos : 0 < 1 - u' * v' * S ^ 2 := one_sub_mul_mul_sq_pos hu'.1 hu'.2 hv'.1.le hv'.2.le hS2_le
        have hprod : (∏ _k : Fin 3, (1 - u' * v' * S ^ 2) ^ (-(1 / 2 : ℝ))) / (1 - u' * v' * S ^ 2) =
            (1 - u' * v' * S ^ 2) ^ (-(5 / 2 : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
            ← Real.rpow_mul hpos.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos]
          congr 1; norm_num
        calc betaDensity v' * (S * (1 - u' * v' * S ^ 2) ^ (-(5 / 2 : ℝ)))
            = betaDensity v' * (S * ((∏ _k : Fin 3, (1 - u' * v' * S ^ 2) ^ (-(1 / 2 : ℝ))) /
                (1 - u' * v' * S ^ 2))) := by rw [hprod]
          _ = betaDensity v' * (∏ _k : Fin 3, (1 - u' * v' * S ^ 2) ^ (-(1 / 2 : ℝ))) *
                (S / (1 - u' * v' * S ^ 2)) := by ring
      rw [hsplit, mul_add, hfS]
    rw [← hL_val]; unfold qIntegral
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    have hR_out := qIntegral_outer_integrable hu 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hL_out)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hR_out)
      measurableSet_Ioo fun u' hu' => ?_
    refine mul_le_mul_of_nonneg_left ?_ (betaDensity_nonneg hu'.1.le hu'.2.le)
    have hR_in : IntervalIntegrable (fun v' => betaDensity v' *
        (∏ k : Fin 3, (1 - u' * v' * (u k) ^ 2) ^ (-(1 / 2 : ℝ))) *
        (u 1 / (1 - u' * v' * (u 1) ^ 2))) volume 0 1 := by
      have hrew : (fun v' => betaDensity v' * (∏ k : Fin 3, (1 - u' * v' * (u k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (u 1 / (1 - u' * v' * (u 1) ^ 2))) = fun v' => betaDensity v' * gR u' v' := by
        funext v'; dsimp only [gR]; ring
      rw [hrew]
      refine betaDensity_intervalIntegrable.mul_continuousOn fun v' hv' => ?_
      rw [Set.uIcc_of_le zero_le_one] at hv'
      have hpos : ∀ j : Fin 3, 0 < 1 - u' * v' * (u j) ^ 2 := fun j =>
        one_sub_mul_mul_sq_pos hu'.1 hu'.2 hv'.1 hv'.2 (by have := abs_le.mp (hu j); nlinarith)
      have hfac : ∀ j : Fin 3, ContinuousAt (fun z : ℝ => (1 - u' * z * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) v' := fun j => by
        have heq : (fun z : ℝ => (1 - u' * z * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) =
            fun z : ℝ => (1 - (u' * (u j) ^ 2) * z) ^ (-(1 / 2 : ℝ)) := by funext z; ring_nf
        rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith [hpos j])
      have hprod_c : ContinuousAt (fun z : ℝ => ∏ j : Fin 3, (1 - u' * z * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) v' := by
        simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
      have hdiv_c : ContinuousAt (fun z : ℝ => u 1 / (1 - u' * z * (u 1) ^ 2)) v' :=
        continuousAt_const.div
          (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
          (hpos 1).ne'
      exact (hprod_c.mul hdiv_c).continuousWithinAt
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hL_in u' hu'))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hR_in)
      measurableSet_Ioo fun v' hv' => by
        have hbv := betaDensity_nonneg hv'.1.le hv'.2.le
        have h := hpt u' hu' v' hv'
        dsimp only [gR] at h
        have hmul := mul_le_mul_of_nonneg_left h hbv
        linarith
  have hf_cmp := three_fIso_div_three_le hS0 hS1
  rw [Fin.sum_univ_three]
  nlinarith

/-- Unsorted Eq `(11)`: permute `u` into sorted order via an explicit `Equiv.Perm (Fin 3)`. -/
lemma rankThree_eq11 {u : Fin 3 → ℝ} (hu : ∀ k : Fin 3, |u k| ≤ 1)
    (hS0 : 0 ≤ ∑ k : Fin 3, u k) (hS1 : ∑ k : Fin 3, u k ≤ 1) :
    3 * fIso ((∑ k : Fin 3, u k) / 3) - (7 / 15 - cConst) * (1 - ∑ k : Fin 3, u k) / 2 ≤
      ∑ k : Fin 3, qIntegral u k := by
  have hex_perm : ∃ σ : Equiv.Perm (Fin 3), u (σ 0) ≤ u (σ 1) ∧ u (σ 1) ≤ u (σ 2) := by
    rcases le_total (u 0) (u 1) with h01 | h10
    · rcases le_total (u 1) (u 2) with h12 | h21
      · exact ⟨1, h01, h12⟩
      · rcases le_total (u 0) (u 2) with h02 | h20
        · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
          have h0 : σ 0 = 0 := by decide
          have h1 : σ 1 = 2 := by decide
          have h2 : σ 2 = 1 := by decide
          exact ⟨σ, by rw [h0, h1]; exact h02, by rw [h1, h2]; exact h21⟩
        · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
          have h0 : σ 0 = 2 := by decide
          have h1 : σ 1 = 0 := by decide
          have h2 : σ 2 = 1 := by decide
          exact ⟨σ, by rw [h0, h1]; exact h20, by rw [h1, h2]; exact h01⟩
    · rcases le_total (u 0) (u 2) with h02 | h20
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have h0 : σ 0 = 1 := by decide
        have h1 : σ 1 = 0 := by decide
        have h2 : σ 2 = 2 := by decide
        exact ⟨σ, by rw [h0, h1]; exact h10, by rw [h1, h2]; exact h02⟩
      · rcases le_total (u 1) (u 2) with h12 | h21
        · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
          have h0 : σ 0 = 1 := by decide
          have h1 : σ 1 = 2 := by decide
          have h2 : σ 2 = 0 := by decide
          exact ⟨σ, by rw [h0, h1]; exact h12, by rw [h1, h2]; exact h20⟩
        · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
          have h0 : σ 0 = 2 := by decide
          have h1 : σ 1 = 1 := by decide
          have h2 : σ 2 = 0 := by decide
          exact ⟨σ, by rw [h0, h1]; exact h21, by rw [h1, h2]; exact h10⟩
  obtain ⟨σ, h01, h12⟩ := hex_perm
  have hsum_u : ∑ k : Fin 3, (u ∘ σ) k = ∑ k : Fin 3, u k := Equiv.sum_comp σ u
  have hsum_q : ∑ k : Fin 3, qIntegral (u ∘ σ) k = ∑ k : Fin 3, qIntegral u k := by
    simp_rw [qIntegral_perm]; exact Equiv.sum_comp σ (qIntegral u)
  have hu' := rankThree_eq11_sorted (u := u ∘ σ) (fun k => hu (σ k)) h01 h12
    (by rwa [hsum_u]) (by rwa [hsum_u])
  rwa [hsum_u, hsum_q] at hu'

/-- First half of Equation `(10)`: for every `t` with `|t_k| ≤ 1` and all Bell masses nonnegative, and
    for every Bell row `s : Fin 4`,
    `Q_s ≤ (1 - B_3) + 0.39 * p_s`. -/
lemma rankThree_diag_bound {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1)
    (hp_nn : ∀ s : Fin 4, 0 ≤ (1 + ∑ k : Fin 3, bellSign s k * t k) / 4) (s : Fin 4) :
    (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4 ≤
      (1 - B3) + (39 / 100 : ℝ) * ((1 + ∑ k : Fin 3, bellSign s k * t k) / 4) := by
  let u : Fin 3 → ℝ := fun k => -bellSign s k * t k
  have hu : ∀ k : Fin 3, |u k| ≤ 1 := fun k => by
    dsimp only [u]; rw [abs_mul]
    rcases bellSign_eq_one_or_neg_one s k with h | h <;> simp [h, ht k]
  set p_s := (1 + ∑ k : Fin 3, bellSign s k * t k) / 4
  set Q_s := (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4
  set S := ∑ k : Fin 3, u k
  set F := ∑ k : Fin 3, qIntegral u k
  have hS_eq : S = 1 - 4 * p_s := by
    dsimp only [S, u, p_s]; simp only [Fin.sum_univ_three]; ring
  have hF_eq : F = 1 - 4 * Q_s := by
    have hq_u : ∀ k : Fin 3, qIntegral u k = -bellSign s k * qIntegral t k := fun k => by
      have h := qIntegral_sign_flip t (fun j => -bellSign s j)
        (fun j => by rcases bellSign_eq_one_or_neg_one s j with h' | h' <;> simp [h']) k
      exact h
    dsimp only [F, Q_s]; simp only [hq_u, Fin.sum_univ_three]; ring
  have hps_nn : 0 ≤ p_s := hp_nn s
  have hS_le1 : S ≤ 1 := by linarith
  have hB3_eq : 3 * fIso (1 / 3) = 4 * B3 - 3 := by unfold B3; ring
  have hF_goal : 3 * fIso (1 / 3) - (39 / 100 : ℝ) * (1 - S) ≤ F := by
    by_cases hS0 : 0 ≤ S
    · have h11 := rankThree_eq11 hu hS0 hS_le1
      have hlip := fIso_lip_third (x₁ := S / 3) (x₂ := 1 / 3) (by linarith) (by linarith) le_rfl
      have hc := cConst_gt
      have h3lip : 3 * fIso (1 / 3) - 3 * fIso (S / 3) ≤ (294 / 1000 : ℝ) * (1 - S) := by linarith
      nlinarith
    · push Not at hS0
      have hpos_le : ∑ k : Fin 3, max (u k) 0 ≤ (3 + S) / 2 := by
        have hterm : ∀ k : Fin 3, 2 * max (u k) 0 - u k = |u k| := fun k => by
          rcases le_total (u k) 0 with h | h
          · rw [max_eq_right h, abs_of_nonpos h]; ring
          · rw [max_eq_left h, abs_of_nonneg h]; ring
        have hsum_abs : ∑ k : Fin 3, |u k| ≤ 3 := by
          simp only [Fin.sum_univ_three]; linarith [hu 0, hu 1, hu 2]
        have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2
        simp only [Fin.sum_univ_three] at hsum_abs ⊢
        dsimp only [S] at *; simp only [Fin.sum_univ_three] at hS_eq ⊢
        linarith
      have hq_ge : ∀ k : Fin 3, (1 / 3 : ℝ) * u k - (1 / 3 - cConst) * max (u k) 0 ≤ qIntegral u k :=
        fun k => qIntegral_ge_third_sub_pos hu k
      have hsum_q : (1 / 3 : ℝ) * S - (1 / 3 - cConst) * ((3 + S) / 2) ≤ F := by
        have h0 := hq_ge 0; have h1 := hq_ge 1; have h2 := hq_ge 2
        have hc_le : cConst ≤ 1 / 3 := by
          have h := qIntegral_ratio_bounds (t := ![1, 0, 0]) (fun k => by fin_cases k <;> norm_num)
            (a := 0) (by norm_num)
          simp at h; linarith
        dsimp only [S, F] at hpos_le ⊢; simp only [Fin.sum_univ_three] at hpos_le ⊢
        nlinarith
      have h3f_lt : 3 * fIso (1 / 3) < 288 / 1000 := by
        have hb := B3_bounds_exact.2
        linarith
      have hc := cConst_gt
      have h3S_nn : 0 ≤ 3 + S := by
        dsimp only [S]; simp only [Fin.sum_univ_three]
        linarith [(abs_le.mp (hu 0)).1, (abs_le.mp (hu 1)).1, (abs_le.mp (hu 2)).1]
      nlinarith
  linarith

/-! ## Complementary-Scaled Skew Norm Bound: Eq `(10)` Second Half -/

/-- Secant representation `d = b₀ * pf(A)` with `(m, b₀)` satisfying Equation `(4)`! -/
lemma hIntegral_secant_exists {r l : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    let m := (hIntegral (r ^ 2) + hIntegral (l ^ 2)) / 2
    ∃ b0 : ℝ,
      (hIntegral (r ^ 2) - hIntegral (l ^ 2)) / 2 = b0 * ((r ^ 2 - l ^ 2) / 16) ∧
      (424 / 1000 : ℝ) ≤ m ∧ m ≤ 1 / 2 ∧
      0 ≤ b0 ∧ b0 ≤ 2 ∧
      b0 ≤ (344 / 1000 : ℝ) + (2 - 344 / 1000) * (m - 424 / 1000) / (76 / 1000) := by
  dsimp only
  set m := (hIntegral (r ^ 2) + hIntegral (l ^ 2)) / 2
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 ≤ 1 := by nlinarith
  have hl2_0 : 0 ≤ l ^ 2 := sq_nonneg l
  have hl2_1 : l ^ 2 ≤ 1 := by nlinarith
  have hbr := hIntegral_bounds_01 hr2_0 hr2_1
  have hbl := hIntegral_bounds_01 hl2_0 hl2_1
  have hm_lo : (424 / 1000 : ℝ) ≤ m := by dsimp only [m]; linarith
  have hm_hi : m ≤ 1 / 2 := by dsimp only [m]; linarith
  by_cases heq : r ^ 2 = l ^ 2
  · refine ⟨0, by rw [heq]; ring, hm_lo, hm_hi, le_rfl, by norm_num, ?_⟩
    have : 0 ≤ (m - 424 / 1000 : ℝ) := by linarith
    linarith
  · set b0 : ℝ := 8 * (hIntegral (r ^ 2) - hIntegral (l ^ 2)) / (r ^ 2 - l ^ 2)
    have hneq : r ^ 2 - l ^ 2 ≠ 0 := sub_ne_zero.mpr heq
    have hrep : (hIntegral (r ^ 2) - hIntegral (l ^ 2)) / 2 = b0 * ((r ^ 2 - l ^ 2) / 16) := by
      dsimp only [b0]; field_simp [hneq]; ring
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · have hsec := hIntegral_secant_bound hr2_0 hlt.le hl2_1
      have hpos : 0 < l ^ 2 - r ^ 2 := sub_pos.mpr hlt
      have hb0_eq : b0 = 8 * (hIntegral (l ^ 2) - hIntegral (r ^ 2)) / (l ^ 2 - r ^ 2) := by
        dsimp only [b0]; field_simp [hneq, hpos.ne']; ring
      have hmono := hIntegral_mono hr2_0 hlt.le hl2_1
      refine ⟨b0, hrep, hm_lo, hm_hi, ?_, ?_, ?_⟩
      · rw [hb0_eq]; exact div_nonneg (by linarith) hpos.le
      · rw [hb0_eq, div_le_iff₀ hpos]; linarith [hsec.2]
      · rw [hb0_eq, div_le_iff₀ hpos]
        have hm_comm : (hIntegral (r ^ 2) + hIntegral (l ^ 2)) / 2 = m := rfl
        have h1 := hsec.1; rw [hm_comm] at h1; linarith
    · have hsec := hIntegral_secant_bound hl2_0 hgt.le hr2_1
      have hpos : 0 < r ^ 2 - l ^ 2 := sub_pos.mpr hgt
      have hmono := hIntegral_mono hl2_0 hgt.le hr2_1
      refine ⟨b0, hrep, hm_lo, hm_hi, ?_, ?_, ?_⟩
      · dsimp only [b0]; exact div_nonneg (by linarith) hpos.le
      · dsimp only [b0]; rw [div_le_iff₀ hpos]; linarith [hsec.2]
      · dsimp only [b0]; rw [div_le_iff₀ hpos]
        have hm_comm : (hIntegral (l ^ 2) + hIntegral (r ^ 2)) / 2 = m := by dsimp only [m]; ring
        have h1 := hsec.1; rw [hm_comm] at h1; linarith

/-- Euclidean triangle inequality on `Fin 3 → ℝ`: `√(∑ (u_a + v_a)²) ≤ √(∑ u_a²) + √(∑ v_a²)`. -/
lemma sqrt_sum_add_le_fin3 (u v : Fin 3 → ℝ) :
    Real.sqrt (∑ a : Fin 3, (u a + v a) ^ 2) ≤
      Real.sqrt (∑ a : Fin 3, (u a) ^ 2) + Real.sqrt (∑ a : Fin 3, (v a) ^ 2) := by
  have hU : 0 ≤ ∑ a : Fin 3, (u a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ ∑ a : Fin 3, (v a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ a : Fin 3, u a * v a) ^ 2 ≤ (∑ a : Fin 3, (u a) ^ 2) * (∑ a : Fin 3, (v a) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hcross : ∑ a : Fin 3, u a * v a ≤ Real.sqrt (∑ a : Fin 3, (u a) ^ 2) * Real.sqrt (∑ a : Fin 3, (v a) ^ 2) := by
    have hsq : (Real.sqrt (∑ a : Fin 3, (u a) ^ 2) * Real.sqrt (∑ a : Fin 3, (v a) ^ 2)) ^ 2 =
        (∑ a : Fin 3, (u a) ^ 2) * (∑ a : Fin 3, (v a) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hV]
    have hrhs_nn : 0 ≤ Real.sqrt (∑ a : Fin 3, (u a) ^ 2) * Real.sqrt (∑ a : Fin 3, (v a) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    by_contra hlt
    push Not at hlt
    nlinarith
  have hexp : ∑ a : Fin 3, (u a + v a) ^ 2 ≤
      (Real.sqrt (∑ a : Fin 3, (u a) ^ 2) + Real.sqrt (∑ a : Fin 3, (v a) ^ 2)) ^ 2 := by
    have h1 : ∑ a : Fin 3, (u a + v a) ^ 2 =
        (∑ a : Fin 3, (u a) ^ 2) + (∑ a : Fin 3, (v a) ^ 2) + 2 * ∑ a : Fin 3, u a * v a := by
      simp only [Fin.sum_univ_three]; ring
    have h2 : (Real.sqrt (∑ a : Fin 3, (u a) ^ 2) + Real.sqrt (∑ a : Fin 3, (v a) ^ 2)) ^ 2 =
        (∑ a : Fin 3, (u a) ^ 2) + (∑ a : Fin 3, (v a) ^ 2) +
        2 * (Real.sqrt (∑ a : Fin 3, (u a) ^ 2) * Real.sqrt (∑ a : Fin 3, (v a) ^ 2)) := by
      ring_nf; rw [Real.sq_sqrt hU, Real.sq_sqrt hV]
    linarith
  calc Real.sqrt (∑ a : Fin 3, (u a + v a) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ a : Fin 3, (u a) ^ 2) + Real.sqrt (∑ a : Fin 3, (v a) ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hexp
    _ = _ := Real.sqrt_sq (by positivity)

set_option maxHeartbeats 400000 in
/-- Core algebraic inequality of Section 5 (nonnegative Pfaffian orientation):
    for any real skew `K` with `‖X_K‖ + ‖Y_K‖ ≤ 1`, `pf(K) ≥ 0`, probability vector `p`,
    and `(m, b₀)` satisfying Eq `(4)`, `N = (B_3 - m) K - b₀ pf(K) * (D K D)` has
    `‖X_N‖ + ‖Y_N‖ ≤ B_3 - 0.39`. -/
lemma rankThree_skew_norm_core {p : Fin 4 → ℝ} (hp : ∀ i : Fin 4, 0 ≤ p i)
    (hp1 : ∑ i : Fin 4, p i = 1)
    {K : Matrix (Fin 4) (Fin 4) ℝ} (_hK : IsSkew4 K)
    (hK_nrm : Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2) +
      Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2) ≤ 1)
    (hpf_nn : 0 ≤ pfaffian K)
    {m b0 : ℝ} (hm_lo : (424 / 1000 : ℝ) ≤ m) (hm_hi : m ≤ 1 / 2)
    (hb0_0 : 0 ≤ b0) (hb0_2 : b0 ≤ 2)
    (hb0_line : b0 ≤ (344 / 1000 : ℝ) + (2 - 344 / 1000) * (m - 424 / 1000) / (76 / 1000)) :
    let α := B3 - m
    let DKD : Matrix (Fin 4) (Fin 4) ℝ := fun i j => p i * K i j * p j
    let N : Matrix (Fin 4) (Fin 4) ℝ := α • K - (b0 * pfaffian K) • hodgeDual DKD
    Real.sqrt (∑ a : Fin 3, (skewX N a) ^ 2) +
      Real.sqrt (∑ a : Fin 3, (skewY N a) ^ 2) ≤ B3 - 39 / 100 := by
  dsimp only
  set α := B3 - m
  set u := pfaffian K
  set x := Real.sqrt (∑ a : Fin 3, (skewX K a) ^ 2)
  set y := Real.sqrt (∑ a : Fin 3, (skewY K a) ^ 2)
  set DKD : Matrix (Fin 4) (Fin 4) ℝ := fun i j => p i * K i j * p j
  set N : Matrix (Fin 4) (Fin 4) ℝ := α • K - (b0 * u) • hodgeDual DKD
  have hB3_lo : (821 / 1000 : ℝ) < B3 := by linarith [B3_bounds_exact.1]
  have hα_ge : (321 / 1000 : ℝ) ≤ α := by dsimp only [α]; linarith
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = ∑ a : Fin 3, (skewX K a) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hy2 : y ^ 2 = ∑ a : Fin 3, (skewY K a) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hu_eq : u = x ^ 2 - y ^ 2 := by
    dsimp only [u]; rw [pfaffian_eq_sq_sub K, hx2, hy2]
  have hu_le1 : u ≤ 1 := by nlinarith
  have hy_le : y ≤ (1 - u) / 2 := by
    have hxm : x - y ≥ u := by
      have hfac : (x + y) * (x - y) = u := by rw [hu_eq]; ring
      by_cases h0 : x + y = 0
      · have hx_z : x = 0 := by linarith
        have hy_z : y = 0 := by linarith
        nlinarith
      · have hpos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm h0)
        have hxm_nn : 0 ≤ x - y := by nlinarith
        nlinarith
    linarith
  let Bp : Fin 3 → ℝ :=
    ![b0 * u * (p 0 * p 1 + p 2 * p 3) / 2,
      b0 * u * (p 0 * p 2 + p 1 * p 3) / 2,
      b0 * u * (p 0 * p 3 + p 1 * p 2) / 2]
  let Ep : Fin 3 → ℝ :=
    ![b0 * u * (p 0 * p 1 - p 2 * p 3) / 2,
      b0 * u * (p 0 * p 2 - p 1 * p 3) / 2,
      b0 * u * (p 0 * p 3 - p 1 * p 2) / 2]
  set C := b0 * u / 8
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hC_le : C ≤ 1 / 4 := by dsimp only [C]; nlinarith
  have hpair_sum_le : ∀ (q0 q1 q2 q3 : ℝ), 0 ≤ q0 → 0 ≤ q1 → 0 ≤ q2 → 0 ≤ q3 →
      q0 + q1 + q2 + q3 = 1 → q0 * q1 + q2 * q3 ≤ 1 / 4 := by
    intro q0 q1 q2 q3 hq0 hq1 hq2 hq3 hsum
    have h1 : q0 * q1 ≤ (q0 + q1) ^ 2 / 4 := by nlinarith [sq_nonneg (q0 - q1)]
    have h2 : q2 * q3 ≤ (q2 + q3) ^ 2 / 4 := by nlinarith [sq_nonneg (q2 - q3)]
    have h3 : (q0 + q1) ^ 2 + (q2 + q3) ^ 2 ≤ (q0 + q1 + q2 + q3) ^ 2 := by
      nlinarith [mul_nonneg (add_nonneg hq0 hq1) (add_nonneg hq2 hq3)]
    rw [hsum] at h3; linarith
  have hBp_bounds : ∀ a : Fin 3, |Ep a| ≤ Bp a ∧ Bp a ≤ C := by
    intro a
    have hp_sum4 : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp1
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> simp) with rfl | rfl | rfl
    · have hle := hpair_sum_le (p 0) (p 1) (p 2) (p 3) (hp 0) (hp 1) (hp 2) (hp 3) hp_sum4
      refine ⟨?_, ?_⟩
      · change |b0 * u * (p 0 * p 1 - p 2 * p 3) / 2| ≤ b0 * u * (p 0 * p 1 + p 2 * p 3) / 2
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg hb0_0 hpf_nn, mul_nonneg (hp 0) (hp 1), mul_nonneg (hp 2) (hp 3)]
      · change b0 * u * (p 0 * p 1 + p 2 * p 3) / 2 ≤ b0 * u / 8
        nlinarith [mul_nonneg hb0_0 hpf_nn]
    · have hle := hpair_sum_le (p 0) (p 2) (p 1) (p 3) (hp 0) (hp 2) (hp 1) (hp 3) (by linarith)
      refine ⟨?_, ?_⟩
      · change |b0 * u * (p 0 * p 2 - p 1 * p 3) / 2| ≤ b0 * u * (p 0 * p 2 + p 1 * p 3) / 2
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg hb0_0 hpf_nn, mul_nonneg (hp 0) (hp 2), mul_nonneg (hp 1) (hp 3)]
      · change b0 * u * (p 0 * p 2 + p 1 * p 3) / 2 ≤ b0 * u / 8
        nlinarith [mul_nonneg hb0_0 hpf_nn]
    · have hle := hpair_sum_le (p 0) (p 3) (p 1) (p 2) (hp 0) (hp 3) (hp 1) (hp 2) (by linarith)
      refine ⟨?_, ?_⟩
      · change |b0 * u * (p 0 * p 3 - p 1 * p 2) / 2| ≤ b0 * u * (p 0 * p 3 + p 1 * p 2) / 2
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg hb0_0 hpf_nn, mul_nonneg (hp 0) (hp 3), mul_nonneg (hp 1) (hp 2)]
      · change b0 * u * (p 0 * p 3 + p 1 * p 2) / 2 ≤ b0 * u / 8
        nlinarith [mul_nonneg hb0_0 hpf_nn]
  have hN01 : N 0 1 = α * K 0 1 - b0 * u * (p 2 * K 2 3 * p 3) := by
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show hodgeDual DKD 0 1 = p 2 * K 2 3 * p 3 from rfl]
  have hN23 : N 2 3 = α * K 2 3 - b0 * u * (p 0 * K 0 1 * p 1) := by
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show hodgeDual DKD 2 3 = p 0 * K 0 1 * p 1 from rfl]
  have hN02 : N 0 2 = α * K 0 2 - b0 * u * (-(p 1 * K 1 3 * p 3)) := by
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show hodgeDual DKD 0 2 = -(p 1 * K 1 3 * p 3) from rfl]
  have hN13 : N 1 3 = α * K 1 3 - b0 * u * (-(p 0 * K 0 2 * p 2)) := by
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show hodgeDual DKD 1 3 = -(p 0 * K 0 2 * p 2) from rfl]
  have hN03 : N 0 3 = α * K 0 3 - b0 * u * (p 1 * K 1 2 * p 2) := by
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show hodgeDual DKD 0 3 = p 1 * K 1 2 * p 2 from rfl]
  have hN12 : N 1 2 = α * K 1 2 - b0 * u * (p 0 * K 0 3 * p 3) := by
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show hodgeDual DKD 1 2 = p 0 * K 0 3 * p 3 from rfl]
  have hXN_eq : ∀ a : Fin 3, skewX N a = (α - Bp a) * skewX K a + (-(Ep a) * skewY K a) := by
    intro a
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> simp) with rfl | rfl | rfl
    · have hl : skewX N 0 = (N 0 1 + N 2 3) / 2 := rfl
      have hxk : skewX K 0 = (K 0 1 + K 2 3) / 2 := rfl
      have hyk : skewY K 0 = (K 0 1 - K 2 3) / 2 := rfl
      have hbp : Bp 0 = b0 * u * (p 0 * p 1 + p 2 * p 3) / 2 := rfl
      have hep : Ep 0 = b0 * u * (p 0 * p 1 - p 2 * p 3) / 2 := rfl
      rw [hl, hxk, hyk, hbp, hep, hN01, hN23]; ring
    · have hl : skewX N 1 = (N 0 2 - N 1 3) / 2 := rfl
      have hxk : skewX K 1 = (K 0 2 - K 1 3) / 2 := rfl
      have hyk : skewY K 1 = (K 0 2 + K 1 3) / 2 := rfl
      have hbp : Bp 1 = b0 * u * (p 0 * p 2 + p 1 * p 3) / 2 := rfl
      have hep : Ep 1 = b0 * u * (p 0 * p 2 - p 1 * p 3) / 2 := rfl
      rw [hl, hxk, hyk, hbp, hep, hN02, hN13]; ring
    · have hl : skewX N 2 = (N 0 3 + N 1 2) / 2 := rfl
      have hxk : skewX K 2 = (K 0 3 + K 1 2) / 2 := rfl
      have hyk : skewY K 2 = (K 0 3 - K 1 2) / 2 := rfl
      have hbp : Bp 2 = b0 * u * (p 0 * p 3 + p 1 * p 2) / 2 := rfl
      have hep : Ep 2 = b0 * u * (p 0 * p 3 - p 1 * p 2) / 2 := rfl
      rw [hl, hxk, hyk, hbp, hep, hN03, hN12]; ring
  have hYN_eq : ∀ a : Fin 3, skewY N a = (Ep a * skewX K a) + ((α + Bp a) * skewY K a) := by
    intro a
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> simp) with rfl | rfl | rfl
    · have hl : skewY N 0 = (N 0 1 - N 2 3) / 2 := rfl
      have hxk : skewX K 0 = (K 0 1 + K 2 3) / 2 := rfl
      have hyk : skewY K 0 = (K 0 1 - K 2 3) / 2 := rfl
      have hbp : Bp 0 = b0 * u * (p 0 * p 1 + p 2 * p 3) / 2 := rfl
      have hep : Ep 0 = b0 * u * (p 0 * p 1 - p 2 * p 3) / 2 := rfl
      rw [hl, hxk, hyk, hbp, hep, hN01, hN23]; ring
    · have hl : skewY N 1 = (N 0 2 + N 1 3) / 2 := rfl
      have hxk : skewX K 1 = (K 0 2 - K 1 3) / 2 := rfl
      have hyk : skewY K 1 = (K 0 2 + K 1 3) / 2 := rfl
      have hbp : Bp 1 = b0 * u * (p 0 * p 2 + p 1 * p 3) / 2 := rfl
      have hep : Ep 1 = b0 * u * (p 0 * p 2 - p 1 * p 3) / 2 := rfl
      rw [hl, hxk, hyk, hbp, hep, hN02, hN13]; ring
    · have hl : skewY N 2 = (N 0 3 - N 1 2) / 2 := rfl
      have hxk : skewX K 2 = (K 0 3 + K 1 2) / 2 := rfl
      have hyk : skewY K 2 = (K 0 3 - K 1 2) / 2 := rfl
      have hbp : Bp 2 = b0 * u * (p 0 * p 3 + p 1 * p 2) / 2 := rfl
      have hep : Ep 2 = b0 * u * (p 0 * p 3 - p 1 * p 2) / 2 := rfl
      rw [hl, hxk, hyk, hbp, hep, hN03, hN12]; ring
  -- Apply Euclidean triangle inequality on `X_N` and `Y_N`
  have hXN_tri : Real.sqrt (∑ a : Fin 3, (skewX N a) ^ 2) ≤
      Real.sqrt (∑ a : Fin 3, ((α - Bp a) * skewX K a) ^ 2) +
      Real.sqrt (∑ a : Fin 3, (-(Ep a) * skewY K a) ^ 2) := by
    have hfun : (fun a => (skewX N a) ^ 2) =
        fun a => ((α - Bp a) * skewX K a + (-(Ep a) * skewY K a)) ^ 2 := funext fun a => by rw [hXN_eq a]
    rw [hfun]; exact sqrt_sum_add_le_fin3 _ _
  have hYN_tri : Real.sqrt (∑ a : Fin 3, (skewY N a) ^ 2) ≤
      Real.sqrt (∑ a : Fin 3, (Ep a * skewX K a) ^ 2) +
      Real.sqrt (∑ a : Fin 3, ((α + Bp a) * skewY K a) ^ 2) := by
    have hfun : (fun a => (skewY N a) ^ 2) =
        fun a => (Ep a * skewX K a + (α + Bp a) * skewY K a) ^ 2 := funext fun a => by rw [hYN_eq a]
    rw [hfun]; exact sqrt_sum_add_le_fin3 _ _
  -- Bound the `Y_K` contribution by `y * (α + 2 * C)`
  have hY_part : Real.sqrt (∑ a : Fin 3, (-(Ep a) * skewY K a) ^ 2) +
      Real.sqrt (∑ a : Fin 3, ((α + Bp a) * skewY K a) ^ 2) ≤ y * (α + 2 * C) := by
    have h1 : ∑ a : Fin 3, (-(Ep a) * skewY K a) ^ 2 ≤ (C * y) ^ 2 := by
      rw [mul_pow, hy2, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hEa : (Ep a) ^ 2 ≤ C ^ 2 := by
        have h := le_trans (hBp_bounds a).1 (hBp_bounds a).2
        have h1' := (abs_le.mp h).1; have h2' := (abs_le.mp h).2; nlinarith only [h1', h2', hC0]
      calc (-(Ep a) * skewY K a) ^ 2 = (Ep a) ^ 2 * (skewY K a) ^ 2 := by ring
        _ ≤ C ^ 2 * (skewY K a) ^ 2 := mul_le_mul_of_nonneg_right hEa (sq_nonneg _)
    have h2 : ∑ a : Fin 3, ((α + Bp a) * skewY K a) ^ 2 ≤ ((α + C) * y) ^ 2 := by
      rw [mul_pow, hy2, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hBnn : 0 ≤ Bp a := le_trans (abs_nonneg _) (hBp_bounds a).1
      have hBa : (α + Bp a) ^ 2 ≤ (α + C) ^ 2 := by nlinarith only [hα_ge, hBnn, (hBp_bounds a).2]
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hBa (sq_nonneg _)
    have hs1 : Real.sqrt (∑ a : Fin 3, (-(Ep a) * skewY K a) ^ 2) ≤ C * y := by
      calc _ ≤ Real.sqrt ((C * y) ^ 2) := Real.sqrt_le_sqrt h1
        _ = C * y := Real.sqrt_sq (mul_nonneg hC0 hy0)
    have hs2 : Real.sqrt (∑ a : Fin 3, ((α + Bp a) * skewY K a) ^ 2) ≤ (α + C) * y := by
      calc _ ≤ Real.sqrt (((α + C) * y) ^ 2) := Real.sqrt_le_sqrt h2
        _ = (α + C) * y := Real.sqrt_sq (by positivity)
    linarith
  -- Bound the `X_K` contribution by `x * (α + 0.37 * C)`
  have hX_part : Real.sqrt (∑ a : Fin 3, ((α - Bp a) * skewX K a) ^ 2) +
      Real.sqrt (∑ a : Fin 3, (Ep a * skewX K a) ^ 2) ≤ x * (α + (37 / 100 : ℝ) * C) := by
    by_cases hx_zero : x = 0
    · have hX0 : ∀ a : Fin 3, skewX K a = 0 := fun a => by
        have h : ∑ k : Fin 3, (skewX K k) ^ 2 = 0 := by rw [← hx2, hx_zero]; norm_num
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h a (Finset.mem_univ a))
      simp [hX0, hx_zero]
    have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    set U := (∑ a : Fin 3, Bp a * (skewX K a) ^ 2) / x ^ 2
    have hU0 : 0 ≤ U := div_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (le_trans (abs_nonneg _) (hBp_bounds a).1) (sq_nonneg _)) (sq_nonneg x)
    have hU_le : U ≤ C := by
      dsimp only [U]; rw [div_le_iff₀ (pow_pos hx_pos 2), hx2, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hBp_bounds a).2 (sq_nonneg _)
    set P := α ^ 2 - (2 * α - C) * U
    set Q := C * U
    have hP0 : 0 ≤ P := by dsimp only [P]; nlinarith only [hα_ge, hC_le, hC0, hU0, hU_le]
    have hQ0 : 0 ≤ Q := mul_nonneg hC0 hU0
    have h1 : ∑ a : Fin 3, ((α - Bp a) * skewX K a) ^ 2 ≤ x ^ 2 * P := by
      have hU_mul : x ^ 2 * U = ∑ a : Fin 3, Bp a * (skewX K a) ^ 2 := by
        dsimp only [U]; field_simp [hx_pos.ne']
      have hstep : ∑ a : Fin 3, ((α - Bp a) * skewX K a) ^ 2 ≤
          ∑ a : Fin 3, (α ^ 2 - (2 * α - C) * Bp a) * (skewX K a) ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hBnn : 0 ≤ Bp a := le_trans (abs_nonneg _) (hBp_bounds a).1
        have hB2 : (Bp a) ^ 2 ≤ C * Bp a := by nlinarith only [hBnn, (hBp_bounds a).2]
        have hdiff : (α ^ 2 - (2 * α - C) * Bp a) - (α - Bp a) ^ 2 = C * Bp a - (Bp a) ^ 2 := by ring
        have hfac : (α - Bp a) ^ 2 ≤ α ^ 2 - (2 * α - C) * Bp a := by linarith only [hB2, hdiff]
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
      have heq : ∑ a : Fin 3, (α ^ 2 - (2 * α - C) * Bp a) * (skewX K a) ^ 2 = x ^ 2 * P := by
        calc ∑ a : Fin 3, (α ^ 2 - (2 * α - C) * Bp a) * (skewX K a) ^ 2
            = α ^ 2 * (∑ a : Fin 3, (skewX K a) ^ 2) - (2 * α - C) * (∑ a : Fin 3, Bp a * (skewX K a) ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ => by ring
          _ = α ^ 2 * x ^ 2 - (2 * α - C) * (x ^ 2 * U) := by rw [← hx2, ← hU_mul]
          _ = x ^ 2 * P := by dsimp only [P]; ring
      linarith only [hstep, heq]
    have h2 : ∑ a : Fin 3, (Ep a * skewX K a) ^ 2 ≤ x ^ 2 * Q := by
      have hU_mul : x ^ 2 * U = ∑ a : Fin 3, Bp a * (skewX K a) ^ 2 := by
        dsimp only [U]; field_simp [hx_pos.ne']
      calc ∑ a : Fin 3, (Ep a * skewX K a) ^ 2
          ≤ ∑ a : Fin 3, (C * Bp a) * (skewX K a) ^ 2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hBnn : 0 ≤ Bp a := le_trans (abs_nonneg _) (hBp_bounds a).1
            have hE2 : (Ep a) ^ 2 ≤ C * Bp a := by
              have h1' := (abs_le.mp (hBp_bounds a).1).1; have h2' := (abs_le.mp (hBp_bounds a).1).2
              nlinarith only [hBnn, h1', h2', (hBp_bounds a).2]
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right hE2 (sq_nonneg _)
        _ = C * ∑ a : Fin 3, Bp a * (skewX K a) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = x ^ 2 * Q := by rw [← hU_mul]; dsimp only [Q]; ring
    have hs1 : Real.sqrt (∑ a : Fin 3, ((α - Bp a) * skewX K a) ^ 2) ≤ x * Real.sqrt P := by
      calc _ ≤ Real.sqrt (x ^ 2 * P) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (x ^ 2) * Real.sqrt P := Real.sqrt_mul (sq_nonneg x) P
        _ = x * Real.sqrt P := by rw [Real.sqrt_sq hx0]
    have hs2 : Real.sqrt (∑ a : Fin 3, (Ep a * skewX K a) ^ 2) ≤ x * Real.sqrt Q := by
      calc _ ≤ Real.sqrt (x ^ 2 * Q) := Real.sqrt_le_sqrt h2
        _ = Real.sqrt (x ^ 2) * Real.sqrt Q := Real.sqrt_mul (sq_nonneg x) Q
        _ = x * Real.sqrt Q := by rw [Real.sqrt_sq hx0]
    have hPQ_le : Real.sqrt P + Real.sqrt Q ≤ α + (37 / 100 : ℝ) * C := by
      by_cases hC_zero : C = 0
      · have hU_zero : U = 0 := le_antisymm (hC_zero ▸ hU_le) hU0
        have hP_eq : P = α ^ 2 := by dsimp only [P]; rw [hC_zero, hU_zero]; ring
        have hQ_eq : Q = 0 := by dsimp only [Q]; rw [hC_zero, zero_mul]
        rw [hP_eq, hQ_eq, Real.sqrt_sq (by linarith only [hα_ge]), Real.sqrt_zero, add_zero, hC_zero, mul_zero, add_zero]
      have hC_pos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC_zero)
      have h2aC : 0 < 2 * α - C := by linarith only [hα_ge, hC_le]
      have hid : 2 * α * (C * P + (2 * α - C) * Q) - C * (2 * α - C) * (Real.sqrt P + Real.sqrt Q) ^ 2 =
          (C * Real.sqrt P - (2 * α - C) * Real.sqrt Q) ^ 2 := by
        have hsp : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP0
        have hsq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ0
        ring_nf; rw [hsp, hsq]; ring
      have hlinPQ : C * P + (2 * α - C) * Q = C * α ^ 2 := by dsimp only [P, Q]; ring
      have hcs_sq : (2 * α - C) * (Real.sqrt P + Real.sqrt Q) ^ 2 ≤ 2 * α ^ 3 := by
        have h1' : C * ((2 * α - C) * (Real.sqrt P + Real.sqrt Q) ^ 2) ≤ C * (2 * α ^ 3) := by
          have : 0 ≤ (C * Real.sqrt P - (2 * α - C) * Real.sqrt Q) ^ 2 := sq_nonneg _
          rw [hlinPQ] at hid; linarith only [hid, this]
        exact le_of_mul_le_mul_left h1' hC_pos
      have hchord : 2 * α ^ 3 ≤ (2 * α - C) * (α + (37 / 100 : ℝ) * C) ^ 2 := by
        have hfac : (2 * α - C) * (α + (37 / 100 : ℝ) * C) ^ 2 - 2 * α ^ 3 =
            C * ((48 / 100 : ℝ) * α ^ 2 - (4662 / 10000 : ℝ) * α * C - (1369 / 10000 : ℝ) * C ^ 2) := by ring
        have hC_rat : C ≤ (250 / 321 : ℝ) * α := by linarith only [hC_le, hα_ge]
        have hquad : 0 ≤ (48 / 100 : ℝ) * α ^ 2 - (4662 / 10000 : ℝ) * α * C - (1369 / 10000 : ℝ) * C ^ 2 := by
          nlinarith only [hC0, hα_ge, hC_rat]
        have := mul_nonneg hC0 hquad
        linarith only [hfac, this]
      have hsq_le : (Real.sqrt P + Real.sqrt Q) ^ 2 ≤ (α + (37 / 100 : ℝ) * C) ^ 2 :=
        le_of_mul_le_mul_left (le_trans hcs_sq hchord) h2aC
      nlinarith only [hsq_le, hα_ge, hC0, Real.sqrt_nonneg P, Real.sqrt_nonneg Q]
    have hmul := mul_le_mul_of_nonneg_left hPQ_le hx0
    linarith only [hs1, hs2, hmul]
  -- Final assembly: `α (x + y) + C (0.37 x + 2 y) ≤ α + 0.432 b₀ / 8 ≤ B_3 - 0.39`
  have hxy_comb : (37 / 100 : ℝ) * x + 2 * y ≤ 37 / 100 + (815 / 1000 : ℝ) * (1 - u) := by linarith only [hK_nrm, hy_le]
  have hu_quad : u * (37 / 100 + (815 / 1000 : ℝ) * (1 - u)) ≤ 432 / 1000 := by
    nlinarith only [sq_nonneg (u - 1185 / 1630)]
  have hb0_m : (432 / 1000 : ℝ) * b0 / 8 ≤ m - 39 / 100 := by linarith only [hm_lo, hm_hi, hb0_0, hb0_2, hb0_line]
  have hC_term : C * ((37 / 100 : ℝ) * x + 2 * y) ≤ (432 / 1000 : ℝ) * b0 / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hxy_comb hC0
    have h2 : C * (37 / 100 + (815 / 1000 : ℝ) * (1 - u)) =
        (b0 / 8) * (u * (37 / 100 + (815 / 1000 : ℝ) * (1 - u))) := by dsimp only [C]; ring
    have h3 := mul_le_mul_of_nonneg_left hu_quad (by linarith only [hb0_0] : 0 ≤ b0 / 8)
    linarith only [h1, h2, h3]
  have hα_xy : α * (x + y) ≤ α := by nlinarith only [hα_ge, hK_nrm]
  have htot : Real.sqrt (∑ a : Fin 3, (skewX N a) ^ 2) + Real.sqrt (∑ a : Fin 3, (skewY N a) ^ 2) ≤
      α * (x + y) + C * ((37 / 100 : ℝ) * x + 2 * y) := by linarith
  dsimp only [α] at hα_xy htot ⊢
  linarith

/-- Swapping indices `0 ↔ 1` reverses orientation (`pf(K') = -pf(K)`) while preserving skew norm
    and equivariance of `N = α K - b₀ pf(K) * (D K D)`. -/
lemma rankThree_skew_norm_bound {p : Fin 4 → ℝ} (hp : ∀ i : Fin 4, 0 < p i)
    (hp1 : ∑ i : Fin 4, p i = 1)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSkew4 A)
    (hpsd : (Matrix.diagonal (fun i => (p i : ℂ)) + Complex.I • A.map Complex.ofReal).PosSemidef)
    (hr1 : 4 * Real.sqrt (∑ a : Fin 3, (skewX A a) ^ 2) ≤ 1)
    (hl1 : 4 * Real.sqrt (∑ a : Fin 3, (skewY A a) ^ 2) ≤ 1) :
    let r := 4 * Real.sqrt (∑ a : Fin 3, (skewX A a) ^ 2)
    let l := 4 * Real.sqrt (∑ a : Fin 3, (skewY A a) ^ 2)
    let Astar := skewFromXY (hIntegral (r ^ 2) • skewX A) (hIntegral (l ^ 2) • skewY A)
    let N : Matrix (Fin 4) (Fin 4) ℝ :=
      fun i j => (B3 * A i j - Astar i j) / (Real.sqrt (p i) * Real.sqrt (p j))
    Real.sqrt (∑ a : Fin 3, (skewX N a) ^ 2) +
      Real.sqrt (∑ a : Fin 3, (skewY N a) ^ 2) ≤ B3 - 39 / 100 := by
  dsimp only
  set r := 4 * Real.sqrt (∑ a : Fin 3, (skewX A a) ^ 2)
  set l := 4 * Real.sqrt (∑ a : Fin 3, (skewY A a) ^ 2)
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hl0 : 0 ≤ l := by dsimp only [l]; positivity
  set m := (hIntegral (r ^ 2) + hIntegral (l ^ 2)) / 2
  obtain ⟨b0, hb0_rep, hm_lo, hm_hi, hb0_0, hb0_2, hb0_line⟩ := hIntegral_secant_exists hr0 hr1 hl0 hl1
  have hpfA_eq : pfaffian A = (r ^ 2 - l ^ 2) / 16 := by
    rw [pfaffian_eq_sq_sub A]
    have hr2 : r ^ 2 = 16 * ∑ a : Fin 3, (skewX A a) ^ 2 := by
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
    have hl2 : l ^ 2 = 16 * ∑ a : Fin 3, (skewY A a) ^ 2 := by
      dsimp only [l]; rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
    linarith
  have hAstar_eq : skewFromXY (hIntegral (r ^ 2) • skewX A) (hIntegral (l ^ 2) • skewY A) =
      m • A + (b0 * pfaffian A) • hodgeDual A := by
    rw [skewFromXY_scale_eq_hodge, ← isSkew4_eq_skewFromXY hA, hpfA_eq, ← hb0_rep]
  set K : Matrix (Fin 4) (Fin 4) ℝ := fun i j => A i j / (Real.sqrt (p i) * Real.sqrt (p j))
  obtain ⟨hK_sk, hK_nrm, _⟩ := bell_psd_scaled_norm_and_pfaffian hp hA hpsd
  have hpfA_K : pfaffian A = Real.sqrt (p 0) * Real.sqrt (p 1) * Real.sqrt (p 2) * Real.sqrt (p 3) * pfaffian K := by
    simp only [pfaffian, K]
    have h0 : Real.sqrt (p 0) ≠ 0 := (Real.sqrt_pos.mpr (hp 0)).ne'
    have h1 : Real.sqrt (p 1) ≠ 0 := (Real.sqrt_pos.mpr (hp 1)).ne'
    have h2 : Real.sqrt (p 2) ≠ 0 := (Real.sqrt_pos.mpr (hp 2)).ne'
    have h3 : Real.sqrt (p 3) ≠ 0 := (Real.sqrt_pos.mpr (hp 3)).ne'
    field_simp [h0, h1, h2, h3]
  set DKD : Matrix (Fin 4) (Fin 4) ℝ := fun i j => p i * K i j * p j
  set N : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (B3 * A i j - skewFromXY (hIntegral (r ^ 2) • skewX A) (hIntegral (l ^ 2) • skewY A) i j) /
      (Real.sqrt (p i) * Real.sqrt (p j))
  have hN_eq : N = (B3 - m) • K - (b0 * pfaffian K) • hodgeDual DKD := by
    have hh : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ),
        hodgeDual M 0 0 = 0 ∧ hodgeDual M 0 1 = M 2 3 ∧ hodgeDual M 0 2 = -M 1 3 ∧ hodgeDual M 0 3 = M 1 2 ∧
        hodgeDual M 1 0 = -M 2 3 ∧ hodgeDual M 1 1 = 0 ∧ hodgeDual M 1 2 = M 0 3 ∧ hodgeDual M 1 3 = -M 0 2 ∧
        hodgeDual M 2 0 = M 1 3 ∧ hodgeDual M 2 1 = -M 0 3 ∧ hodgeDual M 2 2 = 0 ∧ hodgeDual M 2 3 = M 0 1 ∧
        hodgeDual M 3 0 = -M 1 2 ∧ hodgeDual M 3 1 = M 0 2 ∧ hodgeDual M 3 2 = -M 0 1 ∧ hodgeDual M 3 3 = 0 :=
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hHA := hh A; have hHD := hh DKD
    have hK_app : ∀ a b : Fin 4, K a b = A a b / (Real.sqrt (p a) * Real.sqrt (p b)) := fun _ _ => rfl
    have hDKD_sqrt : ∀ a b : Fin 4, DKD a b = Real.sqrt (p a) * A a b * Real.sqrt (p b) := fun a b => by
      dsimp only [DKD, K]
      have ha : Real.sqrt (p a) ≠ 0 := (Real.sqrt_pos.mpr (hp a)).ne'
      have hb : Real.sqrt (p b) ≠ 0 := (Real.sqrt_pos.mpr (hp b)).ne'
      have hsa : p a / Real.sqrt (p a) = Real.sqrt (p a) := by
        rw [div_eq_iff ha, Real.mul_self_sqrt (hp a).le]
      have hsb : p b / Real.sqrt (p b) = Real.sqrt (p b) := by
        rw [div_eq_iff hb, Real.mul_self_sqrt (hp b).le]
      calc p a * (A a b / (Real.sqrt (p a) * Real.sqrt (p b))) * p b
          = (p a / Real.sqrt (p a)) * A a b * (p b / Real.sqrt (p b)) := by ring
        _ = Real.sqrt (p a) * A a b * Real.sqrt (p b) := by rw [hsa, hsb]
    ext i j
    dsimp only [N]
    rw [hAstar_eq]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hK_app]
    have hij : Real.sqrt (p i) * Real.sqrt (p j) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (hp i)).ne' (Real.sqrt_pos.mpr (hp j)).ne'
    rw [div_eq_iff hij]
    have hrhs : ((B3 - m) * (A i j / (Real.sqrt (p i) * Real.sqrt (p j))) -
        b0 * pfaffian K * hodgeDual DKD i j) * (Real.sqrt (p i) * Real.sqrt (p j)) =
        (B3 - m) * A i j - b0 * pfaffian K * hodgeDual DKD i j * (Real.sqrt (p i) * Real.sqrt (p j)) := by
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hij]
    rw [hrhs]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl
    all_goals
      simp only [hHA, hHD, hDKD_sqrt, hpfA_K]
      ring
  rw [hN_eq]
  by_cases hpf : 0 ≤ pfaffian K
  · exact rankThree_skew_norm_core (fun i => (hp i).le) hp1 hK_sk hK_nrm hpf hm_lo hm_hi hb0_0 hb0_2 hb0_line
  · push Not at hpf
    -- Swap indices `0 ↔ 1` to flip Pfaffian sign `pf(K') = -pf(K) ≥ 0`
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let p' : Fin 4 → ℝ := fun i => p (σ i)
    let K' : Matrix (Fin 4) (Fin 4) ℝ := fun i j => K (σ i) (σ j)
    let DKD' : Matrix (Fin 4) (Fin 4) ℝ := fun i j => p' i * K' i j * p' j
    let N0 : Matrix (Fin 4) (Fin 4) ℝ := (B3 - m) • K - (b0 * pfaffian K) • hodgeDual DKD
    let N' : Matrix (Fin 4) (Fin 4) ℝ := (B3 - m) • K' - (b0 * pfaffian K') • hodgeDual DKD'
    have hp'_nn : ∀ i : Fin 4, 0 ≤ p' i := fun i => (hp (σ i)).le
    have hp'_sum : ∑ i : Fin 4, p' i = 1 := by rw [← hp1]; exact Equiv.sum_comp σ p
    have hK'_sk : IsSkew4 K' := by
      ext i j; exact isSkew4_entry_neg hK_sk (σ i) (σ j)
    have hσ0 : σ 0 = 1 := by decide
    have hσ1 : σ 1 = 0 := by decide
    have hσ2 : σ 2 = 2 := by decide
    have hσ3 : σ 3 = 3 := by decide
    have hpf_flip : pfaffian K' = -pfaffian K := by
      have h10 : K 1 0 = -K 0 1 := isSkew4_entry_neg hK_sk 0 1
      dsimp only [pfaffian, K']
      rw [hσ0, hσ1, hσ2, hσ3, h10]; ring
    have hswap_norm : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ), IsSkew4 M →
        Real.sqrt (∑ a : Fin 3, (skewX (fun i j => M (σ i) (σ j)) a) ^ 2) =
          Real.sqrt (∑ a : Fin 3, (skewY M a) ^ 2) ∧
        Real.sqrt (∑ a : Fin 3, (skewY (fun i j => M (σ i) (σ j)) a) ^ 2) =
          Real.sqrt (∑ a : Fin 3, (skewX M a) ^ 2) := by
      intro M hM
      have h10 : M 1 0 = -M 0 1 := isSkew4_entry_neg hM 0 1
      constructor
      · congr 1; simp [Fin.sum_univ_three, skewX, skewY, hσ0, hσ1, hσ2, hσ3, h10]; ring
      · congr 1; simp [Fin.sum_univ_three, skewX, skewY, hσ0, hσ1, hσ2, hσ3, h10]; ring
    have hK'_nrm : Real.sqrt (∑ a : Fin 3, (skewX K' a) ^ 2) +
        Real.sqrt (∑ a : Fin 3, (skewY K' a) ^ 2) ≤ 1 := by
      have hs := hswap_norm K hK_sk
      change Real.sqrt (∑ a : Fin 3, (skewX K' a) ^ 2) = _ ∧ _ at hs
      linarith [hs.1, hs.2]
    have hN'_eq : N' = fun i j => N0 (σ i) (σ j) := by
      have hh : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ),
          hodgeDual M 0 0 = 0 ∧ hodgeDual M 0 1 = M 2 3 ∧ hodgeDual M 0 2 = -M 1 3 ∧ hodgeDual M 0 3 = M 1 2 ∧
          hodgeDual M 1 0 = -M 2 3 ∧ hodgeDual M 1 1 = 0 ∧ hodgeDual M 1 2 = M 0 3 ∧ hodgeDual M 1 3 = -M 0 2 ∧
          hodgeDual M 2 0 = M 1 3 ∧ hodgeDual M 2 1 = -M 0 3 ∧ hodgeDual M 2 2 = 0 ∧ hodgeDual M 2 3 = M 0 1 ∧
          hodgeDual M 3 0 = -M 1 2 ∧ hodgeDual M 3 1 = M 0 2 ∧ hodgeDual M 3 2 = -M 0 1 ∧ hodgeDual M 3 3 = 0 :=
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hHD' := hh DKD'; have hHD := hh DKD
      have hDKD'_app : ∀ a b : Fin 4, DKD' a b = p (σ a) * K (σ a) (σ b) * p (σ b) := fun _ _ => rfl
      have hDKD_app : ∀ a b : Fin 4, DKD a b = p a * K a b * p b := fun _ _ => rfl
      have hK'_app : ∀ a b : Fin 4, K' a b = K (σ a) (σ b) := fun _ _ => rfl
      have hK10 : K 1 0 = -K 0 1 := isSkew4_entry_neg hK_sk 0 1
      ext i j
      dsimp only [N', N0]
      rw [hpf_flip]
      have hK0 : K 0 0 = 0 := isSkew4_diag_zero hK_sk 0
      have hK1 : K 1 1 = 0 := isSkew4_diag_zero hK_sk 1
      have hK2 : K 2 2 = 0 := isSkew4_diag_zero hK_sk 2
      have hK3 : K 3 3 = 0 := isSkew4_diag_zero hK_sk 3
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl
      all_goals
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          hσ0, hσ1, hσ2, hσ3, hHD', hHD, hDKD'_app, hDKD_app, hK'_app, hK10, hK0, hK1, hK2, hK3]
        ring
    have hN0_sk : IsSkew4 N0 := by
      unfold IsSkew4
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, N0, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      rw [show K j i = -K i j from isSkew4_entry_neg hK_sk i j,
        isSkew4_entry_neg (hodgeDual_isSkew DKD) i j]
      ring
    have hcore := rankThree_skew_norm_core hp'_nn hp'_sum hK'_sk hK'_nrm (by linarith)
      hm_lo hm_hi hb0_0 hb0_2 hb0_line
    dsimp only at hcore
    change Real.sqrt (∑ a : Fin 3, (skewX N' a) ^ 2) +
      Real.sqrt (∑ a : Fin 3, (skewY N' a) ^ 2) ≤ B3 - 39 / 100 at hcore
    have hN_swap := hswap_norm N0 hN0_sk
    rw [hN'_eq] at hcore
    linarith [hN_swap.1, hN_swap.2]

/-! ## Radial Continuity of `qIntegral` and Boundary Lift of `R_* - B_3 ρ ≤ (1 - B_3) I` -/

/-- Radial continuity of `qIntegral`: `qIntegral (λ • t) a → qIntegral t a` as `λ → 1⁻`. -/
lemma tendsto_qIntegral_radial {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1) (a : Fin 3) :
    Tendsto (fun c : ℝ => qIntegral (c • t) a) (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds (qIntegral t a)) := by
  have ht2 : ∀ k : Fin 3, (t k) ^ 2 ≤ 1 := fun k => by have := abs_le.mp (ht k); nlinarith
  rw [tendsto_iff_seq_tendsto]
  intro cn hcn
  have hev_ioo : ∀ᶠ n in atTop, cn n ∈ Set.Ioo (0 : ℝ) 1 :=
    hcn.eventually self_mem_nhdsWithin
  have hlim_c : Tendsto cn atTop (nhds 1) := tendsto_nhds_of_tendsto_nhdsWithin hcn
  -- Define clipped sequence `dn n = if cn n ∈ (0, 1) then cn n else 1/2`
  let dn : ℕ → ℝ := fun n => if cn n ∈ Set.Ioo (0 : ℝ) 1 then cn n else 1 / 2
  have hdn_ioo : ∀ n : ℕ, dn n ∈ Set.Ioo (0 : ℝ) 1 := fun n => by
    dsimp only [dn]; split_ifs with h
    · exact h
    · norm_num
  have hdn_lim : Tendsto dn atTop (nhds 1) := by
    refine hlim_c.congr' ?_
    filter_upwards [hev_ioo] with n hn
    dsimp only [dn]
    simp only [hn, ↓reduceIte]
  have hdn_ht : ∀ n : ℕ, ∀ k : Fin 3, |(dn n • t) k| ≤ 1 := fun n k => by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hdn_ioo n).1]
    nlinarith [(hdn_ioo n).2, ht k, abs_nonneg (t k)]
  -- Show outer integral converges by DCT with dominating function `|t a| * betaDensity u * ∫ β(v) (1 - uv)^{-5/2}`
  have hinner_lim : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n => ∫ v in (0 : ℝ)..1, betaDensity v *
        (∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
        ((dn n • t) a / (1 - u * v * ((dn n • t) a) ^ 2)))
      atTop (nhds (∫ v in (0 : ℝ)..1, betaDensity v *
        (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ))) *
        (t a / (1 - u * v * (t a) ^ 2)))) := by
    intro u hu
    simp_rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun v => betaDensity v * (|t a| * (1 - u * v) ^ (-(5 / 2 : ℝ)))) ?_ ?_ ?_ ?_
    · intro n
      refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp ?_).aestronglyMeasurable
      have hrew : (fun v => betaDensity v *
          (∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          ((dn n • t) a / (1 - u * v * ((dn n • t) a) ^ 2))) =
          fun v => betaDensity v * ((∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
            ((dn n • t) a / (1 - u * v * ((dn n • t) a) ^ 2))) := by funext v; ring
      rw [hrew]
      refine betaDensity_intervalIntegrable.mul_continuousOn fun v hv => ?_
      rw [Set.uIcc_of_le zero_le_one] at hv
      have hdt2 : ∀ k : Fin 3, ((dn n • t) k) ^ 2 ≤ 1 := fun k => by have := abs_le.mp (hdn_ht n k); nlinarith
      have hpos : ∀ k : Fin 3, 0 < 1 - u * v * ((dn n • t) k) ^ 2 := fun k =>
        one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1 hv.2 (hdt2 k)
      have hfac : ∀ k : Fin 3, ContinuousAt (fun z => (1 - u * z * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) v := fun k => by
        have heq : (fun z : ℝ => (1 - u * z * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) =
            fun z : ℝ => (1 - (u * ((dn n • t) k) ^ 2) * z) ^ (-(1 / 2 : ℝ)) := by funext z; ring_nf
        rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith [hpos k])
      have hprod_c : ContinuousAt (fun z => ∏ k : Fin 3, (1 - u * z * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) v := by
        simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
      have hdiv_c : ContinuousAt (fun z => (dn n • t) a / (1 - u * z * ((dn n • t) a) ^ 2)) v :=
        continuousAt_const.div
          (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
          (hpos a).ne'
      exact (hprod_c.mul hdiv_c).continuousWithinAt
    · have h5 : IntervalIntegrable (fun v => betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) volume 0 1 :=
        betaDensity_intervalIntegrable.mul_continuousOn fun v hv => by
          rw [Set.uIcc_of_le zero_le_one] at hv
          exact (continuousAt_one_sub_mul_rpow (by nlinarith [hu.1, hu.2, hv.1, hv.2])).continuousWithinAt
      have h := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h5).const_mul |t a|
      refine MeasureTheory.IntegrableOn.congr_fun h (fun v _ => by ring) measurableSet_Ioo
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hbv := betaDensity_nonneg hv.1.le hv.2.le
      have h1muv : 0 < 1 - u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2]
      have hdt2 : ∀ k : Fin 3, ((dn n • t) k) ^ 2 ≤ 1 := fun k => by have := abs_le.mp (hdn_ht n k); nlinarith
      have hpos : ∀ k : Fin 3, 0 < 1 - u * v * ((dn n • t) k) ^ 2 := fun k =>
        one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1.le hv.2.le (hdt2 k)
      have hp_nn : 0 ≤ ∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ)) :=
        Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hpos k).le _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hbv, abs_of_nonneg hp_nn, abs_div,
        abs_of_pos (hpos a)]
      have hfac_le : ∀ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - u * v) ^ (-(1 / 2 : ℝ)) := fun k =>
        Real.rpow_le_rpow_of_nonpos h1muv (one_sub_mul_le_one_sub_mul_sq hu.1.le hv.1.le (hdt2 k)) (by norm_num)
      have hprod_le : ∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - u * v) ^ (-(3 / 2 : ℝ)) := by
        have h32 : (1 - u * v) ^ (-(1 / 2 : ℝ)) * (1 - u * v) ^ (-(1 / 2 : ℝ)) * (1 - u * v) ^ (-(1 / 2 : ℝ)) =
            (1 - u * v) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1muv, ← Real.rpow_add h1muv]; congr 1; norm_num
        rw [Fin.prod_univ_three, ← h32]
        exact mul_le_mul
          (mul_le_mul (hfac_le 0) (hfac_le 1) (Real.rpow_nonneg (hpos 1).le _) (Real.rpow_nonneg h1muv.le _))
          (hfac_le 2) (Real.rpow_nonneg (hpos 2).le _)
          (mul_nonneg (Real.rpow_nonneg h1muv.le _) (Real.rpow_nonneg h1muv.le _))
      have hta_le : |(dn n • t) a| ≤ |t a| := by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hdn_ioo n).1]
        nlinarith [(hdn_ioo n).2, abs_nonneg (t a)]
      have hdiv_le : |(dn n • t) a| / (1 - u * v * ((dn n • t) a) ^ 2) ≤ |t a| * (1 - u * v) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact div_le_div₀ (abs_nonneg _) hta_le h1muv (one_sub_mul_le_one_sub_mul_sq hu.1.le hv.1.le (hdt2 a))
      have h52 : (1 - u * v) ^ (-(3 / 2 : ℝ)) * (1 - u * v) ^ (-(1 : ℝ)) = (1 - u * v) ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_add h1muv]; congr 1; norm_num
      have htot : (∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (|(dn n • t) a| / (1 - u * v * ((dn n • t) a) ^ 2)) ≤ |t a| * (1 - u * v) ^ (-(5 / 2 : ℝ)) := by
        calc _ ≤ (1 - u * v) ^ (-(3 / 2 : ℝ)) * (|t a| * (1 - u * v) ^ (-(1 : ℝ))) :=
              mul_le_mul hprod_le hdiv_le (div_nonneg (abs_nonneg _) (hpos a).le) (Real.rpow_nonneg h1muv.le _)
          _ = |t a| * (1 - u * v) ^ (-(5 / 2 : ℝ)) := by rw [← h52]; ring
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htot hbv
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hpos : ∀ k : Fin 3, 0 < 1 - u * v * (t k) ^ 2 := fun k =>
        one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1.le hv.2.le (ht2 k)
      have hfac_t : ∀ k : Fin 3, Tendsto (fun n => (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ)))
          atTop (nhds ((1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)))) := fun k => by
        have hbase : Tendsto (fun n => 1 - u * v * (dn n * t k) ^ 2) atTop (nhds (1 - u * v * (t k) ^ 2)) := by
          have h1 : Tendsto (fun n => (dn n * t k) ^ 2) atTop (nhds ((1 * t k) ^ 2)) :=
            (hdn_lim.mul_const (t k)).pow 2
          rw [one_mul] at h1
          exact tendsto_const_nhds.sub (h1.const_mul (u * v))
        exact hbase.rpow tendsto_const_nhds (Or.inl (hpos k).ne')
      have hprod_t : Tendsto (fun n => ∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ)))
          atTop (nhds (∏ k : Fin 3, (1 - u * v * (t k) ^ 2) ^ (-(1 / 2 : ℝ)))) := by
        simp_rw [Fin.prod_univ_three]; exact ((hfac_t 0).mul (hfac_t 1)).mul (hfac_t 2)
      have hdiv_t : Tendsto (fun n => (dn n • t) a / (1 - u * v * ((dn n • t) a) ^ 2))
          atTop (nhds (t a / (1 - u * v * (t a) ^ 2))) := by
        have hnum : Tendsto (fun n => dn n * t a) atTop (nhds (t a)) := by
          simpa [one_mul] using hdn_lim.mul_const (t a)
        have hden : Tendsto (fun n => 1 - u * v * (dn n * t a) ^ 2) atTop (nhds (1 - u * v * (t a) ^ 2)) := by
          have h1 : Tendsto (fun n => (dn n * t a) ^ 2) atTop (nhds ((1 * t a) ^ 2)) :=
            (hdn_lim.mul_const (t a)).pow 2
          rw [one_mul] at h1; exact tendsto_const_nhds.sub (h1.const_mul (u * v))
        exact hnum.div hden (hpos a).ne'
      exact ((hprod_t.const_mul (betaDensity v)).mul hdiv_t)
  -- Outer DCT for `dn`
  have houter_lim : Tendsto (fun n => qIntegral (dn n • t) a) atTop (nhds (qIntegral t a)) := by
    unfold qIntegral
    refine Tendsto.const_mul cConst ?_
    have hrew_out : ∀ f : ℝ → ℝ, ∫ u in (0 : ℝ)..1, f u = ∫ u in Set.Ioo (0 : ℝ) 1, f u := fun f => by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [show (fun n : ℕ => ∫ u in (0 : ℝ)..1, betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v *
          (∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          ((dn n • t) a / (1 - u * v * ((dn n • t) a) ^ 2))) =
        (fun n : ℕ => ∫ u in Set.Ioo (0 : ℝ) 1, betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v *
          (∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          ((dn n • t) a / (1 - u * v * ((dn n • t) a) ^ 2))) from funext fun n => hrew_out _,
      hrew_out]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun u => |t a| * (betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))))
      ?_ ?_ ?_ ?_
    · intro n
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (qIntegral_outer_integrable (hdn_ht n) a)).aestronglyMeasurable
    · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (double_beta_inv_rpow_integrable (a := (5 / 2 : ℝ)) (by norm_num) summable_five_halves_beta)).const_mul |t a|
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hbu := betaDensity_nonneg hu.1.le hu.2.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbu]
      have h5 : IntervalIntegrable (fun v => betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) volume 0 1 :=
        betaDensity_intervalIntegrable.mul_continuousOn fun v hv => by
          rw [Set.uIcc_of_le zero_le_one] at hv
          exact (continuousAt_one_sub_mul_rpow (by nlinarith [hu.1, hu.2, hv.1, hv.2])).continuousWithinAt
      have hinner_bd : |∫ v in (0 : ℝ)..1, betaDensity v *
          (∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          ((dn n • t) a / (1 - u * v * ((dn n • t) a) ^ 2))| ≤
          |t a| * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_const_mul]
        have hnorm := MeasureTheory.norm_integral_le_integral_norm
          (f := fun v => betaDensity v *
            (∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
            ((dn n • t) a / (1 - u * v * ((dn n • t) a) ^ 2)))
          (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
        rw [Real.norm_eq_abs] at hnorm
        refine le_trans hnorm ?_
        have hdt2 : ∀ k : Fin 3, ((dn n • t) k) ^ 2 ≤ 1 := fun k => by have := abs_le.mp (hdn_ht n k); nlinarith
        have hmeas_v : IntegrableOn (fun v => betaDensity v *
            (∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
            ((dn n • t) a / (1 - u * v * ((dn n • t) a) ^ 2))) (Set.Ioo (0 : ℝ) 1) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
          have hrew : (fun v => betaDensity v *
              (∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
              ((dn n • t) a / (1 - u * v * ((dn n • t) a) ^ 2))) =
              fun v => betaDensity v * ((∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
                ((dn n • t) a / (1 - u * v * ((dn n • t) a) ^ 2))) := by funext v; ring
          rw [hrew]
          refine betaDensity_intervalIntegrable.mul_continuousOn fun v hv => ?_
          rw [Set.uIcc_of_le zero_le_one] at hv
          have hpos : ∀ k : Fin 3, 0 < 1 - u * v * ((dn n • t) k) ^ 2 := fun k =>
            one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1 hv.2 (hdt2 k)
          have hfac : ∀ k : Fin 3, ContinuousAt (fun z => (1 - u * z * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) v := fun k => by
            have heq : (fun z : ℝ => (1 - u * z * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) =
                fun z : ℝ => (1 - (u * ((dn n • t) k) ^ 2) * z) ^ (-(1 / 2 : ℝ)) := by funext z; ring_nf
            rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith [hpos k])
          have hprod_c : ContinuousAt (fun z => ∏ k : Fin 3, (1 - u * z * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) v := by
            simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
          have hdiv_c : ContinuousAt (fun z => (dn n • t) a / (1 - u * z * ((dn n • t) a) ^ 2)) v :=
            continuousAt_const.div
              (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
              (hpos a).ne'
          exact (hprod_c.mul hdiv_c).continuousWithinAt
        refine MeasureTheory.setIntegral_mono_on hmeas_v.norm
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h5).const_mul |t a|)
          measurableSet_Ioo fun v hv => ?_
        have hbv := betaDensity_nonneg hv.1.le hv.2.le
        have h1muv : 0 < 1 - u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2]
        have hpos : ∀ k : Fin 3, 0 < 1 - u * v * ((dn n • t) k) ^ 2 := fun k =>
          one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1.le hv.2.le (hdt2 k)
        have hp_nn : 0 ≤ ∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ)) :=
          Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hpos k).le _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hbv, abs_of_nonneg hp_nn, abs_div,
          abs_of_pos (hpos a)]
        have hfac_le : ∀ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - u * v) ^ (-(1 / 2 : ℝ)) := fun k =>
          Real.rpow_le_rpow_of_nonpos h1muv (one_sub_mul_le_one_sub_mul_sq hu.1.le hv.1.le (hdt2 k)) (by norm_num)
        have hprod_le : ∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - u * v) ^ (-(3 / 2 : ℝ)) := by
          have h32 : (1 - u * v) ^ (-(1 / 2 : ℝ)) * (1 - u * v) ^ (-(1 / 2 : ℝ)) * (1 - u * v) ^ (-(1 / 2 : ℝ)) =
              (1 - u * v) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add h1muv, ← Real.rpow_add h1muv]; congr 1; norm_num
          rw [Fin.prod_univ_three, ← h32]
          exact mul_le_mul
            (mul_le_mul (hfac_le 0) (hfac_le 1) (Real.rpow_nonneg (hpos 1).le _) (Real.rpow_nonneg h1muv.le _))
            (hfac_le 2) (Real.rpow_nonneg (hpos 2).le _)
            (mul_nonneg (Real.rpow_nonneg h1muv.le _) (Real.rpow_nonneg h1muv.le _))
        have hta_le : |(dn n • t) a| ≤ |t a| := by
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hdn_ioo n).1]
          nlinarith [(hdn_ioo n).2, abs_nonneg (t a)]
        have hdiv_le : |(dn n • t) a| / (1 - u * v * ((dn n • t) a) ^ 2) ≤ |t a| * (1 - u * v) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv]
          exact div_le_div₀ (abs_nonneg _) hta_le h1muv (one_sub_mul_le_one_sub_mul_sq hu.1.le hv.1.le (hdt2 a))
        have h52 : (1 - u * v) ^ (-(3 / 2 : ℝ)) * (1 - u * v) ^ (-(1 : ℝ)) = (1 - u * v) ^ (-(5 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1muv]; congr 1; norm_num
        have htot : (∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
            (|(dn n • t) a| / (1 - u * v * ((dn n • t) a) ^ 2)) ≤ |t a| * (1 - u * v) ^ (-(5 / 2 : ℝ)) := by
          calc _ ≤ (1 - u * v) ^ (-(3 / 2 : ℝ)) * (|t a| * (1 - u * v) ^ (-(1 : ℝ))) :=
                mul_le_mul hprod_le hdiv_le (div_nonneg (abs_nonneg _) (hpos a).le) (Real.rpow_nonneg h1muv.le _)
            _ = |t a| * (1 - u * v) ^ (-(5 / 2 : ℝ)) := by rw [← h52]; ring
        have := mul_le_mul_of_nonneg_left htot hbv; linarith
      calc betaDensity u * |∫ v in (0 : ℝ)..1, betaDensity v *
            (∏ k : Fin 3, (1 - u * v * ((dn n • t) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
            ((dn n • t) a / (1 - u * v * ((dn n • t) a) ^ 2))|
          ≤ betaDensity u * (|t a| * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hinner_bd hbu
        _ = |t a| * (betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (hinner_lim u hu).const_mul (betaDensity u)
  refine houter_lim.congr' ?_
  filter_upwards [hev_ioo] with n hn
  dsimp only [Function.comp_apply, dn]; simp [hn]

/-- Radial continuity of `hIntegral`: `hIntegral (c² s) → hIntegral s` as `c → 1⁻`. -/
lemma tendsto_hIntegral_radial {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Tendsto (fun c : ℝ => hIntegral (c ^ 2 * s)) (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds (hIntegral s)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun c hc hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hc0 : 0 ≤ c ^ 2 * s := by positivity
  have hc_le : c ^ 2 * s ≤ s := by
    have : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    nlinarith
  have hsub := hIntegral_sub_le_quarter hc0 hc_le hs1
  have hmono := hIntegral_mono hc0 hc_le hs1
  have h1mc : 1 - c < ε := by
    have := (abs_lt.mp hdist).1; linarith [min_le_right (1 / 2 : ℝ) ε]
  have hdiff : s - c ^ 2 * s ≤ 2 * (1 - c) := by
    have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have hle : s * (1 - c ^ 2) ≤ 1 * (1 - c ^ 2) := mul_le_mul_of_nonneg_right hs1 h1c
    nlinarith [hc.1, hc.2]
  rw [abs_of_nonpos (by linarith)]
  linarith

set_option maxHeartbeats 600000 in
/-- Main rank-3 operator upper bound (Section 5): for EVERY valid diagonal-correlation two-qubit
    state `ρ = pauliState a b (diagonal t)` (including singular boundary states!),
    `((1 - B_3) • 1 - (R_* - B_3 • ρ)).PosSemidef`. -/
lemma rankThree_general_upper_psd {a b t : Fin 3 → ℝ}
    (hpsd : (pauliState a b (Matrix.diagonal t)).PosSemidef) :
    (((1 - B3 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      (pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
        (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b) (Matrix.diagonal (qIntegral t)) -
        (B3 : ℂ) • pauliState a b (Matrix.diagonal t))).PosSemidef := by
  -- First prove the interior case `∀ s, 0 < p s`
  have hinterior : ∀ (a' b' t' : Fin 3 → ℝ),
      (pauliState a' b' (Matrix.diagonal t')).PosSemidef →
      (∀ s : Fin 4, 0 < (1 + ∑ k : Fin 3, bellSign s k * t' k) / 4) →
      (∑ k : Fin 3, (a' k) ^ 2 ≤ 1) →
      (∑ k : Fin 3, (b' k) ^ 2 ≤ 1) →
      (((1 - B3 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        (pauliState (hIntegral (∑ k : Fin 3, (a' k) ^ 2) • a')
          (hIntegral (∑ k : Fin 3, (b' k) ^ 2) • b') (Matrix.diagonal (qIntegral t')) -
          (B3 : ℂ) • pauliState a' b' (Matrix.diagonal t'))).PosSemidef := by
    intro a' b' t' hpsd' hp_pos ha_le hb_le
    rw [bellU_posSemidef_iff] at hpsd' ⊢
    rw [bellU_conj_pauliState_diag] at hpsd'
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, bellU_unitary.1,
      bellU_conj_pauliState_diag, bellU_conj_pauliState_diag]
    let p : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * t' k) / 4
    let Q : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * qIntegral t' k) / 4
    let g : Fin 4 → ℝ := fun s => (1 - B3) - Q s + B3 * p s
    let XA : Fin 3 → ℝ := ![b' 2 / 4, b' 0 / 4, -b' 1 / 4]
    let YA : Fin 3 → ℝ := ![a' 2 / 4, a' 0 / 4, a' 1 / 4]
    let A : Matrix (Fin 4) (Fin 4) ℝ := skewFromXY XA YA
    let hr : ℝ := hIntegral (∑ k : Fin 3, (b' k) ^ 2)
    let hl : ℝ := hIntegral (∑ k : Fin 3, (a' k) ^ 2)
    let Astar : Matrix (Fin 4) (Fin 4) ℝ := skewFromXY (hr • XA) (hl • YA)
    let L : Matrix (Fin 4) (Fin 4) ℝ := B3 • A - Astar
    have hA_sk : IsSkew4 A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, skewFromXY]
    have hL_sk : IsSkew4 L := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L, A, Astar, skewFromXY] <;> ring
    have hmat_eq :
        ((1 - B3 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        ((Matrix.diagonal (fun s : Fin 4 => (Q s : ℂ)) +
          Complex.I • (skewFromXY ![((hr • b') 2) / 4, ((hr • b') 0) / 4, -((hr • b') 1) / 4]
            ![((hl • a') 2) / 4, ((hl • a') 0) / 4, ((hl • a') 1) / 4]).map Complex.ofReal) -
          (B3 : ℂ) • (Matrix.diagonal (fun s : Fin 4 => (p s : ℂ)) +
            Complex.I • A.map Complex.ofReal)) =
        Matrix.diagonal (fun s : Fin 4 => (g s : ℂ)) + Complex.I • L.map Complex.ofReal := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [g, L, A, Astar, XA, YA, skewFromXY, Matrix.diagonal] <;> ring
    change (((1 - B3 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        ((Matrix.diagonal (fun s : Fin 4 => (Q s : ℂ)) +
          Complex.I • (skewFromXY ![((hr • b') 2) / 4, ((hr • b') 0) / 4, -((hr • b') 1) / 4]
            ![((hl • a') 2) / 4, ((hl • a') 0) / 4, ((hl • a') 1) / 4]).map Complex.ofReal) -
          (B3 : ℂ) • (Matrix.diagonal (fun s : Fin 4 => (p s : ℂ)) +
            Complex.I • A.map Complex.ofReal))).PosSemidef
    rw [hmat_eq]
    have hp_sum1 : ∑ s : Fin 4, p s = 1 := bell_masses_sum_one t'
    have ht_abs : ∀ k : Fin 3, |t' k| ≤ 1 := by
      intro k
      have ht_eq : t' k = ∑ s : Fin 4, bellSign s k * p s := by
        fin_cases k <;> simp [p, bellSign, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring
      rw [ht_eq, abs_le]
      constructor
      · calc -(1 : ℝ) = -(∑ s : Fin 4, p s) := by rw [hp_sum1]
          _ = ∑ s : Fin 4, -p s := by rw [Finset.sum_neg_distrib]
          _ ≤ ∑ s : Fin 4, bellSign s k * p s := Finset.sum_le_sum fun s _ => by
              have hps : 0 < p s := hp_pos s
              rcases bellSign_eq_one_or_neg_one s k with h | h <;> rw [h] <;> linarith
      · calc ∑ s : Fin 4, bellSign s k * p s
            ≤ ∑ s : Fin 4, p s := Finset.sum_le_sum fun s _ => by
              have hps : 0 < p s := hp_pos s
              rcases bellSign_eq_one_or_neg_one s k with h | h <;> rw [h] <;> linarith
          _ = 1 := hp_sum1
    have hB3_39 : 0 < B3 - 39 / 100 := by linarith [B3_bounds_exact.1]
    have hg_ge : ∀ s : Fin 4, (B3 - 39 / 100) * p s ≤ g s := fun s => by
      have hdiag := rankThree_diag_bound ht_abs (fun r => (hp_pos r).le) s
      dsimp only [g, Q, p]; linarith
    have hg_pos : ∀ s : Fin 4, 0 < g s := fun s => lt_of_lt_of_le (mul_pos hB3_39 (hp_pos s)) (hg_ge s)
    refine bell_posSemidef_of_scaled_norm_le_one hg_pos hL_sk ?_
    -- Show `‖D_g^{-1/2} L D_g^{-1/2}‖ ≤ 1` from `‖D_p^{-1/2} L D_p^{-1/2}‖ ≤ B_3 - 0.39`
    have hXA_eq : skewX A = XA := by
      funext k
      fin_cases k <;> simp [skewX, A, skewFromXY]
      ring
    have hYA_eq : skewY A = YA := by
      funext k
      fin_cases k <;> simp [skewY, A, skewFromXY]
      ring
    have hr1 : 4 * Real.sqrt (∑ k : Fin 3, (skewX A k) ^ 2) ≤ 1 := by
      have h1 : ∑ k : Fin 3, (skewX A k) ^ 2 = (∑ k : Fin 3, (b' k) ^ 2) / 16 := by
        rw [hXA_eq]; simp [XA, Fin.sum_univ_three]; ring
      rw [h1, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsq : Real.sqrt (∑ k : Fin 3, (b' k) ^ 2) ≤ 1 := by
        calc _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hb_le
          _ = 1 := Real.sqrt_one
      linarith
    have hl1 : 4 * Real.sqrt (∑ k : Fin 3, (skewY A k) ^ 2) ≤ 1 := by
      have h1 : ∑ k : Fin 3, (skewY A k) ^ 2 = (∑ k : Fin 3, (a' k) ^ 2) / 16 := by
        rw [hYA_eq]; simp [YA, Fin.sum_univ_three]; ring
      rw [h1, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsq : Real.sqrt (∑ k : Fin 3, (a' k) ^ 2) ≤ 1 := by
        calc _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ha_le
          _ = 1 := Real.sqrt_one
      linarith
    have hN_nrm := rankThree_skew_norm_bound hp_pos hp_sum1 hA_sk hpsd' hr1 hl1
    have hAstar_match : skewFromXY
        (hIntegral ((4 * Real.sqrt (∑ k : Fin 3, (skewX A k) ^ 2)) ^ 2) • skewX A)
        (hIntegral ((4 * Real.sqrt (∑ k : Fin 3, (skewY A k) ^ 2)) ^ 2) • skewY A) = Astar := by
      have hr2 : (4 * Real.sqrt (∑ k : Fin 3, (skewX A k) ^ 2)) ^ 2 = ∑ k : Fin 3, (b' k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), hXA_eq]
        simp [XA, Fin.sum_univ_three]; ring
      have hl2 : (4 * Real.sqrt (∑ k : Fin 3, (skewY A k) ^ 2)) ^ 2 = ∑ k : Fin 3, (a' k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), hYA_eq]
        simp [YA, Fin.sum_univ_three]; ring
      rw [hr2, hl2, hXA_eq, hYA_eq]
    dsimp only at hN_nrm
    rw [hAstar_match] at hN_nrm
    -- Compare `K_g = D_g^{-1/2} L D_g^{-1/2}` against `N = D_p^{-1/2} L D_p^{-1/2}` using `g s ≥ (B_3 - 0.39) p s`!
    -- Even better: `D_g + i L = (D_g - (B_3 - 0.39) D_p) + (B_3 - 0.39) * (D_p + i (B_3 - 0.39)^{-1} L)`!
    -- Wait: we are ALREADY inside `bell_posSemidef_of_scaled_norm_le_one`, OR just show directly:
    -- `Kg i j = N i j * √(p i / g i) * √(p j / g j)` and `√(p i / g i) ≤ 1 / √(B_3 - 0.39)`!
    -- Apply `bell_posSemidef_of_scaled_norm_le_one` to `D_p` FIRST (wait: that's 10x shorter!!)!
    -- Look: we just need `‖Kg‖ ≤ 1`, which by `skew_exists_unit_attaining_norm` OR by noticing
    -- `diag(g) + i L = diag(g - (B3 - 0.39) p) + (B3 - 0.39) * (diag(p) + i ((B3 - 0.39)⁻¹ • L))`!
    -- Let's prove `‖Kg‖ ≤ 1` directly using `Kg = S N S` where `S = diag(√(p_i / g_i))` with `S_i ≤ (B3 - 0.39)^{-1/2}`!
    set Kg : Matrix (Fin 4) (Fin 4) ℝ := fun i j => L i j / (Real.sqrt (g i) * Real.sqrt (g j))
    set N : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (B3 * A i j - Astar i j) / (Real.sqrt (p i) * Real.sqrt (p j))
    have hKg_sk : IsSkew4 Kg := by
      ext i j; change L j i / (Real.sqrt (g j) * Real.sqrt (g i)) = -(L i j / (Real.sqrt (g i) * Real.sqrt (g j)))
      rw [isSkew4_entry_neg hL_sk i j, mul_comm (Real.sqrt (g j)), neg_div]
    have hN_sk : IsSkew4 N := by
      ext i j; change (B3 * A j i - Astar j i) / (Real.sqrt (p j) * Real.sqrt (p i)) =
        -((B3 * A i j - Astar i j) / (Real.sqrt (p i) * Real.sqrt (p j)))
      have hLji : B3 * A j i - Astar j i = -(B3 * A i j - Astar i j) := isSkew4_entry_neg hL_sk i j
      rw [hLji, mul_comm (Real.sqrt (p j)), neg_div]
    obtain ⟨u, hu1, hKu⟩ := skew_exists_unit_attaining_norm hKg_sk
    set nrmKg := Real.sqrt (∑ k : Fin 3, (skewX Kg k) ^ 2) + Real.sqrt (∑ k : Fin 3, (skewY Kg k) ^ 2)
    have hS_le : ∀ i : Fin 4, Real.sqrt (p i) / Real.sqrt (g i) ≤ 1 / Real.sqrt (B3 - 39 / 100) := fun i => by
      have hpi : 0 < p i := hp_pos i
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (hg_pos i)) (Real.sqrt_pos.mpr hB3_39), one_mul,
        ← Real.sqrt_mul hpi.le]
      exact Real.sqrt_le_sqrt (by linarith [show p i * (B3 - 39 / 100) = (B3 - 39 / 100) * p i by ring, hg_ge i])
    let w : Fin 4 → ℝ := fun i => (Real.sqrt (p i) / Real.sqrt (g i)) * u i
    have hKw_eq : ∀ i : Fin 4, Kg.mulVec u i = (Real.sqrt (p i) / Real.sqrt (g i)) * N.mulVec w i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Kg, N, L, w, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpi : Real.sqrt (p i) ≠ 0 := (Real.sqrt_pos.mpr (hp_pos i)).ne'
      have hpj : Real.sqrt (p j) ≠ 0 := (Real.sqrt_pos.mpr (hp_pos j)).ne'
      have hgi : Real.sqrt (g i) ≠ 0 := (Real.sqrt_pos.mpr (hg_pos i)).ne'
      have hgj : Real.sqrt (g j) ≠ 0 := (Real.sqrt_pos.mpr (hg_pos j)).ne'
      field_simp [hpi, hpj, hgi, hgj]
    have hw_sq : ∑ i : Fin 4, (w i) ^ 2 ≤ 1 / (B3 - 39 / 100) := by
      calc ∑ i : Fin 4, (w i) ^ 2
          = ∑ i : Fin 4, (Real.sqrt (p i) / Real.sqrt (g i)) ^ 2 * (u i) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by dsimp only [w]; ring
        _ ≤ ∑ i : Fin 4, (1 / (B3 - 39 / 100)) * (u i) ^ 2 := Finset.sum_le_sum fun i _ => by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have h1 := pow_le_pow_left₀ (by positivity) (hS_le i) 2
            have hrhs : (1 / Real.sqrt (B3 - 39 / 100)) ^ 2 = 1 / (B3 - 39 / 100) := by
              rw [div_pow, one_pow, Real.sq_sqrt hB3_39.le]
            linarith
        _ = 1 / (B3 - 39 / 100) := by rw [← Finset.mul_sum, hu1, mul_one]
    have hKg_sq : nrmKg ^ 2 ≤ 1 := by
      rw [← hKu]
      calc ∑ i : Fin 4, (Kg.mulVec u i) ^ 2
          = ∑ i : Fin 4, (Real.sqrt (p i) / Real.sqrt (g i)) ^ 2 * (N.mulVec w i) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [hKw_eq i, mul_pow]
        _ ≤ ∑ i : Fin 4, (1 / (B3 - 39 / 100)) * (N.mulVec w i) ^ 2 := Finset.sum_le_sum fun i _ => by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have h1 := pow_le_pow_left₀ (by positivity) (hS_le i) 2
            have hrhs : (1 / Real.sqrt (B3 - 39 / 100)) ^ 2 = 1 / (B3 - 39 / 100) := by
              rw [div_pow, one_pow, Real.sq_sqrt hB3_39.le]
            linarith
        _ = (1 / (B3 - 39 / 100)) * ∑ i : Fin 4, (N.mulVec w i) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (B3 - 39 / 100)) * ((B3 - 39 / 100) ^ 2 * ∑ i : Fin 4, (w i) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hNw := skew_mulVec_normSq_le hN_sk w
            have hN_sq : (Real.sqrt (∑ k : Fin 3, (skewX N k) ^ 2) +
                Real.sqrt (∑ k : Fin 3, (skewY N k) ^ 2)) ^ 2 ≤ (B3 - 39 / 100) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hN_nrm 2
            exact le_trans hNw (mul_le_mul_of_nonneg_right hN_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ ≤ (1 / (B3 - 39 / 100)) * ((B3 - 39 / 100) ^ 2 * (1 / (B3 - 39 / 100))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_sq (sq_nonneg _)) (by positivity)
        _ = 1 := by
            have hinv : ∀ x : ℝ, x ≠ 0 → (1 / x) * (x ^ 2 * (1 / x)) = 1 := fun x hx => by
              field_simp [hx]
            exact hinv (B3 - 39 / 100) hB3_39.ne'
    change nrmKg ≤ 1
    nlinarith [show 0 ≤ nrmKg by positivity]
  -- Now lift from interior `c • (a, b, t)` (`0 < c < 1`) to `c = 1` via radial continuity!
  have hpsd_bell : (bellUᴴ * pauliState a b (Matrix.diagonal t) * bellU).PosSemidef :=
    (bellU_posSemidef_iff _).mp hpsd
  rw [bellU_conj_pauliState_diag] at hpsd_bell
  let XA : Fin 3 → ℝ := ![b 2 / 4, b 0 / 4, -b 1 / 4]
  let YA : Fin 3 → ℝ := ![a 2 / 4, a 0 / 4, a 1 / 4]
  let A : Matrix (Fin 4) (Fin 4) ℝ := skewFromXY XA YA
  have hA_sk : IsSkew4 A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, skewFromXY]
  have hp_nn : ∀ s : Fin 4, 0 ≤ (1 + ∑ k : Fin 3, bellSign s k * t k) / 4 :=
    fun s => bell_psd_diag_nonneg hA_sk hpsd_bell s
  have hp_sum1 : ∑ s : Fin 4, (1 + ∑ k : Fin 3, bellSign s k * t k) / 4 = 1 := bell_masses_sum_one t
  have ht_abs : ∀ k : Fin 3, |t k| ≤ 1 := by
    intro k
    have ht_eq : t k = ∑ s : Fin 4, bellSign s k * ((1 + ∑ j : Fin 3, bellSign s j * t j) / 4) := by
      fin_cases k <;> simp [bellSign, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring
    rw [ht_eq, abs_le]
    constructor
    · calc -(1 : ℝ) = -(∑ s : Fin 4, (1 + ∑ j : Fin 3, bellSign s j * t j) / 4) := by rw [hp_sum1]
        _ = ∑ s : Fin 4, -((1 + ∑ j : Fin 3, bellSign s j * t j) / 4) := by rw [Finset.sum_neg_distrib]
        _ ≤ _ := Finset.sum_le_sum fun s _ => by
            rcases bellSign_eq_one_or_neg_one s k with h | h <;> rw [h] <;> linarith [hp_nn s]
    · calc _ ≤ ∑ s : Fin 4, (1 + ∑ j : Fin 3, bellSign s j * t j) / 4 := Finset.sum_le_sum fun s _ => by
            rcases bellSign_eq_one_or_neg_one s k with h | h <;> rw [h] <;> linarith [hp_nn s]
        _ = 1 := hp_sum1
  -- Marginal length bounds `∑ (a k)^2 ≤ 1`, `∑ (b k)^2 ≤ 1` directly from `hpsd`
  have hab_sq_le1 : ∑ k : Fin 3, (a k) ^ 2 ≤ 1 ∧ ∑ k : Fin 3, (b k) ^ 2 ≤ 1 :=
    pauliState_diag_marginal_normSq_le_one hpsd
  have hM_herm : ((((1 - B3 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      (pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
        (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b) (Matrix.diagonal (qIntegral t)) -
        (B3 : ℂ) • pauliState a b (Matrix.diagonal t)))).IsHermitian := by
    change (_ - (_ - _))ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      (pauliState_isHermitian _ _ _).eq, (pauliState_isHermitian _ _ _).eq]
    simp
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM_herm, fun w => ?_⟩
  let M : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun c =>
    ((1 - B3 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      (pauliState (hIntegral (∑ k : Fin 3, ((c • a) k) ^ 2) • (c • a))
        (hIntegral (∑ k : Fin 3, ((c • b) k) ^ 2) • (c • b)) (Matrix.diagonal (qIntegral (c • t))) -
        (B3 : ℂ) • pauliState (c • a) (c • b) (Matrix.diagonal (c • t)))
  have hM_pos : ∀ c ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (star w ⬝ᵥ (M c).mulVec w).re := by
    intro c hc
    have hps_c : pauliState (c • a) (c • b) (Matrix.diagonal (c • t)) =
        (c : ℂ) • pauliState a b (Matrix.diagonal t) +
        (((1 - c) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      ext p q; unfold pauliState
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Pi.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_zero,
        Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte]
      by_cases hpq : p = q <;> (simp only [hpq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]; ring)
    have hpsd_c : (pauliState (c • a) (c • b) (Matrix.diagonal (c • t))).PosSemidef := by
      rw [hps_c]
      have h1 : ((c : ℂ) • pauliState a b (Matrix.diagonal t)).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by change ((c : ℂ) • _)ᴴ = _; rw [Matrix.conjTranspose_smul, hpsd.isHermitian.eq]; simp,
          fun x => ?_⟩
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
        have hre := (Complex.le_def.mp hx).1; have him := (Complex.le_def.mp hx).2
        rw [Complex.le_def]; simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him ⊢
        exact ⟨by nlinarith [hc.1], by nlinarith [hc.1]⟩
      have h2 : ((((1 - c) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by change (_ • (1 : Matrix _ _ ℂ))ᴴ = _; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp,
          fun x => ?_⟩
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        have hx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp Matrix.PosSemidef.one).2 x
        rw [Matrix.one_mulVec] at hx
        have hre := (Complex.le_def.mp hx).1; have him := (Complex.le_def.mp hx).2
        rw [Complex.le_def]; simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him ⊢
        exact ⟨by nlinarith [hc.2], by nlinarith [hc.2]⟩
      exact h1.add h2
    have hp_c_pos : ∀ s : Fin 4, 0 < (1 + ∑ k : Fin 3, bellSign s k * (c • t) k) / 4 := fun s => by
      have hrew : (1 + ∑ k : Fin 3, bellSign s k * (c • t) k) / 4 =
          c * ((1 + ∑ k : Fin 3, bellSign s k * t k) / 4) + (1 - c) / 4 := by
        simp [Fin.sum_univ_three]; ring
      rw [hrew]; nlinarith [hp_nn s, hc.1, hc.2]
    have ha_c : ∑ k : Fin 3, ((c • a) k) ^ 2 ≤ 1 := by
      have h1 : ∑ k : Fin 3, ((c • a) k) ^ 2 = c ^ 2 * ∑ k : Fin 3, (a k) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [mul_pow]
      rw [h1]; nlinarith [hab_sq_le1.1, hc.1, hc.2, Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (a k)]
    have hb_c : ∑ k : Fin 3, ((c • b) k) ^ 2 ≤ 1 := by
      have h1 : ∑ k : Fin 3, ((c • b) k) ^ 2 = c ^ 2 * ∑ k : Fin 3, (b k) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [mul_pow]
      rw [h1]; nlinarith [hab_sq_le1.2, hc.1, hc.2, Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (b k)]
    have hMc := hinterior (c • a) (c • b) (c • t) hpsd_c hp_c_pos ha_c hb_c
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMc).2 w
    exact (Complex.le_def.mp hq).1
  -- Show `c ↦ (star w ⬝ᵥ (M c).mulVec w).re` tends to `(star w ⬝ᵥ (M 1).mulVec w).re` as `c → 1⁻`
  have htend_entry : ∀ p q : Fin 2 × Fin 2,
      Tendsto (fun c : ℝ => M c p q) (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds (M 1 p q)) := by
    intro p q
    have ha_sum : ∀ c : ℝ, ∑ k : Fin 3, ((c • a) k) ^ 2 = c ^ 2 * ∑ k : Fin 3, (a k) ^ 2 := fun c => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [mul_pow]
    have hb_sum : ∀ c : ℝ, ∑ k : Fin 3, ((c • b) k) ^ 2 = c ^ 2 * ∑ k : Fin 3, (b k) ^ 2 := fun c => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [mul_pow]
    have hta : Tendsto (fun c : ℝ => hIntegral (∑ k : Fin 3, ((c • a) k) ^ 2))
        (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds (hIntegral (∑ k : Fin 3, (a k) ^ 2))) := by
      simp_rw [ha_sum]
      exact tendsto_hIntegral_radial (Finset.sum_nonneg fun _ _ => sq_nonneg _) hab_sq_le1.1
    have htb : Tendsto (fun c : ℝ => hIntegral (∑ k : Fin 3, ((c • b) k) ^ 2))
        (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds (hIntegral (∑ k : Fin 3, (b k) ^ 2))) := by
      simp_rw [hb_sum]
      exact tendsto_hIntegral_radial (Finset.sum_nonneg fun _ _ => sq_nonneg _) hab_sq_le1.2
    have htc : Tendsto (fun c : ℝ => c) (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds (1 : ℝ)) :=
      tendsto_nhds_of_tendsto_nhdsWithin tendsto_id
    have ht_ps : ∀ (fa fb : ℝ → Fin 3 → ℝ) (ft : ℝ → Fin 3 → ℝ) (a0 b0 t0 : Fin 3 → ℝ),
        (∀ k, Tendsto (fun c => fa c k) (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds (a0 k))) →
        (∀ k, Tendsto (fun c => fb c k) (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds (b0 k))) →
        (∀ k, Tendsto (fun c => ft c k) (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds (t0 k))) →
        Tendsto (fun c => pauliState (fa c) (fb c) (Matrix.diagonal (ft c)) p q)
          (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds (pauliState a0 b0 (Matrix.diagonal t0) p q)) := by
      intro fa fb ft a0 b0 t0 hfa hfb hft
      unfold pauliState
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
      refine Tendsto.const_mul _ (((tendsto_const_nhds.add ?_).add ?_).add ?_)
      · exact tendsto_finsetSum _ fun i _ =>
          ((Complex.continuous_ofReal.tendsto _).comp (hfa i)).mul tendsto_const_nhds
      · exact tendsto_finsetSum _ fun j _ =>
          ((Complex.continuous_ofReal.tendsto _).comp (hfb j)).mul tendsto_const_nhds
      · refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          simpa [Matrix.diagonal] using ((Complex.continuous_ofReal.tendsto _).comp (hft i)).mul tendsto_const_nhds
        · simp [Matrix.diagonal, hij]
    dsimp only [M]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine tendsto_const_nhds.sub ((ht_ps _ _ _ _ _ _ ?_ ?_ ?_).sub ((ht_ps _ _ _ _ _ _ ?_ ?_ ?_).const_mul _))
    · intro k
      have h := (hta.mul (htc.mul_const (a k)))
      simpa [one_mul, Pi.smul_apply, smul_eq_mul] using h
    · intro k
      have h := (htb.mul (htc.mul_const (b k)))
      simpa [one_mul, Pi.smul_apply, smul_eq_mul] using h
    · intro k; simpa [one_smul] using tendsto_qIntegral_radial ht_abs k
    · intro k; simpa [one_smul, Pi.smul_apply, smul_eq_mul] using htc.mul_const (a k)
    · intro k; simpa [one_smul, Pi.smul_apply, smul_eq_mul] using htc.mul_const (b k)
    · intro k; simpa [one_smul, Pi.smul_apply, smul_eq_mul] using htc.mul_const (t k)
  have htend_quad : Tendsto (fun c : ℝ => (star w ⬝ᵥ (M c).mulVec w).re)
      (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds ((star w ⬝ᵥ (M 1).mulVec w).re)) := by
    have hq : Tendsto (fun c : ℝ => star w ⬝ᵥ (M c).mulVec w)
        (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds (star w ⬝ᵥ (M 1).mulVec w)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact tendsto_finsetSum _ fun p _ =>
        tendsto_const_nhds.mul (tendsto_finsetSum _ fun q _ => (htend_entry p q).mul tendsto_const_nhds)
    exact (Complex.continuous_re.tendsto _).comp hq
  have hne : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨by norm_num, le_rfl⟩)
  have hre_nn : 0 ≤ (star w ⬝ᵥ (M 1).mulVec w).re :=
    ge_of_tendsto htend_quad (eventually_nhdsWithin_of_forall hM_pos)
  have hM1_eq : M 1 = ((1 - B3 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      (pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
        (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b) (Matrix.diagonal (qIntegral t)) -
        (B3 : ℂ) • pauliState a b (Matrix.diagonal t)) := by
    simp [M]
  rw [hM1_eq] at hre_nn
  set M1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((1 - B3 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      (pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
        (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b) (Matrix.diagonal (qIntegral t)) -
        (B3 : ℂ) • pauliState a b (Matrix.diagonal t))
  have him0 : (star w ⬝ᵥ M1.mulVec w).im = 0 := by
    have hconj : star (star w ⬝ᵥ M1.mulVec w) = star w ⬝ᵥ M1.mulVec w := by
      calc star (star w ⬝ᵥ M1.mulVec w)
          = star (M1.mulVec w) ⬝ᵥ star (star w) := by
              simp only [dotProduct, star_sum, star_mul, mul_comm, Pi.star_apply]
        _ = (star w ᵥ* M1ᴴ) ⬝ᵥ w := by rw [star_star, Matrix.star_mulVec]
        _ = star w ⬝ᵥ M1.mulVec w := by rw [hM_herm.eq, Matrix.dotProduct_mulVec]
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  exact Complex.le_def.mpr ⟨by simpa using hre_nn, by simpa using him0.symm⟩

end QuantumGaussianRounding
