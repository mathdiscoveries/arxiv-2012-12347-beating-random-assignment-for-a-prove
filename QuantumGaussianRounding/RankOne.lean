/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QuantumGaussianRounding.Defs
public import QuantumGaussianRounding.BellSkew
public import QuantumGaussianRounding.SchwingerAnalysis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-One Rounding Bounds, Exact Integer Interval Certificate, and Separation Witness

In Section 6 of draft 4, equations (7), (8) and (9) give the rank-one cubic bound,
strengthened Jensen inequality and interval bound, respectively. Section 9.1 proves
the separation. Section and equation references below follow the proof notes
*Proof of the Gaussian rounding bounds* (`proof.md`).

This module implements Section 3 and the separation argument of Section 6 in pure-kernel Lean 4.
- Bell-row sign algebra (`otherBellRow`) and small-mass gap bounds (`p_s ≤ 1/2`).
- Skew norm cubic bound Eq `(5)` and smaller-mass linear bound `M(T) = 1/6 - 0.216 T`.
- Strengthened Jensen inequality Eq `(6)`, which gives a lower bound for each truncation length. The
  certificate uses two degree-24 sums in `w²`, multiplied by `w` and `w³`.
- Exact integer certificate with 19 intervals and degree-24 Horner sums in the squared arguments
  proving Eq `(7)` on `(0, 1/4]`, `G(T) > 0.025`
  on `[1/4, 1/2]`, and `0.4986 < C_1 ≤ 1/2`.
- General rank-1 PSD guarantee `R_* - B_1 ρ ≥ 0` for every diagonal-correlation two-qubit state
  `ρ`, and the strictly quadratic rank-1 bound `C_1 p_s ≤ Q_s` on every Bell row of every valid
  two-qubit correlation vector.
- Order-82 positive-recurrence certificate proving the strict two-qubit separation
  `a_e < 0.4983 d_e` for the rank-1 projector `P = L(28/197)` at the state `ρ = L(12/37)`, which is
  a suboptimal feasible input for the single unit-weight edge `P`.
-/

@[expose] public section

namespace QuantumGaussianRounding

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory

/-! ## Bell-Row Sign Algebra and Small-Mass / Smaller-Mass Diagonal Bounds -/

/-- For each Bell row `s₀ : Fin 4` and coordinate `k : Fin 3`, `otherBellRow s₀ k` is the unique
    Bell row distinct from `s₀` whose sign agrees with `s₀` on coordinate `k` and disagrees on the
    other two coordinates. -/
def otherBellRow : Fin 4 → Fin 3 → Fin 4
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 3
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 3
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 3
  | ⟨3, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨1, _⟩ => 0
  | ⟨3, _⟩, ⟨2, _⟩ => 2

lemma bellSign_sq (s : Fin 4) (k : Fin 3) : (bellSign s k) ^ 2 = 1 := by
  fin_cases s <;> fin_cases k <;> simp [bellSign]

lemma bellSign_eq_one_or_neg_one (s : Fin 4) (k : Fin 3) :
    bellSign s k = 1 ∨ bellSign s k = -1 := by
  fin_cases s <;> fin_cases k <;> simp [bellSign]

lemma bellSign_otherBellRow (s₀ : Fin 4) (k j : Fin 3) :
    bellSign (otherBellRow s₀ k) j = if j = k then bellSign s₀ j else -bellSign s₀ j := by
  fin_cases s₀ <;> fin_cases k <;> fin_cases j <;> simp [otherBellRow, bellSign]

lemma otherBellRow_ne (s₀ : Fin 4) (k : Fin 3) : otherBellRow s₀ k ≠ s₀ := by
  fin_cases s₀ <;> fin_cases k <;> decide

lemma exists_otherBellRow_of_ne (s₀ s : Fin 4) (h : s ≠ s₀) :
    ∃ k : Fin 3, otherBellRow s₀ k = s := by
  revert h
  fin_cases s₀ <;> fin_cases s <;> decide

lemma intervalIntegrable_congr_eq {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hfg : ∀ x, f x = g x) :
    IntervalIntegrable g volume 0 1 := by
  rwa [show g = f from funext fun x => (hfg x).symm]

/-- Lightweight unnormalized rational pair `(n, d)` denoting `n / (d + 1)`, so kernel `decide`
    reduces exact inequalities instantaneously without `Rat.normalize`. -/
abbrev QPair := ℤ × ℕ

def qOfNat (n : ℕ) : QPair := (n, 0)
def qFrac (n : ℤ) (d : ℕ) : QPair := (n, d - 1)
noncomputable def qVal (q : QPair) : ℝ := (q.1 : ℝ) / ((q.2 + 1 : ℕ) : ℝ)

def qAdd (p q : QPair) : QPair :=
  (p.1 * ((q.2 + 1 : ℕ) : ℤ) + q.1 * ((p.2 + 1 : ℕ) : ℤ), (p.2 + 1) * (q.2 + 1) - 1)

def qSub (p q : QPair) : QPair :=
  (p.1 * ((q.2 + 1 : ℕ) : ℤ) - q.1 * ((p.2 + 1 : ℕ) : ℤ), (p.2 + 1) * (q.2 + 1) - 1)

def qMul (p q : QPair) : QPair :=
  (p.1 * q.1, (p.2 + 1) * (q.2 + 1) - 1)

def qLt (p q : QPair) : Bool :=
  decide (p.1 * ((q.2 + 1 : ℕ) : ℤ) < q.1 * ((p.2 + 1 : ℕ) : ℤ))

def qLe (p q : QPair) : Bool :=
  decide (p.1 * ((q.2 + 1 : ℕ) : ℤ) ≤ q.1 * ((p.2 + 1 : ℕ) : ℤ))

lemma qVal_ofNat (n : ℕ) : qVal (qOfNat n) = (n : ℝ) := by
  simp [qVal, qOfNat]

lemma qVal_frac (n : ℤ) {d : ℕ} (hd : 0 < d) : qVal (qFrac n d) = (n : ℝ) / (d : ℝ) := by
  unfold qVal qFrac
  rw [Nat.sub_add_cancel hd]

lemma qVal_add (p q : QPair) : qVal (qAdd p q) = qVal p + qVal q := by
  unfold qVal qAdd
  have hp : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := by positivity
  have hq : (0 : ℝ) < ((q.2 + 1 : ℕ) : ℝ) := by positivity
  have h1 : 1 ≤ (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [Nat.sub_add_cancel h1]
  push_cast
  field_simp [hp.ne', hq.ne']

lemma qVal_sub (p q : QPair) : qVal (qSub p q) = qVal p - qVal q := by
  unfold qVal qSub
  have hp : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := by positivity
  have hq : (0 : ℝ) < ((q.2 + 1 : ℕ) : ℝ) := by positivity
  have h1 : 1 ≤ (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [Nat.sub_add_cancel h1]
  push_cast
  field_simp [hp.ne', hq.ne']

lemma qVal_mul (p q : QPair) : qVal (qMul p q) = qVal p * qVal q := by
  unfold qVal qMul
  have h1 : 1 ≤ (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [Nat.sub_add_cancel h1]
  push_cast; rw [mul_div_mul_comm]

lemma qLt_sound {p q : QPair} (h : qLt p q = true) : qVal p < qVal q := by
  unfold qLt at h
  have h1 := of_decide_eq_true h
  have hp : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := by positivity
  have hq : (0 : ℝ) < ((q.2 + 1 : ℕ) : ℝ) := by positivity
  unfold qVal
  rw [div_lt_div_iff₀ hp hq]
  have hr : ((p.1 * ((q.2 + 1 : ℕ) : ℤ) : ℤ) : ℝ) < ((q.1 * ((p.2 + 1 : ℕ) : ℤ) : ℤ) : ℝ) :=
    Int.cast_lt.mpr h1
  push_cast at hr ⊢; exact hr

lemma qLe_sound {p q : QPair} (h : qLe p q = true) : qVal p ≤ qVal q := by
  unfold qLe at h
  have h1 := of_decide_eq_true h
  have hp : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := by positivity
  have hq : (0 : ℝ) < ((q.2 + 1 : ℕ) : ℝ) := by positivity
  unfold qVal
  rw [div_le_div_iff₀ hp hq]
  have hr : ((p.1 * ((q.2 + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((q.1 * ((p.2 + 1 : ℕ) : ℤ) : ℤ) : ℝ) :=
    Int.cast_le.mpr h1
  push_cast at hr ⊢; exact hr

lemma otherBellRow_inj (s₀ : Fin 4) : Function.Injective (otherBellRow s₀) := by
  intro a b hab
  fin_cases s₀ <;> fin_cases a <;> fin_cases b <;> simp [otherBellRow] at hab ⊢

lemma sum_fin4_split_otherBellRow (s₀ : Fin 4) (f : Fin 4 → ℝ) :
    (∑ s : Fin 4, f s) = f s₀ + ∑ k : Fin 3, f (otherBellRow s₀ k) := by
  fin_cases s₀ <;> simp [Fin.sum_univ_four, Fin.sum_univ_three, otherBellRow] <;> ring

lemma bell_masses_sum_one (t : Fin 3 → ℝ) :
    ∑ s : Fin 4, (1 + ∑ k : Fin 3, bellSign s k * t k) / 4 = 1 := by
  simp [Fin.sum_univ_four, Fin.sum_univ_three, bellSign]; ring

/-- Exact identity `u_k = 1 - 2 T + 2 p_{r_k}` where `T = 1 - p_{s₀}`,
    `u_k = bellSign s₀ k * t k`, and `r_k = otherBellRow s₀ k`. -/
lemma signed_coord_eq_bell_mass (t : Fin 3 → ℝ) (s₀ : Fin 4) (k : Fin 3) :
    let p : Fin 4 → ℝ := fun s => (1 + ∑ j : Fin 3, bellSign s j * t j) / 4
    bellSign s₀ k * t k = 1 - 2 * (1 - p s₀) + 2 * p (otherBellRow s₀ k) := by
  fin_cases s₀ <;> fin_cases k <;> simp [otherBellRow, bellSign, Fin.sum_univ_three] <;> ring

/-- Exact identity `4 Q_{r_k} = 1 - q'_k - ∑_{l ≠ k} (q'_l - q'_k)` for `q'_j = s₀_j q_j`. -/
lemma four_Q_otherBellRow (q : Fin 3 → ℝ) (s₀ : Fin 4) (k : Fin 3) :
    let q' : Fin 3 → ℝ := fun j => bellSign s₀ j * q j
    4 * ((1 + ∑ j : Fin 3, bellSign (otherBellRow s₀ k) j * q j) / 4) =
      1 - q' k - ∑ l ∈ Finset.univ.erase k, (q' l - q' k) := by
  fin_cases s₀ <;> fin_cases k <;>
    simp [otherBellRow, bellSign, Fin.sum_univ_three, Finset.sum_erase_eq_sub] <;> ring

/-- Signed `qIntegral`: `bellSign s k * qIntegral t k = qIntegral (fun j => bellSign s j * t j) k`. -/
lemma bellSign_mul_qIntegral (t : Fin 3 → ℝ) (s : Fin 4) (k : Fin 3) :
    bellSign s k * qIntegral t k = qIntegral (fun j => bellSign s j * t j) k :=
  (qIntegral_sign_flip t (bellSign s) (bellSign_eq_one_or_neg_one s) k).symm

/-- For any `|t_k| ≤ 1`, every coordinate satisfies `qIntegral t k ≥ (1/3) t_k - (1/3 - c) max (t_k) 0`. -/
lemma qIntegral_ge_third_sub_pos {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1) (k : Fin 3) :
    (1 / 3 : ℝ) * t k - (1 / 3 - cConst) * max (t k) 0 ≤ qIntegral t k := by
  by_cases hk : 0 ≤ t k
  · rw [max_eq_left hk]
    have h := (qIntegral_ratio_bounds ht hk).1
    linarith
  · push Not at hk
    rw [max_eq_right hk.le, mul_zero, sub_zero]
    let sgn : Fin 3 → ℝ := fun j => if j = k then -1 else 1
    have hsgn : ∀ j : Fin 3, sgn j = 1 ∨ sgn j = -1 := fun j => by
      dsimp only [sgn]; split_ifs <;> simp
    have hflip := qIntegral_sign_flip t sgn hsgn k
    have hts : ∀ j : Fin 3, |sgn j * t j| ≤ 1 := fun j => by
      rw [abs_mul]; rcases hsgn j with h | h <;> simp [h, ht j]
    have hpos : 0 ≤ sgn k * t k := by simp [sgn]; linarith
    have hub := (qIntegral_ratio_bounds hts hpos).2
    simp only [sgn, ↓reduceIte, neg_one_mul] at hflip hub
    linarith

/-- Small-mass diagonal gap bound (Section 3, paragraph 1): for `|t k| ≤ 1` at every coordinate
    and `p_s ≤ 1/2`,
    `Q_s - B1 * p_s > 0.058` and `Q_s - (1/2) * p_s > 0`. -/
lemma small_mass_gap_lower {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1) (s : Fin 4)
    (hp_le : (1 + ∑ k : Fin 3, bellSign s k * t k) / 4 ≤ 1 / 2) :
    let p_s := (1 + ∑ k : Fin 3, bellSign s k * t k) / 4
    let Q_s := (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4
    (58 / 1000 : ℝ) < Q_s - B1 * p_s ∧ (0 : ℝ) < Q_s - (1 / 2 : ℝ) * p_s := by
  dsimp only
  let u : Fin 3 → ℝ := fun k => bellSign s k * t k
  have hu_abs : ∀ k : Fin 3, |u k| ≤ 1 := fun k => by
    dsimp only [u]; rw [abs_mul]
    rcases bellSign_eq_one_or_neg_one s k with h | h <;> simp [h, ht k]
  have hu_le1 : ∀ k : Fin 3, u k ≤ 1 := fun k => (abs_le.mp (hu_abs k)).2
  have hu_sum : u 0 + u 1 + u 2 ≤ 1 := by
    have h : ∑ k : Fin 3, u k ≤ 1 := by linarith
    simpa [Fin.sum_univ_three] using h
  have hpos_sum : max (u 0) 0 + max (u 1) 0 + max (u 2) 0 ≤ 2 := by
    simp only [max_def]
    split_ifs <;> linarith [hu_le1 0, hu_le1 1, hu_le1 2]
  have hq_ge : ∀ k : Fin 3, (1 / 3 : ℝ) * u k - (1 / 3 - cConst) * max (u k) 0 ≤
      bellSign s k * qIntegral t k := fun k => by
    rw [bellSign_mul_qIntegral]
    exact qIntegral_ge_third_sub_pos hu_abs k
  have hsum_q : (1 / 3 : ℝ) * (∑ k : Fin 3, u k) - (1 / 3 - cConst) * 2 ≤
      ∑ k : Fin 3, bellSign s k * qIntegral t k := by
    have h0 := hq_ge 0; have h1 := hq_ge 1; have h2 := hq_ge 2
    have hc_le : cConst ≤ 1 / 3 := by
      have h := (qIntegral_ratio_bounds (t := ![1, 0, 0]) (fun k => by fin_cases k <;> norm_num)
        (a := 0) (by norm_num)).1
      have h2' := (qIntegral_ratio_bounds (t := ![1, 0, 0]) (fun k => by fin_cases k <;> norm_num)
        (a := 0) (by norm_num)).2
      simp at h h2'; linarith
    simp only [Fin.sum_univ_three]
    nlinarith
  have hc := cConst_gt
  unfold B1
  constructor <;> nlinarith

/-- For `0 ≤ s ≤ 1`, `|B1 - h(s)| ≤ 0.074 - 0.042 s`. This is the first step of Eq `(5)`:
    `skew_norm_eq5` applies it at `s = r²` and `s = l²`. -/
lemma abs_B1_sub_hIntegral_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |B1 - hIntegral s| ≤ 74 / 1000 - (42 / 1000 : ℝ) * s := by
  have htan := hIntegral_ge_tangent_zero hs0 hs1
  have h0b := hIntegral_zero_bounds
  have hhi : hIntegral s ≤ 1 / 2 := (hIntegral_bounds_01 hs0 hs1).2
  unfold B1
  rw [abs_le]
  constructor <;> nlinarith

lemma skew_norm_eq5 {r l : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    let nrmA := (r + l) / 4
    let nrmL := (r * |B1 - hIntegral (r ^ 2)| + l * |B1 - hIntegral (l ^ 2)|) / 4
    nrmL ≤ (74 / 1000 : ℝ) * nrmA - (168 / 1000 : ℝ) * nrmA ^ 3 ∧ nrmL ≤ 37 / 1000 := by
  dsimp only
  have hr2_le : r ^ 2 ≤ 1 := by nlinarith
  have hl2_le : l ^ 2 ≤ 1 := by nlinarith
  have hbr := abs_B1_sub_hIntegral_le (sq_nonneg r) hr2_le
  have hbl := abs_B1_sub_hIntegral_le (sq_nonneg l) hl2_le
  have hcub : (r + l) ^ 3 / 4 ≤ r ^ 3 + l ^ 3 := by
    have h : 4 * (r ^ 3 + l ^ 3) - (r + l) ^ 3 = 3 * (r + l) * (r - l) ^ 2 := by ring
    have hnn : 0 ≤ 3 * (r + l) * (r - l) ^ 2 := by positivity
    linarith
  have h1 : (r * |B1 - hIntegral (r ^ 2)| + l * |B1 - hIntegral (l ^ 2)|) / 4 ≤
      (74 / 1000 : ℝ) * ((r + l) / 4) - (168 / 1000 : ℝ) * ((r + l) / 4) ^ 3 := by
    have hstep : r * |B1 - hIntegral (r ^ 2)| + l * |B1 - hIntegral (l ^ 2)| ≤
        (74 / 1000 : ℝ) * (r + l) - (42 / 1000 : ℝ) * (r ^ 3 + l ^ 3) := by
      have h1r := mul_le_mul_of_nonneg_left hbr hr0
      have h1l := mul_le_mul_of_nonneg_left hbl hl0
      linarith
    have h2 : (42 / 1000 : ℝ) * ((r + l) ^ 3 / 4) ≤ (42 / 1000 : ℝ) * (r ^ 3 + l ^ 3) := by
      nlinarith
    linarith
  refine ⟨h1, ?_⟩
  have hpos : 0 ≤ ((r + l) / 4) ^ 3 := by positivity
  have hle : (r + l) / 4 ≤ 1 / 2 := by linarith
  linarith

/-- Under the cubic norm estimate of Eq `(5)` and `‖A‖² ≤ z`, `‖L‖² ≤ z (0.074 - 0.168 z)²` when
    `z ≤ 1/10`, and `‖L‖² ≤ z (0.074)²` without that restriction. The rank-one proof takes
    `z = (1 - T) y`. -/
lemma skew_norm_sq_le_Rcub {nrmA nrmL z : ℝ} (hL0 : 0 ≤ nrmL) (hA0 : 0 ≤ nrmA)
    (h5 : nrmL ≤ (74 / 1000 : ℝ) * nrmA - (168 / 1000 : ℝ) * nrmA ^ 3)
    (hz0 : 0 ≤ z) (hA_le : nrmA ^ 2 ≤ z) :
    (z ≤ 1 / 10 → nrmL ^ 2 ≤ z * (74 / 1000 - (168 / 1000 : ℝ) * z) ^ 2) ∧
    nrmL ^ 2 ≤ z * (74 / 1000 : ℝ) ^ 2 := by
  have hA_sq : nrmA ≤ Real.sqrt z := by
    calc nrmA = Real.sqrt (nrmA ^ 2) := (Real.sqrt_sq hA0).symm
      _ ≤ Real.sqrt z := Real.sqrt_le_sqrt hA_le
  constructor
  · intro hz10
    set b := Real.sqrt z
    have hb0 : 0 ≤ b := Real.sqrt_nonneg z
    have hb2 : b ^ 2 = z := Real.sq_sqrt hz0
    have hmono : (74 / 1000 : ℝ) * nrmA - (168 / 1000 : ℝ) * nrmA ^ 3 ≤
        (74 / 1000 : ℝ) * b - (168 / 1000 : ℝ) * b ^ 3 := by
      have hdiff : ((74 / 1000 : ℝ) * b - (168 / 1000 : ℝ) * b ^ 3) -
          ((74 / 1000 : ℝ) * nrmA - (168 / 1000 : ℝ) * nrmA ^ 3) =
          (b - nrmA) * (74 / 1000 - (168 / 1000 : ℝ) * (b ^ 2 + b * nrmA + nrmA ^ 2)) := by ring
      have h3b : b ^ 2 + b * nrmA + nrmA ^ 2 ≤ 3 * z := by nlinarith [hA_sq, hb2]
      have hfac : 0 ≤ 74 / 1000 - (168 / 1000 : ℝ) * (b ^ 2 + b * nrmA + nrmA ^ 2) := by linarith
      have hbm : 0 ≤ b - nrmA := sub_nonneg.mpr hA_sq
      nlinarith
    have hL_le : nrmL ≤ b * (74 / 1000 - (168 / 1000 : ℝ) * z) := by
      have heq : (74 / 1000 : ℝ) * b - (168 / 1000 : ℝ) * b ^ 3 =
          b * (74 / 1000 - (168 / 1000 : ℝ) * z) := by
        calc (74 / 1000 : ℝ) * b - (168 / 1000 : ℝ) * b ^ 3
            = b * (74 / 1000 - (168 / 1000 : ℝ) * b ^ 2) := by ring
          _ = b * (74 / 1000 - (168 / 1000 : ℝ) * z) := by rw [hb2]
      linarith
    have hsq := pow_le_pow_left₀ hL0 hL_le 2
    rw [mul_pow, hb2] at hsq
    exact hsq
  · have hL_le : nrmL ≤ (74 / 1000 : ℝ) * nrmA := by nlinarith [pow_nonneg hA0 3]
    have hsq := pow_le_pow_left₀ hL0 hL_le 2
    nlinarith

/-- Smaller-mass gap bound (Section 3, paragraph 3): assume `|t k| ≤ 1` for every `k`
    and `p_s ≥ 0` for every Bell row. When `p_{s₀} ≥ 1/2` and `T = 1 - p_{s₀}`,
    every other Bell row `r = otherBellRow s₀ j` satisfies `g_r ≥ M(T) = 1/6 - 0.216 T > 0.058`. -/
lemma smaller_mass_M_bound {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1)
    (hp_nn : ∀ s : Fin 4, 0 ≤ (1 + ∑ k : Fin 3, bellSign s k * t k) / 4)
    (s₀ : Fin 4)
    (hs0_ge : 1 / 2 ≤ (1 + ∑ k : Fin 3, bellSign s₀ k * t k) / 4) (j : Fin 3) :
    let p : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * t k) / 4
    let Q : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4
    let T := 1 - p s₀
    1 / 6 - (216 / 1000 : ℝ) * T ≤ Q (otherBellRow s₀ j) - B1 * p (otherBellRow s₀ j) ∧
    (58 / 1000 : ℝ) < 1 / 6 - (216 / 1000 : ℝ) * T := by
  dsimp only
  let p : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * t k) / 4
  let Q : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4
  let T : ℝ := 1 - p s₀
  let u : Fin 3 → ℝ := fun k => bellSign s₀ k * t k
  let q' : Fin 3 → ℝ := fun k => bellSign s₀ k * qIntegral t k
  have hp_nn' : ∀ s : Fin 4, 0 ≤ p s := hp_nn
  have hT_le : T ≤ 1 / 2 := by dsimp only [T, p]; linarith
  have hT_nn : 0 ≤ T := by
    have hsum1 := bell_masses_sum_one t
    have hsp := sum_fin4_split_otherBellRow s₀ p
    have hother_nn : 0 ≤ ∑ k : Fin 3, p (otherBellRow s₀ k) :=
      Finset.sum_nonneg fun k _ => hp_nn' (otherBellRow s₀ k)
    dsimp only [T]; linarith
  have hsum_other : ∑ k : Fin 3, p (otherBellRow s₀ k) = T := by
    have hsum1 := bell_masses_sum_one t
    have hsp := sum_fin4_split_otherBellRow s₀ p
    dsimp only [T]; linarith
  have hpj_le_T : p (otherBellRow s₀ j) ≤ T := by
    rw [← hsum_other]
    exact Finset.single_le_sum (fun k _ => hp_nn' (otherBellRow s₀ k)) (Finset.mem_univ j)
  have hu_eq : ∀ k : Fin 3, u k = 1 - 2 * T + 2 * p (otherBellRow s₀ k) := fun k =>
    signed_coord_eq_bell_mass t s₀ k
  have hu_abs : ∀ k : Fin 3, |u k| ≤ 1 := fun k => by
    dsimp only [u]; rw [abs_mul]
    rcases bellSign_eq_one_or_neg_one s₀ k with h | h <;> simp [h, ht k]
  have hu_nn : ∀ k : Fin 3, 0 ≤ u k := fun k => by
    rw [hu_eq k]; linarith [hp_nn' (otherBellRow s₀ k)]
  have hq'_eq : ∀ k : Fin 3, q' k = qIntegral u k := fun k => bellSign_mul_qIntegral t s₀ k
  have hqj_ub : q' j ≤ (1 / 3 : ℝ) * u j := by
    rw [hq'_eq j]; exact (qIntegral_ratio_bounds hu_abs (hu_nn j)).2
  have hdiff_ub : ∀ l : Fin 3,
      q' l - q' j ≤ 2 * (282 / 1000 : ℝ) * (p (otherBellRow s₀ l) - p (otherBellRow s₀ j)) +
        2 * (7 / 15 - 282 / 1000 : ℝ) * max (p (otherBellRow s₀ l) - p (otherBellRow s₀ j)) 0 := by
    intro l
    have hdu : u l - u j = 2 * (p (otherBellRow s₀ l) - p (otherBellRow s₀ j)) := by
      rw [hu_eq l, hu_eq j]; ring
    rw [hq'_eq l, hq'_eq j]
    by_cases hlj : p (otherBellRow s₀ j) ≤ p (otherBellRow s₀ l)
    · have h1 : u j ≤ u l := by linarith
      have hub := (qIntegral_divdiff_bounds hu_abs h1).2
      rw [hdu] at hub
      rw [max_eq_left (sub_nonneg.mpr hlj)]
      linarith
    · push Not at hlj
      have h1 : u l ≤ u j := by linarith
      have hlb := (qIntegral_divdiff_bounds hu_abs h1).1
      rw [max_eq_right (sub_nonpos.mpr hlj.le), mul_zero, add_zero]
      have hdu' : u j - u l = 2 * (p (otherBellRow s₀ j) - p (otherBellRow s₀ l)) := by linarith
      rw [hdu'] at hlb
      have hc := cConst_gt
      nlinarith
  have hpos_le : ∀ l : Fin 3,
      max (p (otherBellRow s₀ l) - p (otherBellRow s₀ j)) 0 ≤ p (otherBellRow s₀ l) := fun l => by
    exact max_le (by linarith [hp_nn' (otherBellRow s₀ j)]) (hp_nn' (otherBellRow s₀ l))
  have hsum_diff : ∑ l ∈ Finset.univ.erase j, (q' l - q' j) ≤
      2 * (282 / 1000 : ℝ) * (T - 3 * p (otherBellRow s₀ j)) +
      2 * (7 / 15 - 282 / 1000 : ℝ) * (T - p (otherBellRow s₀ j)) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ.erase j) fun l _ => hdiff_ub l
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hsum1 : ∑ l ∈ Finset.univ.erase j, (p (otherBellRow s₀ l) - p (otherBellRow s₀ j)) =
        T - 3 * p (otherBellRow s₀ j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ j), hsum_other,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]
      norm_num; ring
    have hsum2 : ∑ l ∈ Finset.univ.erase j, max (p (otherBellRow s₀ l) - p (otherBellRow s₀ j)) 0 ≤
        T - p (otherBellRow s₀ j) := by
      calc ∑ l ∈ Finset.univ.erase j, max (p (otherBellRow s₀ l) - p (otherBellRow s₀ j)) 0
          ≤ ∑ l ∈ Finset.univ.erase j, p (otherBellRow s₀ l) :=
            Finset.sum_le_sum fun l _ => hpos_le l
        _ = T - p (otherBellRow s₀ j) := by
            rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), hsum_other]
    rw [hsum1] at h1
    linarith
  have h4Q := four_Q_otherBellRow (qIntegral t) s₀ j
  change 4 * Q (otherBellRow s₀ j) = 1 - q' j - ∑ l ∈ Finset.univ.erase j, (q' l - q' j) at h4Q
  have h4Q_ge : 4 * Q (otherBellRow s₀ j) ≥
      1 - (1 / 3 : ℝ) * (1 - 2 * T + 2 * p (otherBellRow s₀ j)) -
        (2 * (282 / 1000 : ℝ) * (T - 3 * p (otherBellRow s₀ j)) +
          2 * (7 / 15 - 282 / 1000 : ℝ) * (T - p (otherBellRow s₀ j))) := by
    rw [hu_eq j] at hqj_ub
    linarith
  unfold B1
  constructor
  · change 1 / 6 - (216 / 1000 : ℝ) * T ≤ Q (otherBellRow s₀ j) - (498 / 1000 : ℝ) * p (otherBellRow s₀ j)
    linarith
  · change (58 / 1000 : ℝ) < 1 / 6 - (216 / 1000 : ℝ) * T
    linarith

/-! ## Strengthened Jensen Inequality Eq `(6)` -/

/-- Elementary `C²` Taylor lower bound: if `g` has derivative `g'` and `g'` has derivative `g'' ≥ m`
    on `[w, b]`, then for all `x, v ∈ [w, b]`, `g v ≥ g x + g' x * (v - x) + (m / 2) * (v - x)²`. -/
lemma quadratic_lower_of_second_deriv {g g' g'' : ℝ → ℝ} {w b m : ℝ} (_hwb : w ≤ b)
    (hg : ∀ t ∈ Set.Icc w b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc w b, HasDerivAt g' (g'' t) t)
    (hm : ∀ t ∈ Set.Icc w b, m ≤ g'' t)
    {x v : ℝ} (hx : x ∈ Set.Icc w b) (hv : v ∈ Set.Icc w b) :
    g x + g' x * (v - x) + (m / 2) * (v - x) ^ 2 ≤ g v := by
  let φ : ℝ → ℝ := fun t => g t - g x - g' x * (t - x) - (m / 2) * (t - x) ^ 2
  let φ' : ℝ → ℝ := fun t => g' t - g' x - m * (t - x)
  have hφ_deriv : ∀ t ∈ Set.Icc w b, HasDerivAt φ (φ' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => g s - g x) (g' t) t := (hg t ht).sub_const _
    have h2 : HasDerivAt (fun s => g' x * (s - x)) (g' x) t := by
      simpa using ((hasDerivAt_id t).sub_const x).const_mul (g' x)
    have h3 : HasDerivAt (fun s => (m / 2) * (s - x) ^ 2) (m * (t - x)) t := by
      have hp : HasDerivAt (fun s => (s - x) ^ 2) (2 * (t - x)) t := by
        have h := ((hasDerivAt_id t).sub_const x).pow 2
        convert h using 1
        · funext s; simp
        · dsimp only [id_eq]; ring
      convert hp.const_mul (m / 2) using 1; ring
    exact (h1.sub h2).sub h3
  have hφ'_deriv : ∀ t ∈ Set.Icc w b, HasDerivAt φ' (g'' t - m) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => g' s - g' x) (g'' t) t := (hg' t ht).sub_const _
    have h2 : HasDerivAt (fun s => m * (s - x)) m t := by
      simpa using ((hasDerivAt_id t).sub_const x).const_mul m
    exact h1.sub h2
  have hφ'_mono : MonotoneOn φ' (Set.Icc w b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc w b)
      (fun t ht => (hφ'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hφ'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [(hφ'_deriv t (interior_subset ht)).deriv]
    linarith [hm t (interior_subset ht)]
  have hφ'x : φ' x = 0 := by simp [φ']
  have hφx : φ x = 0 := by simp [φ]
  have hφ_nn : 0 ≤ φ v := by
    rcases le_total x v with hxv | hvx
    · have hmono : MonotoneOn φ (Set.Icc x b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc x b)
          (fun t ht => (hφ_deriv t ⟨le_trans hx.1 ht.1, ht.2⟩).continuousAt.continuousWithinAt)
          (fun t ht => (hφ_deriv t ⟨le_trans hx.1 (interior_subset ht).1, (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        have ht' : t ∈ Set.Icc w b := ⟨le_trans hx.1 (interior_subset ht).1, (interior_subset ht).2⟩
        rw [(hφ_deriv t ht').deriv, ← hφ'x]
        exact hφ'_mono hx ht' (interior_subset ht).1
      rw [← hφx]
      exact hmono ⟨le_rfl, hx.2⟩ ⟨hxv, hv.2⟩ hxv
    · have hanti : AntitoneOn φ (Set.Icc w x) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc w x)
          (fun t ht => (hφ_deriv t ⟨ht.1, le_trans ht.2 hx.2⟩).continuousAt.continuousWithinAt)
          (fun t ht => (hφ_deriv t ⟨(interior_subset ht).1, le_trans (interior_subset ht).2 hx.2⟩).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        have ht' : t ∈ Set.Icc w b := ⟨(interior_subset ht).1, le_trans (interior_subset ht).2 hx.2⟩
        rw [(hφ_deriv t ht').deriv, ← hφ'x]
        exact hφ'_mono ht' hx (interior_subset ht).2
      rw [← hφx]
      exact hanti ⟨hv.1, hvx⟩ ⟨hx.1, le_rfl⟩ hvx
  dsimp only [φ] at hφ_nn; linarith

/-- Pointwise strengthened Jensen inequality for the Schwinger integrand at fixed `z ∈ (0, 1)`:
    for `0 ≤ w ≤ u_j ≤ 1` with `x = (u₀ + u₁ + u₂) / 3`,
    `(∏_j (1 - z u_j²)^{-1/2}) (∑_j u_j / (1 - z u_j²))`
    `≥ 3 x (1 - z x²)^{-5/2} + (1/2) z w (9 + 5 z w²) (1 - z w²)^{-9/2} ∑_j (u_j - x)²`. -/
lemma schwinger_pointwise_strengthened_jensen {z w : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {u : Fin 3 → ℝ} (hu_lo : ∀ j : Fin 3, w ≤ u j) (hu_hi : ∀ j : Fin 3, u j ≤ 1) :
    let x := (∑ j : Fin 3, u j) / 3
    3 * x * (1 - z * x ^ 2) ^ (-(5 / 2 : ℝ)) +
      ((1 / 2 : ℝ) * z * w * (9 + 5 * z * w ^ 2) * (1 - z * w ^ 2) ^ (-(9 / 2 : ℝ))) *
        (∑ j : Fin 3, (u j - x) ^ 2) ≤
      (∏ j : Fin 3, (1 - z * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
        (∑ j : Fin 3, u j / (1 - z * (u j) ^ 2)) := by
  dsimp only
  set x := (∑ j : Fin 3, u j) / 3
  have hx_lo : w ≤ x := by
    dsimp only [x]; simp only [Fin.sum_univ_three]
    linarith [hu_lo 0, hu_lo 1, hu_lo 2]
  have hx_hi : x ≤ 1 := by
    dsimp only [x]; simp only [Fin.sum_univ_three]
    linarith [hu_hi 0, hu_hi 1, hu_hi 2]
  have h1mz : ∀ t ∈ Set.Icc w 1, 0 < 1 - z * t ^ 2 := fun t ht => by
    have ht0 : 0 ≤ t := le_trans hw0 ht.1
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.2]
    nlinarith [sq_nonneg t]
  have hsum_dev : ∑ j : Fin 3, (u j - x) = 0 := by
    simp only [Fin.sum_univ_three, x]; ring
  -- Function 1: `F t = t / (1 - z t²)`
  let F : ℝ → ℝ := fun t => t / (1 - z * t ^ 2)
  let F' : ℝ → ℝ := fun t => (1 + z * t ^ 2) / (1 - z * t ^ 2) ^ 2
  let F'' : ℝ → ℝ := fun t => 2 * z * t * (3 + z * t ^ 2) / (1 - z * t ^ 2) ^ 3
  have hF_d : ∀ t ∈ Set.Icc w 1, HasDerivAt F (F' t) t := by
    intro t ht
    have hden : 1 - z * t ^ 2 ≠ 0 := (h1mz t ht).ne'
    have h1 : HasDerivAt (fun s => 1 - z * s ^ 2) (-(2 * z * t)) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul z).const_sub 1
      convert hp using 1; ring
    have hq := (hasDerivAt_id t).div h1 hden
    convert hq using 1
    · funext s; rfl
    · dsimp only [F', id_eq]; field_simp [hden]; ring
  have hF'_d : ∀ t ∈ Set.Icc w 1, HasDerivAt F' (F'' t) t := by
    intro t ht
    have hden : 1 - z * t ^ 2 ≠ 0 := (h1mz t ht).ne'
    have hnum : HasDerivAt (fun s => 1 + z * s ^ 2) (2 * z * t) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul z).const_add 1
      convert hp using 1; ring
    have hden_d : HasDerivAt (fun s => (1 - z * s ^ 2) ^ 2) (-4 * z * t * (1 - z * t ^ 2)) t := by
      have h1 : HasDerivAt (fun s => 1 - z * s ^ 2) (-(2 * z * t)) t := by
        have hp := ((hasDerivAt_pow 2 t).const_mul z).const_sub 1
        convert hp using 1; ring
      have hp := h1.pow 2
      convert hp using 1; ring
    have hq := hnum.div hden_d (pow_ne_zero 2 hden)
    convert hq using 1; dsimp only [F'']; field_simp [hden]; ring
  have hF''_ge : ∀ t ∈ Set.Icc w 1, F'' w ≤ F'' t := by
    intro t ht
    dsimp only [F'']
    have ht0 : 0 ≤ t := le_trans hw0 ht.1
    have h1w : 0 < 1 - z * w ^ 2 := h1mz w ⟨le_rfl, hw1⟩
    have h1t : 0 < 1 - z * t ^ 2 := h1mz t ht
    have hw2_le : w ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
    have hden_le : (1 - z * t ^ 2) ^ 3 ≤ (1 - z * w ^ 2) ^ 3 :=
      pow_le_pow_left₀ h1t.le (by nlinarith [hz0]) 3
    have hnum_le : 2 * z * w * (3 + z * w ^ 2) ≤ 2 * z * t * (3 + z * t ^ 2) := by
      have h3_le : 3 + z * w ^ 2 ≤ 3 + z * t ^ 2 := by nlinarith
      nlinarith [mul_le_mul ht.1 h3_le (by positivity) ht0]
    exact div_le_div₀ (by positivity) hnum_le (pow_pos h1t 3) hden_le
  have hF_sum : 3 * F x + (F'' w / 2) * ∑ j : Fin 3, (u j - x) ^ 2 ≤ ∑ j : Fin 3, F (u j) := by
    have hpt : ∀ j : Fin 3, F x + F' x * (u j - x) + (F'' w / 2) * (u j - x) ^ 2 ≤ F (u j) :=
      fun j => quadratic_lower_of_second_deriv hw1 hF_d hF'_d hF''_ge ⟨hx_lo, hx_hi⟩ ⟨hu_lo j, hu_hi j⟩
    have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hsum_dev, mul_zero,
      add_zero] at hs
    exact_mod_cast hs
  -- Function 2: `H t = -(1/2) * log (1 - z t²)`
  let H : ℝ → ℝ := fun t => -(1 / 2 : ℝ) * Real.log (1 - z * t ^ 2)
  let H' : ℝ → ℝ := fun t => z * t / (1 - z * t ^ 2)
  let H'' : ℝ → ℝ := fun t => z * (1 + z * t ^ 2) / (1 - z * t ^ 2) ^ 2
  have hH_d : ∀ t ∈ Set.Icc w 1, HasDerivAt H (H' t) t := by
    intro t ht
    have hden : 1 - z * t ^ 2 ≠ 0 := (h1mz t ht).ne'
    have h1 : HasDerivAt (fun s => 1 - z * s ^ 2) (-(2 * z * t)) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul z).const_sub 1
      convert hp using 1; ring
    have hlog := (h1.log hden).const_mul (-(1 / 2 : ℝ))
    convert hlog using 1; dsimp only [H']; field_simp [hden]
  have hH'_d : ∀ t ∈ Set.Icc w 1, HasDerivAt H' (H'' t) t := by
    intro t ht
    have hden : 1 - z * t ^ 2 ≠ 0 := (h1mz t ht).ne'
    have hnum : HasDerivAt (fun s => z * s) z t := by simpa using (hasDerivAt_id t).const_mul z
    have h1 : HasDerivAt (fun s => 1 - z * s ^ 2) (-(2 * z * t)) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul z).const_sub 1
      convert hp using 1; ring
    have hq := hnum.div h1 hden
    convert hq using 1; dsimp only [H'']; field_simp [hden]; ring
  have hH''_ge : ∀ t ∈ Set.Icc w 1, H'' w ≤ H'' t := by
    intro t ht
    dsimp only [H'']
    have ht0 : 0 ≤ t := le_trans hw0 ht.1
    have h1w : 0 < 1 - z * w ^ 2 := h1mz w ⟨le_rfl, hw1⟩
    have h1t : 0 < 1 - z * t ^ 2 := h1mz t ht
    have hw2_le : w ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
    have hden_le : (1 - z * t ^ 2) ^ 2 ≤ (1 - z * w ^ 2) ^ 2 :=
      pow_le_pow_left₀ h1t.le (by nlinarith [hz0]) 2
    have hnum_le : z * (1 + z * w ^ 2) ≤ z * (1 + z * t ^ 2) := by nlinarith [hz0]
    exact div_le_div₀ (by positivity) hnum_le (pow_pos h1t 2) hden_le
  have hH_sum : 3 * H x + (H'' w / 2) * ∑ j : Fin 3, (u j - x) ^ 2 ≤ ∑ j : Fin 3, H (u j) := by
    have hpt : ∀ j : Fin 3, H x + H' x * (u j - x) + (H'' w / 2) * (u j - x) ^ 2 ≤ H (u j) :=
      fun j => quadratic_lower_of_second_deriv hw1 hH_d hH'_d hH''_ge ⟨hx_lo, hx_hi⟩ ⟨hu_lo j, hu_hi j⟩
    have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hsum_dev, mul_zero,
      add_zero] at hs
    exact_mod_cast hs
  -- Exponentiate `H` and multiply the two nonnegative inequalities
  have hexp_H : ∀ t ∈ Set.Icc w 1, Real.exp (H t) = (1 - z * t ^ 2) ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    dsimp only [H]
    rw [Real.rpow_def_of_pos (h1mz t ht), mul_comm]
  have hprod_eq : ∏ j : Fin 3, (1 - z * (u j) ^ 2) ^ (-(1 / 2 : ℝ)) = Real.exp (∑ j : Fin 3, H (u j)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => (hexp_H (u j) ⟨hu_lo j, hu_hi j⟩).symm
  have hexp_3Hx : Real.exp (3 * H x) = (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) := by
    dsimp only [H]
    rw [Real.rpow_def_of_pos (h1mz x ⟨hx_lo, hx_hi⟩)]; congr 1; ring
  have hprod_ge : (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) *
      (1 + (H'' w / 2) * ∑ j : Fin 3, (u j - x) ^ 2) ≤
      ∏ j : Fin 3, (1 - z * (u j) ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [hprod_eq, ← hexp_3Hx]
    calc Real.exp (3 * H x) * (1 + (H'' w / 2) * ∑ j : Fin 3, (u j - x) ^ 2)
        ≤ Real.exp (3 * H x) * Real.exp ((H'' w / 2) * ∑ j : Fin 3, (u j - x) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((H'' w / 2) * ∑ j : Fin 3, (u j - x) ^ 2)])
            (Real.exp_pos _).le
      _ = Real.exp (3 * H x + (H'' w / 2) * ∑ j : Fin 3, (u j - x) ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (∑ j : Fin 3, H (u j)) := Real.exp_le_exp.mpr hH_sum
  have h1mx : 0 < 1 - z * x ^ 2 := h1mz x ⟨hx_lo, hx_hi⟩
  have h1mw : 0 < 1 - z * w ^ 2 := h1mz w ⟨le_rfl, hw1⟩
  have hFx_nn : 0 ≤ F x := div_nonneg (le_trans hw0 hx_lo) h1mx.le
  have hF''w_nn : 0 ≤ F'' w := by dsimp only [F'']; positivity
  have hH''w_nn : 0 ≤ H'' w := by dsimp only [H'']; positivity
  have hS_nn : 0 ≤ ∑ j : Fin 3, (u j - x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmul_ge := mul_le_mul hprod_ge hF_sum
    (by positivity) (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (h1mz (u j) ⟨hu_lo j, hu_hi j⟩).le _)
  have h52 : (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) * (3 * F x) = 3 * x * (1 - z * x ^ 2) ^ (-(5 / 2 : ℝ)) := by
    dsimp only [F]
    have hpow : (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) / (1 - z * x ^ 2) = (1 - z * x ^ 2) ^ (-(5 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h1mx]; congr 1; norm_num
    calc (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) * (3 * (x / (1 - z * x ^ 2)))
        = 3 * x * ((1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) / (1 - z * x ^ 2)) := by ring
      _ = 3 * x * (1 - z * x ^ 2) ^ (-(5 / 2 : ℝ)) := by rw [hpow]
  have hwx2 : w ^ 2 ≤ x ^ 2 := by nlinarith [hx_lo, hw0]
  have h1mx_le : 1 - z * x ^ 2 ≤ 1 - z * w ^ 2 := by nlinarith [hz0]
  have hcx_ge_w : (1 - z * w ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos h1mx h1mx_le (by norm_num)
  have hFx_ge_Fw : F w ≤ F x := by
    dsimp only [F]
    exact div_le_div₀ (le_trans hw0 hx_lo) hx_lo h1mx h1mx_le
  have hcoeff_eq : (1 - z * w ^ 2) ^ (-(3 / 2 : ℝ)) * ((F'' w + 3 * F w * H'' w) / 2) =
      (1 / 2 : ℝ) * z * w * (9 + 5 * z * w ^ 2) * (1 - z * w ^ 2) ^ (-(9 / 2 : ℝ)) := by
    have hsum_f : (F'' w + 3 * F w * H'' w) / 2 =
        (1 / 2 : ℝ) * z * w * (9 + 5 * z * w ^ 2) / (1 - z * w ^ 2) ^ 3 := by
      dsimp only [F, F'', H'']; field_simp [h1mw.ne']; ring
    rw [hsum_f]
    have h92 : (1 - z * w ^ 2) ^ (-(3 / 2 : ℝ)) / (1 - z * w ^ 2) ^ 3 =
        (1 - z * w ^ 2) ^ (-(9 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast (1 - z * w ^ 2) 3, ← Real.rpow_neg h1mw.le,
        ← Real.rpow_add h1mw]
      congr 1; norm_num
    calc (1 - z * w ^ 2) ^ (-(3 / 2 : ℝ)) * ((1 / 2 : ℝ) * z * w * (9 + 5 * z * w ^ 2) / (1 - z * w ^ 2) ^ 3)
        = (1 / 2 : ℝ) * z * w * (9 + 5 * z * w ^ 2) *
            ((1 - z * w ^ 2) ^ (-(3 / 2 : ℝ)) / (1 - z * w ^ 2) ^ 3) := by ring
      _ = _ := by rw [h92]
  have hcross_nn : 0 ≤ (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) * ((H'' w / 2) * (F'' w / 2) *
      (∑ j : Fin 3, (u j - x) ^ 2) ^ 2) := by positivity
  have hstep : (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) * (1 + (H'' w / 2) * ∑ j : Fin 3, (u j - x) ^ 2) *
      (3 * F x + (F'' w / 2) * ∑ j : Fin 3, (u j - x) ^ 2) ≥
      3 * x * (1 - z * x ^ 2) ^ (-(5 / 2 : ℝ)) +
      ((1 / 2 : ℝ) * z * w * (9 + 5 * z * w ^ 2) * (1 - z * w ^ 2) ^ (-(9 / 2 : ℝ))) *
        (∑ j : Fin 3, (u j - x) ^ 2) := by
    have hlin : (1 - z * w ^ 2) ^ (-(3 / 2 : ℝ)) * ((F'' w + 3 * F w * H'' w) / 2) ≤
        (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) * ((F'' w + 3 * F x * H'' w) / 2) := by
      refine mul_le_mul hcx_ge_w ?_ (by positivity) (Real.rpow_nonneg h1mx.le _)
      have h3 : 3 * F w * H'' w ≤ 3 * F x * H'' w := by
        have := mul_le_mul_of_nonneg_right hFx_ge_Fw hH''w_nn
        linarith
      linarith
    rw [hcoeff_eq] at hlin
    have hexp : (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) * (1 + (H'' w / 2) * ∑ j : Fin 3, (u j - x) ^ 2) *
        (3 * F x + (F'' w / 2) * ∑ j : Fin 3, (u j - x) ^ 2) =
        (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) * (3 * F x) +
        ((1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) * ((F'' w + 3 * F x * H'' w) / 2)) *
          (∑ j : Fin 3, (u j - x) ^ 2) +
        (1 - z * x ^ 2) ^ (-(3 / 2 : ℝ)) * ((H'' w / 2) * (F'' w / 2) * (∑ j : Fin 3, (u j - x) ^ 2) ^ 2) := by
      ring
    rw [hexp, h52]
    have hlin_s := mul_le_mul_of_nonneg_right hlin hS_nn
    linarith [hlin_s, hcross_nn]
  exact le_trans hstep hmul_ge

/-- Pure-`Nat` scaled Pochhammer `2^n * pochhammer (a₂ / 2) n`. -/
def poch2 (a2 : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => poch2 a2 n * (a2 + 2 * n)

lemma poch2_cast (a2 n : ℕ) :
    (poch2 a2 n : ℝ) / (2 : ℝ) ^ n = pochhammer ((a2 : ℝ) / 2) n := by
  induction n with
  | zero => simp [poch2, pochhammer]
  | succ k ih =>
    rw [poch2, pochhammer_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      pow_succ, ← ih]
    ring

/-- The `N`-term lower polynomial for `J(w)` in Eq `(6)`. At `N = 25`, the value the certificate uses,
    its two sums in `w²` have degree 24 and the full polynomial has degree 51 in `w`. -/
noncomputable def JPolyExact (N : ℕ) (w : ℝ) : ℝ :=
  cConst * ∑ n ∈ Finset.range N,
    (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
      ((9 / 2 : ℝ) * w * (pochhammer (1 / 2 : ℝ) (n + 1) / pochhammer (5 / 2 : ℝ) (n + 1)) ^ 2 +
        (5 / 2 : ℝ) * w ^ 3 * (pochhammer (1 / 2 : ℝ) (n + 2) / pochhammer (5 / 2 : ℝ) (n + 2)) ^ 2) *
      w ^ (2 * n)

set_option maxHeartbeats 400000 in
/-- Strengthened Jensen integrated bound (Eq `(6)`): assume `|t k| ≤ 1` for every `k`
    and `p_s ≥ 0` for every Bell row. For `p_{s₀} ≥ 1/2`, `T = 1 - p_{s₀} > 0`, any natural `N`,
    and any `j : Fin 3` with `y = p_{otherBellRow s₀ j}`,
    `Q_{s₀} - B1 * p_{s₀} ≥ (1 + 3 f(1 - 4T/3))/4 - B1 (1 - T) + (3/2) JPolyExact N (1 - 2T) (y - T/3)²`. -/
lemma strengthened_jensen_eq6 (N : ℕ) {t : Fin 3 → ℝ} (ht : ∀ k : Fin 3, |t k| ≤ 1)
    (hp_nn : ∀ s : Fin 4, 0 ≤ (1 + ∑ k : Fin 3, bellSign s k * t k) / 4)
    (s₀ : Fin 4)
    (hs0_ge : 1 / 2 ≤ (1 + ∑ k : Fin 3, bellSign s₀ k * t k) / 4)
    (hs0_lt1 : (1 + ∑ k : Fin 3, bellSign s₀ k * t k) / 4 < 1) (j₀ : Fin 3) :
    let p : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * t k) / 4
    let Q : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4
    let T := 1 - p s₀
    let y := p (otherBellRow s₀ j₀)
    ((1 + 3 * fIso (1 - 4 * T / 3)) / 4 - B1 * (1 - T)) +
      (3 / 2 : ℝ) * JPolyExact N (1 - 2 * T) * (y - T / 3) ^ 2 ≤
      Q s₀ - B1 * p s₀ := by
  dsimp only
  let p : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * t k) / 4
  let Q : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4
  let T : ℝ := 1 - p s₀
  let y : ℝ := p (otherBellRow s₀ j₀)
  let u : Fin 3 → ℝ := fun k => bellSign s₀ k * t k
  let x : ℝ := 1 - 4 * T / 3
  let w : ℝ := 1 - 2 * T
  have hp_nn' : ∀ s : Fin 4, 0 ≤ p s := hp_nn
  have hT_pos : 0 < T := by dsimp only [T, p]; linarith
  have hT_le : T ≤ 1 / 2 := by dsimp only [T, p]; linarith
  have hw0 : 0 ≤ w := by dsimp only [w]; linarith
  have hw1 : w < 1 := by dsimp only [w]; linarith
  have hx0 : 0 ≤ x := by dsimp only [x]; linarith
  have hx1 : x < 1 := by dsimp only [x]; linarith
  have hsum_other : ∑ k : Fin 3, p (otherBellRow s₀ k) = T := by
    have hsum1 := bell_masses_sum_one t
    have hsp := sum_fin4_split_otherBellRow s₀ p
    dsimp only [T]; linarith
  have hu_eq : ∀ k : Fin 3, u k = w + 2 * p (otherBellRow s₀ k) := fun k =>
    signed_coord_eq_bell_mass t s₀ k
  have hu_abs : ∀ k : Fin 3, |u k| ≤ 1 := fun k => by
    dsimp only [u]; rw [abs_mul]
    rcases bellSign_eq_one_or_neg_one s₀ k with h | h <;> simp [h, ht k]
  have hu_lo : ∀ k : Fin 3, w ≤ u k := fun k => by rw [hu_eq k]; linarith [hp_nn' (otherBellRow s₀ k)]
  have hu_hi : ∀ k : Fin 3, u k ≤ 1 := fun k => (abs_le.mp (hu_abs k)).2
  have hx_eq : (∑ k : Fin 3, u k) / 3 = x := by
    simp only [hu_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_other, x, w]
    norm_num; ring
  have hdev_ge : 6 * (y - T / 3) ^ 2 ≤ ∑ k : Fin 3, (u k - x) ^ 2 := by
    have hrew : ∑ k : Fin 3, (u k - x) ^ 2 = 4 * ∑ k : Fin 3, (p (otherBellRow s₀ k) - T / 3) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [hu_eq k]; dsimp only [x, w]; ring
    rw [hrew]
    set p0 := p (otherBellRow s₀ 0)
    set p1 := p (otherBellRow s₀ 1)
    set p2 := p (otherBellRow s₀ 2)
    have hsum3 : p0 + p1 + p2 = T := by simpa [Fin.sum_univ_three, p0, p1, p2] using hsum_other
    have hsum_sq : ∑ k : Fin 3, (p (otherBellRow s₀ k) - T / 3) ^ 2 =
        (p0 - T / 3) ^ 2 + (p1 - T / 3) ^ 2 + (p2 - T / 3) ^ 2 := by
      simp only [Fin.sum_univ_three, p0, p1, p2]
    rw [hsum_sq]
    have hy_case : y = p0 ∨ y = p1 ∨ y = p2 := by
      fin_cases j₀
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    rcases hy_case with h | h | h <;> rw [h]
    · have hid : 4 * ((p0 - T / 3) ^ 2 + (p1 - T / 3) ^ 2 + (p2 - T / 3) ^ 2) - 6 * (p0 - T / 3) ^ 2 =
          2 * (p1 - p2) ^ 2 := by rw [← hsum3]; ring
      linarith [sq_nonneg (p1 - p2)]
    · have hid : 4 * ((p0 - T / 3) ^ 2 + (p1 - T / 3) ^ 2 + (p2 - T / 3) ^ 2) - 6 * (p1 - T / 3) ^ 2 =
          2 * (p0 - p2) ^ 2 := by rw [← hsum3]; ring
      linarith [sq_nonneg (p0 - p2)]
    · have hid : 4 * ((p0 - T / 3) ^ 2 + (p1 - T / 3) ^ 2 + (p2 - T / 3) ^ 2) - 6 * (p2 - T / 3) ^ 2 =
          2 * (p0 - p1) ^ 2 := by rw [← hsum3]; ring
      linarith [sq_nonneg (p0 - p1)]
  -- Lower bound `∑ k, bellSign s₀ k * qIntegral t k = ∑ k, qIntegral u k`
  have hQ_eq : ∑ k : Fin 3, bellSign s₀ k * qIntegral t k = ∑ k : Fin 3, qIntegral u k :=
    Finset.sum_congr rfl fun k _ => bellSign_mul_qIntegral t s₀ k
  have h3f_eq : 3 * fIso x = ∑ k : Fin 3, qIntegral (fun _ => x) k := by
    simp only [qIntegral_iso hx0 hx1.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; norm_num
  -- Pointwise finite-polynomial lower bound on `(1 - z w²)^{-9/2}` for `z ∈ (0, 1)`
  have hpoly_pt : ∀ z : ℝ, 0 < z → z < 1 →
      ∑ n ∈ Finset.range N, (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
        ((9 / 2 : ℝ) * w * z ^ (n + 1) + (5 / 2 : ℝ) * w ^ 3 * z ^ (n + 2)) * w ^ (2 * n) ≤
      (1 / 2 : ℝ) * z * w * (9 + 5 * z * w ^ 2) * (1 - z * w ^ 2) ^ (-(9 / 2 : ℝ)) := by
    intro z hz0 hz1
    have hzw0 : 0 ≤ z * w ^ 2 := by positivity
    have hzw1 : z * w ^ 2 < 1 := by
      have hw2 : w ^ 2 < 1 := by nlinarith
      nlinarith
    have hsum92 := hasSum_pochhammer_inv_rpow (a := (9 / 2 : ℝ)) (by norm_num) hzw0 hzw1
    have hpart : ∑ n ∈ Finset.range N, (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) * (z * w ^ 2) ^ n ≤
        (1 - z * w ^ 2) ^ (-(9 / 2 : ℝ)) :=
      sum_le_hasSum (Finset.range N) (fun n _ => by
        have := pochhammer_pos (a := (9 / 2 : ℝ)) (by norm_num) n
        have : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
        positivity) hsum92
    have hmul := mul_le_mul_of_nonneg_left hpart (by positivity : 0 ≤ (1 / 2 : ℝ) * z * w * (9 + 5 * z * w ^ 2))
    rw [Finset.mul_sum] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_pow, ← pow_mul]; ring
  -- Integrate `schwinger_pointwise_strengthened_jensen` over `u', v' ∈ (0, 1)`
  let gLHS : ℝ → ℝ → ℝ := fun u' v' =>
    3 * x * (1 - u' * v' * x ^ 2) ^ (-(5 / 2 : ℝ)) +
    (6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
      (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
        ((9 / 2 : ℝ) * w * (u' * v') ^ (n + 1) + (5 / 2 : ℝ) * w ^ 3 * (u' * v') ^ (n + 2)) * w ^ (2 * n)
  let gRHS : ℝ → ℝ → ℝ := fun u' v' =>
    (∏ j : Fin 3, (1 - u' * v' * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
      (∑ j : Fin 3, u j / (1 - u' * v' * (u j) ^ 2))
  have hpt_le : ∀ u' ∈ Set.Ioo (0 : ℝ) 1, ∀ v' ∈ Set.Ioo (0 : ℝ) 1, gLHS u' v' ≤ gRHS u' v' := by
    intro u' hu' v' hv'
    have hz0 : 0 < u' * v' := mul_pos hu'.1 hv'.1
    have hz1 : u' * v' < 1 := by nlinarith [hu'.1, hu'.2, hv'.1, hv'.2]
    have hjens := schwinger_pointwise_strengthened_jensen hz0 hz1 hw0 hw1.le hu_lo hu_hi
    rw [hx_eq] at hjens
    have h1 := hpoly_pt (u' * v') hz0 hz1
    have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * (u' * v') * w * (9 + 5 * (u' * v') * w ^ 2) *
        (1 - (u' * v') * w ^ 2) ^ (-(9 / 2 : ℝ)) := by
      have hpos : 0 < 1 - (u' * v') * w ^ 2 := by nlinarith [sq_nonneg w, hw1]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hpos.le _)
    have hstep1 : (6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
        (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          ((9 / 2 : ℝ) * w * (u' * v') ^ (n + 1) + (5 / 2 : ℝ) * w ^ 3 * (u' * v') ^ (n + 2)) * w ^ (2 * n) ≤
        ((1 / 2 : ℝ) * (u' * v') * w * (9 + 5 * (u' * v') * w ^ 2) *
          (1 - (u' * v') * w ^ 2) ^ (-(9 / 2 : ℝ))) * (∑ k : Fin 3, (u k - x) ^ 2) := by
      calc _ ≤ (6 * (y - T / 3) ^ 2) * ((1 / 2 : ℝ) * (u' * v') * w * (9 + 5 * (u' * v') * w ^ 2) *
              (1 - (u' * v') * w ^ 2) ^ (-(9 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((1 / 2 : ℝ) * (u' * v') * w * (9 + 5 * (u' * v') * w ^ 2) *
              (1 - (u' * v') * w ^ 2) ^ (-(9 / 2 : ℝ))) * (6 * (y - T / 3) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hdev_ge hcoeff_nn
    dsimp only [gLHS, gRHS]; linarith
  -- Evaluate the double integral of `gLHS`
  have hx_term_int : ∀ u' ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun v' => betaDensity v' * (3 * x * (1 - u' * v' * x ^ 2) ^ (-(5 / 2 : ℝ)))) volume 0 1 := by
    intro u' hu'
    refine betaDensity_intervalIntegrable.mul_continuousOn fun v' hv' => ?_
    rw [Set.uIcc_of_le zero_le_one] at hv'
    have hpos : 0 < 1 - u' * v' * x ^ 2 := one_sub_mul_mul_sq_pos hu'.1 hu'.2 hv'.1 hv'.2 (by nlinarith)
    have heq : (fun z : ℝ => (1 - u' * z * x ^ 2) ^ (-(5 / 2 : ℝ))) =
        fun z : ℝ => (1 - (u' * x ^ 2) * z) ^ (-(5 / 2 : ℝ)) := by funext z; ring_nf
    exact (continuousAt_const.mul (by rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith))).continuousWithinAt
  have hpoly_inner_int : ∀ u' ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun v' => betaDensity v' * ((6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
        (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          ((9 / 2 : ℝ) * w * (u' * v') ^ (n + 1) + (5 / 2 : ℝ) * w ^ 3 * (u' * v') ^ (n + 2)) * w ^ (2 * n)))
        volume 0 1 := by
    intro u' _
    refine betaDensity_intervalIntegrable.mul_continuousOn ?_
    refine Continuous.continuousOn ?_
    refine continuous_const.mul (continuous_finsetSum _ fun n _ => ?_)
    exact (continuous_const.mul ((continuous_const.mul ((continuous_const.mul continuous_id).pow (n + 1))).add
      (continuous_const.mul ((continuous_const.mul continuous_id).pow (n + 2))))).mul continuous_const
  have hLHS_inner_int : ∀ u' ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun v' => betaDensity v' * gLHS u' v') volume 0 1 := by
    intro u' hu'
    exact intervalIntegrable_congr_eq ((hx_term_int u' hu').add (hpoly_inner_int u' hu')) fun v' => by
      dsimp only [gLHS]; ring
  have hRHS_single_int : ∀ (k : Fin 3) (u' : ℝ), u' ∈ Set.Ioo (0 : ℝ) 1 →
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
      one_sub_mul_mul_sq_pos hu'.1 hu'.2 hv'.1 hv'.2 (by have := abs_le.mp (hu_abs j); nlinarith)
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
  have hRHS_inner_int : ∀ u' ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun v' => betaDensity v' * gRHS u' v') volume 0 1 := by
    intro u' hu'
    have hs := IntervalIntegrable.sum (s := Finset.univ) fun k _ => hRHS_single_int k u' hu'
    exact intervalIntegrable_congr_eq hs fun v' => by
      dsimp only [gRHS]; rw [Finset.sum_apply, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  -- Outer integrability of LHS and RHS
  have hx2 : x ^ 2 ≤ 1 := by
    have := mul_le_mul hx1.le hx1.le hx0 zero_le_one; linarith
  have hLHS_outer_x : IntervalIntegrable (fun u' => betaDensity u' *
      ∫ v' in (0 : ℝ)..1, betaDensity v' * (3 * x * (1 - u' * v' * x ^ 2) ^ (-(5 / 2 : ℝ)))) volume 0 1 := by
    refine double_beta_integrable_of_bound hx_term_int ?_ ⟨3 * x, by positivity, fun u' hu' v' hv' => ?_⟩
    · intro u₀ hu₀ v' hv'
      have hpos : 0 < 1 - u₀ * v' * x ^ 2 := one_sub_mul_mul_sq_pos hu₀.1 hu₀.2 hv'.1.le hv'.2.le hx2
      have heq : (fun z : ℝ => (1 - z * v' * x ^ 2) ^ (-(5 / 2 : ℝ))) =
          fun z : ℝ => (1 - z * (v' * x ^ 2)) ^ (-(5 / 2 : ℝ)) := by funext z; ring_nf
      exact continuousAt_const.mul (by rw [heq]; exact continuousAt_one_sub_var_mul_rpow (by linarith))
    · have huv_lt1 : u' * v' < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hu'.1.le hv'.2.le) hu'.2
      have huv_nn : 0 ≤ u' * v' := mul_nonneg hu'.1.le hv'.1.le
      have h1muv : 0 < 1 - u' * v' := by linarith
      have hpos : 0 < 1 - u' * v' * x ^ 2 := one_sub_mul_mul_sq_pos hu'.1 hu'.2 hv'.1.le hv'.2.le hx2
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hpos.le _))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 - u' * v' * x ^ 2) ^ (-(5 / 2 : ℝ))
          ≤ (1 - u' * v') ^ (-(5 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos h1muv (one_sub_mul_le_one_sub_mul_sq hu'.1.le hv'.1.le hx2)
              (by norm_num)
        _ ≤ (1 - u' * v') ^ (-(7 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge h1muv (by linarith) (by norm_num)
  have hterm_int_v : ∀ (k : ℕ) (u' : ℝ),
      IntervalIntegrable (fun v' => betaDensity v' * (u' * v') ^ k) volume 0 1 := fun k u' =>
    betaDensity_intervalIntegrable.mul_continuousOn (((continuous_const.mul continuous_id).pow k).continuousOn)
  have houter_k : ∀ k : ℕ, IntervalIntegrable
      (fun u' => betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * (u' * v') ^ k) volume 0 1 := fun k => by
    have heq : (fun u' => betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * (u' * v') ^ k) =
        fun u' => (pochhammer (1 / 2 : ℝ) k / pochhammer (5 / 2 : ℝ) k) * (betaDensity u' * u' ^ k) := by
      funext u'
      have h1 : ∀ v' : ℝ, betaDensity v' * (u' * v') ^ k = u' ^ k * (betaDensity v' * v' ^ k) := fun v' => by
        rw [mul_pow]; ring
      simp_rw [h1]
      rw [intervalIntegral.integral_const_mul, betaDensity_moment k]; ring
    rw [heq]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (betaDensity_mul_pow_integrableOn k)).const_mul _
  have hinner_poly_eval : ∀ u' : ℝ,
      ∫ v' in (0 : ℝ)..1, betaDensity v' * ((6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
        (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          ((9 / 2 : ℝ) * w * (u' * v') ^ (n + 1) + (5 / 2 : ℝ) * w ^ 3 * (u' * v') ^ (n + 2)) * w ^ (2 * n)) =
      (6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
        (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) * w ^ (2 * n) *
          ((9 / 2 : ℝ) * w * (∫ v' in (0 : ℝ)..1, betaDensity v' * (u' * v') ^ (n + 1)) +
           (5 / 2 : ℝ) * w ^ 3 * (∫ v' in (0 : ℝ)..1, betaDensity v' * (u' * v') ^ (n + 2))) := by
    intro u'
    have hrew : (fun v' => betaDensity v' * ((6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
        (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          ((9 / 2 : ℝ) * w * (u' * v') ^ (n + 1) + (5 / 2 : ℝ) * w ^ 3 * (u' * v') ^ (n + 2)) * w ^ (2 * n))) =
        fun v' => (6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
          ((pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) * w ^ (2 * n) *
            (((9 / 2 : ℝ) * w) * (betaDensity v' * (u' * v') ^ (n + 1)) +
             ((5 / 2 : ℝ) * w ^ 3) * (betaDensity v' * (u' * v') ^ (n + 2)))) := by
      funext v'; rw [← mul_left_comm]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1; refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hterm_int_v (n + 1) u').const_mul _) ((hterm_int_v (n + 2) u').const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · intro n _
      exact (((hterm_int_v (n + 1) u').const_mul _).add ((hterm_int_v (n + 2) u').const_mul _)).const_mul _
  have hLHS_outer_poly : IntervalIntegrable (fun u' => betaDensity u' *
      ∫ v' in (0 : ℝ)..1, betaDensity v' * ((6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
        (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          ((9 / 2 : ℝ) * w * (u' * v') ^ (n + 1) + (5 / 2 : ℝ) * w ^ 3 * (u' * v') ^ (n + 2)) * w ^ (2 * n)))
      volume 0 1 := by
    have hsum_int : IntervalIntegrable (fun u' => (6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
        (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) * w ^ (2 * n) *
          (((9 / 2 : ℝ) * w) * (betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * (u' * v') ^ (n + 1)) +
           ((5 / 2 : ℝ) * w ^ 3) * (betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * (u' * v') ^ (n + 2))))
        volume 0 1 := by
      have hs := IntervalIntegrable.sum (s := Finset.range N) fun n _ =>
        (((houter_k (n + 1)).const_mul ((9 / 2 : ℝ) * w)).add
          ((houter_k (n + 2)).const_mul ((5 / 2 : ℝ) * w ^ 3))).const_mul
            ((pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) * w ^ (2 * n))
      exact intervalIntegrable_congr_eq (hs.const_mul (6 * (y - T / 3) ^ 2)) fun u' => by
        rw [Finset.sum_apply]
    exact intervalIntegrable_congr_eq hsum_int fun u' => by
      rw [hinner_poly_eval u', ← mul_left_comm]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
  have hLHS_outer_int : IntervalIntegrable (fun u' => betaDensity u' *
      ∫ v' in (0 : ℝ)..1, betaDensity v' * gLHS u' v') volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hsum := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hLHS_outer_x).add
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hLHS_outer_poly)
    refine MeasureTheory.IntegrableOn.congr_fun hsum (fun u' hu' => ?_) measurableSet_Ioo
    rw [Pi.add_apply, ← mul_add, ← intervalIntegral.integral_add (hx_term_int u' hu') (hpoly_inner_int u' hu')]
    congr 1; refine intervalIntegral.integral_congr fun v' _ => by dsimp only [gLHS]; ring
  have hRHS_outer_int : IntervalIntegrable (fun u' => betaDensity u' *
      ∫ v' in (0 : ℝ)..1, betaDensity v' * gRHS u' v') volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hsum : IntegrableOn (fun u' => ∑ k : Fin 3, betaDensity u' *
        ∫ v' in (0 : ℝ)..1, betaDensity v' * (∏ j : Fin 3, (1 - u' * v' * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
          (u k / (1 - u' * v' * (u k) ^ 2))) (Set.Ioo (0 : ℝ) 1) volume :=
      MeasureTheory.integrable_finsetSum Finset.univ fun k _ =>
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (qIntegral_outer_integrable hu_abs k)
    refine MeasureTheory.IntegrableOn.congr_fun hsum (fun u' hu' => ?_) measurableSet_Ioo
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ => hRHS_single_int k u' hu']
    congr 1; refine intervalIntegral.integral_congr fun v' _ => ?_
    dsimp only [gRHS]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- Evaluate the two pieces of `cConst * ∫∫ gLHS`
  have hval_x : cConst * ∫ u' in (0 : ℝ)..1, betaDensity u' *
      ∫ v' in (0 : ℝ)..1, betaDensity v' * (3 * x * (1 - u' * v' * x ^ 2) ^ (-(5 / 2 : ℝ))) = 3 * fIso x := by
    have h1 : ∫ u' in (0 : ℝ)..1, betaDensity u' *
        ∫ v' in (0 : ℝ)..1, betaDensity v' * (3 * x * (1 - u' * v' * x ^ 2) ^ (-(5 / 2 : ℝ))) =
        3 * ∫ u' in (0 : ℝ)..1, betaDensity u' *
          ∫ v' in (0 : ℝ)..1, betaDensity v' * (∏ _k : Fin 3, (1 - u' * v' * x ^ 2) ^ (-(1 / 2 : ℝ))) *
            (x / (1 - u' * v' * x ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul 3]
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u' hu' => ?_
      rw [mul_left_comm (3 : ℝ), ← intervalIntegral.integral_const_mul 3]
      congr 1
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v' hv' => ?_
      have hpos : 0 < 1 - u' * v' * x ^ 2 := one_sub_mul_mul_sq_pos hu'.1 hu'.2 hv'.1.le hv'.2.le hx2
      have hprod : (∏ _k : Fin 3, (1 - u' * v' * x ^ 2) ^ (-(1 / 2 : ℝ))) / (1 - u' * v' * x ^ 2) =
          (1 - u' * v' * x ^ 2) ^ (-(5 / 2 : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul hpos.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos]
        congr 1; norm_num
      calc betaDensity v' * (3 * x * (1 - u' * v' * x ^ 2) ^ (-(5 / 2 : ℝ)))
          = 3 * (betaDensity v' * (x * ((∏ _k : Fin 3, (1 - u' * v' * x ^ 2) ^ (-(1 / 2 : ℝ))) /
              (1 - u' * v' * x ^ 2)))) := by rw [hprod]; ring
        _ = 3 * (betaDensity v' * (∏ _k : Fin 3, (1 - u' * v' * x ^ 2) ^ (-(1 / 2 : ℝ))) *
              (x / (1 - u' * v' * x ^ 2))) := by ring
    rw [h1, mul_left_comm, ← qIntegral_iso hx0 hx1.le 0]; rfl
  have hval_poly : cConst * ∫ u' in (0 : ℝ)..1, betaDensity u' *
      ∫ v' in (0 : ℝ)..1, betaDensity v' * ((6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
        (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          ((9 / 2 : ℝ) * w * (u' * v') ^ (n + 1) + (5 / 2 : ℝ) * w ^ 3 * (u' * v') ^ (n + 2)) * w ^ (2 * n)) =
      6 * JPolyExact N w * (y - T / 3) ^ 2 := by
    have hpull : ∫ u' in (0 : ℝ)..1, betaDensity u' *
        ∫ v' in (0 : ℝ)..1, betaDensity v' * ((6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
          (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
            ((9 / 2 : ℝ) * w * (u' * v') ^ (n + 1) + (5 / 2 : ℝ) * w ^ 3 * (u' * v') ^ (n + 2)) * w ^ (2 * n)) =
        (6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
          (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) * w ^ (2 * n) *
            ((9 / 2 : ℝ) * w * (∫ u' in (0 : ℝ)..1, betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * (u' * v') ^ (n + 1)) +
             (5 / 2 : ℝ) * w ^ 3 * (∫ u' in (0 : ℝ)..1, betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * (u' * v') ^ (n + 2))) := by
      simp_rw [hinner_poly_eval]
      have hrew2 : (fun u' => betaDensity u' * ((6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
            (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) * w ^ (2 * n) *
              ((9 / 2 : ℝ) * w * (∫ v' in (0 : ℝ)..1, betaDensity v' * (u' * v') ^ (n + 1)) +
               (5 / 2 : ℝ) * w ^ 3 * (∫ v' in (0 : ℝ)..1, betaDensity v' * (u' * v') ^ (n + 2))))) =
          fun u' => (6 * (y - T / 3) ^ 2) * ∑ n ∈ Finset.range N,
            (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) * w ^ (2 * n) *
              (((9 / 2 : ℝ) * w) * (betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * (u' * v') ^ (n + 1)) +
               ((5 / 2 : ℝ) * w ^ 3) * (betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * (u' * v') ^ (n + 2))) := by
        funext u'; rw [← mul_left_comm]; congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hrew2, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · congr 1; refine Finset.sum_congr rfl fun n _ => ?_
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add ((houter_k (n + 1)).const_mul _) ((houter_k (n + 2)).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · intro n _
        exact (((houter_k (n + 1)).const_mul _).add ((houter_k (n + 2)).const_mul _)).const_mul _
    rw [hpull]
    simp_rw [double_beta_moment]
    unfold JPolyExact
    have hsum_eq : ∑ n ∈ Finset.range N,
        (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) * w ^ (2 * n) *
          ((9 / 2 : ℝ) * w * (pochhammer (1 / 2 : ℝ) (n + 1) / pochhammer (5 / 2 : ℝ) (n + 1)) ^ 2 +
           (5 / 2 : ℝ) * w ^ 3 * (pochhammer (1 / 2 : ℝ) (n + 2) / pochhammer (5 / 2 : ℝ) (n + 2)) ^ 2) =
        ∑ n ∈ Finset.range N,
          (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
            ((9 / 2 : ℝ) * w * (pochhammer (1 / 2 : ℝ) (n + 1) / pochhammer (5 / 2 : ℝ) (n + 1)) ^ 2 +
             (5 / 2 : ℝ) * w ^ 3 * (pochhammer (1 / 2 : ℝ) (n + 2) / pochhammer (5 / 2 : ℝ) (n + 2)) ^ 2) *
          w ^ (2 * n) := Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_eq]; ring
  -- Combine integral monotonicity `∫∫ gLHS ≤ ∫∫ gRHS = (∑ qIntegral u) / cConst`
  have hc_pos : 0 < cConst := by unfold cConst; have := Real.pi_pos; positivity
  have hRHS_val : cConst * ∫ u' in (0 : ℝ)..1, betaDensity u' *
      ∫ v' in (0 : ℝ)..1, betaDensity v' * gRHS u' v' = ∑ k : Fin 3, qIntegral u k := by
    have hsum_int : ∫ u' in (0 : ℝ)..1, betaDensity u' *
        ∫ v' in (0 : ℝ)..1, betaDensity v' * gRHS u' v' =
        ∑ k : Fin 3, ∫ u' in (0 : ℝ)..1, betaDensity u' *
          ∫ v' in (0 : ℝ)..1, betaDensity v' *
            (∏ j : Fin 3, (1 - u' * v' * (u j) ^ 2) ^ (-(1 / 2 : ℝ))) *
            (u k / (1 - u' * v' * (u k) ^ 2)) := by
      rw [← intervalIntegral.integral_finsetSum fun k _ => qIntegral_outer_integrable hu_abs k]
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u' hu' => ?_
      rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ => hRHS_single_int k u' hu']
      congr 1; refine intervalIntegral.integral_congr fun v' _ => ?_
      dsimp only [gRHS]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_int, Finset.mul_sum]; rfl
  have hLHS_val : cConst * ∫ u' in (0 : ℝ)..1, betaDensity u' *
      ∫ v' in (0 : ℝ)..1, betaDensity v' * gLHS u' v' =
      3 * fIso x + 6 * JPolyExact N w * (y - T / 3) ^ 2 := by
    rw [← hval_x, ← hval_poly, ← mul_add, ← intervalIntegral.integral_add hLHS_outer_x hLHS_outer_poly]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u' hu' => ?_
    rw [← mul_add, ← intervalIntegral.integral_add (hx_term_int u' hu') (hpoly_inner_int u' hu')]
    congr 1; refine intervalIntegral.integral_congr fun v' _ => by dsimp only [gLHS]; ring
  have hint_le : ∫ u' in (0 : ℝ)..1, betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * gLHS u' v' ≤
      ∫ u' in (0 : ℝ)..1, betaDensity u' * ∫ v' in (0 : ℝ)..1, betaDensity v' * gRHS u' v' := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hLHS_outer_int)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hRHS_outer_int)
      measurableSet_Ioo fun u' hu' => ?_
    refine mul_le_mul_of_nonneg_left ?_ (betaDensity_nonneg hu'.1.le hu'.2.le)
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hLHS_inner_int u' hu'))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hRHS_inner_int u' hu'))
      measurableSet_Ioo fun v' hv' =>
        mul_le_mul_of_nonneg_left (hpt_le u' hu' v' hv') (betaDensity_nonneg hv'.1.le hv'.2.le)
  have hmain : 3 * fIso x + 6 * JPolyExact N w * (y - T / 3) ^ 2 ≤ ∑ k : Fin 3, qIntegral u k := by
    rw [← hLHS_val, ← hRHS_val]
    exact mul_le_mul_of_nonneg_left hint_le hc_pos.le
  rw [hQ_eq]
  have hp_eq : 1 - T = p s₀ := by dsimp only [T]; ring
  rw [hp_eq]
  dsimp only [x, w, y, T, p] at hmain ⊢
  linarith

/-! ## Exact Integer Certificate for Eq `(7)` and `C_1 > 0.4986`: 19 Intervals, Degree-24 Horner Sums in the Squared Arguments -/

def certScale : ℕ := 10 ^ 10
def certDeg : ℕ := 24
def certDen : ℕ := 1280

def cfNat (n : ℕ) : ℕ :=
  (certScale * 8 * 10 ^ 13 * poch2 5 n) /
    (31415926535898 * 2 ^ n * Nat.factorial n * (2 * n + 1) ^ 2 * (2 * n + 3) ^ 2)

def cfdNat (n : ℕ) : ℕ := (2 * n + 1) * cfNat n

def cj1Nat (n : ℕ) : ℕ :=
  (certScale * 8 * 10 ^ 13 * poch2 9 n) /
    (31415926535898 * 2 ^ n * Nat.factorial n * (2 * n + 3) ^ 2 * (2 * n + 5) ^ 2)

def cj2Nat (n : ℕ) : ℕ :=
  (certScale * 8 * 10 ^ 13 * poch2 9 n) /
    (31415926535898 * 2 ^ n * Nat.factorial n * (2 * n + 5) ^ 2 * (2 * n + 7) ^ 2)

lemma cfNat_le_exact (n : ℕ) :
    (cfNat n : ℝ) / (certScale : ℝ) ≤ cConst * isoCoeff n := by
  have hpi := pi_bounds_d13.2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hdiv : ((cfNat n : ℝ)) ≤
      ((certScale * 8 * 10 ^ 13 * poch2 5 n : ℕ) : ℝ) /
      ((31415926535898 * 2 ^ n * Nat.factorial n * (2 * n + 1) ^ 2 * (2 * n + 3) ^ 2 : ℕ) : ℝ) := by
    exact Nat.cast_div_le
  have hpoch := poch2_cast 5 n
  have h52 : ((5 : ℕ) : ℝ) / 2 = (5 / 2 : ℝ) := by norm_num
  rw [h52] at hpoch
  have hmu := pochhammer_half_div_five_halves n
  have hiso : isoCoeff n =
      (pochhammer (5 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
        (9 / ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) ^ 2)) := by
    unfold isoCoeff
    have h5 := (pochhammer_pos (a := (5 / 2 : ℝ)) (by norm_num) n).ne'
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have hsq : (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2 =
        9 / ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) ^ 2) := by
      rw [hmu, div_pow, mul_pow]; norm_num
    rw [← hsq]; field_simp [h5, hfac]
  have hS_pos : (0 : ℝ) < (certScale : ℝ) := by unfold certScale; positivity
  have hden_pos : (0 : ℝ) < (31415926535898 : ℝ) * (2 : ℝ) ^ n * (Nat.factorial n : ℝ) *
      (2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) ^ 2 := by
    have : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  have hcast : ((cfNat n : ℝ) / (certScale : ℝ)) ≤
      (8 * 10 ^ 13 / 31415926535898 : ℝ) *
        (pochhammer (5 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
        (1 / ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) ^ 2)) := by
    calc (cfNat n : ℝ) / (certScale : ℝ)
        ≤ (((certScale * 8 * 10 ^ 13 * poch2 5 n : ℕ) : ℝ) /
            ((31415926535898 * 2 ^ n * Nat.factorial n * (2 * n + 1) ^ 2 * (2 * n + 3) ^ 2 : ℕ) : ℝ)) /
            (certScale : ℝ) := div_le_div_of_nonneg_right hdiv hS_pos.le
      _ = (8 * 10 ^ 13 / 31415926535898 : ℝ) *
            (((poch2 5 n : ℝ) / (2 : ℝ) ^ n) / (Nat.factorial n : ℝ)) *
            (1 / ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) ^ 2)) := by
          push_cast; field_simp [hS_pos.ne', hden_pos.ne']; ring
      _ = _ := by rw [hpoch]
  have hc_ge : (8 * 10 ^ 13 / 31415926535898 : ℝ) ≤ 9 * cConst := by
    unfold cConst
    have h1 : 9 * (8 / (9 * Real.pi)) = 8 / Real.pi := by field_simp [hpi_pos.ne']
    rw [h1, div_le_div_iff₀ (by norm_num) hpi_pos]
    linarith
  rw [hiso]
  have hfac_nn : 0 ≤ (pochhammer (5 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
      (1 / ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) ^ 2)) := by
    have := pochhammer_pos (a := (5 / 2 : ℝ)) (by norm_num) n
    have : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  calc (cfNat n : ℝ) / (certScale : ℝ)
      ≤ (8 * 10 ^ 13 / 31415926535898 : ℝ) *
          ((pochhammer (5 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
            (1 / ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) ^ 2))) := by linarith
    _ ≤ (9 * cConst) * ((pochhammer (5 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          (1 / ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) ^ 2))) :=
        mul_le_mul_of_nonneg_right hc_ge hfac_nn
    _ = cConst * ((pochhammer (5 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          (9 / ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) ^ 2))) := by ring

lemma cj1Nat_le_exact (n : ℕ) :
    (cj1Nat n : ℝ) / (certScale : ℝ) ≤
      cConst * (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
        (pochhammer (1 / 2 : ℝ) (n + 1) / pochhammer (5 / 2 : ℝ) (n + 1)) ^ 2 := by
  have hpi := pi_bounds_d13.2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hdiv : ((cj1Nat n : ℝ)) ≤
      ((certScale * 8 * 10 ^ 13 * poch2 9 n : ℕ) : ℝ) /
      ((31415926535898 * 2 ^ n * Nat.factorial n * (2 * n + 3) ^ 2 * (2 * n + 5) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_div_le
  have hpoch := poch2_cast 9 n
  have h92 : ((9 : ℕ) : ℝ) / 2 = (9 / 2 : ℝ) := by norm_num
  rw [h92] at hpoch
  have hmu := pochhammer_half_div_five_halves (n + 1)
  have hS_pos : (0 : ℝ) < (certScale : ℝ) := by unfold certScale; positivity
  have hden_pos : (0 : ℝ) < (31415926535898 : ℝ) * (2 : ℝ) ^ n * (Nat.factorial n : ℝ) *
      (2 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 5) ^ 2 := by
    have : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  have hsq : (pochhammer (1 / 2 : ℝ) (n + 1) / pochhammer (5 / 2 : ℝ) (n + 1)) ^ 2 =
      9 / ((2 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 5) ^ 2) := by
    rw [hmu, div_pow, mul_pow]; push_cast; ring_nf
  have hc_ge : (8 * 10 ^ 13 / 31415926535898 : ℝ) ≤ 9 * cConst := by
    unfold cConst
    have h1 : 9 * (8 / (9 * Real.pi)) = 8 / Real.pi := by field_simp [hpi_pos.ne']
    rw [h1, div_le_div_iff₀ (by norm_num) hpi_pos]; linarith
  have hcast : (cj1Nat n : ℝ) / (certScale : ℝ) ≤
      (8 * 10 ^ 13 / 31415926535898 : ℝ) *
        ((pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          (1 / ((2 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 5) ^ 2))) := by
    calc (cj1Nat n : ℝ) / (certScale : ℝ)
        ≤ (((certScale * 8 * 10 ^ 13 * poch2 9 n : ℕ) : ℝ) /
            ((31415926535898 * 2 ^ n * Nat.factorial n * (2 * n + 3) ^ 2 * (2 * n + 5) ^ 2 : ℕ) : ℝ)) /
            (certScale : ℝ) := div_le_div_of_nonneg_right hdiv hS_pos.le
      _ = (8 * 10 ^ 13 / 31415926535898 : ℝ) *
            ((((poch2 9 n : ℝ) / (2 : ℝ) ^ n) / (Nat.factorial n : ℝ)) *
              (1 / ((2 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 5) ^ 2))) := by
          push_cast; field_simp [hS_pos.ne', hden_pos.ne']; ring
      _ = _ := by rw [hpoch]
  rw [hsq]
  have hfac_nn : 0 ≤ (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
      (1 / ((2 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 5) ^ 2)) := by
    have := pochhammer_pos (a := (9 / 2 : ℝ)) (by norm_num) n
    have : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  calc (cj1Nat n : ℝ) / (certScale : ℝ)
      ≤ (8 * 10 ^ 13 / 31415926535898 : ℝ) *
          ((pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
            (1 / ((2 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 5) ^ 2))) := hcast
    _ ≤ (9 * cConst) * ((pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          (1 / ((2 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 5) ^ 2))) :=
        mul_le_mul_of_nonneg_right hc_ge hfac_nn
    _ = _ := by ring

lemma cj2Nat_le_exact (n : ℕ) :
    (cj2Nat n : ℝ) / (certScale : ℝ) ≤
      cConst * (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
        (pochhammer (1 / 2 : ℝ) (n + 2) / pochhammer (5 / 2 : ℝ) (n + 2)) ^ 2 := by
  have hpi := pi_bounds_d13.2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hdiv : ((cj2Nat n : ℝ)) ≤
      ((certScale * 8 * 10 ^ 13 * poch2 9 n : ℕ) : ℝ) /
      ((31415926535898 * 2 ^ n * Nat.factorial n * (2 * n + 5) ^ 2 * (2 * n + 7) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_div_le
  have hpoch := poch2_cast 9 n
  have h92 : ((9 : ℕ) : ℝ) / 2 = (9 / 2 : ℝ) := by norm_num
  rw [h92] at hpoch
  have hmu := pochhammer_half_div_five_halves (n + 2)
  have hS_pos : (0 : ℝ) < (certScale : ℝ) := by unfold certScale; positivity
  have hden_pos : (0 : ℝ) < (31415926535898 : ℝ) * (2 : ℝ) ^ n * (Nat.factorial n : ℝ) *
      (2 * (n : ℝ) + 5) ^ 2 * (2 * (n : ℝ) + 7) ^ 2 := by
    have : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  have hsq : (pochhammer (1 / 2 : ℝ) (n + 2) / pochhammer (5 / 2 : ℝ) (n + 2)) ^ 2 =
      9 / ((2 * (n : ℝ) + 5) ^ 2 * (2 * (n : ℝ) + 7) ^ 2) := by
    rw [hmu, div_pow, mul_pow]; push_cast; ring_nf
  have hc_ge : (8 * 10 ^ 13 / 31415926535898 : ℝ) ≤ 9 * cConst := by
    unfold cConst
    have h1 : 9 * (8 / (9 * Real.pi)) = 8 / Real.pi := by field_simp [hpi_pos.ne']
    rw [h1, div_le_div_iff₀ (by norm_num) hpi_pos]; linarith
  have hcast : (cj2Nat n : ℝ) / (certScale : ℝ) ≤
      (8 * 10 ^ 13 / 31415926535898 : ℝ) *
        ((pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          (1 / ((2 * (n : ℝ) + 5) ^ 2 * (2 * (n : ℝ) + 7) ^ 2))) := by
    calc (cj2Nat n : ℝ) / (certScale : ℝ)
        ≤ (((certScale * 8 * 10 ^ 13 * poch2 9 n : ℕ) : ℝ) /
            ((31415926535898 * 2 ^ n * Nat.factorial n * (2 * n + 5) ^ 2 * (2 * n + 7) ^ 2 : ℕ) : ℝ)) /
            (certScale : ℝ) := div_le_div_of_nonneg_right hdiv hS_pos.le
      _ = (8 * 10 ^ 13 / 31415926535898 : ℝ) *
            ((((poch2 9 n : ℝ) / (2 : ℝ) ^ n) / (Nat.factorial n : ℝ)) *
              (1 / ((2 * (n : ℝ) + 5) ^ 2 * (2 * (n : ℝ) + 7) ^ 2))) := by
          push_cast; field_simp [hS_pos.ne', hden_pos.ne']; ring
      _ = _ := by rw [hpoch]
  rw [hsq]
  have hfac_nn : 0 ≤ (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
      (1 / ((2 * (n : ℝ) + 5) ^ 2 * (2 * (n : ℝ) + 7) ^ 2)) := by
    have := pochhammer_pos (a := (9 / 2 : ℝ)) (by norm_num) n
    have : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  calc (cj2Nat n : ℝ) / (certScale : ℝ)
      ≤ (8 * 10 ^ 13 / 31415926535898 : ℝ) *
          ((pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
            (1 / ((2 * (n : ℝ) + 5) ^ 2 * (2 * (n : ℝ) + 7) ^ 2))) := hcast
    _ ≤ (9 * cConst) * ((pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          (1 / ((2 * (n : ℝ) + 5) ^ 2 * (2 * (n : ℝ) + 7) ^ 2))) :=
        mul_le_mul_of_nonneg_right hc_ge hfac_nn
    _ = _ := by ring

/-- Pure-`Nat` downward Horner evaluator `hornerFloorFrom c num den start m ≤ ∑_{k < m} c(start+k) (num/den)^k`. -/
def hornerFloorFrom (c : ℕ → ℕ) (num den : ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => c start + (hornerFloorFrom c num den (start + 1) m * num) / den

/-- Pure-`Nat` upward Horner evaluator `hornerCeilFrom c num den start m ≥ ∑_{k < m} c(start+k) (num/den)^k`. -/
def hornerCeilFrom (c : ℕ → ℕ) (num den : ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => c start + (hornerCeilFrom c num den (start + 1) m * num + den - 1) / den

lemma hornerFloorFrom_le (c : ℕ → ℕ) (num den : ℕ) (hden : 0 < den) (m start : ℕ) :
    (hornerFloorFrom c num den start m : ℝ) ≤
      ∑ k ∈ Finset.range m, (c (start + k) : ℝ) * ((num : ℝ) / (den : ℝ)) ^ k := by
  induction m generalizing start with
  | zero => simp [hornerFloorFrom]
  | succ m ih =>
    rw [hornerFloorFrom, Finset.sum_range_succ', Nat.cast_add, add_zero, pow_zero, mul_one, add_comm]
    have hdiv : (((hornerFloorFrom c num den (start + 1) m * num) / den : ℕ) : ℝ) ≤
        (hornerFloorFrom c num den (start + 1) m : ℝ) * ((num : ℝ) / (den : ℝ)) := by
      have h1 : (((hornerFloorFrom c num den (start + 1) m * num) / den : ℕ) : ℝ) ≤
          ((hornerFloorFrom c num den (start + 1) m * num : ℕ) : ℝ) / (den : ℝ) := Nat.cast_div_le
      push_cast at h1; linarith [show (hornerFloorFrom c num den (start + 1) m : ℝ) * (num : ℝ) / (den : ℝ) =
        (hornerFloorFrom c num den (start + 1) m : ℝ) * ((num : ℝ) / (den : ℝ)) by ring]
    have hih := mul_le_mul_of_nonneg_right (ih (start + 1)) (by positivity : 0 ≤ (num : ℝ) / (den : ℝ))
    rw [Finset.sum_mul] at hih
    have hsum_eq : ∑ k ∈ Finset.range m, (c (start + 1 + k) : ℝ) * ((num : ℝ) / (den : ℝ)) ^ k *
        ((num : ℝ) / (den : ℝ)) =
        ∑ k ∈ Finset.range m, (c (start + (k + 1)) : ℝ) * ((num : ℝ) / (den : ℝ)) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show start + 1 + k = start + (k + 1) by omega, pow_succ]; ring
    rw [hsum_eq] at hih
    linarith

lemma hornerCeilFrom_ge (c : ℕ → ℕ) (num den : ℕ) (hden : 0 < den) (m start : ℕ) :
    ∑ k ∈ Finset.range m, (c (start + k) : ℝ) * ((num : ℝ) / (den : ℝ)) ^ k ≤
      (hornerCeilFrom c num den start m : ℝ) := by
  induction m generalizing start with
  | zero => simp [hornerCeilFrom]
  | succ m ih =>
    rw [hornerCeilFrom, Finset.sum_range_succ', Nat.cast_add, add_zero, pow_zero, mul_one, add_comm]
    have hdiv : (hornerCeilFrom c num den (start + 1) m : ℝ) * ((num : ℝ) / (den : ℝ)) ≤
        (((hornerCeilFrom c num den (start + 1) m * num + den - 1) / den : ℕ) : ℝ) := by
      have hnat : hornerCeilFrom c num den (start + 1) m * num ≤
          ((hornerCeilFrom c num den (start + 1) m * num + den - 1) / den) * den := by
        have hq := Nat.div_add_mod (hornerCeilFrom c num den (start + 1) m * num + den - 1) den
        have hmod := Nat.mod_lt (hornerCeilFrom c num den (start + 1) m * num + den - 1) hden
        rw [mul_comm den] at hq
        omega
      have hreal : (hornerCeilFrom c num den (start + 1) m : ℝ) * (num : ℝ) ≤
          (((hornerCeilFrom c num den (start + 1) m * num + den - 1) / den : ℕ) : ℝ) * (den : ℝ) := by
        exact_mod_cast hnat
      have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
      rw [mul_div_assoc', div_le_iff₀ hden_pos]; exact hreal
    have hih := mul_le_mul_of_nonneg_right (ih (start + 1)) (by positivity : 0 ≤ (num : ℝ) / (den : ℝ))
    rw [Finset.sum_mul] at hih
    have hsum_eq : ∑ k ∈ Finset.range m, (c (start + 1 + k) : ℝ) * ((num : ℝ) / (den : ℝ)) ^ k *
        ((num : ℝ) / (den : ℝ)) =
        ∑ k ∈ Finset.range m, (c (start + (k + 1)) : ℝ) * ((num : ℝ) / (den : ℝ)) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show start + 1 + k = start + (k + 1) by omega, pow_succ]; ring
    rw [hsum_eq] at hih
    linarith

/-- Elementary convexity of `t ↦ t ^ k` on `[0, ∞)` (zero calculus imports):
    `u ^ k ≥ v ^ k + k * v ^ (k - 1) * (u - v)` for `k ≥ 1`, `u, v ≥ 0`. -/
lemma pow_ge_tangent_nonneg {k : ℕ} (hk : 1 ≤ k) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    v ^ k + (k : ℝ) * v ^ (k - 1) * (u - v) ≤ u ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hgeom : u ^ (m + 1) - v ^ (m + 1) = (u - v) * ∑ i ∈ Finset.range (m + 1), u ^ i * v ^ (m - i) := by
    induction m with
    | zero => rw [zero_add, Finset.sum_range_one]; simp
    | succ r ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add]
      have hrew : ∑ i ∈ Finset.range (r + 1), u ^ i * v ^ (r + 1 - i) =
          v * ∑ i ∈ Finset.range (r + 1), u ^ i * v ^ (r - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show r + 1 - i = (r - i) + 1 by omega, pow_succ]; ring
      rw [hrew, ← mul_assoc, mul_comm (u - v) v, mul_assoc, ← ih]; ring
  have hdiff : u ^ (m + 1) - v ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * v ^ m * (u - v) =
      (u - v) * ∑ i ∈ Finset.range (m + 1), (u ^ i * v ^ (m - i) - v ^ m) := by
    rw [hgeom, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hnn : 0 ≤ (u - v) * ∑ i ∈ Finset.range (m + 1), (u ^ i * v ^ (m - i) - v ^ m) := by
    rcases le_total v u with hvu | huv
    · refine mul_nonneg (sub_nonneg.mpr hvu) (Finset.sum_nonneg fun i hi => ?_)
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : v ^ i ≤ u ^ i := pow_le_pow_left₀ hv hvu i
      have h2 : v ^ i * v ^ (m - i) = v ^ m := by rw [← pow_add, Nat.add_sub_of_le him]
      rw [← h2]; exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right h1 (pow_nonneg hv _))
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huv) (Finset.sum_nonpos fun i hi => ?_)
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : u ^ i ≤ v ^ i := pow_le_pow_left₀ hu huv i
      have h2 : v ^ i * v ^ (m - i) = v ^ m := by rw [← pow_add, Nat.add_sub_of_le him]
      rw [← h2]; exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right h1 (pow_nonneg hv _))
  linarith

/-- `fPolyLo` is `x` times a degree-24 polynomial in `x²` and minorizes `fIso` on `[0, 1]`
    (`fPolyLo_le_fIso`). The next definitions are `Gtilde` and `GtildeDeriv`. -/
noncomputable def fPolyLo (x : ℝ) : ℝ :=
  x * ∑ n ∈ Finset.range (certDeg + 1), ((cfNat n : ℝ) / (certScale : ℝ)) * x ^ (2 * n)

noncomputable def Gtilde (T : ℝ) : ℝ :=
  (1 + 3 * fPolyLo (1 - 4 * T / 3)) / 4 - B1 * (1 - T)

noncomputable def GtildeDeriv (T : ℝ) : ℝ :=
  B1 - ∑ n ∈ Finset.range (certDeg + 1), ((cfdNat n : ℝ) / (certScale : ℝ)) * (1 - 4 * T / 3) ^ (2 * n)

lemma fPolyLo_le_fIso {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fPolyLo x ≤ fIso x := by
  unfold fPolyLo fIso
  have hterm : ∀ n : ℕ, ((cfNat n : ℝ) / (certScale : ℝ)) * x ^ (2 * n) ≤
      cConst * fSeriesTerm x n := fun n => by
    rw [fSeriesTerm_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cfNat_le_exact n) (pow_nonneg hx0 _)
  have hsum_le : ∑ n ∈ Finset.range (certDeg + 1), ((cfNat n : ℝ) / (certScale : ℝ)) * x ^ (2 * n) ≤
      cConst * ∑' n : ℕ, fSeriesTerm x n := by
    calc ∑ n ∈ Finset.range (certDeg + 1), ((cfNat n : ℝ) / (certScale : ℝ)) * x ^ (2 * n)
        ≤ ∑ n ∈ Finset.range (certDeg + 1), cConst * fSeriesTerm x n :=
          Finset.sum_le_sum fun n _ => hterm n
      _ = cConst * ∑ n ∈ Finset.range (certDeg + 1), fSeriesTerm x n := (Finset.mul_sum _ _ _).symm
      _ ≤ cConst * ∑' n : ℕ, fSeriesTerm x n := by
          refine mul_le_mul_of_nonneg_left ?_ (by unfold cConst; have := Real.pi_pos; positivity)
          exact (summable_fSeriesTerm (by rw [abs_of_nonneg hx0]; exact hx1)).sum_le_tsum
            (Finset.range (certDeg + 1)) (fun n _ => by
              rw [fSeriesTerm_eq]; exact mul_nonneg (isoCoeff_pos n).le (pow_nonneg hx0 _))
  have hmul := mul_le_mul_of_nonneg_left hsum_le hx0
  linarith

lemma Gtilde_tangent_le {T b : ℝ} (_hT0 : 0 ≤ T) (hT1 : T ≤ 1 / 2) (_hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    Gtilde b + GtildeDeriv b * (T - b) ≤ Gtilde T := by
  unfold Gtilde GtildeDeriv fPolyLo
  set u := 1 - 4 * T / 3
  set v := 1 - 4 * b / 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have huv : u - v = -(4 / 3 : ℝ) * (T - b) := by dsimp only [u, v]; ring
  have hsum : ∑ n ∈ Finset.range (certDeg + 1), ((cfNat n : ℝ) / (certScale : ℝ)) *
      (v ^ (2 * n + 1) + ((2 * n + 1 : ℕ) : ℝ) * v ^ (2 * n) * (u - v)) ≤
      ∑ n ∈ Finset.range (certDeg + 1), ((cfNat n : ℝ) / (certScale : ℝ)) * u ^ (2 * n + 1) := by
    refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa [Nat.add_sub_cancel] using pow_ge_tangent_nonneg (k := 2 * n + 1) (by omega) hu hv
  have hl : u * ∑ n ∈ Finset.range (certDeg + 1), ((cfNat n : ℝ) / (certScale : ℝ)) * u ^ (2 * n) =
      ∑ n ∈ Finset.range (certDeg + 1), ((cfNat n : ℝ) / (certScale : ℝ)) * u ^ (2 * n + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by rw [pow_succ]; ring
  have hr : v * ∑ n ∈ Finset.range (certDeg + 1), ((cfNat n : ℝ) / (certScale : ℝ)) * v ^ (2 * n) =
      ∑ n ∈ Finset.range (certDeg + 1), ((cfNat n : ℝ) / (certScale : ℝ)) * v ^ (2 * n + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by rw [pow_succ]; ring
  have hlin : ∑ n ∈ Finset.range (certDeg + 1), ((cfNat n : ℝ) / (certScale : ℝ)) *
      (v ^ (2 * n + 1) + ((2 * n + 1 : ℕ) : ℝ) * v ^ (2 * n) * (u - v)) =
      (∑ n ∈ Finset.range (certDeg + 1), ((cfNat n : ℝ) / (certScale : ℝ)) * v ^ (2 * n + 1)) -
      (4 / 3 : ℝ) * (T - b) * ∑ n ∈ Finset.range (certDeg + 1),
        ((cfdNat n : ℝ) / (certScale : ℝ)) * v ^ (2 * n) := by
    rw [huv, Finset.mul_sum]
    have hsplit : ∀ n : ℕ, ((cfNat n : ℝ) / (certScale : ℝ)) *
        (v ^ (2 * n + 1) + ((2 * n + 1 : ℕ) : ℝ) * v ^ (2 * n) * (-(4 / 3 : ℝ) * (T - b))) =
        ((cfNat n : ℝ) / (certScale : ℝ)) * v ^ (2 * n + 1) -
        (4 / 3 : ℝ) * (T - b) * (((cfdNat n : ℝ) / (certScale : ℝ)) * v ^ (2 * n)) := fun n => by
      unfold cfdNat; push_cast; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
  rw [hl, hr]; rw [hlin] at hsum; linarith

/-- Certificate check at `T = 1/4`: `Gtilde(1/4) > 0.025` and `GtildeDeriv(1/4) > 0`. -/
lemma Gtilde_at_quarter :
    (25 / 1000 : ℝ) < Gtilde (1 / 4) ∧ (0 : ℝ) < GtildeDeriv (1 / 4) := by
  have h1 : 594 * certScale < 3000 * ((hornerFloorFrom cfNat 4 9 0 (certDeg + 1) * 2) / 3) := by
    decide
  have h2 : 1000 * hornerCeilFrom cfdNat 4 9 0 (certDeg + 1) < 498 * certScale := by
    decide
  have hS : (0 : ℝ) < (certScale : ℝ) := by unfold certScale; positivity
  have hf_lo : (((hornerFloorFrom cfNat 4 9 0 (certDeg + 1) * 2) / 3 : ℕ) : ℝ) / (certScale : ℝ) ≤
      fPolyLo (2 / 3) := by
    unfold fPolyLo
    have hfl := hornerFloorFrom_le cfNat 4 9 (by norm_num) (certDeg + 1) 0
    have hdiv : (((hornerFloorFrom cfNat 4 9 0 (certDeg + 1) * 2) / 3 : ℕ) : ℝ) ≤
        (hornerFloorFrom cfNat 4 9 0 (certDeg + 1) : ℝ) * (2 / 3 : ℝ) := by
      have h : (((hornerFloorFrom cfNat 4 9 0 (certDeg + 1) * 2) / 3 : ℕ) : ℝ) ≤
          ((hornerFloorFrom cfNat 4 9 0 (certDeg + 1) * 2 : ℕ) : ℝ) / 3 := Nat.cast_div_le
      push_cast at h; linarith
    have hsum_eq : ∑ n ∈ Finset.range (certDeg + 1), ((cfNat n : ℝ) / (certScale : ℝ)) * (2 / 3 : ℝ) ^ (2 * n) =
        (∑ n ∈ Finset.range (certDeg + 1), (cfNat n : ℝ) * ((4 : ℝ) / 9) ^ n) / (certScale : ℝ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [pow_mul]; norm_num; ring
    rw [hsum_eq]
    have hfl' : (hornerFloorFrom cfNat 4 9 0 (certDeg + 1) : ℝ) ≤
        ∑ n ∈ Finset.range (certDeg + 1), (cfNat n : ℝ) * ((4 : ℝ) / 9) ^ n := by
      simpa using hfl
    have hstep := mul_le_mul_of_nonneg_right hfl' (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hle2 : (((hornerFloorFrom cfNat 4 9 0 (certDeg + 1) * 2) / 3 : ℕ) : ℝ) ≤
        (2 / 3 : ℝ) * ∑ n ∈ Finset.range (certDeg + 1), (cfNat n : ℝ) * ((4 : ℝ) / 9) ^ n := by linarith
    calc _ ≤ ((2 / 3 : ℝ) * ∑ n ∈ Finset.range (certDeg + 1), (cfNat n : ℝ) * ((4 : ℝ) / 9) ^ n) /
            (certScale : ℝ) := div_le_div_of_nonneg_right hle2 hS.le
      _ = _ := by ring
  have hfd_hi : ∑ n ∈ Finset.range (certDeg + 1), ((cfdNat n : ℝ) / (certScale : ℝ)) * (2 / 3 : ℝ) ^ (2 * n) ≤
      ((hornerCeilFrom cfdNat 4 9 0 (certDeg + 1) : ℕ) : ℝ) / (certScale : ℝ) := by
    have hcl := hornerCeilFrom_ge cfdNat 4 9 (by norm_num) (certDeg + 1) 0
    have hsum_eq : ∑ n ∈ Finset.range (certDeg + 1), ((cfdNat n : ℝ) / (certScale : ℝ)) * (2 / 3 : ℝ) ^ (2 * n) =
        (∑ n ∈ Finset.range (certDeg + 1), (cfdNat n : ℝ) * ((4 : ℝ) / 9) ^ n) / (certScale : ℝ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [pow_mul]; norm_num; ring
    rw [hsum_eq]
    have hcl' : ∑ n ∈ Finset.range (certDeg + 1), (cfdNat n : ℝ) * ((4 : ℝ) / 9) ^ n ≤
        (hornerCeilFrom cfdNat 4 9 0 (certDeg + 1) : ℝ) := by simpa using hcl
    exact div_le_div_of_nonneg_right hcl' hS.le
  have h1r : (594 : ℝ) * (certScale : ℝ) <
      3000 * (((hornerFloorFrom cfNat 4 9 0 (certDeg + 1) * 2) / 3 : ℕ) : ℝ) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr h1
    push_cast at h; exact h
  have h1d : (594 / 3000 : ℝ) <
      (((hornerFloorFrom cfNat 4 9 0 (certDeg + 1) * 2) / 3 : ℕ) : ℝ) / (certScale : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) hS]; linarith
  have h2r : (1000 : ℝ) * (hornerCeilFrom cfdNat 4 9 0 (certDeg + 1) : ℝ) <
      498 * (certScale : ℝ) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr h2
    push_cast at h; exact h
  have h2d : ((hornerCeilFrom cfdNat 4 9 0 (certDeg + 1) : ℕ) : ℝ) / (certScale : ℝ) <
      (498 / 1000 : ℝ) := by
    rw [div_lt_div_iff₀ hS (by norm_num)]; linarith
  have h14 : (1 - 4 * (1 / 4 : ℝ) / 3) = 2 / 3 := by norm_num
  constructor
  · unfold Gtilde B1; rw [h14]; linarith
  · unfold GtildeDeriv B1; rw [h14]; linarith

/-- For all `T ∈ [1/4, 1/2]`, `G(T) > 0.025`. -/
lemma G_gt_quarter_on_upper {T : ℝ} (hT1 : 1 / 4 ≤ T) (hT2 : T ≤ 1 / 2) :
    (25 / 1000 : ℝ) < (1 + 3 * fIso (1 - 4 * T / 3)) / 4 - B1 * (1 - T) := by
  have ht := Gtilde_tangent_le (T := T) (b := 1 / 4) (by linarith) hT2 (by norm_num) (by norm_num)
  have hq := Gtilde_at_quarter
  have hG_ge : Gtilde T ≤ (1 + 3 * fIso (1 - 4 * T / 3)) / 4 - B1 * (1 - T) := by
    unfold Gtilde
    have hf := fPolyLo_le_fIso (x := 1 - 4 * T / 3) (by linarith) (by linarith)
    linarith
  nlinarith

/-- Computable exact `QPair` (`ℤ × ℕ`) verifier for a single subinterval `[pa / 1280, pb / 1280] ⊆ [0, 1/4]`. -/
def checkCertInterval (pa pb : ℕ) : Bool :=
  let a := qFrac pa certDen
  let b := qFrac pb certDen
  let one := qOfNat 1
  let zero := qOfNat 0
  let eps := qSub b a
  let xn : ℕ := 3 * certDen - 4 * pb
  let xd : ℕ := 3 * certDen
  let f_b : ℕ := (hornerFloorFrom cfNat (xn * xn) (xd * xd) 0 (certDeg + 1) * xn) / xd
  let fd_b : ℕ := hornerFloorFrom cfdNat (xn * xn) (xd * xd) 0 (certDeg + 1)
  let G_b_lo := qSub (qAdd (qFrac 1 4) (qFrac (3 * f_b) (4 * certScale)))
    (qMul (qFrac 498 1000) (qSub one b))
  let Gp_b_hi := qSub (qFrac 498 1000) (qFrac fd_b certScale)
  let Gp_pos := if qLe zero Gp_b_hi then Gp_b_hi else zero
  let G_lo := qSub G_b_lo (qMul eps Gp_pos)
  let ok_C1 : Bool := qLt (qMul (qFrac 6 10000) (qSub one a)) G_lo
  let Mb := qSub (qFrac 1 6) (qMul (qFrac 216 1000) b)
  let wn : ℕ := certDen - 2 * pb
  let wd : ℕ := certDen
  let j1 : ℕ := hornerFloorFrom cj1Nat (wn * wn) (wd * wd) 0 (certDeg + 1)
  let j2 : ℕ := hornerFloorFrom cj2Nat (wn * wn) (wd * wd) 0 (certDeg + 1)
  let wq := qFrac wn wd
  let wq3 := qMul (qMul wq wq) wq
  let J_lo := qAdd (qMul (qMul (qFrac 9 2) wq) (qFrac j1 certScale))
    (qMul (qMul (qFrac 5 2) wq3) (qFrac j2 certScale))
  let a0 := qFrac 74 1000
  let b1 := if pb ≤ 128 then qFrac 168 1000 else zero
  let z0 := qMul b (qSub one b)
  let t1 := qSub a0 (qMul b1 z0)
  let R0 := qMul z0 (qMul t1 t1)
  let Rp0 := qMul t1 (qSub a0 (qMul (qOfNat 3) (qMul b1 z0)))
  let A := qMul (qMul (qFrac 3 2) Mb) J_lo
  let B := qMul Rp0 (qSub one a)
  let K0 := qSub (qMul Mb G_lo)
    (qAdd (qSub R0 (qMul Rp0 z0)) (qMul B (qMul b (qFrac 1 3))))
  let umax := qMul (qFrac 2 3) b
  let ok_Rp : Bool := qLe zero Rp0
  let ok_A : Bool := qLt zero A
  let ok_K0 : Bool := qLt zero K0
  let ok_quad : Bool :=
    qLt (qMul B B) (qMul (qOfNat 4) (qMul A K0)) ||
    (qLe (qMul (qOfNat 2) (qMul A umax)) B &&
      qLt zero (qAdd (qSub (qMul (qMul A umax) umax) (qMul B umax)) K0))
  ok_C1 && ok_Rp && ok_A && ok_K0 && ok_quad

/-- The 19 adaptive intervals covering `[0, 1/4]` with common denominator `1280`. -/
def certIntervals : List (ℕ × ℕ) :=
  [(0, 32), (32, 36), (36, 38), (38, 40), (40, 42), (42, 43), (43, 44), (44, 46), (46, 48),
   (48, 50), (50, 52), (52, 56), (56, 64), (64, 80), (80, 96), (96, 128), (128, 176), (176, 224),
   (224, 320)]

lemma certIntervals_all_ok : certIntervals.all (fun p => checkCertInterval p.1 p.2) = true := by
  decide

set_option maxHeartbeats 600000 in
/-- For natural endpoints `pa ≤ pb ≤ 320`, a successful `checkCertInterval pa pb` gives
    `G(T) > 0.0006 (1 - T)` and the polynomial version of Eq `(7)` for
    `T ∈ [pa/1280, pb/1280]` and `y ∈ [T/3, T]`. The cubic correction is used when `pb ≤ 128`. -/
lemma cert_interval_sound {pa pb : ℕ} (hpa : pa ≤ pb) (hpb : pb ≤ 320)
    (hok : checkCertInterval pa pb = true)
    {T : ℝ} (hT_lo : (pa : ℝ) / (certDen : ℝ) ≤ T) (hT_hi : T ≤ (pb : ℝ) / (certDen : ℝ)) :
    let G_T := (1 + 3 * fIso (1 - 4 * T / 3)) / 4 - B1 * (1 - T)
    let M_T := 1 / 6 - (216 / 1000 : ℝ) * T
    let b1 : ℝ := if pb ≤ 128 then 168 / 1000 else 0
    (6 / 10000 : ℝ) * (1 - T) < G_T ∧
    ∀ y : ℝ, T / 3 ≤ y → y ≤ T →
      ((1 - T) * y) * (74 / 1000 - b1 * ((1 - T) * y)) ^ 2 <
        M_T * (G_T + (3 / 2 : ℝ) * JPolyExact (certDeg + 1) (1 - 2 * T) * (y - T / 3) ^ 2) := by
  dsimp only
  -- Bind all `QPair` intermediate expressions identically to `checkCertInterval`
  let qa := qFrac pa certDen
  let qb := qFrac pb certDen
  let qone := qOfNat 1
  let qzero := qOfNat 0
  let qeps := qSub qb qa
  let xn : ℕ := 3 * certDen - 4 * pb
  let xd : ℕ := 3 * certDen
  let f_b : ℕ := (hornerFloorFrom cfNat (xn * xn) (xd * xd) 0 (certDeg + 1) * xn) / xd
  let fd_b : ℕ := hornerFloorFrom cfdNat (xn * xn) (xd * xd) 0 (certDeg + 1)
  let qG_b_lo := qSub (qAdd (qFrac 1 4) (qFrac (3 * f_b) (4 * certScale)))
    (qMul (qFrac 498 1000) (qSub qone qb))
  let qGp_b_hi := qSub (qFrac 498 1000) (qFrac fd_b certScale)
  let qGp_pos := if qLe qzero qGp_b_hi then qGp_b_hi else qzero
  let qG_lo := qSub qG_b_lo (qMul qeps qGp_pos)
  let qMb := qSub (qFrac 1 6) (qMul (qFrac 216 1000) qb)
  let wn : ℕ := certDen - 2 * pb
  let wd : ℕ := certDen
  let j1 : ℕ := hornerFloorFrom cj1Nat (wn * wn) (wd * wd) 0 (certDeg + 1)
  let j2 : ℕ := hornerFloorFrom cj2Nat (wn * wn) (wd * wd) 0 (certDeg + 1)
  let qwq := qFrac wn wd
  let qwq3 := qMul (qMul qwq qwq) qwq
  let qJ_lo := qAdd (qMul (qMul (qFrac 9 2) qwq) (qFrac j1 certScale))
    (qMul (qMul (qFrac 5 2) qwq3) (qFrac j2 certScale))
  let qa0 := qFrac 74 1000
  let qb1 := if pb ≤ 128 then qFrac 168 1000 else qzero
  let qz0 := qMul qb (qSub qone qb)
  let qt1 := qSub qa0 (qMul qb1 qz0)
  let qR0 := qMul qz0 (qMul qt1 qt1)
  let qRp0 := qMul qt1 (qSub qa0 (qMul (qOfNat 3) (qMul qb1 qz0)))
  let qA := qMul (qMul (qFrac 3 2) qMb) qJ_lo
  let qB := qMul qRp0 (qSub qone qa)
  let qK0 := qSub (qMul qMb qG_lo)
    (qAdd (qSub qR0 (qMul qRp0 qz0)) (qMul qB (qMul qb (qFrac 1 3))))
  let qumax := qMul (qFrac 2 3) qb
  have hok' :
      qLt (qMul (qFrac 6 10000) (qSub qone qa)) qG_lo = true ∧
      qLe qzero qRp0 = true ∧
      qLt qzero qA = true ∧
      qLt qzero qK0 = true ∧
      (qLt (qMul qB qB) (qMul (qOfNat 4) (qMul qA qK0)) = true ∨
        (qLe (qMul (qOfNat 2) (qMul qA qumax)) qB = true ∧
          qLt qzero (qAdd (qSub (qMul (qMul qA qumax) qumax) (qMul qB qumax)) qK0) = true)) := by
    unfold checkCertInterval at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    exact ⟨hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩
  obtain ⟨hok_C1, hok_Rp, hok_A, hok_K0, hok_quad⟩ := hok'
  have hD_pos : 0 < certDen := by unfold certDen; omega
  have hS_nat : 0 < certScale := by unfold certScale; positivity
  have hS_pos : (0 : ℝ) < (certScale : ℝ) := by exact_mod_cast hS_nat
  have h4S_nat : 0 < 4 * certScale := by omega
  set a : ℝ := (pa : ℝ) / (certDen : ℝ)
  set b : ℝ := (pb : ℝ) / (certDen : ℝ)
  set eps : ℝ := b - a
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have hab : a ≤ b := by
    dsimp only [a, b]; exact div_le_div_of_nonneg_right (by exact_mod_cast hpa) (by exact_mod_cast hD_pos.le)
  have hb14 : b ≤ 1 / 4 := by
    dsimp only [b, certDen]
    have : (pb : ℝ) ≤ 320 := by exact_mod_cast hpb
    linarith
  have hT0 : 0 ≤ T := le_trans ha0 hT_lo
  have hT14 : T ≤ 1 / 4 := le_trans hT_hi hb14
  -- Evaluate `qVal` for each `QPair`
  have hv_a : qVal qa = a := by dsimp only [qa, a]; rw [qVal_frac _ hD_pos]; simp only [Int.cast_natCast]
  have hv_b : qVal qb = b := by dsimp only [qb, b]; rw [qVal_frac _ hD_pos]; simp only [Int.cast_natCast]
  have hv_one : qVal qone = 1 := by simp [qone, qVal_ofNat]
  have hv_zero : qVal qzero = 0 := by simp [qzero, qVal_ofNat]
  have hv_eps : qVal qeps = eps := by dsimp only [qeps, eps]; rw [qVal_sub, hv_b, hv_a]
  have hxn_cast : (xn : ℝ) / (xd : ℝ) = 1 - 4 * b / 3 := by
    have h4 : 4 * pb ≤ 3 * certDen := by unfold certDen; omega
    dsimp only [xn, xd, b]; rw [Nat.cast_sub h4]; push_cast; unfold certDen; ring
  have hwn_cast : (wn : ℝ) / (wd : ℝ) = 1 - 2 * b := by
    have h2 : 2 * pb ≤ certDen := by unfold certDen; omega
    dsimp only [wn, wd, b]; rw [Nat.cast_sub h2]; push_cast; unfold certDen; ring
  set G_b_lo : ℝ := 1 / 4 + 3 * (f_b : ℝ) / (4 * (certScale : ℝ)) - (498 / 1000 : ℝ) * (1 - b)
  set Gp_b_hi : ℝ := (498 / 1000 : ℝ) - (fd_b : ℝ) / (certScale : ℝ)
  set G_lo : ℝ := G_b_lo - eps * (if 0 ≤ Gp_b_hi then Gp_b_hi else 0)
  have hv_Gb : qVal qG_b_lo = G_b_lo := by
    dsimp only [qG_b_lo, G_b_lo]
    rw [qVal_sub, qVal_add, qVal_mul, qVal_sub, qVal_frac _ (by omega), qVal_frac _ h4S_nat,
      qVal_frac _ (by omega), hv_one, hv_b]
    push_cast; ring
  have hv_Gpb : qVal qGp_b_hi = Gp_b_hi := by
    dsimp only [qGp_b_hi, Gp_b_hi]
    rw [qVal_sub, qVal_frac _ (by omega), qVal_frac _ hS_nat]
    push_cast; ring
  have hv_Gp_pos : qVal qGp_pos = if 0 ≤ Gp_b_hi then Gp_b_hi else 0 := by
    dsimp only [qGp_pos]
    by_cases h : qLe qzero qGp_b_hi = true
    · have hr : 0 ≤ Gp_b_hi := by
        have := qLe_sound h; rwa [hv_zero, hv_Gpb] at this
      simp only [h, ↓reduceIte, hr, hv_Gpb]
    · have hfalse : qLe qzero qGp_b_hi = false := Bool.eq_false_iff.mpr h
      have hnot : ¬(0 ≤ Gp_b_hi) := by
        intro hr
        have hlt : ¬(qzero.1 * ((qGp_b_hi.2 + 1 : ℕ) : ℤ) ≤ qGp_b_hi.1 * ((qzero.2 + 1 : ℕ) : ℤ)) := by
          unfold qLe at hfalse; exact of_decide_eq_false hfalse
        have hle' : (qzero.1 : ℝ) / ((qzero.2 + 1 : ℕ) : ℝ) ≤ (qGp_b_hi.1 : ℝ) / ((qGp_b_hi.2 + 1 : ℕ) : ℝ) := by
          change qVal qzero ≤ qVal qGp_b_hi; rw [hv_zero, hv_Gpb]; exact hr
        have hp1 : (0 : ℝ) < ((qzero.2 + 1 : ℕ) : ℝ) := by positivity
        have hp2 : (0 : ℝ) < ((qGp_b_hi.2 + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hp1 hp2] at hle'
        have hint : qzero.1 * ((qGp_b_hi.2 + 1 : ℕ) : ℤ) ≤ qGp_b_hi.1 * ((qzero.2 + 1 : ℕ) : ℤ) := by
          exact_mod_cast hle'
        exact hlt hint
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hnot, hv_zero]
  have hv_G_lo : qVal qG_lo = G_lo := by
    dsimp only [qG_lo, G_lo]; rw [qVal_sub, qVal_mul, hv_Gb, hv_eps, hv_Gp_pos]
  -- Connect Horner bounds to `fPolyLo`, `Gtilde`, `GtildeDeriv`
  have hfb_le : (f_b : ℝ) / (certScale : ℝ) ≤ fPolyLo (1 - 4 * b / 3) := by
    unfold fPolyLo; rw [← hxn_cast]
    have hxd : 0 < xd := by dsimp only [xd, certDen]; omega
    have hfl := hornerFloorFrom_le cfNat (xn * xn) (xd * xd) (by positivity) (certDeg + 1) 0
    have hdiv : (f_b : ℝ) ≤ (hornerFloorFrom cfNat (xn * xn) (xd * xd) 0 (certDeg + 1) : ℝ) *
        ((xn : ℝ) / (xd : ℝ)) := by
      have h : (f_b : ℝ) ≤ ((hornerFloorFrom cfNat (xn * xn) (xd * xd) 0 (certDeg + 1) * xn : ℕ) : ℝ) / (xd : ℝ) :=
        Nat.cast_div_le
      push_cast at h; linarith [show (hornerFloorFrom cfNat (xn * xn) (xd * xd) 0 (certDeg + 1) : ℝ) * (xn : ℝ) / (xd : ℝ) =
        (hornerFloorFrom cfNat (xn * xn) (xd * xd) 0 (certDeg + 1) : ℝ) * ((xn : ℝ) / (xd : ℝ)) by ring]
    have hsum_eq : ∑ n ∈ Finset.range (certDeg + 1),
        ((cfNat n : ℝ) / (certScale : ℝ)) * ((xn : ℝ) / (xd : ℝ)) ^ (2 * n) =
        (∑ n ∈ Finset.range (certDeg + 1), (cfNat n : ℝ) * (((xn * xn : ℕ) : ℝ) / ((xd * xd : ℕ) : ℝ)) ^ n) /
          (certScale : ℝ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [pow_mul]; push_cast; ring
    rw [hsum_eq]
    have hfl' : (hornerFloorFrom cfNat (xn * xn) (xd * xd) 0 (certDeg + 1) : ℝ) ≤
        ∑ n ∈ Finset.range (certDeg + 1), (cfNat n : ℝ) * (((xn * xn : ℕ) : ℝ) / ((xd * xd : ℕ) : ℝ)) ^ n := by
      simpa using hfl
    have hle := mul_le_mul_of_nonneg_right hfl' (by positivity : 0 ≤ (xn : ℝ) / (xd : ℝ))
    calc (f_b : ℝ) / (certScale : ℝ)
        ≤ (((xn : ℝ) / (xd : ℝ)) * ∑ n ∈ Finset.range (certDeg + 1),
            (cfNat n : ℝ) * (((xn * xn : ℕ) : ℝ) / ((xd * xd : ℕ) : ℝ)) ^ n) / (certScale : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hS_pos.le
      _ = _ := by ring
  have hfdb_le : (fd_b : ℝ) / (certScale : ℝ) ≤
      ∑ n ∈ Finset.range (certDeg + 1), ((cfdNat n : ℝ) / (certScale : ℝ)) * (1 - 4 * b / 3) ^ (2 * n) := by
    rw [← hxn_cast]
    have hxd : 0 < xd := by dsimp only [xd, certDen]; omega
    have hfl := hornerFloorFrom_le cfdNat (xn * xn) (xd * xd) (by positivity) (certDeg + 1) 0
    have hsum_eq : ∑ n ∈ Finset.range (certDeg + 1),
        ((cfdNat n : ℝ) / (certScale : ℝ)) * ((xn : ℝ) / (xd : ℝ)) ^ (2 * n) =
        (∑ n ∈ Finset.range (certDeg + 1), (cfdNat n : ℝ) * (((xn * xn : ℕ) : ℝ) / ((xd * xd : ℕ) : ℝ)) ^ n) /
          (certScale : ℝ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [pow_mul]; push_cast; ring
    rw [hsum_eq]
    exact div_le_div_of_nonneg_right (by simpa using hfl) hS_pos.le
  have hG_lo_le : G_lo ≤ (1 + 3 * fIso (1 - 4 * T / 3)) / 4 - B1 * (1 - T) := by
    have htan := Gtilde_tangent_le (T := T) (b := b) hT0 (by linarith) (le_trans ha0 hab) (by linarith)
    have hGb : G_b_lo ≤ Gtilde b := by
      unfold Gtilde B1; dsimp only [G_b_lo]
      have h34 : 3 * (f_b : ℝ) / (4 * (certScale : ℝ)) = (3 / 4 : ℝ) * ((f_b : ℝ) / (certScale : ℝ)) := by ring
      linarith
    have hGpb : GtildeDeriv b ≤ Gp_b_hi := by unfold GtildeDeriv B1; dsimp only [Gp_b_hi]; linarith
    have hmax : GtildeDeriv b * (T - b) ≥ -eps * (if 0 ≤ Gp_b_hi then Gp_b_hi else 0) := by
      have hbT : 0 ≤ b - T := sub_nonneg.mpr hT_hi
      have hbT_le : b - T ≤ eps := by dsimp only [eps]; linarith
      have hterm : GtildeDeriv b * (T - b) = -(b - T) * GtildeDeriv b := by ring
      rw [hterm]
      split_ifs with hpos
      · have h1 : (b - T) * GtildeDeriv b ≤ (b - T) * Gp_b_hi := mul_le_mul_of_nonneg_left hGpb hbT
        have h2 : (b - T) * Gp_b_hi ≤ eps * Gp_b_hi := mul_le_mul_of_nonneg_right hbT_le hpos
        linarith
      · push Not at hpos
        have h1 : GtildeDeriv b ≤ 0 := le_trans hGpb hpos.le
        have h2 : (b - T) * GtildeDeriv b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbT h1
        linarith
    have hf_le := fPolyLo_le_fIso (x := 1 - 4 * T / 3) (by linarith) (by linarith)
    have hGT_le : Gtilde T ≤ (1 + 3 * fIso (1 - 4 * T / 3)) / 4 - B1 * (1 - T) := by
      unfold Gtilde; linarith
    dsimp only [G_lo]; linarith
  have hC1_r : (6 / 10000 : ℝ) * (1 - a) < G_lo := by
    have h := qLt_sound hok_C1
    rw [qVal_mul, qVal_sub, qVal_frac _ (by omega), hv_one, hv_a, hv_G_lo] at h
    push_cast at h; exact h
  refine ⟨by linarith, fun y hy_lo hy_hi => ?_⟩
  -- Now prove Eq `(7)` on `[a, b]`
  set Mb : ℝ := 1 / 6 - (216 / 1000 : ℝ) * b
  have hMb_pos : 0 < Mb := by dsimp only [Mb]; linarith
  have hM_ge : Mb ≤ 1 / 6 - (216 / 1000 : ℝ) * T := by dsimp only [Mb]; linarith
  set wb : ℝ := 1 - 2 * b
  have hwb0 : 0 ≤ wb := by dsimp only [wb]; linarith
  have hwb_le_wT : wb ≤ 1 - 2 * T := by dsimp only [wb]; linarith
  set J_lo : ℝ := (9 / 2 : ℝ) * wb * ((j1 : ℝ) / (certScale : ℝ)) +
    (5 / 2 : ℝ) * wb ^ 3 * ((j2 : ℝ) / (certScale : ℝ))
  have hv_Mb : qVal qMb = Mb := by
    dsimp only [qMb, Mb]; rw [qVal_sub, qVal_mul, qVal_frac _ (by omega), qVal_frac _ (by omega), hv_b]
    push_cast; ring
  have hv_wq : qVal qwq = wb := by
    dsimp only [qwq, wb]; rw [qVal_frac _ hD_pos]; simp only [Int.cast_natCast]; exact hwn_cast
  have hv_J_lo : qVal qJ_lo = J_lo := by
    dsimp only [qJ_lo, qwq3, J_lo]
    rw [qVal_add, qVal_mul, qVal_mul, qVal_mul, qVal_mul, qVal_mul, qVal_mul,
      hv_wq, qVal_frac 9 (by omega), qVal_frac 5 (by omega),
      qVal_frac (j1 : ℤ) hS_nat, qVal_frac (j2 : ℤ) hS_nat]
    push_cast; ring
  have hJ_le : J_lo ≤ JPolyExact (certDeg + 1) (1 - 2 * T) := by
    have hJ_mono : JPolyExact (certDeg + 1) wb ≤ JPolyExact (certDeg + 1) (1 - 2 * T) := by
      unfold JPolyExact
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_)
        (by unfold cConst; have := Real.pi_pos; positivity)
      have hp_nn : 0 ≤ pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ) :=
        div_nonneg (pochhammer_pos (by norm_num) n).le (by exact_mod_cast (Nat.factorial_pos n).le)
      have h1m2T_nn : 0 ≤ 1 - 2 * T := by linarith
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hp_nn)
        (pow_le_pow_left₀ hwb0 hwb_le_wT (2 * n)) (pow_nonneg hwb0 _) (by positivity)
      have h1 : (9 / 2 : ℝ) * wb * (pochhammer (1 / 2 : ℝ) (n + 1) / pochhammer (5 / 2 : ℝ) (n + 1)) ^ 2 ≤
          (9 / 2 : ℝ) * (1 - 2 * T) * (pochhammer (1 / 2 : ℝ) (n + 1) / pochhammer (5 / 2 : ℝ) (n + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwb_le_wT (by norm_num)) (sq_nonneg _)
      have h2 : (5 / 2 : ℝ) * wb ^ 3 * (pochhammer (1 / 2 : ℝ) (n + 2) / pochhammer (5 / 2 : ℝ) (n + 2)) ^ 2 ≤
          (5 / 2 : ℝ) * (1 - 2 * T) ^ 3 * (pochhammer (1 / 2 : ℝ) (n + 2) / pochhammer (5 / 2 : ℝ) (n + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hwb0 hwb_le_wT 3) (by norm_num))
          (sq_nonneg _)
      linarith
    refine le_trans ?_ hJ_mono
    have hwd : 0 < wd := hD_pos
    have hj1_le := hornerFloorFrom_le cj1Nat (wn * wn) (wd * wd) (by positivity) (certDeg + 1) 0
    have hj2_le := hornerFloorFrom_le cj2Nat (wn * wn) (wd * wd) (by positivity) (certDeg + 1) 0
    have hj1_r : (j1 : ℝ) / (certScale : ℝ) ≤ ∑ n ∈ Finset.range (certDeg + 1),
        cConst * (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          (pochhammer (1 / 2 : ℝ) (n + 1) / pochhammer (5 / 2 : ℝ) (n + 1)) ^ 2 * wb ^ (2 * n) := by
      have h1 : (j1 : ℝ) / (certScale : ℝ) ≤ ∑ n ∈ Finset.range (certDeg + 1),
          ((cj1Nat n : ℝ) / (certScale : ℝ)) * wb ^ (2 * n) := by
        rw [← hwn_cast]
        have hsum_eq : ∑ n ∈ Finset.range (certDeg + 1),
            ((cj1Nat n : ℝ) / (certScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) ^ (2 * n) =
            (∑ n ∈ Finset.range (certDeg + 1), (cj1Nat n : ℝ) * (((wn * wn : ℕ) : ℝ) / ((wd * wd : ℕ) : ℝ)) ^ n) /
              (certScale : ℝ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n _ => ?_; rw [pow_mul]; push_cast; ring
        rw [hsum_eq]; exact div_le_div_of_nonneg_right (by simpa using hj1_le) hS_pos.le
      exact le_trans h1 (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (cj1Nat_le_exact n) (pow_nonneg hwb0 _))
    have hj2_r : (j2 : ℝ) / (certScale : ℝ) ≤ ∑ n ∈ Finset.range (certDeg + 1),
        cConst * (pochhammer (9 / 2 : ℝ) n / (Nat.factorial n : ℝ)) *
          (pochhammer (1 / 2 : ℝ) (n + 2) / pochhammer (5 / 2 : ℝ) (n + 2)) ^ 2 * wb ^ (2 * n) := by
      have h1 : (j2 : ℝ) / (certScale : ℝ) ≤ ∑ n ∈ Finset.range (certDeg + 1),
          ((cj2Nat n : ℝ) / (certScale : ℝ)) * wb ^ (2 * n) := by
        rw [← hwn_cast]
        have hsum_eq : ∑ n ∈ Finset.range (certDeg + 1),
            ((cj2Nat n : ℝ) / (certScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) ^ (2 * n) =
            (∑ n ∈ Finset.range (certDeg + 1), (cj2Nat n : ℝ) * (((wn * wn : ℕ) : ℝ) / ((wd * wd : ℕ) : ℝ)) ^ n) /
              (certScale : ℝ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n _ => ?_; rw [pow_mul]; push_cast; ring
        rw [hsum_eq]; exact div_le_div_of_nonneg_right (by simpa using hj2_le) hS_pos.le
      exact le_trans h1 (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (cj2Nat_le_exact n) (pow_nonneg hwb0 _))
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left hj1_r (by positivity : 0 ≤ (9 / 2 : ℝ) * wb))
      (mul_le_mul_of_nonneg_left hj2_r (by positivity : 0 ≤ (5 / 2 : ℝ) * wb ^ 3))
    refine le_trans hcomb (le_of_eq ?_)
    unfold JPolyExact
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  -- Concave tangent upper bound on `R_cub(z) = z * (a0 - b1 z)²`
  set a0 : ℝ := 74 / 1000
  set b1 : ℝ := if pb ≤ 128 then 168 / 1000 else 0
  set z0 : ℝ := b * (1 - b)
  set R0 : ℝ := z0 * (a0 - b1 * z0) ^ 2
  set Rp0 : ℝ := (a0 - b1 * z0) * (a0 - 3 * b1 * z0)
  have hv_a0 : qVal qa0 = a0 := by dsimp only [qa0, a0]; rw [qVal_frac _ (by omega)]; norm_num
  have hv_b1 : qVal qb1 = b1 := by
    dsimp only [qb1, b1]; split_ifs
    · rw [qVal_frac _ (by omega)]; norm_num
    · exact hv_zero
  have hv_z0 : qVal qz0 = z0 := by dsimp only [qz0, z0]; rw [qVal_mul, qVal_sub, hv_one, hv_b]
  have hv_t1 : qVal qt1 = a0 - b1 * z0 := by dsimp only [qt1]; rw [qVal_sub, qVal_mul, hv_a0, hv_b1, hv_z0]
  have hv_R0 : qVal qR0 = R0 := by
    dsimp only [qR0, R0]
    rw [qVal_mul qz0 (qMul qt1 qt1), qVal_mul qt1 qt1, hv_z0, hv_t1]; ring
  have hv_Rp0 : qVal qRp0 = Rp0 := by
    dsimp only [qRp0, Rp0]
    rw [qVal_mul qt1 _, hv_t1, qVal_sub qa0 _, qVal_mul (qOfNat 3) _, qVal_mul qb1 qz0,
      qVal_ofNat 3, hv_a0, hv_b1, hv_z0]
    push_cast; ring
  have hRp0_nn : 0 ≤ Rp0 := by have := qLe_sound hok_Rp; rwa [hv_zero, hv_Rp0] at this
  set z := (1 - T) * y
  have hR_le_tan : z * (a0 - b1 * z) ^ 2 ≤ R0 + Rp0 * ((1 - a) * y - z0) := by
    have hconc : z * (a0 - b1 * z) ^ 2 ≤ R0 + Rp0 * (z - z0) := by
      have hid : R0 + Rp0 * (z - z0) - z * (a0 - b1 * z) ^ 2 =
          b1 * (z - z0) ^ 2 * (2 * a0 - b1 * (z + 2 * z0)) := by dsimp only [R0, Rp0]; ring
      have hnn : 0 ≤ b1 * (z - z0) ^ 2 * (2 * a0 - b1 * (z + 2 * z0)) := by
        dsimp only [b1]
        split_ifs with hle
        · have hb10 : b ≤ 1 / 10 := by
            dsimp only [b, certDen]
            have : (pb : ℝ) ≤ 128 := by exact_mod_cast hle
            linarith
          have hz0_le : z0 ≤ 1 / 10 := by
            dsimp only [z0]
            have h1 : b * (1 - b) ≤ b * 1 := mul_le_mul_of_nonneg_left (by linarith) (le_trans ha0 hab)
            linarith
          have hz_le : z ≤ 1 / 10 := by
            dsimp only [z]
            have h1 : (1 - T) * y ≤ 1 * T := mul_le_mul (by linarith) hy_hi (by linarith) zero_le_one
            linarith
          have h2a : 0 ≤ 2 * a0 - (168 / 1000 : ℝ) * (z + 2 * z0) := by dsimp only [a0]; linarith
          exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h2a
        · simp
      linarith
    have hz_le_ay : z ≤ (1 - a) * y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hRp_step : Rp0 * (z - z0) ≤ Rp0 * ((1 - a) * y - z0) :=
      mul_le_mul_of_nonneg_left (by linarith) hRp0_nn
    linarith
  -- Quadratic lower bound on `u = max 0 (y - b / 3) ∈ [0, 2b / 3]`
  set u := max (0 : ℝ) (y - b / 3)
  set A : ℝ := (3 / 2 : ℝ) * Mb * J_lo
  set B : ℝ := Rp0 * (1 - a)
  set K0 : ℝ := Mb * G_lo - (R0 - Rp0 * z0 + Rp0 * (1 - a) * (b / 3))
  set umax : ℝ := (2 / 3 : ℝ) * b
  have hv_A : qVal qA = A := by
    dsimp only [qA, A]
    rw [qVal_mul (qMul (qFrac 3 2) qMb) qJ_lo, qVal_mul (qFrac 3 2) qMb,
      qVal_frac 3 (by omega), hv_Mb, hv_J_lo]
    push_cast; ring
  have hv_B : qVal qB = B := by
    dsimp only [qB, B]
    rw [qVal_mul qRp0 (qSub qone qa), qVal_sub qone qa, hv_Rp0, hv_one, hv_a]
  have hv_K0 : qVal qK0 = K0 := by
    dsimp only [qK0, K0]
    rw [qVal_sub (qMul qMb qG_lo) _, qVal_mul qMb qG_lo, hv_Mb, hv_G_lo,
      qVal_add (qSub qR0 _) _, qVal_sub qR0 _, hv_R0, qVal_mul qRp0 qz0, hv_Rp0, hv_z0,
      qVal_mul qB _, hv_B, qVal_mul qb _, hv_b, qVal_frac 1 (by omega)]
    dsimp only [B]; push_cast; ring
  have hv_umax : qVal qumax = umax := by
    dsimp only [qumax, umax]
    rw [qVal_mul (qFrac 2 3) qb, qVal_frac 2 (by omega), hv_b]
    push_cast; ring
  have hu0 : 0 ≤ u := le_max_left _ _
  have hu_le : u ≤ umax := by
    dsimp only [u, umax]; exact max_le (by linarith) (by linarith)
  have hy_le_u : y ≤ b / 3 + u := by
    dsimp only [u]; linarith [le_max_right (0 : ℝ) (y - b / 3)]
  have hu_le_dev : u ≤ y - T / 3 := by
    dsimp only [u]; exact max_le (by linarith) (by linarith)
  have hA_pos : 0 < A := by have := qLt_sound hok_A; rwa [hv_zero, hv_A] at this
  have hK0_pos : 0 < K0 := by have := qLt_sound hok_K0; rwa [hv_zero, hv_K0] at this
  have hquad_pos : 0 < A * u ^ 2 - B * u + K0 := by
    rcases hok_quad with hdisc | ⟨hslope, hend⟩
    · have hdisc_r : B * B < 4 * A * K0 := by
        have h := qLt_sound hdisc
        rw [qVal_mul qB qB, hv_B, qVal_mul (qOfNat 4) _, qVal_ofNat 4, qVal_mul qA qK0, hv_A, hv_K0] at h
        push_cast at h; linarith
      have hsq : 4 * A * (A * u ^ 2 - B * u + K0) = (2 * A * u - B) ^ 2 + (4 * A * K0 - B * B) := by ring
      have h4A : 0 < 4 * A := by linarith
      have hpos : 0 < 4 * A * (A * u ^ 2 - B * u + K0) := by
        rw [hsq]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr hdisc_r)
      exact pos_of_mul_pos_right hpos h4A.le
    · have hslope_r : 2 * A * umax ≤ B := by
        have h := qLe_sound hslope
        rw [qVal_mul (qOfNat 2) _, qVal_ofNat 2, qVal_mul qA qumax, hv_A, hv_umax, hv_B] at h
        push_cast at h; linarith
      have hend_r : 0 < A * umax * umax - B * umax + K0 := by
        have h := qLt_sound hend
        rw [qVal_add (qSub _ _) qK0, hv_K0, qVal_sub _ (qMul qB qumax),
          qVal_mul (qMul qA qumax) qumax, qVal_mul qA qumax, qVal_mul qB qumax,
          hv_zero, hv_A, hv_umax, hv_B] at h
        exact h
      have hdiff : (A * u ^ 2 - B * u + K0) - (A * umax * umax - B * umax + K0) =
          (umax - u) * (B - A * (u + umax)) := by ring
      have hAu : A * (u + umax) ≤ 2 * A * umax := by
        have := mul_le_mul_of_nonneg_left (show u + umax ≤ 2 * umax by linarith) hA_pos.le
        linarith
      have hnonneg : 0 ≤ (umax - u) * (B - A * (u + umax)) :=
        mul_nonneg (sub_nonneg.mpr hu_le) (sub_nonneg.mpr (le_trans hAu hslope_r))
      exact lt_of_lt_of_le hend_r (sub_nonneg.mp (hdiff ▸ hnonneg))
  -- Assemble LHS > RHS
  have hB_nn : 0 ≤ B := mul_nonneg hRp0_nn (by linarith)
  have hJ_nn : 0 ≤ J_lo := by dsimp only [J_lo]; positivity
  clear qa qb qone qzero qeps qG_b_lo qGp_b_hi qGp_pos qG_lo qMb qwq qwq3 qJ_lo
    qa0 qb1 qz0 qt1 qR0 qRp0 qA qB qK0 qumax hok_C1 hok_Rp hok_A hok_K0 hok_quad
    hv_a hv_b hv_one hv_zero hv_eps hv_Gb hv_Gpb hv_Gp_pos hv_G_lo hv_Mb hv_wq hv_J_lo
    hv_a0 hv_b1 hv_z0 hv_t1 hv_R0 hv_Rp0 hv_A hv_B hv_K0 hv_umax hfb_le hfdb_le hxn_cast hwn_cast
  have hRHS_ub : z * (a0 - b1 * z) ^ 2 ≤ (R0 - Rp0 * z0 + Rp0 * (1 - a) * (b / 3)) + B * u := by
    have h1 : Rp0 * (1 - a) * y ≤ Rp0 * (1 - a) * (b / 3 + u) := mul_le_mul_of_nonneg_left hy_le_u hB_nn
    calc z * (a0 - b1 * z) ^ 2
        ≤ R0 + Rp0 * ((1 - a) * y - z0) := hR_le_tan
      _ = R0 - Rp0 * z0 + Rp0 * (1 - a) * y := by ring
      _ ≤ R0 - Rp0 * z0 + Rp0 * (1 - a) * (b / 3 + u) := by linarith [h1]
      _ = (R0 - Rp0 * z0 + Rp0 * (1 - a) * (b / 3)) + B * u := by dsimp only [B]; ring
  have hLHS_lb : Mb * G_lo + A * u ^ 2 ≤
      (1 / 6 - (216 / 1000 : ℝ) * T) *
        (((1 + 3 * fIso (1 - 4 * T / 3)) / 4 - B1 * (1 - T)) +
          (3 / 2 : ℝ) * JPolyExact (certDeg + 1) (1 - 2 * T) * (y - T / 3) ^ 2) := by
    have hG_pos : 0 < G_lo := lt_of_le_of_lt (by linarith) hC1_r
    have hM_nn : 0 ≤ 1 / 6 - (216 / 1000 : ℝ) * T := by linarith
    have h1 : Mb * G_lo ≤ (1 / 6 - (216 / 1000 : ℝ) * T) *
        ((1 + 3 * fIso (1 - 4 * T / 3)) / 4 - B1 * (1 - T)) :=
      mul_le_mul hM_ge hG_lo_le hG_pos.le hM_nn
    have h2 : A * u ^ 2 ≤ (1 / 6 - (216 / 1000 : ℝ) * T) *
        ((3 / 2 : ℝ) * JPolyExact (certDeg + 1) (1 - 2 * T) * (y - T / 3) ^ 2) := by
      dsimp only [A]
      have hu2 : u ^ 2 ≤ (y - T / 3) ^ 2 := pow_le_pow_left₀ hu0 hu_le_dev 2
      have hMJ : Mb * J_lo ≤ (1 / 6 - (216 / 1000 : ℝ) * T) * JPolyExact (certDeg + 1) (1 - 2 * T) :=
        mul_le_mul hM_ge hJ_le hJ_nn hM_nn
      have h32_nn : 0 ≤ (3 / 2 : ℝ) * ((1 / 6 - (216 / 1000 : ℝ) * T) * JPolyExact (certDeg + 1) (1 - 2 * T)) :=
        mul_nonneg (by norm_num) (mul_nonneg hM_nn (le_trans hJ_nn hJ_le))
      have h32 : (3 / 2 : ℝ) * (Mb * J_lo) * u ^ 2 ≤
          (3 / 2 : ℝ) * ((1 / 6 - (216 / 1000 : ℝ) * T) * JPolyExact (certDeg + 1) (1 - 2 * T)) *
            (y - T / 3) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMJ (by norm_num)) hu2 (sq_nonneg u) h32_nn
      linarith
    linarith
  dsimp only [K0] at hquad_pos
  linarith

/-- Coverage of `[0, 1/4]` by the 19 adaptive intervals. -/
lemma mem_certIntervals_of_Icc {T : ℝ} (hT0 : 0 ≤ T) (hT14 : T ≤ 1 / 4) :
    ∃ p ∈ certIntervals, p.1 ≤ p.2 ∧ p.2 ≤ 320 ∧
      (p.1 : ℝ) / (certDen : ℝ) ≤ T ∧ T ≤ (p.2 : ℝ) / (certDen : ℝ) := by
  have hstep : ∀ (x : ℝ), 0 ≤ x → x ≤ 320 →
      ∃ p ∈ certIntervals, p.1 ≤ p.2 ∧ p.2 ≤ 320 ∧ (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ) := by
    intro x hx0 hx320
    by_cases h1 : x ≤ 32
    · exact ⟨(0, 32), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h1⟩
    by_cases h2 : x ≤ 36
    · exact ⟨(32, 36), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h2⟩
    by_cases h3 : x ≤ 38
    · exact ⟨(36, 38), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h3⟩
    by_cases h4 : x ≤ 40
    · exact ⟨(38, 40), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h4⟩
    by_cases h5 : x ≤ 42
    · exact ⟨(40, 42), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h5⟩
    by_cases h6 : x ≤ 43
    · exact ⟨(42, 43), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h6⟩
    by_cases h7 : x ≤ 44
    · exact ⟨(43, 44), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h7⟩
    by_cases h8 : x ≤ 46
    · exact ⟨(44, 46), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h8⟩
    by_cases h9 : x ≤ 48
    · exact ⟨(46, 48), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h9⟩
    by_cases h10 : x ≤ 50
    · exact ⟨(48, 50), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h10⟩
    by_cases h11 : x ≤ 52
    · exact ⟨(50, 52), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h11⟩
    by_cases h12 : x ≤ 56
    · exact ⟨(52, 56), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h12⟩
    by_cases h13 : x ≤ 64
    · exact ⟨(56, 64), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h13⟩
    by_cases h14 : x ≤ 80
    · exact ⟨(64, 80), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h14⟩
    by_cases h15 : x ≤ 96
    · exact ⟨(80, 96), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h15⟩
    by_cases h16 : x ≤ 128
    · exact ⟨(96, 128), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h16⟩
    by_cases h17 : x ≤ 176
    · exact ⟨(128, 176), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h17⟩
    by_cases h18 : x ≤ 224
    · exact ⟨(176, 224), by simp [certIntervals], by omega, by omega, by norm_num; linarith, h18⟩
    exact ⟨(224, 320), by simp [certIntervals], by omega, by omega, by norm_num; linarith, hx320⟩
  obtain ⟨p, hpmem, h1, h2, hlo, hhi⟩ := hstep (T * (certDen : ℝ)) (by unfold certDen; positivity)
    (by unfold certDen; norm_num; linarith)
  have hd : (0 : ℝ) < (certDen : ℝ) := by unfold certDen; positivity
  exact ⟨p, hpmem, h1, h2, (div_le_iff₀ hd).mpr hlo, (le_div_iff₀ hd).mpr hhi⟩

/-- Master certificate consequence on `[0, 1/4]`: BOTH `G(T) > 0.0006 (1 - T)` AND Eq `(7)`. -/
lemma rankOne_cert_on_lower {T : ℝ} (hT0 : 0 ≤ T) (hT14 : T ≤ 1 / 4) :
    let G_T := (1 + 3 * fIso (1 - 4 * T / 3)) / 4 - B1 * (1 - T)
    let M_T := 1 / 6 - (216 / 1000 : ℝ) * T
    (6 / 10000 : ℝ) * (1 - T) < G_T ∧
    ∀ y : ℝ, T / 3 ≤ y → y ≤ T →
      (T ≤ 1 / 10 → ((1 - T) * y) * (74 / 1000 - (168 / 1000 : ℝ) * ((1 - T) * y)) ^ 2 <
        M_T * (G_T + (3 / 2 : ℝ) * JPolyExact (certDeg + 1) (1 - 2 * T) * (y - T / 3) ^ 2)) ∧
      (1 / 10 < T → ((1 - T) * y) * (74 / 1000 : ℝ) ^ 2 <
        M_T * (G_T + (3 / 2 : ℝ) * JPolyExact (certDeg + 1) (1 - 2 * T) * (y - T / 3) ^ 2)) := by
  dsimp only
  obtain ⟨⟨pa, pb⟩, hmem, hpa, hpb, hlo, hhi⟩ := mem_certIntervals_of_Icc hT0 hT14
  have hok : checkCertInterval pa pb = true := (List.all_eq_true.mp certIntervals_all_ok) (pa, pb) hmem
  obtain ⟨hC1, hEq7⟩ := cert_interval_sound hpa hpb hok hlo hhi
  refine ⟨hC1, fun y hy_lo hy_hi => ?_⟩
  have hbase := hEq7 y hy_lo hy_hi
  constructor
  · intro hT10
    by_cases hpb128 : pb ≤ 128
    · simpa [hpb128] using hbase
    · -- If `T ≤ 1/10` yet `pb > 128`, then since `128` is a grid point `pa ≥ 128`, so `T = 1/10`;
      -- even better, `(74/1000 - 168/1000 * z)² ≤ (74/1000)²` since `0 ≤ 168/1000 * z ≤ 74/1000`!
      simp only [hpb128, ↓reduceIte, zero_mul, sub_zero] at hbase
      have hz0 : 0 ≤ (1 - T) * y := mul_nonneg (by linarith) (by linarith)
      have hz10 : (1 - T) * y ≤ 1 / 10 := by nlinarith
      have hsq_le : (74 / 1000 - (168 / 1000 : ℝ) * ((1 - T) * y)) ^ 2 ≤ (74 / 1000 : ℝ) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsq_le hz0
      linarith
  · intro hTgt10
    have hpb_gt : ¬(pb ≤ 128) := by
      intro hle
      have hb10 : (pb : ℝ) / (certDen : ℝ) ≤ 1 / 10 := by
        unfold certDen
        have : (pb : ℝ) ≤ 128 := by exact_mod_cast hle
        linarith
      linarith
    simpa [hpb_gt] using hbase

/-! ## Main General Rank-1 PSD Theorem and Strictly Quadratic `C_1` Bounds -/

set_option maxHeartbeats 600000 in
/-- Main general rank-1 operator inequality (Section 3): for every valid diagonal-correlation
    two-qubit state `ρ = pauliState a b (diagonal t)`, `R_* - B_1 ρ` is positive semidefinite! -/
lemma rankOne_general_bell_psd {a b t : Fin 3 → ℝ}
    (hpsd : (pauliState a b (Matrix.diagonal t)).PosSemidef) :
    (pauliState (hIntegral (∑ k : Fin 3, (a k) ^ 2) • a)
      (hIntegral (∑ k : Fin 3, (b k) ^ 2) • b) (Matrix.diagonal (qIntegral t)) -
      (B1 : ℂ) • pauliState a b (Matrix.diagonal t)).PosSemidef := by
  -- Transform into the phased Bell basis
  rw [bellU_posSemidef_iff] at hpsd ⊢
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    bellU_conj_pauliState_diag, bellU_conj_pauliState_diag]
  rw [bellU_conj_pauliState_diag] at hpsd
  let p : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * t k) / 4
  let Q : Fin 4 → ℝ := fun s => (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4
  let g : Fin 4 → ℝ := fun s => Q s - B1 * p s
  let XA : Fin 3 → ℝ := ![b 2 / 4, b 0 / 4, -b 1 / 4]
  let YA : Fin 3 → ℝ := ![a 2 / 4, a 0 / 4, a 1 / 4]
  let A : Matrix (Fin 4) (Fin 4) ℝ := skewFromXY XA YA
  let hr : ℝ := hIntegral (∑ k : Fin 3, (b k) ^ 2)
  let hl : ℝ := hIntegral (∑ k : Fin 3, (a k) ^ 2)
  let L : Matrix (Fin 4) (Fin 4) ℝ := skewFromXY ((hr - B1) • XA) ((hl - B1) • YA)
  have hA_sk : IsSkew4 A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, skewFromXY]
  have hL_sk : IsSkew4 L := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, skewFromXY]
  have hmat_eq :
      (Matrix.diagonal (fun s : Fin 4 => (Q s : ℂ)) +
        Complex.I • (skewFromXY ![((hr • b) 2) / 4, ((hr • b) 0) / 4, -((hr • b) 1) / 4]
          ![((hl • a) 2) / 4, ((hl • a) 0) / 4, ((hl • a) 1) / 4]).map Complex.ofReal) -
      (B1 : ℂ) • (Matrix.diagonal (fun s : Fin 4 => (p s : ℂ)) +
        Complex.I • A.map Complex.ofReal) =
      Matrix.diagonal (fun s : Fin 4 => (g s : ℂ)) + Complex.I • L.map Complex.ofReal := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, L, A, XA, YA, skewFromXY, Matrix.diagonal] <;> ring
  change (Matrix.diagonal (fun s : Fin 4 => (Q s : ℂ)) +
        Complex.I • (skewFromXY ![((hr • b) 2) / 4, ((hr • b) 0) / 4, -((hr • b) 1) / 4]
          ![((hl • a) 2) / 4, ((hl • a) 0) / 4, ((hl • a) 1) / 4]).map Complex.ofReal) -
      (B1 : ℂ) • (Matrix.diagonal (fun s : Fin 4 => (p s : ℂ)) +
        Complex.I • A.map Complex.ofReal) |>.PosSemidef
  rw [hmat_eq]
  have hp_nn : ∀ s : Fin 4, 0 ≤ p s := fun s => bell_psd_diag_nonneg hA_sk hpsd s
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
  -- Compute `skewX A`, `skewY A`, `skewX L`, `skewY L` and marginal lengths `r, l`
  have hXA_eq : skewX A = XA := by
    funext k; fin_cases k; all_goals (simp [skewX, A, skewFromXY]; try ring)
  have hYA_eq : skewY A = YA := by
    funext k; fin_cases k; all_goals (simp [skewY, A, skewFromXY]; try ring)
  have hXL_eq : skewX L = (hr - B1) • XA := by
    funext k; fin_cases k; all_goals (simp [skewX, L, skewFromXY]; try ring)
  have hYL_eq : skewY L = (hl - B1) • YA := by
    funext k; fin_cases k; all_goals (simp [skewY, L, skewFromXY]; try ring)
  set r := Real.sqrt (∑ k : Fin 3, (b k) ^ 2)
  set l := Real.sqrt (∑ k : Fin 3, (a k) ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hl_nn : 0 ≤ l := Real.sqrt_nonneg _
  have hXA_sq : ∑ k : Fin 3, (skewX A k) ^ 2 = (r / 4) ^ 2 := by
    rw [hXA_eq, div_pow]
    have hr2 : r ^ 2 = ∑ k : Fin 3, (b k) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hr2]; simp [XA, Fin.sum_univ_three]; ring
  have hYA_sq : ∑ k : Fin 3, (skewY A k) ^ 2 = (l / 4) ^ 2 := by
    rw [hYA_eq, div_pow]
    have hl2 : l ^ 2 = ∑ k : Fin 3, (a k) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hl2]; simp [YA, Fin.sum_univ_three]; ring
  have hnrmA_eq : Real.sqrt (∑ k : Fin 3, (skewX A k) ^ 2) +
      Real.sqrt (∑ k : Fin 3, (skewY A k) ^ 2) = (r + l) / 4 := by
    rw [hXA_sq, hYA_sq, Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]; ring
  have hnrmL_eq : Real.sqrt (∑ k : Fin 3, (skewX L k) ^ 2) +
      Real.sqrt (∑ k : Fin 3, (skewY L k) ^ 2) =
      (r * |B1 - hIntegral (r ^ 2)| + l * |B1 - hIntegral (l ^ 2)|) / 4 := by
    have hr2 : r ^ 2 = ∑ k : Fin 3, (b k) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hl2 : l ^ 2 = ∑ k : Fin 3, (a k) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 : ∑ k : Fin 3, (skewX L k) ^ 2 = ((hr - B1) * (r / 4)) ^ 2 := by
      rw [hXL_eq, mul_pow, div_pow, hr2]
      simp [XA, Fin.sum_univ_three]; ring
    have h2 : ∑ k : Fin 3, (skewY L k) ^ 2 = ((hl - B1) * (l / 4)) ^ 2 := by
      rw [hYL_eq, mul_pow, div_pow, hl2]
      simp [YA, Fin.sum_univ_three]; ring
    rw [h1, h2, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ r / 4), abs_of_nonneg (by linarith : 0 ≤ l / 4),
      abs_sub_comm hr B1, abs_sub_comm hl B1]
    dsimp only [hr, hl]; rw [← hr2, ← hl2]; ring
  -- Use `bell_psd_area_and_pfaffian_nonneg` with `M2 = 1/4` for `(r + l)/4 ≤ 1/2`, then
  -- `bell_psd_xy_normSq_le` for `r ≤ 1` and `l ≤ 1`
  have hpair_14 : ∀ i j : Fin 4, i ≠ j → p i * p j ≤ 1 / 4 := fun i j hij => by
    have hsum2 : p i + p j ≤ 1 := by
      rw [← hp_sum1]
      have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hp_nn k
      rwa [Finset.sum_pair hij] at hle
    nlinarith [sq_nonneg (p i - p j), hp_nn i, hp_nn j]
  have hnrmA_le_half : (r + l) / 4 ≤ 1 / 2 := by
    have hb := (bell_psd_area_and_pfaffian_nonneg hp_nn hpair_14 hA_sk hpsd).1
    rw [hnrmA_eq] at hb
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hrl_le1 : r ≤ 1 ∧ l ≤ 1 := by
    have hxy := bell_psd_xy_normSq_le hp_sum1 hpsd
    have hr_sq : (r / 4) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← hXA_sq, hXA_eq]; exact hxy.1
    have hl_sq : (l / 4) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← hYA_sq, hYA_eq]; exact hxy.2
    exact ⟨by nlinarith, by nlinarith⟩
  have h5 := skew_norm_eq5 hr_nn hrl_le1.1 hl_nn hrl_le1.2
  -- Case split on whether all Bell masses `p s ≤ 1/2` or some `p s₀ ≥ 1/2`
  by_cases hall : ∀ s : Fin 4, p s ≤ 1 / 2
  · have hg_gt : ∀ s : Fin 4, (58 / 1000 : ℝ) < g s := fun s =>
      (small_mass_gap_lower ht_abs s (hall s)).1
    refine bell_posSemidef_of_pair_products (fun s => by linarith [hg_gt s]) hL_sk fun i j _ => ?_
    rw [hnrmL_eq]
    have hL_nn : 0 ≤ (r * |B1 - hIntegral (r ^ 2)| + l * |B1 - hIntegral (l ^ 2)|) / 4 := by positivity
    nlinarith [h5.2, hg_gt i, hg_gt j]
  · push Not at hall
    obtain ⟨s₀, hs0_gt⟩ := hall
    set T := 1 - p s₀
    have hT_nn : 0 ≤ T := by
      have hsp := sum_fin4_split_otherBellRow s₀ p
      have hother_nn : 0 ≤ ∑ k : Fin 3, p (otherBellRow s₀ k) :=
        Finset.sum_nonneg fun k _ => hp_nn _
      dsimp only [T]; linarith
    have hT_lt_half : T < 1 / 2 := by dsimp only [T]; linarith
    -- Handle `T = 0` (`p s₀ = 1`, all other `p_j = 0`, so `A = 0` and `L = 0`)
    by_cases hT0 : T = 0
    · have hp_s0 : p s₀ = 1 := by dsimp only [T] at hT0; linarith
      have hp_other0 : ∀ s : Fin 4, s ≠ s₀ → p s = 0 := by
        intro s hs
        have hsp := sum_fin4_split_otherBellRow s₀ p
        have hsum0 : ∑ k : Fin 3, p (otherBellRow s₀ k) = 0 := by linarith
        have h0 : ∀ k : Fin 3, p (otherBellRow s₀ k) = 0 := fun k =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp_nn _)).mp hsum0 k (Finset.mem_univ k)
        obtain ⟨k, rfl⟩ := exists_otherBellRow_of_ne s₀ s hs; exact h0 k
      have hM0 : ∀ i j : Fin 4, i ≠ j → p i * p j ≤ 0 := fun i j hij => by
        by_cases hi : i = s₀
        · subst hi; rw [hp_other0 j hij.symm, mul_zero]
        · rw [hp_other0 i hi, zero_mul]
      have hnrmA0 : (r + l) / 4 = 0 := by
        have hb := (bell_psd_area_and_pfaffian_nonneg hp_nn hM0 hA_sk hpsd).1
        rw [hnrmA_eq, Real.sqrt_zero] at hb; linarith
      have hr0 : r = 0 := by linarith
      have hl0 : l = 0 := by linarith
      have hL0 : L = 0 := by
        have hL_frob := skew_frobenius_sq hL_sk
        have hX0 : ∑ k : Fin 3, (skewX L k) ^ 2 = 0 := by
          have h1 : ∑ k : Fin 3, (XA k) ^ 2 = 0 := by rw [← hXA_eq, hXA_sq, hr0]; norm_num
          have hXA_zero : ∀ k : Fin 3, XA k = 0 := fun k =>
            sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 k (Finset.mem_univ k))
          rw [hXL_eq]; simp [hXA_zero]
        have hY0 : ∑ k : Fin 3, (skewY L k) ^ 2 = 0 := by
          have h1 : ∑ k : Fin 3, (YA k) ^ 2 = 0 := by rw [← hYA_eq, hYA_sq, hl0]; norm_num
          have hYA_zero : ∀ k : Fin 3, YA k = 0 := fun k =>
            sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 k (Finset.mem_univ k))
          rw [hYL_eq]; simp [hYA_zero]
        rw [hX0, hY0, add_zero, mul_zero] at hL_frob
        ext i j
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).mp
          hL_frob i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hi j (Finset.mem_univ j))
      have ht_s0 : ∀ k : Fin 3, bellSign s₀ k * t k = 1 := by
        intro k
        have h := signed_coord_eq_bell_mass t s₀ k
        have hpk : p (otherBellRow s₀ k) = 0 := hp_other0 _ (otherBellRow_ne s₀ k)
        change bellSign s₀ k * t k = 1 - 2 * (1 - p s₀) + 2 * p (otherBellRow s₀ k) at h
        rw [hp_s0, hpk] at h; linarith
      have hg_pos : ∀ s : Fin 4, 0 < g s := by
        intro s
        by_cases hs : s = s₀
        · rw [hs]
          have hq : ∑ k : Fin 3, bellSign s₀ k * qIntegral t k = 1 := by
            have h1 : ∀ k : Fin 3, bellSign s₀ k * qIntegral t k = 1 / 3 := fun k => by
              rw [bellSign_mul_qIntegral]
              have hfun : (fun j => bellSign s₀ j * t j) = fun _ => (1 : ℝ) := funext ht_s0
              rw [hfun, qIntegral_iso zero_le_one le_rfl, fIso_one]
            simp [h1]
          dsimp only [g, Q]; rw [hq, hp_s0]; unfold B1; norm_num
        · have hps : p s ≤ 1 / 2 := by rw [hp_other0 s hs]; norm_num
          dsimp only [g, Q, p]
          linarith [(small_mass_gap_lower ht_abs s hps).1]
      refine bell_posSemidef_of_pair_products hg_pos hL_sk fun i j _ => ?_
      rw [hL0]
      have h0 : (Real.sqrt (∑ k : Fin 3, (skewX (0 : Matrix (Fin 4) (Fin 4) ℝ) k) ^ 2) +
          Real.sqrt (∑ k : Fin 3, (skewY (0 : Matrix (Fin 4) (Fin 4) ℝ) k) ^ 2)) ^ 2 = 0 := by
        simp [skewX, skewY, Fin.sum_univ_three]
      rw [h0]; exact mul_nonneg (hg_pos i).le (hg_pos j).le
    -- Main case: `0 < T < 1/2`
    have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
    have hs0_lt1 : p s₀ < 1 := by dsimp only [T] at hT_pos; linarith
    -- Pick `j₀ : Fin 3` maximizing `p (otherBellRow s₀ j)`
    have hex_max : ∃ j₀ : Fin 3, ∀ j : Fin 3, p (otherBellRow s₀ j) ≤ p (otherBellRow s₀ j₀) := by
      rcases le_total (p (otherBellRow s₀ 0)) (p (otherBellRow s₀ 1)) with h01 | h10
      · rcases le_total (p (otherBellRow s₀ 1)) (p (otherBellRow s₀ 2)) with h12 | h21
        · exact ⟨2, fun j => by fin_cases j; exact le_trans h01 h12; exact h12; exact le_rfl⟩
        · exact ⟨1, fun j => by fin_cases j; exact h01; exact le_rfl; exact h21⟩
      · rcases le_total (p (otherBellRow s₀ 0)) (p (otherBellRow s₀ 2)) with h02 | h20
        · exact ⟨2, fun j => by fin_cases j; exact h02; exact le_trans h10 h02; exact le_rfl⟩
        · exact ⟨0, fun j => by fin_cases j; exact le_rfl; exact h10; exact h20⟩
    obtain ⟨j₀, hj₀_max⟩ := hex_max
    set y := p (otherBellRow s₀ j₀)
    have hsum_other : ∑ k : Fin 3, p (otherBellRow s₀ k) = T := by
      have hsp := sum_fin4_split_otherBellRow s₀ p; dsimp only [T]; linarith
    have hy_lo : T / 3 ≤ y := by
      have h0 := hj₀_max 0; have h1 := hj₀_max 1; have h2 := hj₀_max 2
      simp only [Fin.sum_univ_three] at hsum_other; linarith
    have hy_hi : y ≤ T := by
      rw [← hsum_other]
      exact Finset.single_le_sum (fun k _ => hp_nn _) (Finset.mem_univ j₀)
    have hM_other : ∀ s : Fin 4, s ≠ s₀ →
        1 / 6 - (216 / 1000 : ℝ) * T ≤ g s ∧ (58 / 1000 : ℝ) < 1 / 6 - (216 / 1000 : ℝ) * T := by
      intro s hs
      obtain ⟨k, rfl⟩ := exists_otherBellRow_of_ne s₀ s hs
      exact smaller_mass_M_bound ht_abs hp_nn s₀ hs0_gt.le k
    -- Bound every pair product `p i * p j ≤ (1 - T) * y` for `i ≠ j`
    have hpair_T : ∀ i j : Fin 4, i ≠ j → p i * p j ≤ (1 - T) * y := by
      intro i j hij
      have hps0 : p s₀ = 1 - T := by dsimp only [T]; ring
      have hother_le_y : ∀ s : Fin 4, s ≠ s₀ → p s ≤ y := fun s hs => by
        obtain ⟨k, rfl⟩ := exists_otherBellRow_of_ne s₀ s hs; exact hj₀_max k
      by_cases hi : i = s₀
      · subst hi; rw [hps0]; exact mul_le_mul_of_nonneg_left (hother_le_y j hij.symm) (by linarith)
      · by_cases hj : j = s₀
        · subst hj; rw [hps0, mul_comm]; exact mul_le_mul_of_nonneg_left (hother_le_y i hi) (by linarith)
        · have hi_le : p i ≤ y := hother_le_y i hi
          have hj_le : p j ≤ 1 - T := by linarith [hother_le_y j hj]
          calc p i * p j ≤ y * (1 - T) := mul_le_mul hi_le hj_le (hp_nn j) (by linarith)
            _ = (1 - T) * y := mul_comm _ _
    have hnrmA_sq_le : ((r + l) / 4) ^ 2 ≤ (1 - T) * y := by
      have hb := (bell_psd_area_and_pfaffian_nonneg hp_nn hpair_T hA_sk hpsd).1
      rw [hnrmA_eq] at hb
      have hsq := pow_le_pow_left₀ (by positivity) hb 2
      rwa [Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))] at hsq
    have hjens := strengthened_jensen_eq6 (certDeg + 1) ht_abs hp_nn s₀ hs0_gt.le hs0_lt1 j₀
    change ((1 + 3 * fIso (1 - 4 * T / 3)) / 4 - B1 * (1 - T)) +
        (3 / 2 : ℝ) * JPolyExact (certDeg + 1) (1 - 2 * T) * (y - T / 3) ^ 2 ≤ g s₀ at hjens
    have hJ_nn : 0 ≤ JPolyExact (certDeg + 1) (1 - 2 * T) := by
      unfold JPolyExact
      refine mul_nonneg (by unfold cConst; have := Real.pi_pos; positivity) (Finset.sum_nonneg fun n _ => ?_)
      have := pochhammer_pos (a := (9 / 2 : ℝ)) (by norm_num) n
      have : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hw0 : 0 ≤ 1 - 2 * T := by linarith
      positivity
    have hJterm_nn : 0 ≤ (3 / 2 : ℝ) * JPolyExact (certDeg + 1) (1 - 2 * T) * (y - T / 3) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hJ_nn) (sq_nonneg _)
    -- Split into `T ≥ 1/4` vs `T < 1/4`
    by_cases hT14 : 1 / 4 ≤ T
    · have hG_gt := G_gt_quarter_on_upper hT14 hT_lt_half.le
      have hg_s0_gt : (25 / 1000 : ℝ) < g s₀ := by linarith [hjens, hG_gt, hJterm_nn]
      have hg_pos : ∀ s : Fin 4, 0 < g s := fun s => by
        by_cases hs : s = s₀
        · subst hs; linarith
        · linarith [(hM_other s hs).1, (hM_other s hs).2]
      refine bell_posSemidef_of_pair_products hg_pos hL_sk fun i j hij => ?_
      rw [hnrmL_eq]
      have hL_nn : 0 ≤ (r * |B1 - hIntegral (r ^ 2)| + l * |B1 - hIntegral (l ^ 2)|) / 4 := by positivity
      have hL2 : ((r * |B1 - hIntegral (r ^ 2)| + l * |B1 - hIntegral (l ^ 2)|) / 4) ^ 2 ≤ (37 / 1000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hL_nn h5.2 2
      by_cases hi : i = s₀
      · subst hi
        have hgj : (58 / 1000 : ℝ) < g j := lt_of_lt_of_le (hM_other j hij.symm).2 (hM_other j hij.symm).1
        have hprod : (25 / 1000 : ℝ) * (58 / 1000) < g i * g j :=
          mul_lt_mul'' hg_s0_gt hgj (by norm_num) (by norm_num)
        linarith
      · by_cases hj : j = s₀
        · subst hj
          have hgi : (58 / 1000 : ℝ) < g i := lt_of_lt_of_le (hM_other i hi).2 (hM_other i hi).1
          have hprod : (58 / 1000 : ℝ) * (25 / 1000) < g i * g j :=
            mul_lt_mul'' hgi hg_s0_gt (by norm_num) (by norm_num)
          linarith
        · have hgi : (58 / 1000 : ℝ) < g i := lt_of_lt_of_le (hM_other i hi).2 (hM_other i hi).1
          have hgj : (58 / 1000 : ℝ) < g j := lt_of_lt_of_le (hM_other j hj).2 (hM_other j hj).1
          have hprod : (58 / 1000 : ℝ) * (58 / 1000) < g i * g j :=
            mul_lt_mul'' hgi hgj (by norm_num) (by norm_num)
          linarith
    · push Not at hT14
      obtain ⟨hC1_T, hEq7_T⟩ := rankOne_cert_on_lower hT_nn hT14.le
      have hg_s0_pos : 0 < g s₀ := by linarith [hjens, hC1_T, hJterm_nn, hT_lt_half]
      have hg_pos : ∀ s : Fin 4, 0 < g s := fun s => by
        by_cases hs : s = s₀
        · subst hs; exact hg_s0_pos
        · linarith [(hM_other s hs).1, (hM_other s hs).2]
      have hM_prod_gt : ((r * |B1 - hIntegral (r ^ 2)| + l * |B1 - hIntegral (l ^ 2)|) / 4) ^ 2 <
          (1 / 6 - (216 / 1000 : ℝ) * T) * g s₀ := by
        have hR := skew_norm_sq_le_Rcub (by positivity) (by positivity) h5.1
          (mul_nonneg (by linarith) (by linarith)) hnrmA_sq_le
        have hM_pos : 0 < 1 / 6 - (216 / 1000 : ℝ) * T := by linarith
        have hRHS_ge : (1 / 6 - (216 / 1000 : ℝ) * T) *
            (((1 + 3 * fIso (1 - 4 * T / 3)) / 4 - B1 * (1 - T)) +
              (3 / 2 : ℝ) * JPolyExact (certDeg + 1) (1 - 2 * T) * (y - T / 3) ^ 2) ≤
            (1 / 6 - (216 / 1000 : ℝ) * T) * g s₀ :=
          mul_le_mul_of_nonneg_left hjens hM_pos.le
        by_cases hT10 : T ≤ 1 / 10
        · have hz10 : (1 - T) * y ≤ 1 / 10 := by
            have h1 : (1 - T) * y ≤ 1 * T := mul_le_mul (by linarith) hy_hi (by linarith) zero_le_one
            linarith
          have h1 := hR.1 hz10
          have h2 := (hEq7_T y hy_lo hy_hi).1 hT10
          linarith
        · push Not at hT10
          have h1 := hR.2
          have h2 := (hEq7_T y hy_lo hy_hi).2 hT10
          linarith
      refine bell_posSemidef_of_pair_products hg_pos hL_sk fun i j hij => ?_
      rw [hnrmL_eq]
      by_cases hi : i = s₀
      · subst hi
        have hgj := (hM_other j hij.symm).1
        have hmul := mul_le_mul_of_nonneg_right hgj hg_s0_pos.le
        linarith
      · by_cases hj : j = s₀
        · subst hj
          have hgi := (hM_other i hi).1
          have hmul := mul_le_mul_of_nonneg_right hgi hg_s0_pos.le
          linarith
        · have hL_nn : 0 ≤ (r * |B1 - hIntegral (r ^ 2)| + l * |B1 - hIntegral (l ^ 2)|) / 4 := by positivity
          have hL2 : ((r * |B1 - hIntegral (r ^ 2)| + l * |B1 - hIntegral (l ^ 2)|) / 4) ^ 2 ≤ (37 / 1000 : ℝ) ^ 2 :=
            pow_le_pow_left₀ hL_nn h5.2 2
          have hgi : (58 / 1000 : ℝ) < g i := lt_of_lt_of_le (hM_other i hi).2 (hM_other i hi).1
          have hgj : (58 / 1000 : ℝ) < g j := lt_of_lt_of_le (hM_other j hj).2 (hM_other j hj).1
          have hprod : (58 / 1000 : ℝ) * (58 / 1000) < g i * g j :=
            mul_lt_mul'' hgi hgj (by norm_num) (by norm_num)
          linarith

/-! ## Strictly Quadratic Rank-1 Constant `C_1`, Attainment, and Bracket `0.4986 < C_1 ≤ 1/2` -/

lemma fIso_continuousOn : ContinuousOn fIso (Set.Icc (0 : ℝ) 1) := by
  unfold fIso
  have hsum_cont : ContinuousOn (fun x : ℝ => ∑' j : ℕ, fSeriesTerm x j) (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont_sub : Continuous (fun (x : Set.Icc (0 : ℝ) 1) => ∑' j : ℕ, fSeriesTerm (x : ℝ) j) := by
      refine continuous_tsum (fun j => ?_) summable_isoCoeff (fun j x => ?_)
      · change Continuous fun x : Set.Icc (0 : ℝ) 1 => isoCoeff j * (x : ℝ) ^ (2 * j)
        exact continuous_const.mul (continuous_subtype_val.pow (2 * j))
      · rw [fSeriesTerm_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (isoCoeff_pos j),
          abs_of_nonneg (pow_nonneg x.2.1 _)]
        exact mul_le_of_le_one_right (isoCoeff_pos j).le (pow_le_one₀ x.2.1 x.2.2)
    exact hcont_sub
  exact (continuousOn_const.mul continuousOn_id).mul hsum_cont

/-- For every `x ∈ [0, 1]`, `(1 + 3 f(x)) / (1 + 3 x) > 0.4986`. -/
lemma strict_rankOne_ratio_gt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (4986 / 10000 : ℝ) < (1 + 3 * fIso x) / (1 + 3 * x) := by
  have hden : 0 < 1 + 3 * x := by linarith
  rw [lt_div_iff₀ hden]
  set p := (1 + 3 * x) / 4
  by_cases hp : p ≤ 1 / 2
  · -- Small-mass bound at `t = (x, -x, x)` and row `0` (`bellSign 0 = (1, -1, 1)`)
    let t : Fin 3 → ℝ := ![x, -x, x]
    have ht : ∀ k : Fin 3, |t k| ≤ 1 := fun k => by
      fin_cases k <;> simp [t, abs_of_nonneg hx0, hx1]
    have hp0 : (1 + ∑ k : Fin 3, bellSign 0 k * t k) / 4 = p := by
      simp [p, t, bellSign, Fin.sum_univ_three]; ring
    have hQ0 : (1 + ∑ k : Fin 3, bellSign 0 k * qIntegral t k) / 4 = (1 + 3 * fIso x) / 4 := by
      have hq : ∀ k : Fin 3, bellSign 0 k * qIntegral t k = fIso x := fun k => by
        rw [bellSign_mul_qIntegral]
        have hfun : (fun j => bellSign 0 j * t j) = fun _ => x := by
          funext j; fin_cases j <;> simp [t, bellSign]
        rw [hfun, qIntegral_iso hx0 hx1]
      simp [hq]
    have hsm := (small_mass_gap_lower ht 0 (by rw [hp0]; exact hp)).2
    rw [hp0, hQ0] at hsm
    dsimp only [p] at hsm; linarith
  · push Not at hp
    set T := 1 - p
    have hT0 : 0 ≤ T := by dsimp only [T, p]; linarith
    have hT12 : T ≤ 1 / 2 := by dsimp only [T, p] at hp ⊢; linarith
    have hx_eq : 1 - 4 * T / 3 = x := by dsimp only [T, p]; ring
    have hG_gt : (6 / 10000 : ℝ) * (1 - T) < (1 + 3 * fIso (1 - 4 * T / 3)) / 4 - B1 * (1 - T) := by
      by_cases hT14 : T ≤ 1 / 4
      · exact (rankOne_cert_on_lower hT0 hT14).1
      · push Not at hT14
        have hq := G_gt_quarter_on_upper hT14.le hT12
        linarith
    rw [hx_eq] at hG_gt
    unfold B1 at hG_gt
    have h1mT : 1 - T = (1 + 3 * x) / 4 := by dsimp only [T, p]; ring
    rw [h1mT] at hG_gt
    linarith

/-- `C2`: Attainment and bounds for `C_1`: the infimum `C_1` is attained on `[0, 1]`
    by `(1 + 3 f(x)) / (1 + 3 x)` and satisfies `0.4986 < C_1 ≤ 1/2`. -/
lemma C1_attained_and_bounds :
    (∃ x ∈ Set.Icc (0 : ℝ) 1,
      (1 + 3 * fIso x) / (1 + 3 * x) = C1 ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, C1 ≤ (1 + 3 * fIso y) / (1 + 3 * y)) ∧
    (4986 / 10000 : ℝ) < C1 ∧ C1 ≤ 1 / 2 := by
  let g : ℝ → ℝ := fun x => (1 + 3 * fIso x) / (1 + 3 * x)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    refine (continuousOn_const.add (continuousOn_const.mul fIso_continuousOn)).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun x hx => by
        linarith [hx.1]
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  have hS_eq : {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, r = g x} = g '' Set.Icc (0 : ℝ) 1 := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  have hC1_eq : C1 = g x₀ := by
    unfold C1
    change sInf {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, r = g x} = g x₀
    rw [hS_eq]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨g x₀, fun r hr => ?_⟩ ⟨x₀, hx₀_mem, rfl⟩
      rcases hr with ⟨y, hy, rfl⟩; exact hx₀_min hy
    · refine le_csInf ⟨g x₀, x₀, hx₀_mem, rfl⟩ fun r hr => ?_
      rcases hr with ⟨y, hy, rfl⟩; exact hx₀_min hy
  refine ⟨⟨x₀, hx₀_mem, hC1_eq.symm, fun y hy => by rw [hC1_eq]; exact hx₀_min hy⟩, ?_, ?_⟩
  · rw [hC1_eq]; exact strict_rankOne_ratio_gt hx₀_mem.1 hx₀_mem.2
  · have h1 : C1 ≤ g 1 := by rw [hC1_eq]; exact hx₀_min ⟨zero_le_one, le_rfl⟩
    have hg1 : g 1 = 1 / 2 := by dsimp only [g]; rw [fIso_one]; norm_num
    linarith

/-- Strictly quadratic rank-1 Bell-diagonal bound: for every valid two-qubit correlation vector `t`
    (with Bell masses `p_s ≥ 0`), EVERY Bell row satisfies `C_1 * p_s ≤ Q_s`. -/
lemma rankOne_strict_bell_diag_ge {t : Fin 3 → ℝ}
    (hp_nn : ∀ s : Fin 4, 0 ≤ (1 + ∑ k : Fin 3, bellSign s k * t k) / 4) (s : Fin 4) :
    C1 * ((1 + ∑ k : Fin 3, bellSign s k * t k) / 4) ≤
      (1 + ∑ k : Fin 3, bellSign s k * qIntegral t k) / 4 := by
  let p : Fin 4 → ℝ := fun r => (1 + ∑ k : Fin 3, bellSign r k * t k) / 4
  let Q : Fin 4 → ℝ := fun r => (1 + ∑ k : Fin 3, bellSign r k * qIntegral t k) / 4
  have hp_nn' : ∀ r : Fin 4, 0 ≤ p r := hp_nn
  have hp_sum1 : ∑ r : Fin 4, p r = 1 := bell_masses_sum_one t
  have ht_abs : ∀ k : Fin 3, |t k| ≤ 1 := by
    intro k
    have ht_eq : t k = ∑ r : Fin 4, bellSign r k * p r := by
      fin_cases k <;> simp [p, bellSign, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring
    rw [ht_eq, abs_le]
    constructor
    · calc -(1 : ℝ) = -(∑ r : Fin 4, p r) := by rw [hp_sum1]
        _ = ∑ r : Fin 4, -p r := by rw [Finset.sum_neg_distrib]
        _ ≤ ∑ r : Fin 4, bellSign r k * p r := Finset.sum_le_sum fun r _ => by
            rcases bellSign_eq_one_or_neg_one r k with h | h <;> rw [h] <;> linarith [hp_nn' r]
    · calc ∑ r : Fin 4, bellSign r k * p r
          ≤ ∑ r : Fin 4, p r := Finset.sum_le_sum fun r _ => by
            rcases bellSign_eq_one_or_neg_one r k with h | h <;> rw [h] <;> linarith [hp_nn' r]
        _ = 1 := hp_sum1
  obtain ⟨⟨_, _, _, hC1_le⟩, _, hC1_half⟩ := C1_attained_and_bounds
  by_cases hps : p s ≤ 1 / 2
  · have hsm := (small_mass_gap_lower ht_abs s hps).2
    have hmul : C1 * p s ≤ (1 / 2 : ℝ) * p s := mul_le_mul_of_nonneg_right hC1_half (hp_nn' s)
    dsimp only [p, Q] at hsm hmul ⊢; linarith
  · push Not at hps
    by_cases hp1 : p s = 1
    · have hp_other0 : ∀ k : Fin 3, p (otherBellRow s k) = 0 := by
        have hsp := sum_fin4_split_otherBellRow s p
        have hsum0 : ∑ k : Fin 3, p (otherBellRow s k) = 0 := by linarith
        exact fun k => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp_nn' _)).mp hsum0 k (Finset.mem_univ k)
      have ht_s : ∀ k : Fin 3, bellSign s k * t k = 1 := fun k => by
        have h := signed_coord_eq_bell_mass t s k
        change bellSign s k * t k = 1 - 2 * (1 - p s) + 2 * p (otherBellRow s k) at h
        rw [hp1, hp_other0 k] at h; linarith
      have hQ1 : Q s = 1 / 2 := by
        have hq : ∀ k : Fin 3, bellSign s k * qIntegral t k = 1 / 3 := fun k => by
          rw [bellSign_mul_qIntegral]
          have hfun : (fun j => bellSign s j * t j) = fun _ => (1 : ℝ) := funext ht_s
          rw [hfun, qIntegral_iso zero_le_one le_rfl, fIso_one]
        dsimp only [Q]; simp [hq]; norm_num
      change C1 * p s ≤ Q s
      rw [hp1, hQ1, mul_one]; exact hC1_half
    · have hp_lt1 : p s < 1 := by
        have hsp := sum_fin4_split_otherBellRow s p
        have hother_nn : 0 ≤ ∑ k : Fin 3, p (otherBellRow s k) := Finset.sum_nonneg fun k _ => hp_nn' _
        exact lt_of_le_of_ne (by linarith) hp1
      have hjens := strengthened_jensen_eq6 0 ht_abs hp_nn s hps.le hp_lt1 0
      simp only [JPolyExact, Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul, add_zero] at hjens
      set x := 1 - 4 * (1 - p s) / 3
      have hx0 : 0 ≤ x := by dsimp only [x]; linarith
      have hx1 : x ≤ 1 := by dsimp only [x]; linarith
      have hps_eq : p s = (1 + 3 * x) / 4 := by dsimp only [x]; ring
      have hQ_ge : (1 + 3 * fIso x) / 4 ≤ Q s := by
        dsimp only [p, Q, x] at hjens ⊢
        have h1m : 1 - (1 - (1 + ∑ k : Fin 3, bellSign s k * t k) / 4) =
            (1 + ∑ k : Fin 3, bellSign s k * t k) / 4 := by ring
        rw [h1m] at hjens; linarith
      have hrat := hC1_le x ⟨hx0, hx1⟩
      rw [le_div_iff₀ (by linarith : 0 < 1 + 3 * x)] at hrat
      change C1 * p s ≤ Q s
      rw [hps_eq]; linarith

/-! ## Rank-1 Separation Witness `ρ = L(12/37)`, `P = L(28/197)` (`a_e < 0.4983 d_e`) -/

lemma schmidtVec_00 (v : ℝ) : schmidtVec v (0, 0) = (Real.sqrt ((1 + v) / 2) : ℝ) := rfl
lemma schmidtVec_01 (v : ℝ) : schmidtVec v (0, 1) = 0 := rfl
lemma schmidtVec_10 (v : ℝ) : schmidtVec v (1, 0) = 0 := rfl
lemma schmidtVec_11 (v : ℝ) : schmidtVec v (1, 1) = (Real.sqrt ((1 - v) / 2) : ℝ) := rfl

/-- Exact Pauli coordinates of the pure Schmidt projector `schmidtProj v` for `0 ≤ v ≤ 1`. -/
lemma schmidtProj_eq_pauliState {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    schmidtProj v =
      pauliState ![0, 0, v] ![0, 0, v]
        (Matrix.diagonal ![Real.sqrt (1 - v ^ 2), -Real.sqrt (1 - v ^ 2), 1]) := by
  have h1p : 0 ≤ 1 + v := by linarith
  have h1m : 0 ≤ 1 - v := by linarith
  have hsqp : ((Real.sqrt (1 + v) : ℝ) : ℂ) * ((Real.sqrt (1 + v) : ℝ) : ℂ) = 1 + (v : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1p]; push_cast; ring
  have hsqm : ((Real.sqrt (1 - v) : ℝ) : ℂ) * ((Real.sqrt (1 - v) : ℝ) : ℂ) = 1 - (v : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1m]; push_cast; ring
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hpm : ((Real.sqrt (1 + v) : ℝ) : ℂ) * ((Real.sqrt (1 - v) : ℝ) : ℂ) =
      ((Real.sqrt (1 - v ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul h1p, show (1 + v) * (1 - v) = 1 - v ^ 2 by ring]
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [schmidtProj, schmidtVec_00, schmidtVec_01, schmidtVec_10, schmidtVec_11,
      pauliState, twoQubitKron, pauli, Matrix.diagonal, Fin.sum_univ_three] <;>
    first
    | (rw [div_mul_div_comm, hsqp, hsq2]; ring)
    | (rw [div_mul_div_comm, hsqm, hsq2]; ring)
    | (rw [div_mul_div_comm, hpm, hsq2]; ring)
    | (rw [div_mul_div_comm, mul_comm ((Real.sqrt (1 - v) : ℝ) : ℂ), hpm, hsq2]; ring)

lemma schmidtProj_isProjector_and_state {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    IsTwoQubitProjector (schmidtProj v) ∧ IsTwoQubitState (schmidtProj v) := by
  have hnorm : ∑ p : Fin 2 × Fin 2, star (schmidtVec v p) * schmidtVec v p = 1 := by
    have h1p : 0 ≤ (1 + v) / 2 := by linarith
    have h1m : 0 ≤ (1 - v) / 2 := by linarith
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, schmidtVec_00, schmidtVec_01,
      schmidtVec_10, schmidtVec_11, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt h1p, Real.mul_self_sqrt h1m]
    push_cast; ring
  have hH : (schmidtProj v).IsHermitian := by
    ext p q; simp [schmidtProj, Matrix.conjTranspose_apply, mul_comm]
  have hidem : schmidtProj v * schmidtProj v = schmidtProj v := by
    ext p q
    simp only [schmidtProj, Matrix.mul_apply, Matrix.of_apply]
    calc ∑ r : Fin 2 × Fin 2, (schmidtVec v p * star (schmidtVec v r)) * (schmidtVec v r * star (schmidtVec v q))
        = (schmidtVec v p * star (schmidtVec v q)) *
            ∑ r : Fin 2 × Fin 2, star (schmidtVec v r) * schmidtVec v r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = schmidtVec v p * star (schmidtVec v q) := by rw [hnorm, mul_one]
  have htr : (schmidtProj v).trace = 1 := by
    rw [schmidtProj_eq_pauliState hv0 hv1]; exact (pauliState_moments _ _ _).1
  have hpsd : (schmidtProj v).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun x => ?_⟩
    set s : ℂ := ∑ q : Fin 2 × Fin 2, star (schmidtVec v q) * x q
    have hval : star x ⬝ᵥ (schmidtProj v).mulVec x = star s * s := by
      simp only [dotProduct, Matrix.mulVec, schmidtProj, Matrix.of_apply, Pi.star_apply, s,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hval]
    have hre : 0 ≤ (star s * s).re := by
      simp [Complex.mul_re]; nlinarith [sq_nonneg s.re, sq_nonneg s.im]
    have him : (star s * s).im = 0 := by
      simp [Complex.mul_im]; ring
    exact Complex.le_def.mpr ⟨by simpa using hre, by simpa using him.symm⟩
  exact ⟨⟨hH, hidem⟩, ⟨hpsd, htr⟩⟩

/-- Exact positive `O(N)` recurrence for the Taylor coefficients of `(1 - b² z)^{-2} (1 - z)^{-1/2}`
    and `(1 - b² z)^{-1} (1 - z)^{-3/2}` at `b = 35 / 37`. -/
noncomputable def sepP12 (n : ℕ) : ℝ := pochhammer (1 / 2 : ℝ) n / (Nat.factorial n : ℝ)
noncomputable def sepP32 (n : ℕ) : ℝ := pochhammer (3 / 2 : ℝ) n / (Nat.factorial n : ℝ)
noncomputable def sepP52 (n : ℕ) : ℝ := pochhammer (5 / 2 : ℝ) n / (Nat.factorial n : ℝ)

lemma sepP32_succ_eq (n : ℕ) : sepP32 (n + 1) = sepP32 n + sepP12 (n + 1) := by
  unfold sepP32 sepP12
  have h12_32 : pochhammer (1 / 2 : ℝ) (n + 1) = (1 / 2 : ℝ) * pochhammer (3 / 2 : ℝ) n := by
    induction n with
    | zero => simp [pochhammer]
    | succ k ih =>
      rw [pochhammer_succ (1 / 2 : ℝ) (k + 1), ih, pochhammer_succ (3 / 2 : ℝ) k]
      push_cast; ring
  rw [pochhammer_succ, h12_32, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hf, hn1]; ring

lemma sepP52_succ_eq (n : ℕ) : sepP52 (n + 1) = sepP52 n + sepP32 (n + 1) := by
  unfold sepP52 sepP32
  have h32_52 : pochhammer (3 / 2 : ℝ) (n + 1) = (3 / 2 : ℝ) * pochhammer (5 / 2 : ℝ) n := by
    induction n with
    | zero => simp [pochhammer]
    | succ k ih =>
      rw [pochhammer_succ (3 / 2 : ℝ) (k + 1), ih, pochhammer_succ (5 / 2 : ℝ) k]
      push_cast; ring
  rw [pochhammer_succ, h32_52, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hf, hn1]; ring

noncomputable def sepU (b2 : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => b2 * sepU b2 n + sepP12 (n + 1)

noncomputable def sepV (b2 : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => b2 * (sepV b2 n + sepU b2 n) + sepP12 (n + 1)

noncomputable def sepW (b2 : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => b2 * sepW b2 n + sepP32 (n + 1)

lemma sep_nonneg_and_le {b2 : ℝ} (hb0 : 0 ≤ b2) (hb1 : b2 ≤ 1) (n : ℕ) :
    (0 ≤ sepU b2 n ∧ sepU b2 n ≤ sepP32 n) ∧
    (0 ≤ sepV b2 n ∧ sepV b2 n ≤ sepP52 n) ∧
    (0 ≤ sepW b2 n ∧ sepW b2 n ≤ sepP52 n) := by
  have hp12_nn : ∀ k, 0 ≤ sepP12 k := fun k =>
    div_nonneg (pochhammer_pos (by norm_num) k).le (by exact_mod_cast (Nat.factorial_pos k).le)
  have hp32_nn : ∀ k, 0 ≤ sepP32 k := fun k =>
    div_nonneg (pochhammer_pos (by norm_num) k).le (by exact_mod_cast (Nat.factorial_pos k).le)
  induction n with
  | zero =>
    simp [sepU, sepV, sepW, sepP32, sepP52, pochhammer]
  | succ k ih =>
    rcases ih with ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hw0, hw1⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [sepU]; linarith [mul_nonneg hb0 hu0, hp12_nn (k + 1)]
    · rw [sepU, sepP32_succ_eq]; nlinarith
    · rw [sepV]; linarith [mul_nonneg hb0 (add_nonneg hv0 hu0), hp12_nn (k + 1)]
    · rw [sepV, sepP52_succ_eq, sepP32_succ_eq]; nlinarith
    · rw [sepW]; linarith [mul_nonneg hb0 hw0, hp32_nn (k + 1)]
    · rw [sepW, sepP52_succ_eq]; nlinarith

set_option maxHeartbeats 600000 in
/-- Pointwise finite-difference upper bounds for `(1 - b² z)^{-2} (1 - z)^{-1/2}` and
    `(1 - b² z)^{-1} (1 - z)^{-3/2}` in terms of `(1 - z)^{-5/2}` and the first `N` terms! -/
lemma sep_pointwise_upper (N : ℕ) {b2 z : ℝ} (hb0 : 0 ≤ b2) (hb1 : b2 ≤ 1) (hz0 : 0 < z) (hz1 : z < 1) :
    (1 - b2 * z) ^ (-(2 : ℝ)) * (1 - z) ^ (-(1 / 2 : ℝ)) ≤
      (1 - z) ^ (-(5 / 2 : ℝ)) - ∑ n ∈ Finset.range N, (sepP52 n - sepV b2 n) * z ^ n ∧
    (1 - b2 * z) ^ (-(1 : ℝ)) * (1 - z) ^ (-(3 / 2 : ℝ)) ≤
      (1 - z) ^ (-(5 / 2 : ℝ)) - ∑ n ∈ Finset.range N, (sepP52 n - sepW b2 n) * z ^ n := by
  have h1mbz : 0 < 1 - b2 * z := by nlinarith
  have hs12 := hasSum_pochhammer_inv_rpow (a := (1 / 2 : ℝ)) (by norm_num) hz0.le hz1
  have hs32 := hasSum_pochhammer_inv_rpow (a := (3 / 2 : ℝ)) (by norm_num) hz0.le hz1
  have hs52 := hasSum_pochhammer_inv_rpow (a := (5 / 2 : ℝ)) (by norm_num) hz0.le hz1
  have hsumm_U : Summable (fun n => sepU b2 n * z ^ n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (sep_nonneg_and_le hb0 hb1 n).1.1 (pow_nonneg hz0.le _))
      (fun n => mul_le_mul_of_nonneg_right (sep_nonneg_and_le hb0 hb1 n).1.2 (pow_nonneg hz0.le _))
      hs32.summable
  have hsumm_V : Summable (fun n => sepV b2 n * z ^ n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (sep_nonneg_and_le hb0 hb1 n).2.1.1 (pow_nonneg hz0.le _))
      (fun n => mul_le_mul_of_nonneg_right (sep_nonneg_and_le hb0 hb1 n).2.1.2 (pow_nonneg hz0.le _))
      hs52.summable
  have hsumm_W : Summable (fun n => sepW b2 n * z ^ n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (sep_nonneg_and_le hb0 hb1 n).2.2.1 (pow_nonneg hz0.le _))
      (fun n => mul_le_mul_of_nonneg_right (sep_nonneg_and_le hb0 hb1 n).2.2.2 (pow_nonneg hz0.le _))
      hs52.summable
  -- Solve `(1 - b2 z) ∑ U_n z^n = (1 - z)^{-1/2}`
  have hsumm12 : Summable (fun n : ℕ => sepP12 n * z ^ n) := hs12.summable
  have hsumm32 : Summable (fun n : ℕ => sepP32 n * z ^ n) := hs32.summable
  have hU_val : ∑' n : ℕ, sepU b2 n * z ^ n = (1 - b2 * z) ^ (-(1 : ℝ)) * (1 - z) ^ (-(1 / 2 : ℝ)) := by
    have hsh := hsumm_U.tsum_eq_zero_add
    have hsh12 := hsumm12.tsum_eq_zero_add
    have hstep : ∑' n : ℕ, sepU b2 (n + 1) * z ^ (n + 1) =
        b2 * z * (∑' n : ℕ, sepU b2 n * z ^ n) + ∑' n : ℕ, sepP12 (n + 1) * z ^ (n + 1) := by
      have h1 : Summable (fun n : ℕ => b2 * z * (sepU b2 n * z ^ n)) := hsumm_U.mul_left (b2 * z)
      have h2 : Summable (fun n : ℕ => sepP12 (n + 1) * z ^ (n + 1)) :=
        (summable_nat_add_iff 1).mpr hsumm12
      rw [← tsum_mul_left, ← h1.tsum_add h2]
      apply tsum_congr; intro n; rw [sepU, pow_succ]; ring
    have h0U : sepU b2 0 * z ^ 0 = 1 := by simp [sepU]
    have h012 : sepP12 0 * z ^ 0 = 1 := by simp [sepP12, pochhammer]
    have htsum12 : ∑' n : ℕ, sepP12 n * z ^ n = (1 - z) ^ (-(1 / 2 : ℝ)) := hs12.tsum_eq
    have heq : (1 - b2 * z) * (∑' n : ℕ, sepU b2 n * z ^ n) = (1 - z) ^ (-(1 / 2 : ℝ)) := by
      linarith [hsh, hsh12, hstep, h0U, h012, htsum12]
    rw [Real.rpow_neg_one]
    exact (eq_inv_mul_iff_mul_eq₀ h1mbz.ne').mpr heq
  -- Solve `(1 - b2 z) ∑ W_n z^n = (1 - z)^{-3/2}`
  have hW_val : ∑' n : ℕ, sepW b2 n * z ^ n = (1 - b2 * z) ^ (-(1 : ℝ)) * (1 - z) ^ (-(3 / 2 : ℝ)) := by
    have hsh := hsumm_W.tsum_eq_zero_add
    have hsh32 := hsumm32.tsum_eq_zero_add
    have hstep : ∑' n : ℕ, sepW b2 (n + 1) * z ^ (n + 1) =
        b2 * z * (∑' n : ℕ, sepW b2 n * z ^ n) + ∑' n : ℕ, sepP32 (n + 1) * z ^ (n + 1) := by
      have h1 : Summable (fun n : ℕ => b2 * z * (sepW b2 n * z ^ n)) := hsumm_W.mul_left (b2 * z)
      have h2 : Summable (fun n : ℕ => sepP32 (n + 1) * z ^ (n + 1)) :=
        (summable_nat_add_iff 1).mpr hsumm32
      rw [← tsum_mul_left, ← h1.tsum_add h2]
      apply tsum_congr; intro n; rw [sepW, pow_succ]; ring
    have h0W : sepW b2 0 * z ^ 0 = 1 := by simp [sepW]
    have h032 : sepP32 0 * z ^ 0 = 1 := by simp [sepP32, pochhammer]
    have htsum32 : ∑' n : ℕ, sepP32 n * z ^ n = (1 - z) ^ (-(3 / 2 : ℝ)) := hs32.tsum_eq
    have heq : (1 - b2 * z) * (∑' n : ℕ, sepW b2 n * z ^ n) = (1 - z) ^ (-(3 / 2 : ℝ)) := by
      linarith [hsh, hsh32, hstep, h0W, h032, htsum32]
    rw [Real.rpow_neg_one]
    exact (eq_inv_mul_iff_mul_eq₀ h1mbz.ne').mpr heq
  -- Solve `(1 - b2 z) ∑ V_n z^n = (1 - b2 z)^{-1} (1 - z)^{-1/2}`
  have hV_val : ∑' n : ℕ, sepV b2 n * z ^ n = (1 - b2 * z) ^ (-(2 : ℝ)) * (1 - z) ^ (-(1 / 2 : ℝ)) := by
    have hsh := hsumm_V.tsum_eq_zero_add
    have hsh12 := hsumm12.tsum_eq_zero_add
    have hstep : ∑' n : ℕ, sepV b2 (n + 1) * z ^ (n + 1) =
        b2 * z * (∑' n : ℕ, sepV b2 n * z ^ n) + b2 * z * (∑' n : ℕ, sepU b2 n * z ^ n) +
        ∑' n : ℕ, sepP12 (n + 1) * z ^ (n + 1) := by
      have h1 : Summable (fun n : ℕ => b2 * z * (sepV b2 n * z ^ n)) := hsumm_V.mul_left (b2 * z)
      have h2 : Summable (fun n : ℕ => b2 * z * (sepU b2 n * z ^ n)) := hsumm_U.mul_left (b2 * z)
      have h3 : Summable (fun n : ℕ => sepP12 (n + 1) * z ^ (n + 1)) :=
        (summable_nat_add_iff 1).mpr hsumm12
      rw [← tsum_mul_left, ← tsum_mul_left, ← h1.tsum_add h2, ← (h1.add h2).tsum_add h3]
      apply tsum_congr; intro n; rw [sepV, pow_succ]; ring
    have h0V : sepV b2 0 * z ^ 0 = 1 := by simp [sepV]
    have h012 : sepP12 0 * z ^ 0 = 1 := by simp [sepP12, pochhammer]
    have htsum12 : ∑' n : ℕ, sepP12 n * z ^ n = (1 - z) ^ (-(1 / 2 : ℝ)) := hs12.tsum_eq
    have heq : (1 - b2 * z) * (∑' n : ℕ, sepV b2 n * z ^ n) =
        (1 - b2 * z) ^ (-(1 : ℝ)) * (1 - z) ^ (-(1 / 2 : ℝ)) := by
      have h12' : ∑' n : ℕ, sepP12 (n + 1) * z ^ (n + 1) = (1 - z) ^ (-(1 / 2 : ℝ)) - 1 := by
        rw [← htsum12, hsh12, h012]; ring
      have hV1 : ∑' n : ℕ, sepV b2 n * z ^ n =
          1 + (b2 * z * (∑' n : ℕ, sepV b2 n * z ^ n) + b2 * z * (∑' n : ℕ, sepU b2 n * z ^ n) +
            ((1 - z) ^ (-(1 / 2 : ℝ)) - 1)) := by
        conv_lhs => rw [hsh, h0V, hstep, h12']
      have hlin : (1 - b2 * z) * (∑' n : ℕ, sepV b2 n * z ^ n) =
          b2 * z * ((1 - b2 * z) ^ (-(1 : ℝ)) * (1 - z) ^ (-(1 / 2 : ℝ))) + (1 - z) ^ (-(1 / 2 : ℝ)) := by
        rw [← hU_val]
        calc (1 - b2 * z) * (∑' n : ℕ, sepV b2 n * z ^ n)
            = (∑' n : ℕ, sepV b2 n * z ^ n) - b2 * z * (∑' n : ℕ, sepV b2 n * z ^ n) := by ring
          _ = (1 + (b2 * z * (∑' n : ℕ, sepV b2 n * z ^ n) + b2 * z * (∑' n : ℕ, sepU b2 n * z ^ n) +
                ((1 - z) ^ (-(1 / 2 : ℝ)) - 1))) - b2 * z * (∑' n : ℕ, sepV b2 n * z ^ n) := by
              exact congrArg (fun t => t - b2 * z * (∑' n : ℕ, sepV b2 n * z ^ n)) hV1
          _ = b2 * z * (∑' n : ℕ, sepU b2 n * z ^ n) + (1 - z) ^ (-(1 / 2 : ℝ)) := by ring
      rw [hlin, Real.rpow_neg_one]; field_simp [h1mbz.ne']; ring
    have hpow2 : (1 - b2 * z) ^ (-(2 : ℝ)) = (1 - b2 * z)⁻¹ * (1 - b2 * z) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, ← mul_inv, ← sq, Real.rpow_neg h1mbz.le]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow2, mul_assoc]
    exact (eq_inv_mul_iff_mul_eq₀ h1mbz.ne').mpr heq
  have htail : ∀ (seq : ℕ → ℝ), Summable (fun n => seq n * z ^ n) →
      (∀ n, seq n ≤ sepP52 n) →
      ∑' n : ℕ, seq n * z ^ n ≤ (1 - z) ^ (-(5 / 2 : ℝ)) - ∑ n ∈ Finset.range N, (sepP52 n - seq n) * z ^ n := by
    intro seq hs_seq hle
    have hdiff_summ : Summable (fun n : ℕ => (sepP52 n - seq n) * z ^ n) := by
      have h := hs52.summable.sub hs_seq
      convert h using 1; funext n; unfold sepP52; ring
    have hpart_le : ∑ n ∈ Finset.range N, (sepP52 n - seq n) * z ^ n ≤
        ∑' n : ℕ, (sepP52 n - seq n) * z ^ n :=
      hdiff_summ.sum_le_tsum (Finset.range N) fun n _ =>
        mul_nonneg (sub_nonneg.mpr (hle n)) (pow_nonneg hz0.le _)
    have htsum_sub : ∑' n : ℕ, (sepP52 n - seq n) * z ^ n =
        (1 - z) ^ (-(5 / 2 : ℝ)) - ∑' n : ℕ, seq n * z ^ n := by
      rw [← hs52.tsum_eq, ← hs52.summable.tsum_sub hs_seq]
      apply tsum_congr; intro n; unfold sepP52; ring
    linarith
  exact ⟨by rw [← hV_val]; exact htail _ hsumm_V (fun n => (sep_nonneg_and_le hb0 hb1 n).2.1.2),
         by rw [← hW_val]; exact htail _ hsumm_W (fun n => (sep_nonneg_and_le hb0 hb1 n).2.2.2)⟩

/-- Pure-`Nat` order-82 positive recurrence state for the rank-1 separation certificate. -/
structure SepCertState where
  p12 : ℕ
  p32 : ℕ
  uHi : ℕ
  vHi : ℕ
  wHi : ℕ
  isoLo : ℕ
  sumV : ℕ
  sumW : ℕ
  sumIso : ℕ

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

def sepCertStep (n : ℕ) (st : SepCertState) : SepCertState :=
  let muDen := (2 * n + 1) ^ 2 * (2 * n + 3) ^ 2
  let sumV' := st.sumV + cdiv (9 * st.vHi) muDen
  let sumW' := st.sumW + cdiv (9 * st.wHi) muDen
  let sumIso' := st.sumIso + (9 * st.isoLo) / muDen
  let p12' := cdiv (st.p12 * (2 * n + 1)) (2 * n + 2)
  let p32' := cdiv (st.p32 * (2 * n + 3)) (2 * n + 2)
  let isoLo' := (st.isoLo * (2 * n + 5)) / (2 * n + 2)
  let vHi' := cdiv (1225 * (st.vHi + st.uHi)) 1369 + p12'
  let uHi' := cdiv (1225 * st.uHi) 1369 + p12'
  let wHi' := cdiv (1225 * st.wHi) 1369 + p32'
  ⟨p12', p32', uHi', vHi', wHi', isoLo', sumV', sumW', sumIso'⟩

def sepCertRun : ℕ → SepCertState
  | 0 => ⟨certScale, certScale, certScale, certScale, certScale, certScale, 0, 0, 0⟩
  | n + 1 => sepCertStep n (sepCertRun n)

lemma cdiv_ge_div (a b : ℕ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hnat : a ≤ cdiv a b * b := by
    unfold cdiv
    have hq := Nat.div_add_mod (a + b - 1) b
    have hm := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm b] at hq
    omega
  have hreal : (a : ℝ) ≤ (cdiv a b : ℝ) * (b : ℝ) := by exact_mod_cast hnat
  exact (div_le_iff₀ (by exact_mod_cast hb)).mpr hreal

lemma sepCertRun_sound (N : ℕ) :
    let st := sepCertRun N
    let b2 : ℝ := 1225 / 1369
    (sepP12 N ≤ (st.p12 : ℝ) / (certScale : ℝ)) ∧
    (sepP32 N ≤ (st.p32 : ℝ) / (certScale : ℝ)) ∧
    (sepU b2 N ≤ (st.uHi : ℝ) / (certScale : ℝ)) ∧
    (sepV b2 N ≤ (st.vHi : ℝ) / (certScale : ℝ)) ∧
    (sepW b2 N ≤ (st.wHi : ℝ) / (certScale : ℝ)) ∧
    ((st.isoLo : ℝ) / (certScale : ℝ) ≤ sepP52 N) ∧
    (∑ n ∈ Finset.range N, sepV b2 n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2 ≤
      (st.sumV : ℝ) / (certScale : ℝ)) ∧
    (∑ n ∈ Finset.range N, sepW b2 n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2 ≤
      (st.sumW : ℝ) / (certScale : ℝ)) ∧
    ((st.sumIso : ℝ) / (certScale : ℝ) ≤
      ∑ n ∈ Finset.range N, sepP52 n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2) := by
  have hS_pos : (0 : ℝ) < (certScale : ℝ) := by unfold certScale; positivity
  induction N with
  | zero =>
    simp [sepCertRun, sepP12, sepP32, sepP52, sepU, sepV, sepW, pochhammer, div_self hS_pos.ne']
  | succ k ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨hp12, hp32, hu, hv, hw, hiso, hsumV, hsumW, hsumIso⟩
    set st := sepCertRun k
    have hmu_eq : (pochhammer (1 / 2 : ℝ) k / pochhammer (5 / 2 : ℝ) k) ^ 2 =
        9 / (((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2 : ℕ) : ℝ) := by
      rw [pochhammer_half_div_five_halves k, div_pow, mul_pow]; push_cast; ring_nf
    have hmu_pos : 0 < (2 * k + 1) ^ 2 * (2 * k + 3) ^ 2 := by positivity
    have hp12_next : sepP12 (k + 1) ≤ ((sepCertStep k st).p12 : ℝ) / (certScale : ℝ) := by
      have hrec : sepP12 (k + 1) = sepP12 k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
        unfold sepP12
        rw [pochhammer_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hf, hk1]; ring
      rw [hrec]
      have h1 := mul_le_mul_of_nonneg_right hp12 (by positivity : 0 ≤ (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))
      have h2 := cdiv_ge_div (st.p12 * (2 * k + 1)) (2 * k + 2) (by omega)
      have h3 : (st.p12 : ℝ) / (certScale : ℝ) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) =
          (((st.p12 * (2 * k + 1) : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ)) / (certScale : ℝ) := by
        push_cast; ring
      rw [h3] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right h2 hS_pos.le)
    have hp32_next : sepP32 (k + 1) ≤ ((sepCertStep k st).p32 : ℝ) / (certScale : ℝ) := by
      have hrec : sepP32 (k + 1) = sepP32 k * ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 2)) := by
        unfold sepP32
        rw [pochhammer_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hf, hk1]; ring
      rw [hrec]
      have h1 := mul_le_mul_of_nonneg_right hp32 (by positivity : 0 ≤ (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 2))
      have h2 := cdiv_ge_div (st.p32 * (2 * k + 3)) (2 * k + 2) (by omega)
      have h3 : (st.p32 : ℝ) / (certScale : ℝ) * ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 2)) =
          (((st.p32 * (2 * k + 3) : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ)) / (certScale : ℝ) := by
        push_cast; ring
      rw [h3] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right h2 hS_pos.le)
    have hiso_next : ((sepCertStep k st).isoLo : ℝ) / (certScale : ℝ) ≤ sepP52 (k + 1) := by
      have hrec : sepP52 (k + 1) = sepP52 k * ((2 * (k : ℝ) + 5) / (2 * (k : ℝ) + 2)) := by
        unfold sepP52
        rw [pochhammer_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hf, hk1]; ring
      rw [hrec]
      have hdiv : (((st.isoLo * (2 * k + 5)) / (2 * k + 2) : ℕ) : ℝ) ≤
          ((st.isoLo * (2 * k + 5) : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ) := Nat.cast_div_le
      have h1 := div_le_div_of_nonneg_right hdiv hS_pos.le
      have h2 : (((st.isoLo * (2 * k + 5) : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ)) / (certScale : ℝ) =
          (st.isoLo : ℝ) / (certScale : ℝ) * ((2 * (k : ℝ) + 5) / (2 * (k : ℝ) + 2)) := by
        push_cast; ring
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right hiso (by positivity))
    refine ⟨hp12_next, hp32_next, ?_, ?_, ?_, hiso_next, ?_, ?_, ?_⟩
    · rw [sepU]; dsimp only [sepCertRun, sepCertStep]; rw [Nat.cast_add, add_div]
      have h1 : (1225 / 1369 : ℝ) * sepU (1225 / 1369) k ≤
          (((1225 * st.uHi : ℕ) : ℝ) / (1369 : ℝ)) / (certScale : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 1225 / 1369)
        have heq : (1225 / 1369 : ℝ) * ((st.uHi : ℝ) / (certScale : ℝ)) =
            (((1225 * st.uHi : ℕ) : ℝ) / (1369 : ℝ)) / (certScale : ℝ) := by push_cast; ring
        linarith
      have h2 := div_le_div_of_nonneg_right (cdiv_ge_div (1225 * st.uHi) 1369 (by norm_num)) hS_pos.le
      norm_cast at h2
      have hp12' : sepP12 (k + 1) ≤ (cdiv (st.p12 * (2 * k + 1)) (2 * k + 2) : ℝ) / (certScale : ℝ) := hp12_next
      dsimp only [st] at h1 h2 hp12'
      linarith
    · rw [sepV]; dsimp only [sepCertRun, sepCertStep]; rw [Nat.cast_add, add_div]
      have h1 : (1225 / 1369 : ℝ) * (sepV (1225 / 1369) k + sepU (1225 / 1369) k) ≤
          (((1225 * (st.vHi + st.uHi) : ℕ) : ℝ) / (1369 : ℝ)) / (certScale : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left (add_le_add hv hu) (by norm_num : (0 : ℝ) ≤ 1225 / 1369)
        have heq : (1225 / 1369 : ℝ) * ((st.vHi : ℝ) / (certScale : ℝ) + (st.uHi : ℝ) / (certScale : ℝ)) =
            (((1225 * (st.vHi + st.uHi) : ℕ) : ℝ) / (1369 : ℝ)) / (certScale : ℝ) := by push_cast; ring
        linarith
      have h2 := div_le_div_of_nonneg_right (cdiv_ge_div (1225 * (st.vHi + st.uHi)) 1369 (by norm_num)) hS_pos.le
      norm_cast at h2
      have hp12' : sepP12 (k + 1) ≤ (cdiv (st.p12 * (2 * k + 1)) (2 * k + 2) : ℝ) / (certScale : ℝ) := hp12_next
      dsimp only [st] at h1 h2 hp12'
      linarith
    · rw [sepW]; dsimp only [sepCertRun, sepCertStep]; rw [Nat.cast_add, add_div]
      have h1 : (1225 / 1369 : ℝ) * sepW (1225 / 1369) k ≤
          (((1225 * st.wHi : ℕ) : ℝ) / (1369 : ℝ)) / (certScale : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 1225 / 1369)
        have heq : (1225 / 1369 : ℝ) * ((st.wHi : ℝ) / (certScale : ℝ)) =
            (((1225 * st.wHi : ℕ) : ℝ) / (1369 : ℝ)) / (certScale : ℝ) := by push_cast; ring
        linarith
      have h2 := div_le_div_of_nonneg_right (cdiv_ge_div (1225 * st.wHi) 1369 (by norm_num)) hS_pos.le
      norm_cast at h2
      have hp32' : sepP32 (k + 1) ≤ (cdiv (st.p32 * (2 * k + 3)) (2 * k + 2) : ℝ) / (certScale : ℝ) := hp32_next
      dsimp only [st] at h1 h2 hp32'
      linarith
    · rw [Finset.sum_range_succ]; dsimp only [sepCertRun, sepCertStep]; rw [Nat.cast_add, add_div]
      have ht : sepV (1225 / 1369) k * (pochhammer (1 / 2 : ℝ) k / pochhammer (5 / 2 : ℝ) k) ^ 2 ≤
          (cdiv (9 * st.vHi) ((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2) : ℝ) / (certScale : ℝ) := by
        rw [hmu_eq]
        have h1 := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 9 / (((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2 : ℕ) : ℝ))
        have h2 := div_le_div_of_nonneg_right (cdiv_ge_div (9 * st.vHi) ((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2) hmu_pos) hS_pos.le
        have h3 : (st.vHi : ℝ) / (certScale : ℝ) * (9 / (((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2 : ℕ) : ℝ)) =
            (((9 * st.vHi : ℕ) : ℝ) / (((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2 : ℕ) : ℝ)) / (certScale : ℝ) := by
          push_cast; ring
        rw [h3] at h1; exact le_trans h1 h2
      linarith
    · rw [Finset.sum_range_succ]; dsimp only [sepCertRun, sepCertStep]; rw [Nat.cast_add, add_div]
      have ht : sepW (1225 / 1369) k * (pochhammer (1 / 2 : ℝ) k / pochhammer (5 / 2 : ℝ) k) ^ 2 ≤
          (cdiv (9 * st.wHi) ((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2) : ℝ) / (certScale : ℝ) := by
        rw [hmu_eq]
        have h1 := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 9 / (((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2 : ℕ) : ℝ))
        have h2 := div_le_div_of_nonneg_right (cdiv_ge_div (9 * st.wHi) ((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2) hmu_pos) hS_pos.le
        have h3 : (st.wHi : ℝ) / (certScale : ℝ) * (9 / (((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2 : ℕ) : ℝ)) =
            (((9 * st.wHi : ℕ) : ℝ) / (((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2 : ℕ) : ℝ)) / (certScale : ℝ) := by
          push_cast; ring
        rw [h3] at h1; exact le_trans h1 h2
      linarith
    · rw [Finset.sum_range_succ]; dsimp only [sepCertRun, sepCertStep]; rw [Nat.cast_add, add_div]
      have ht : (((9 * st.isoLo) / ((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2) : ℕ) : ℝ) / (certScale : ℝ) ≤
          sepP52 k * (pochhammer (1 / 2 : ℝ) k / pochhammer (5 / 2 : ℝ) k) ^ 2 := by
        rw [hmu_eq]
        have hdiv : (((9 * st.isoLo) / ((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2) : ℕ) : ℝ) ≤
            ((9 * st.isoLo : ℕ) : ℝ) / (((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        have h1 := div_le_div_of_nonneg_right hdiv hS_pos.le
        have h2 : (((9 * st.isoLo : ℕ) : ℝ) / (((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2 : ℕ) : ℝ)) / (certScale : ℝ) =
            (st.isoLo : ℝ) / (certScale : ℝ) * (9 / (((2 * k + 1) ^ 2 * (2 * k + 3) ^ 2 : ℕ) : ℝ)) := by
          push_cast; ring
        rw [h2] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right hiso (by positivity))
      linarith

/-- Pure-`Nat` 8-term upper bound for `hIntegral (144 / 1369)`. -/
def sepHRun : ℕ → ℕ × ℕ × ℕ
  | 0 => (certScale, certScale, 0)
  | m + 1 =>
    let (pm, rpow, acc) := sepHRun m
    let tHi := cdiv (pm * rpow) (certScale * (2 * m + 1) * (2 * m + 3))
    let pm' := cdiv (pm * (2 * m + 1)) (2 * m + 2)
    let rpow' := cdiv (rpow * 144) 1369
    (pm', rpow', acc + tHi)

lemma sepHRun_sound (M : ℕ) :
    let (pm, rpow, acc) := sepHRun M
    sepP12 M ≤ (pm : ℝ) / (certScale : ℝ) ∧
    (144 / 1369 : ℝ) ^ M ≤ (rpow : ℝ) / (certScale : ℝ) ∧
    ∑ m ∈ Finset.range M,
      (sepP12 m / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) * (144 / 1369 : ℝ) ^ m ≤
      (acc : ℝ) / (certScale : ℝ) := by
  have hS_pos : (0 : ℝ) < (certScale : ℝ) := by unfold certScale; positivity
  induction M with
  | zero =>
    simp [sepHRun, sepP12, pochhammer, div_self hS_pos.ne']
  | succ k ih =>
    rcases ih with ⟨hpm, hrp, hacc⟩
    set st := sepHRun k
    change sepP12 (k + 1) ≤ (cdiv (st.1 * (2 * k + 1)) (2 * k + 2) : ℝ) / (certScale : ℝ) ∧
      (144 / 1369 : ℝ) ^ (k + 1) ≤ (cdiv (st.2.1 * 144) 1369 : ℝ) / (certScale : ℝ) ∧
      ∑ m ∈ Finset.range (k + 1),
        (sepP12 m / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) * (144 / 1369 : ℝ) ^ m ≤
        ((st.2.2 + cdiv (st.1 * st.2.1) (certScale * (2 * k + 1) * (2 * k + 3)) : ℕ) : ℝ) / (certScale : ℝ)
    refine ⟨?_, ?_, ?_⟩
    · have hrec : sepP12 (k + 1) = sepP12 k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
        unfold sepP12
        rw [pochhammer_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hf, hk1]; ring
      rw [hrec]
      have h1 := mul_le_mul_of_nonneg_right hpm (by positivity : 0 ≤ (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))
      have h2 := cdiv_ge_div (st.1 * (2 * k + 1)) (2 * k + 2) (by omega)
      have h3 : (st.1 : ℝ) / (certScale : ℝ) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) =
          (((st.1 * (2 * k + 1) : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ)) / (certScale : ℝ) := by
        push_cast; ring
      rw [h3] at h1; exact le_trans h1 (div_le_div_of_nonneg_right h2 hS_pos.le)
    · rw [pow_succ]
      have h1 := mul_le_mul_of_nonneg_right hrp (by norm_num : (0 : ℝ) ≤ 144 / 1369)
      have h2 := cdiv_ge_div (st.2.1 * 144) 1369 (by norm_num)
      have h3 : (st.2.1 : ℝ) / (certScale : ℝ) * (144 / 1369 : ℝ) =
          (((st.2.1 * 144 : ℕ) : ℝ) / (1369 : ℝ)) / (certScale : ℝ) := by push_cast; ring
      rw [h3] at h1; exact le_trans h1 (div_le_div_of_nonneg_right (by exact_mod_cast h2) hS_pos.le)
    · rw [Finset.sum_range_succ, Nat.cast_add, add_div]
      have ht : (sepP12 k / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))) * (144 / 1369 : ℝ) ^ k ≤
          (cdiv (st.1 * st.2.1) (certScale * (2 * k + 1) * (2 * k + 3)) : ℝ) / (certScale : ℝ) := by
        have hp12_nn : 0 ≤ sepP12 k :=
          div_nonneg (pochhammer_pos (by norm_num) k).le (by exact_mod_cast (Nat.factorial_pos k).le)
        have hmul := mul_le_mul hpm hrp (by positivity) (by positivity)
        have hden_pos : (0 : ℝ) < (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) := by positivity
        have hdiv1 := div_le_div_of_nonneg_right hmul hden_pos.le
        have hcd := cdiv_ge_div (st.1 * st.2.1) (certScale * (2 * k + 1) * (2 * k + 3))
          (by unfold certScale; positivity)
        have hcd' := div_le_div_of_nonneg_right hcd hS_pos.le
        have heq1 : ((st.1 : ℝ) / (certScale : ℝ) * ((st.2.1 : ℝ) / (certScale : ℝ))) /
            ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) =
            (((st.1 * st.2.1 : ℕ) : ℝ) / ((certScale * (2 * k + 1) * (2 * k + 3) : ℕ) : ℝ)) / (certScale : ℝ) := by
          push_cast; field_simp [hS_pos.ne', hden_pos.ne']
        have heq2 : (sepP12 k / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))) * (144 / 1369 : ℝ) ^ k =
            (sepP12 k * (144 / 1369 : ℝ) ^ k) / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) := by ring
        rw [heq2]; rw [heq1] at hdiv1; exact le_trans hdiv1 hcd'
      linarith

/-- Top-level exact pure-integer check for the rank-1 separation witness. -/
def sepFinalCheck : Bool :=
  let st := sepCertRun 83
  let hst8 := sepHRun 8
  let q_h := qAdd (qMul (qFrac (4 * 10 ^ 13) 31415926535897) (qFrac hst8.2.2 certScale))
    (qFrac hst8.2.1 (2 * certScale))
  let q_cHi := qFrac (8 * 10 ^ 13) (9 * 31415926535897)
  let q_cLo := qFrac (8 * 10 ^ 13) (9 * 31415926535898)
  let q_iso := qMul q_cLo (qFrac st.sumIso certScale)
  let q_q1 := qMul (qFrac 35 37) (qSub (qAdd (qFrac 1 3) (qMul q_cHi (qFrac st.sumV certScale))) q_iso)
  let q_q3 := qSub (qAdd (qFrac 1 3) (qMul q_cHi (qFrac st.sumW certScale))) q_iso
  let q_num := qAdd (qAdd (qAdd (qOfNat 1) (qMul (qFrac (2 * 12 * 28) (37 * 197)) q_h))
    (qMul (qFrac (2 * 195) 197) q_q1)) q_q3
  let q_lhs := qMul (qFrac 1 4) q_num
  let q_rhs := qFrac (4983 * 7225) (10000 * 7289)
  qLt q_lhs q_rhs

lemma sepFinalCheck_ok : sepFinalCheck = true := by decide

set_option maxHeartbeats 600000 in
/-- Strict rank-1 separation witness (Section 6): at `r = 12/37`, `s = 28/197`,
    `ρ = schmidtProj r`, `P = schmidtProj s`, the rounded expectation `a_e` and SDP value `d_e`
    satisfy `d_e = 7225 / 7289 > 0`, `d_e < 1`, and `a_e < 0.4983 * d_e`! -/
lemma rankOne_separation_exact :
    let r : ℝ := 12 / 37
    let b : ℝ := 35 / 37
    let s : ℝ := 28 / 197
    let ρ := schmidtProj r
    let P := schmidtProj s
    let Rstar := pauliState (hIntegral (r ^ 2) • ![0, 0, r]) (hIntegral (r ^ 2) • ![0, 0, r])
      (Matrix.diagonal (qIntegral ![b, -b, 1]))
    (P * ρ).trace.re = 7225 / 7289 ∧
    (P * Rstar).trace.re < (4983 / 10000 : ℝ) * (P * ρ).trace.re := by
  dsimp only
  set r : ℝ := 12 / 37
  set b : ℝ := 35 / 37
  set s : ℝ := 28 / 197
  set d : ℝ := 195 / 197
  have hrb : Real.sqrt (1 - r ^ 2) = b := by
    rw [show (1 - r ^ 2 : ℝ) = b ^ 2 by dsimp only [r, b]; norm_num, Real.sqrt_sq (by dsimp only [b]; norm_num)]
  have hsd : Real.sqrt (1 - s ^ 2) = d := by
    rw [show (1 - s ^ 2 : ℝ) = d ^ 2 by dsimp only [s, d]; norm_num, Real.sqrt_sq (by dsimp only [d]; norm_num)]
  have hρ_eq : schmidtProj r = pauliState ![0, 0, r] ![0, 0, r] (Matrix.diagonal ![b, -b, 1]) := by
    rw [schmidtProj_eq_pauliState (by dsimp only [r]; norm_num) (by dsimp only [r]; norm_num), hrb]
  have hP_eq : schmidtProj s = pauliState ![0, 0, s] ![0, 0, s] (Matrix.diagonal ![d, -d, 1]) := by
    rw [schmidtProj_eq_pauliState (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num), hsd]
  -- Evaluate `d_e = (P * ρ).trace.re` and `a_e = (P * Rstar).trace.re` via `twoQubit_trace_pauli_expansion`
  have hde : (schmidtProj s * schmidtProj r).trace.re = 7225 / 7289 := by
    have hexp := twoQubit_trace_pauli_expansion (schmidtProj s) (schmidtProj r)
    rw [hP_eq, hρ_eq] at hexp ⊢
    have hPm := pauliState_moments ![0, 0, s] ![0, 0, s] (Matrix.diagonal ![d, -d, 1])
    have hρm := pauliState_moments ![0, 0, r] ![0, 0, r] (Matrix.diagonal ![b, -b, 1])
    rw [hPm.1, hρm.1] at hexp
    simp_rw [hPm.2.1, hρm.2.1, hPm.2.2.1, hρm.2.2.1, hPm.2.2.2, hρm.2.2.2] at hexp
    set lhs := (pauliState ![0, 0, s] ![0, 0, s] (Matrix.diagonal ![d, -d, 1]) *
      pauliState ![0, 0, r] ![0, 0, r] (Matrix.diagonal ![b, -b, 1])).trace
    have hre := congrArg Complex.re hexp
    simp [Fin.sum_univ_three, Matrix.diagonal] at hre
    dsimp only [r, b, s, d] at hre
    linarith
  have hae_eq : (schmidtProj s *
      pauliState (hIntegral (r ^ 2) • ![0, 0, r]) (hIntegral (r ^ 2) • ![0, 0, r])
        (Matrix.diagonal (qIntegral ![b, -b, 1]))).trace.re =
      (1 + 2 * r * s * hIntegral (r ^ 2) + 2 * d * qIntegral ![b, -b, 1] 0 +
        qIntegral ![b, -b, 1] 2) / 4 := by
    have hq1_neg : qIntegral ![b, -b, 1] 1 = -qIntegral ![b, -b, 1] 0 := by
      have hflip := qIntegral_sign_flip ![b, -b, 1] ![1, -1, 1] (fun k => by fin_cases k <;> simp) 1
      have hfun : (fun k : Fin 3 => (![1, -1, 1] : Fin 3 → ℝ) k * (![b, -b, 1] : Fin 3 → ℝ) k) = ![b, b, 1] := by
        funext k; fin_cases k <;> simp
      rw [hfun] at hflip
      have hperm := qIntegral_perm ![b, b, 1] (Equiv.swap (0 : Fin 3) 1) 0
      have hfun2 : (![b, b, 1] : Fin 3 → ℝ) ∘ Equiv.swap (0 : Fin 3) 1 = ![b, b, 1] := by
        funext k; fin_cases k <;> simp [Equiv.swap_apply_def]
      rw [hfun2, Equiv.swap_apply_left] at hperm
      have hflip0 := qIntegral_sign_flip ![b, -b, 1] ![1, -1, 1] (fun k => by fin_cases k <;> simp) 0
      rw [hfun] at hflip0
      simp at hflip hflip0
      linarith
    have hexp := twoQubit_trace_pauli_expansion (schmidtProj s)
      (pauliState (hIntegral (r ^ 2) • ![0, 0, r]) (hIntegral (r ^ 2) • ![0, 0, r])
        (Matrix.diagonal (qIntegral ![b, -b, 1])))
    rw [hP_eq] at hexp ⊢
    have hPm := pauliState_moments ![0, 0, s] ![0, 0, s] (Matrix.diagonal ![d, -d, 1])
    have hRm := pauliState_moments (hIntegral (r ^ 2) • ![0, 0, r]) (hIntegral (r ^ 2) • ![0, 0, r])
      (Matrix.diagonal (qIntegral ![b, -b, 1]))
    rw [hPm.1, hRm.1] at hexp
    simp_rw [hPm.2.1, hRm.2.1, hPm.2.2.1, hRm.2.2.1, hPm.2.2.2, hRm.2.2.2] at hexp
    set lhs := (pauliState ![0, 0, s] ![0, 0, s] (Matrix.diagonal ![d, -d, 1]) *
      pauliState (hIntegral (r ^ 2) • ![0, 0, r]) (hIntegral (r ^ 2) • ![0, 0, r])
        (Matrix.diagonal (qIntegral ![b, -b, 1]))).trace
    have hre := congrArg Complex.re hexp
    simp [Fin.sum_univ_three, Matrix.diagonal, hq1_neg] at hre
    have hcomm : s * (hIntegral (r ^ 2) * r) = r * s * hIntegral (r ^ 2) := by ring
    rw [hcomm] at hre
    have hring : 1 + r * s * hIntegral (r ^ 2) + r * s * hIntegral (r ^ 2) +
        (d * qIntegral ![b, -b, 1] 0 + d * qIntegral ![b, -b, 1] 0 + qIntegral ![b, -b, 1] 2) =
        1 + 2 * r * s * hIntegral (r ^ 2) + 2 * d * qIntegral ![b, -b, 1] 0 + qIntegral ![b, -b, 1] 2 := by ring
    rw [hring] at hre
    rw [← hre]; ring
  refine ⟨hde, ?_⟩
  rw [hae_eq, hde]
  -- Upper bound `q_1 = qIntegral ![b, -b, 1] 0` and `q_3 = qIntegral ![b, -b, 1] 2` via `sep_pointwise_upper 83`
  have hst := sepCertRun_sound 83
  set st := sepCertRun 83
  have hb2_eq : b ^ 2 = 1225 / 1369 := by dsimp only [b]; norm_num
  have hI52_val : cConst * ∫ u in (0 : ℝ)..1, betaDensity u *
      ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ)) = 1 / 3 := by
    have hdb := double_beta_inv_rpow_eq_tsum (a := (5 / 2 : ℝ)) (by norm_num) zero_le_one le_rfl
      (by simpa using summable_five_halves_beta)
    simp only [one_pow, mul_one] at hdb
    rw [hdb]
    have heq : ∑' j : ℕ, (pochhammer (5 / 2 : ℝ) j / (Nat.factorial j : ℝ)) *
        (pochhammer (1 / 2 : ℝ) j / pochhammer (5 / 2 : ℝ) j) ^ 2 = 3 * Real.pi / 8 := by
      rw [← tsum_isoCoeff]; apply tsum_congr; intro j; unfold isoCoeff
      have h5 := (pochhammer_pos (a := (5 / 2 : ℝ)) (by norm_num) j).ne'
      field_simp [h5]
    rw [heq]; unfold cConst; field_simp [Real.pi_ne_zero]; ring
  have hpoly_int : ∀ (seq : ℕ → ℝ),
      ∫ u in (0 : ℝ)..1, betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v * (∑ n ∈ Finset.range 83, seq n * (u * v) ^ n) =
      ∑ n ∈ Finset.range 83, seq n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2 := by
    intro seq
    have hterm_v : ∀ (n : ℕ) (u : ℝ),
        IntervalIntegrable (fun v => betaDensity v * (seq n * (u * v) ^ n)) volume 0 1 := fun n u =>
      betaDensity_intervalIntegrable.mul_continuousOn (by fun_prop)
    have hinner : ∀ u : ℝ,
        ∫ v in (0 : ℝ)..1, betaDensity v * (∑ n ∈ Finset.range 83, seq n * (u * v) ^ n) =
        ∑ n ∈ Finset.range 83, seq n * ∫ v in (0 : ℝ)..1, betaDensity v * (u * v) ^ n := by
      intro u
      have hrew : (fun v => betaDensity v * ∑ n ∈ Finset.range 83, seq n * (u * v) ^ n) =
          fun v => ∑ n ∈ Finset.range 83, betaDensity v * (seq n * (u * v) ^ n) := by
        funext v; rw [Finset.mul_sum]
      rw [hrew, intervalIntegral.integral_finsetSum fun n _ => hterm_v n u]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hrew2 : (fun v => betaDensity v * (seq n * (u * v) ^ n)) =
          fun v => seq n * (betaDensity v * (u * v) ^ n) := by funext v; ring
      rw [hrew2, intervalIntegral.integral_const_mul]
    simp_rw [hinner]
    have houter_n : ∀ n : ℕ, IntervalIntegrable
        (fun u => betaDensity u * (seq n * ∫ v in (0 : ℝ)..1, betaDensity v * (u * v) ^ n)) volume 0 1 := by
      intro n
      have heq : (fun u => betaDensity u * (seq n * ∫ v in (0 : ℝ)..1, betaDensity v * (u * v) ^ n)) =
          fun u => (seq n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n)) * (betaDensity u * u ^ n) := by
        funext u
        have h1 : ∀ v : ℝ, betaDensity v * (u * v) ^ n = u ^ n * (betaDensity v * v ^ n) := fun v => by
          rw [mul_pow]; ring
        simp_rw [h1]; rw [intervalIntegral.integral_const_mul, betaDensity_moment n]; ring
      rw [heq]
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        (betaDensity_mul_pow_integrableOn n)).const_mul _
    have hrew_u : (fun u => betaDensity u * ∑ n ∈ Finset.range 83, seq n * ∫ v in (0 : ℝ)..1, betaDensity v * (u * v) ^ n) =
        fun u => ∑ n ∈ Finset.range 83, betaDensity u * (seq n * ∫ v in (0 : ℝ)..1, betaDensity v * (u * v) ^ n) := by
      funext u; rw [Finset.mul_sum]
    rw [hrew_u, intervalIntegral.integral_finsetSum fun n _ => houter_n n]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hrew_c : (fun u => betaDensity u * (seq n * ∫ v in (0 : ℝ)..1, betaDensity v * (u * v) ^ n)) =
        fun u => seq n * (betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v * (u * v) ^ n) := by
      funext u; ring
    rw [hrew_c, intervalIntegral.integral_const_mul, double_beta_moment n]
  have hpi_lo := pi_bounds_d13.1
  have hpi_hi := pi_bounds_d13.2
  have hc_pos : 0 < cConst := by unfold cConst; have := Real.pi_pos; positivity
  have hc_hi : cConst < (8 : ℝ) * 10 ^ 13 / (9 * 31415926535897) := by
    unfold cConst; have := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hc_lo : (8 : ℝ) * 10 ^ 13 / (9 * 31415926535898) < cConst := by
    unfold cConst; have := Real.pi_pos
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hq_upper : ∀ (a : Fin 3) (scale : ℝ) (seq : ℕ → ℝ) (sumHi : ℕ),
      0 < scale →
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        (∏ k : Fin 3, (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          ((![b, -b, 1] : Fin 3 → ℝ) a / (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) a) ^ 2)) ≤
        scale * ((1 - u * v) ^ (-(5 / 2 : ℝ)) - ∑ n ∈ Finset.range 83, (sepP52 n - seq n) * (u * v) ^ n)) →
      (∑ n ∈ Finset.range 83, seq n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2 ≤
        (sumHi : ℝ) / (certScale : ℝ)) →
      qIntegral ![b, -b, 1] a ≤
        scale * (1 / 3 + ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535897)) * ((sumHi : ℝ) / (certScale : ℝ)) -
          ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535898)) * ((st.sumIso : ℝ) / (certScale : ℝ))) := by
    intro a scale seq sumHi hsc_pos hpt hsum_hi
    have ht_b : ∀ k : Fin 3, |(![b, -b, 1] : Fin 3 → ℝ) k| ≤ 1 := fun k => by
      fin_cases k <;> simp [b] <;> norm_num
    have houter_q := qIntegral_outer_integrable ht_b a
    have houter_5 := double_beta_inv_rpow_integrable (a := (5 / 2 : ℝ)) (by norm_num) summable_five_halves_beta
    have houter_p : IntervalIntegrable (fun u => betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v * ∑ n ∈ Finset.range 83, (sepP52 n - seq n) * (u * v) ^ n) volume 0 1 := by
      have hterm : ∀ n : ℕ, IntervalIntegrable (fun u => betaDensity u *
          ((sepP52 n - seq n) * ∫ v in (0 : ℝ)..1, betaDensity v * (u * v) ^ n)) volume 0 1 := fun n => by
        have heq : (fun u => betaDensity u * ((sepP52 n - seq n) * ∫ v in (0 : ℝ)..1, betaDensity v * (u * v) ^ n)) =
            fun u => ((sepP52 n - seq n) * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n)) *
              (betaDensity u * u ^ n) := by
          funext u
          have h1 : ∀ v : ℝ, betaDensity v * (u * v) ^ n = u ^ n * (betaDensity v * v ^ n) := fun v => by
            rw [mul_pow]; ring
          simp_rw [h1]; rw [intervalIntegral.integral_const_mul, betaDensity_moment n]; ring
        rw [heq]
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
          (betaDensity_mul_pow_integrableOn n)).const_mul _
      have hsum_i := IntervalIntegrable.sum (s := Finset.range 83) fun n _ => hterm n
      refine intervalIntegrable_congr_eq hsum_i fun u => ?_
      rw [Finset.sum_apply, ← Finset.mul_sum]
      congr 1
      have hrew : (fun v => betaDensity v * ∑ n ∈ Finset.range 83, (sepP52 n - seq n) * (u * v) ^ n) =
          fun v => ∑ n ∈ Finset.range 83, (sepP52 n - seq n) * (betaDensity v * (u * v) ^ n) := by
        funext v; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hrew, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ => (intervalIntegral.integral_const_mul _ _).symm
      · intro n _; exact (betaDensity_intervalIntegrable.mul_continuousOn (by fun_prop)).const_mul _
    have houter_rhs : IntervalIntegrable (fun u => scale * ((betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) -
        (betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v *
          ∑ n ∈ Finset.range 83, (sepP52 n - seq n) * (u * v) ^ n))) volume 0 1 :=
      (houter_5.sub houter_p).const_mul scale
    have hint_le : ∫ u in (0 : ℝ)..1, betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v *
          (∏ k : Fin 3, (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          ((![b, -b, 1] : Fin 3 → ℝ) a / (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) a) ^ 2)) ≤
        ∫ u in (0 : ℝ)..1, scale * ((betaDensity u *
          ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) -
          (betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v *
            ∑ n ∈ Finset.range 83, (sepP52 n - seq n) * (u * v) ^ n)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp houter_q)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp houter_rhs)
        measurableSet_Ioo fun u hu => ?_
      have hinner_5 : IntervalIntegrable (fun v => betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) volume 0 1 :=
        betaDensity_intervalIntegrable.mul_continuousOn fun v hv => by
          rw [Set.uIcc_of_le zero_le_one] at hv
          exact (continuousAt_one_sub_mul_rpow (by nlinarith [hu.1, hu.2, hv.1, hv.2])).continuousWithinAt
      have hinner_p : IntervalIntegrable (fun v => betaDensity v *
          ∑ n ∈ Finset.range 83, (sepP52 n - seq n) * (u * v) ^ n) volume 0 1 :=
        betaDensity_intervalIntegrable.mul_continuousOn (by
          refine Continuous.continuousOn (continuous_finsetSum _ fun n _ =>
            continuous_const.mul ((continuous_const.mul continuous_id).pow n)))
      have hinner_q : IntervalIntegrable (fun v => betaDensity v *
          (∏ k : Fin 3, (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
          ((![b, -b, 1] : Fin 3 → ℝ) a / (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) a) ^ 2))) volume 0 1 := by
        have hrew : (fun v => betaDensity v *
            (∏ k : Fin 3, (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
            ((![b, -b, 1] : Fin 3 → ℝ) a / (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) a) ^ 2))) =
            fun v => betaDensity v * ((∏ k : Fin 3, (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
              ((![b, -b, 1] : Fin 3 → ℝ) a / (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) a) ^ 2))) := by funext v; ring
        rw [hrew]
        refine betaDensity_intervalIntegrable.mul_continuousOn fun v hv => ?_
        rw [Set.uIcc_of_le zero_le_one] at hv
        have ht2 : ∀ k : Fin 3, ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2 ≤ 1 := fun k => by
          have := abs_le.mp (ht_b k); nlinarith
        have hpos : ∀ k : Fin 3, 0 < 1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2 := fun k =>
          one_sub_mul_mul_sq_pos hu.1 hu.2 hv.1 hv.2 (ht2 k)
        have hfac : ∀ k : Fin 3, ContinuousAt (fun z => (1 - u * z * ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ))) v := fun k => by
          have heq : (fun z : ℝ => (1 - u * z * ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ))) =
              fun z : ℝ => (1 - (u * ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2) * z) ^ (-(1 / 2 : ℝ)) := by funext z; ring_nf
          rw [heq]; exact continuousAt_one_sub_mul_rpow (by linarith [hpos k])
        have hprod_c : ContinuousAt (fun z => ∏ k : Fin 3, (1 - u * z * ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ))) v := by
          simp_rw [Fin.prod_univ_three]; exact ((hfac 0).mul (hfac 1)).mul (hfac 2)
        have hdiv_c : ContinuousAt (fun z => (![b, -b, 1] : Fin 3 → ℝ) a / (1 - u * z * ((![b, -b, 1] : Fin 3 → ℝ) a) ^ 2)) v :=
          continuousAt_const.div
            (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
            (hpos a).ne'
        exact (hprod_c.mul hdiv_c).continuousWithinAt
      have hrew_r : scale * ((betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) -
          (betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v * ∑ n ∈ Finset.range 83, (sepP52 n - seq n) * (u * v) ^ n)) =
          betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v *
            (scale * ((1 - u * v) ^ (-(5 / 2 : ℝ)) - ∑ n ∈ Finset.range 83, (sepP52 n - seq n) * (u * v) ^ n)) := by
        rw [← mul_sub, ← intervalIntegral.integral_sub hinner_5 hinner_p, mul_left_comm,
          ← intervalIntegral.integral_const_mul scale]
        congr 1; refine intervalIntegral.integral_congr fun v _ => by ring
      rw [hrew_r]
      refine mul_le_mul_of_nonneg_left ?_ (betaDensity_nonneg hu.1.le hu.2.le)
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hinner_r : IntervalIntegrable (fun v => betaDensity v *
          (scale * ((1 - u * v) ^ (-(5 / 2 : ℝ)) - ∑ n ∈ Finset.range 83, (sepP52 n - seq n) * (u * v) ^ n))) volume 0 1 :=
        intervalIntegrable_congr_eq ((hinner_5.sub hinner_p).const_mul scale) fun v => by ring
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hinner_q)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hinner_r)
        measurableSet_Ioo fun v hv => by
          have := hpt u hu v hv
          have hbv := betaDensity_nonneg hv.1.le hv.2.le
          have hmul := mul_le_mul_of_nonneg_left this hbv
          linarith
    have hrhs_eval : cConst * ∫ u in (0 : ℝ)..1, scale * ((betaDensity u *
        ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))) -
        (betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v *
          ∑ n ∈ Finset.range 83, (sepP52 n - seq n) * (u * v) ^ n)) =
        scale * (1 / 3 + cConst * ∑ n ∈ Finset.range 83, seq n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2 -
          cConst * ∑ n ∈ Finset.range 83, sepP52 n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub houter_5 houter_p,
        hpoly_int (fun n => sepP52 n - seq n)]
      have hsplit : ∑ n ∈ Finset.range 83, (sepP52 n - seq n) *
          (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2 =
          (∑ n ∈ Finset.range 83, sepP52 n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2) -
          ∑ n ∈ Finset.range 83, seq n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2 := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hsplit]
      set I5 := ∫ u in (0 : ℝ)..1, betaDensity u * ∫ v in (0 : ℝ)..1, betaDensity v * (1 - u * v) ^ (-(5 / 2 : ℝ))
      set S5 := ∑ n ∈ Finset.range 83, sepP52 n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2
      set Ss := ∑ n ∈ Finset.range 83, seq n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2
      calc cConst * (scale * (I5 - (S5 - Ss)))
          = scale * (cConst * I5 + cConst * Ss - cConst * S5) := by ring
        _ = scale * (1 / 3 + cConst * Ss - cConst * S5) := by rw [hI52_val]
    have hq_le1 : qIntegral ![b, -b, 1] a ≤
        scale * (1 / 3 + cConst * ∑ n ∈ Finset.range 83, seq n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2 -
          cConst * ∑ n ∈ Finset.range 83, sepP52 n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2) := by
      unfold qIntegral; rw [← hrhs_eval]; exact mul_le_mul_of_nonneg_left hint_le hc_pos.le
    have h1 : cConst * ∑ n ∈ Finset.range 83, seq n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2 ≤
        ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535897)) * ((sumHi : ℝ) / (certScale : ℝ)) := by
      calc cConst * ∑ n ∈ Finset.range 83, seq n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2
          ≤ cConst * ((sumHi : ℝ) / (certScale : ℝ)) := mul_le_mul_of_nonneg_left hsum_hi hc_pos.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hc_hi.le (by positivity)
    have h2 : ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535898)) * ((st.sumIso : ℝ) / (certScale : ℝ)) ≤
        cConst * ∑ n ∈ Finset.range 83, sepP52 n * (pochhammer (1 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) ^ 2 := by
      have hiso_le := hst.2.2.2.2.2.2.2.2
      calc _ ≤ cConst * ((st.sumIso : ℝ) / (certScale : ℝ)) := mul_le_mul_of_nonneg_right hc_lo.le (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hiso_le hc_pos.le
    calc qIntegral ![b, -b, 1] a ≤ _ := hq_le1
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hsc_pos.le
  -- Instantiate for `q_1` (`a = 0, scale = b`) and `q_3` (`a = 2, scale = 1`)
  have hv0 : (![b, -b, 1] : Fin 3 → ℝ) 0 = b := rfl
  have hv1 : (![b, -b, 1] : Fin 3 → ℝ) 1 = -b := rfl
  have hv2 : (![b, -b, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  have hq1_ub : qIntegral ![b, -b, 1] 0 ≤
      b * (1 / 3 + ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535897)) * ((st.sumV : ℝ) / (certScale : ℝ)) -
        ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535898)) * ((st.sumIso : ℝ) / (certScale : ℝ))) := by
    refine hq_upper 0 b (sepV (1225 / 1369)) st.sumV (by dsimp only [b]; norm_num) ?_ hst.2.2.2.2.2.2.1
    intro u hu v hv
    have hz0 : 0 < u * v := mul_pos hu.1 hv.1
    have hz1 : u * v < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
    have h1mbz : 0 < 1 - (1225 / 1369 : ℝ) * (u * v) := by nlinarith
    have hpt := (sep_pointwise_upper 83 (b2 := 1225 / 1369) (by norm_num) (by norm_num) hz0 hz1).1
    have hprod_eq : (∏ k : Fin 3, (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
        ((![b, -b, 1] : Fin 3 → ℝ) 0 / (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) 0) ^ 2)) =
        b * ((1 - (1225 / 1369 : ℝ) * (u * v)) ^ (-(2 : ℝ)) * (1 - u * v) ^ (-(1 / 2 : ℝ))) := by
      rw [Fin.prod_univ_three, hv0, hv1, hv2, neg_sq, one_pow, mul_one, hb2_eq]
      have hcomm : 1 - u * v * (1225 / 1369 : ℝ) = 1 - (1225 / 1369 : ℝ) * (u * v) := by ring
      rw [hcomm]
      have hpow : (1 - (1225 / 1369 : ℝ) * (u * v)) ^ (-(1 / 2 : ℝ)) *
          (1 - (1225 / 1369 : ℝ) * (u * v)) ^ (-(1 / 2 : ℝ)) /
          (1 - (1225 / 1369 : ℝ) * (u * v)) = (1 - (1225 / 1369 : ℝ) * (u * v)) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add h1mbz, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h1mbz]
        congr 1; norm_num
      calc _ = b * (((1 - (1225 / 1369 : ℝ) * (u * v)) ^ (-(1 / 2 : ℝ)) *
            (1 - (1225 / 1369 : ℝ) * (u * v)) ^ (-(1 / 2 : ℝ)) /
            (1 - (1225 / 1369 : ℝ) * (u * v))) * (1 - u * v) ^ (-(1 / 2 : ℝ))) := by ring
        _ = _ := by rw [hpow]
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_left hpt (by dsimp only [b]; norm_num)
  have hq3_ub : qIntegral ![b, -b, 1] 2 ≤
      1 * (1 / 3 + ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535897)) * ((st.sumW : ℝ) / (certScale : ℝ)) -
        ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535898)) * ((st.sumIso : ℝ) / (certScale : ℝ))) := by
    refine hq_upper 2 1 (sepW (1225 / 1369)) st.sumW zero_lt_one ?_ hst.2.2.2.2.2.2.2.1
    intro u hu v hv
    have hz0 : 0 < u * v := mul_pos hu.1 hv.1
    have hz1 : u * v < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
    have h1mbz : 0 < 1 - (1225 / 1369 : ℝ) * (u * v) := by nlinarith
    have h1mz : 0 < 1 - u * v := by linarith
    have hpt := (sep_pointwise_upper 83 (b2 := 1225 / 1369) (by norm_num) (by norm_num) hz0 hz1).2
    have hprod_eq : (∏ k : Fin 3, (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) k) ^ 2) ^ (-(1 / 2 : ℝ))) *
        ((![b, -b, 1] : Fin 3 → ℝ) 2 / (1 - u * v * ((![b, -b, 1] : Fin 3 → ℝ) 2) ^ 2)) =
        1 * ((1 - (1225 / 1369 : ℝ) * (u * v)) ^ (-(1 : ℝ)) * (1 - u * v) ^ (-(3 / 2 : ℝ))) := by
      rw [Fin.prod_univ_three, hv0, hv1, hv2, neg_sq, one_pow, mul_one, hb2_eq]
      have hcomm : 1 - u * v * (1225 / 1369 : ℝ) = 1 - (1225 / 1369 : ℝ) * (u * v) := by ring
      rw [hcomm]
      have hpow1 : (1 - (1225 / 1369 : ℝ) * (u * v)) ^ (-(1 / 2 : ℝ)) *
          (1 - (1225 / 1369 : ℝ) * (u * v)) ^ (-(1 / 2 : ℝ)) =
          (1 - (1225 / 1369 : ℝ) * (u * v)) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add h1mbz]; congr 1; norm_num
      have hpow2 : (1 - u * v) ^ (-(1 / 2 : ℝ)) / (1 - u * v) = (1 - u * v) ^ (-(3 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h1mz]; congr 1; norm_num
      calc _ = 1 * (((1 - (1225 / 1369 : ℝ) * (u * v)) ^ (-(1 / 2 : ℝ)) *
            (1 - (1225 / 1369 : ℝ) * (u * v)) ^ (-(1 / 2 : ℝ))) *
            ((1 - u * v) ^ (-(1 / 2 : ℝ)) / (1 - u * v))) := by ring
        _ = _ := by rw [hpow1, hpow2]
    rw [hprod_eq]; exact mul_le_mul_of_nonneg_left hpt zero_le_one
  -- Upper bound `hIntegral (r ^ 2)` via `sepHRun 8`
  have hH_st := sepHRun_sound 8
  set hst8 := sepHRun 8
  have hh_ub : hIntegral (r ^ 2) ≤
      (4 * 10 ^ 13 / 31415926535897 : ℝ) * ((hst8.2.2 : ℝ) / (certScale : ℝ)) +
      (hst8.2.1 : ℝ) / (2 * (certScale : ℝ)) := by
    have hr2_eq : r ^ 2 = 144 / 1369 := by dsimp only [r]; norm_num
    rw [hr2_eq, hIntegral_eq_tsum (by norm_num) (by norm_num)]
    have hsumm : Summable (fun m : ℕ => isoCoeff m * (144 / 1369 : ℝ) ^ m) :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (isoCoeff_pos m).le (by positivity))
        (fun m => mul_le_of_le_one_right (isoCoeff_pos m).le (pow_le_one₀ (by norm_num) (by norm_num)))
        summable_isoCoeff
    rw [← hsumm.sum_add_tsum_nat_add 8, mul_add]
    have hhead : (4 / (3 * Real.pi)) * ∑ m ∈ Finset.range 8, isoCoeff m * (144 / 1369 : ℝ) ^ m ≤
        (4 * 10 ^ 13 / 31415926535897 : ℝ) * ((hst8.2.2 : ℝ) / (certScale : ℝ)) := by
      have hterm_eq : ∀ m : ℕ, isoCoeff m = 3 * (sepP12 m / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) := by
        intro m; unfold isoCoeff sepP12
        have hmu := pochhammer_half_div_five_halves m
        have h5 := (pochhammer_pos (a := (5 / 2 : ℝ)) (by norm_num) m).ne'
        have hf : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
        have hd : (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) ≠ 0 := by positivity
        have h1 : pochhammer (1 / 2 : ℝ) m = pochhammer (5 / 2 : ℝ) m * (3 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) := by
          rw [← hmu]; field_simp [h5]
        rw [sq, h1]; field_simp [h5, hf, hd]
      have hsum_eq : (4 / (3 * Real.pi)) * ∑ m ∈ Finset.range 8, isoCoeff m * (144 / 1369 : ℝ) ^ m =
          (4 / Real.pi) * ∑ m ∈ Finset.range 8,
            (sepP12 m / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) * (144 / 1369 : ℝ) ^ m := by
        simp_rw [hterm_eq, mul_assoc, ← Finset.mul_sum]; field_simp [Real.pi_ne_zero]
      rw [hsum_eq]
      have h4pi : 4 / Real.pi ≤ 4 * 10 ^ 13 / 31415926535897 := by
        rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith
      calc _ ≤ (4 / Real.pi) * ((hst8.2.2 : ℝ) / (certScale : ℝ)) :=
            mul_le_mul_of_nonneg_left hH_st.2.2 (by have := Real.pi_pos; positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right h4pi (by positivity)
    have htail : (4 / (3 * Real.pi)) * ∑' m : ℕ, isoCoeff (m + 8) * (144 / 1369 : ℝ) ^ (m + 8) ≤
        (hst8.2.1 : ℝ) / (2 * (certScale : ℝ)) := by
      have h1 : ∑' m : ℕ, isoCoeff (m + 8) * (144 / 1369 : ℝ) ^ (m + 8) ≤
          (144 / 1369 : ℝ) ^ 8 * ∑' m : ℕ, isoCoeff (m + 8) := by
        rw [← tsum_mul_left]
        refine ((summable_nat_add_iff 8).mpr hsumm).tsum_le_tsum (fun m => ?_)
          (((summable_nat_add_iff 8).mpr summable_isoCoeff).mul_left _)
        rw [pow_add]
        have hle1 : (144 / 1369 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc isoCoeff (m + 8) * ((144 / 1369 : ℝ) ^ m * (144 / 1369 : ℝ) ^ 8)
            = (144 / 1369 : ℝ) ^ 8 * (isoCoeff (m + 8) * (144 / 1369 : ℝ) ^ m) := by ring
          _ ≤ (144 / 1369 : ℝ) ^ 8 * isoCoeff (m + 8) :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (isoCoeff_pos _).le hle1) (by positivity)
      have h2 : ∑' m : ℕ, isoCoeff (m + 8) ≤ 3 * Real.pi / 8 := by
        rw [← tsum_isoCoeff]
        have hsp := summable_isoCoeff.sum_add_tsum_nat_add 8
        have hsnn : 0 ≤ ∑ m ∈ Finset.range 8, isoCoeff m := Finset.sum_nonneg fun m _ => (isoCoeff_pos m).le
        linarith
      have h3 : (4 / (3 * Real.pi)) * ((144 / 1369 : ℝ) ^ 8 * (3 * Real.pi / 8)) =
          (144 / 1369 : ℝ) ^ 8 / 2 := by field_simp [Real.pi_ne_zero]; ring
      calc (4 / (3 * Real.pi)) * ∑' m : ℕ, isoCoeff (m + 8) * (144 / 1369 : ℝ) ^ (m + 8)
          ≤ (4 / (3 * Real.pi)) * ((144 / 1369 : ℝ) ^ 8 * (3 * Real.pi / 8)) :=
            mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity)))
              (by have := Real.pi_pos; positivity)
        _ = (144 / 1369 : ℝ) ^ 8 / 2 := h3
        _ ≤ ((hst8.2.1 : ℝ) / (certScale : ℝ)) / 2 := div_le_div_of_nonneg_right hH_st.2.1 (by norm_num)
        _ = (hst8.2.1 : ℝ) / (2 * (certScale : ℝ)) := by ring
    linarith
  -- Final exact `QPair` check `< 4983 / 10000 * 7225 / 7289` via pure-integer `decide`!
  let q_h := qAdd (qMul (qFrac (4 * 10 ^ 13) 31415926535897) (qFrac hst8.2.2 certScale))
    (qFrac hst8.2.1 (2 * certScale))
  let q_cHi := qFrac (8 * 10 ^ 13) (9 * 31415926535897)
  let q_cLo := qFrac (8 * 10 ^ 13) (9 * 31415926535898)
  let q_iso := qMul q_cLo (qFrac st.sumIso certScale)
  let q_q1 := qMul (qFrac 35 37) (qSub (qAdd (qFrac 1 3) (qMul q_cHi (qFrac st.sumV certScale))) q_iso)
  let q_q3 := qSub (qAdd (qFrac 1 3) (qMul q_cHi (qFrac st.sumW certScale))) q_iso
  let q_num := qAdd (qAdd (qAdd (qOfNat 1) (qMul (qFrac (2 * 12 * 28) (37 * 197)) q_h))
    (qMul (qFrac (2 * 195) 197) q_q1)) q_q3
  let q_lhs := qMul (qFrac 1 4) q_num
  let q_rhs := qFrac (4983 * 7225) (10000 * 7289)
  have hfinal_q : qLt q_lhs q_rhs = true := sepFinalCheck_ok
  have hS_nat : 0 < certScale := by unfold certScale; positivity
  have hfinal_r :
      (1 + 2 * r * s *
          ((4 * 10 ^ 13 / 31415926535897 : ℝ) * ((hst8.2.2 : ℝ) / (certScale : ℝ)) +
            (hst8.2.1 : ℝ) / (2 * (certScale : ℝ))) +
        2 * d * (b * (1 / 3 + ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535897)) * ((st.sumV : ℝ) / (certScale : ℝ)) -
            ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535898)) * ((st.sumIso : ℝ) / (certScale : ℝ)))) +
        1 * (1 / 3 + ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535897)) * ((st.sumW : ℝ) / (certScale : ℝ)) -
            ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535898)) * ((st.sumIso : ℝ) / (certScale : ℝ)))) / 4 <
      (4983 / 10000 : ℝ) * (7225 / 7289) := by
    have h := qLt_sound hfinal_q
    dsimp only [q_lhs, q_rhs, q_num, q_h, q_q1, q_q3, q_iso, q_cHi, q_cLo, r, b, s, d] at h ⊢
    simp only [qVal_add, qVal_sub, qVal_mul, qVal_ofNat,
      qVal_frac _ (by omega : 0 < 4),
      qVal_frac _ (by omega : 0 < 3),
      qVal_frac _ (by omega : 0 < 37),
      qVal_frac _ (by omega : 0 < 197),
      qVal_frac _ (by omega : 0 < 37 * 197),
      qVal_frac _ (by omega : 0 < 10000 * 7289),
      qVal_frac _ (by omega : 0 < 31415926535897),
      qVal_frac _ (by omega : 0 < 9 * 31415926535897),
      qVal_frac _ (by omega : 0 < 9 * 31415926535898),
      qVal_frac _ hS_nat,
      qVal_frac _ (by omega : 0 < 2 * certScale)] at h
    push_cast at h; linarith
  have hlin : (1 + 2 * r * s * hIntegral (r ^ 2) + 2 * d * qIntegral ![b, -b, 1] 0 +
      qIntegral ![b, -b, 1] 2) / 4 ≤
      (1 + 2 * r * s *
          ((4 * 10 ^ 13 / 31415926535897 : ℝ) * ((hst8.2.2 : ℝ) / (certScale : ℝ)) +
            (hst8.2.1 : ℝ) / (2 * (certScale : ℝ))) +
        2 * d * (b * (1 / 3 + ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535897)) * ((st.sumV : ℝ) / (certScale : ℝ)) -
            ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535898)) * ((st.sumIso : ℝ) / (certScale : ℝ)))) +
        1 * (1 / 3 + ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535897)) * ((st.sumW : ℝ) / (certScale : ℝ)) -
            ((8 : ℝ) * 10 ^ 13 / (9 * 31415926535898)) * ((st.sumIso : ℝ) / (certScale : ℝ)))) / 4 := by
    have hrs_nn : 0 ≤ 2 * r * s := by dsimp only [r, s]; norm_num
    have hd_nn : 0 ≤ 2 * d := by dsimp only [d]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hh_ub hrs_nn
    have h2 := mul_le_mul_of_nonneg_left hq1_ub hd_nn
    linarith [h1, h2, hq3_ub]
  linarith

end QuantumGaussianRounding
