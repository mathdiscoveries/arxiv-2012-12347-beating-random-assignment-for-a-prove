/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QuantumGaussianRounding

/-!
# Domain-Model Calibration and Hypothesis-Satisfiability Witnesses (`Sanity`)

Exercises all 40 public domain definitions exported in `Challenge.lean` on
concrete affirmative and negative examples (Pauli algebra, Bloch states,
Kronecker products, two-qubit states/projectors/strict quadraticity, multi-qubit
embeddings and product states, Problem 7 SDP feasibility/objective/optimum,
Gaussian rounding maps `gaussW`/`gaussX`/`roundedSign`/`unitNormalize`/
`roundedDir`/`roundedState`/`expectedEdgeValue`/`expectedHamiltonianValue`,
special functions `cConst`/`pochhammer`/`fSeriesTerm`/`fIso`, constants
`B1`/`B2`/`B3`/`C1`/`boundB`/`boundC`, and explicit witness projectors
`P2_proj`/`singletVec`/`P3_proj`/`schmidtVec`/`schmidtProj`).

Also provides explicit premise-set satisfiability witnesses (distinct from
outer-binder instantiations) for every conditional compared theorem in
`Challenge.lean` (`C3`–`C12`, `C14`), standalone negative tests (`¬` / `≠`)
for the 39 public definitions that are not abbreviations (all but `SDPIdx`), and
concrete applications of `C3`–`C6`, `C8`–`C12` and `C14`.
-/

@[expose] public section

namespace QuantumGaussianRounding.Sanity

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory QuantumGaussianRounding

/-! ## 1. Calibration Examples Using the 40 Public Definitions -/

/-- `pauli`: algebraic multiplication, involution, and distinctness checks. -/
lemma sanity_pauli :
    pauli 0 * pauli 0 = 1 ∧
    pauli 0 * pauli 1 = Complex.I • pauli 2 ∧
    pauli 0 ≠ pauli 1 := by
  refine ⟨pauli_sq 0, pauli_mul_table.1, fun h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [pauli] at h01
  have him := congrArg Complex.im h01
  norm_num at him

/-- `blochMat`: affirmative PSD/pure-state checks and negative check outside the Bloch ball (`‖v‖ > 1`). -/
lemma sanity_blochMat :
    blochMat 0 = ((1 : ℂ) / 2) • 1 ∧
    (blochMat 0).PosSemidef ∧
    (blochMat ![0, 0, 1]) 0 0 = 1 ∧
    (blochMat ![0, 0, 1]) 1 1 = 0 ∧
    ¬ (blochMat ![2, 0, 0]).PosSemidef := by
  refine ⟨?_, blochMat_posSemidef (by simp), ?_, ?_, ?_⟩
  · ext i j; simp [blochMat]
  · simp [blochMat, pauli, Fin.sum_univ_three]; ring
  · simp [blochMat, pauli, Fin.sum_univ_three]
  · intro hpsd
    -- Vector `(1, -1)` gives quadratic form `⟨v, (I + 2 σ_1)/2 v⟩ = -1 < 0`
    let v : Fin 2 → ℂ := ![1, -1]
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    have hval : (star v ⬝ᵥ (blochMat ![2, 0, 0]).mulVec v).re = -1 := by
      simp [v, blochMat, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    have hre := (Complex.le_def.mp hq).1
    rw [hval] at hre
    simp at hre
    linarith

/-- `twoQubitKron`: identity preservation and explicit affirmative/negative entry checks. -/
lemma sanity_twoQubitKron :
    twoQubitKron 1 1 = 1 ∧
    twoQubitKron (pauli 0) (pauli 2) (0, 0) (1, 0) = 1 ∧
    twoQubitKron (pauli 0) (pauli 2) (0, 0) (0, 0) = 0 := by
  refine ⟨twoQubitKron_one_one, ?_, ?_⟩ <;> simp [twoQubitKron, pauli]

/-- `IsTwoQubitState`: affirmative (maximally mixed and pure Schmidt state) and negative (trace ≠ 1). -/
lemma sanity_IsTwoQubitState :
    IsTwoQubitState (((1 : ℂ) / 4) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ∧
    IsTwoQubitState (schmidtProj 0) ∧
    ¬ IsTwoQubitState (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∧
    ¬ IsTwoQubitState (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  refine ⟨⟨Matrix.PosSemidef.one.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩),
      by rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]; norm_num⟩,
    (schmidtProj_isProjector_and_state (v := 0) le_rfl zero_le_one).2, ?_, ?_⟩
  · intro h; have htr := h.2; rw [Matrix.trace_one] at htr; norm_num at htr
  · intro h; have htr := h.2; rw [Matrix.trace_zero] at htr; norm_num at htr

/-- `IsTwoQubitProjector`: affirmative (`P2_proj`, `P3_proj`, `schmidtProj (28/197)`) and
    negative (`(1/2) • I` fails idempotency; `I • 1` fails Hermiticity). -/
lemma sanity_IsTwoQubitProjector :
    IsTwoQubitProjector P2_proj ∧
    IsTwoQubitProjector P3_proj ∧
    IsTwoQubitProjector (schmidtProj (28 / 197)) ∧
    ¬ IsTwoQubitProjector (((1 : ℂ) / 2) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ∧
    ¬ IsTwoQubitProjector (Complex.I • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := by
  obtain ⟨e2, _, _, _, _, hP2, _, _, _, _, _, _, _, _, _⟩ := optimal_sharpness_rankTwo
  obtain ⟨e3, _, _, _, _, hP3, _, _, _, _, _, _, _, _, _⟩ := optimal_sharpness_rankThree
  refine ⟨hP2 ▸ e2.isProjector, hP3 ▸ e3.isProjector,
    (schmidtProj_isProjector_and_state (v := 28 / 197) (by norm_num) (by norm_num)).1, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h.2 (0, 0)) (0, 0)
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    norm_num at h00
  · intro h
    have h00 := congrFun (congrFun h.1.eq (0, 0)) (0, 0)
    simp [Matrix.conjTranspose_apply] at h00
    have him := congrArg Complex.im h00
    norm_num at him

/-- `IsStrictlyQuadratic`: affirmative (`P2_proj`, `P3_proj`) and negative (`schmidtProj (28/197)`
    has non-vanishing `σ_3 ⊗ I` moment `28/197 ≠ 0`). -/
lemma sanity_IsStrictlyQuadratic :
    IsStrictlyQuadratic P2_proj ∧
    IsStrictlyQuadratic P3_proj ∧
    ¬ IsStrictlyQuadratic (schmidtProj (28 / 197)) := by
  obtain ⟨e2, _, _, _, _, hP2, _, hsq2, _, _, _, _, _, _, _⟩ := optimal_sharpness_rankTwo
  obtain ⟨e3, _, _, _, _, hP3, _, hsq3, _, _, _, _, _, _, _⟩ := optimal_sharpness_rankThree
  refine ⟨hP2 ▸ hsq2, hP3 ▸ hsq3, fun hsq => ?_⟩
  have h1 := (hsq 2).1
  rw [schmidtProj_eq_pauliState (by norm_num) (by norm_num),
    (pauliState_moments _ _ _).2.1 2] at h1
  norm_num at h1

/-- `embedTwoQubit`, `productState`, `WeightedEdge`, `hamiltonian`, `IsMultiQubitState`:
    the 3-qubit embedding of `P2_proj` on sites `0, 2` has entry `1/2` at `x = y = ![0, 1, 0]` and
    entry `0` at `x = ![0, 0, 0]`, `y = ![0, 1, 0]`; `productState 0` is a valid multi-qubit state while `0` is not;
    `hamiltonian [] = 0`. -/
lemma sanity_multiQubit_embedding_and_states :
    embedTwoQubit (n := 3) 0 2 P2_proj ![0, 1, 0] ![0, 1, 0] = 1 / 2 ∧
    embedTwoQubit (n := 3) 0 2 P2_proj ![0, 0, 0] ![0, 1, 0] = 0 ∧
    IsMultiQubitState (productState (n := 2) (fun _ => 0)) ∧
    ¬ IsMultiQubitState (0 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) ∧
    hamiltonian ([] : List (WeightedEdge 2)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · simp [embedTwoQubit, P2_proj, twoQubitKron, pauli]
  · have hnot : ¬(∀ k : Fin 3, k ≠ 0 → k ≠ 2 → (![(0 : Fin 2), 0, 0] : Fin 3 → Fin 2) k =
        (![(0 : Fin 2), 1, 0] : Fin 3 → Fin 2) k) := fun h => by
      have h1 := h 1 (by decide) (by decide)
      simp at h1
    simp [embedTwoQubit, hnot]
  · have hprod : productState (n := 2) (fun _ => 0) =
        ((1 : ℂ) / 4) • (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) := by
      ext x y
      simp only [productState, blochMat, Pi.zero_apply, Complex.ofReal_zero, zero_smul,
        Finset.sum_const_zero, add_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.prod_univ_two]
      by_cases hxy : x = y
      · subst hxy; simp; ring
      · have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
          by_contra hall; push Not at hall
          exact hxy (funext fun k => by fin_cases k <;> [exact hall.1; exact hall.2])
        rcases hne with h0 | h1
        · simp [hxy, h0]
        · simp [hxy, h1]
    rw [hprod]
    refine ⟨Matrix.PosSemidef.one.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩), ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  · intro h; have htr := h.2; rw [Matrix.trace_zero] at htr; norm_num at htr

/-- `lambdaMax`, `SDPIdx`, `IsSDPFeasible`, `sdpObjective`, `sdpOptimum`:
    affirmative feasibility (`M = 1`, `ρ_e = I/4`), negative feasibility (`M = 0` fails `M none none = 1`),
    and exact evaluation on the empty instance (`lambdaMax = sdpOptimum = 0`). -/
lemma sanity_sdp_and_lambdaMax :
    IsSDPFeasible ([] : List (WeightedEdge 2)) (1 : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (fun idx => idx.elim0) ∧
    ¬ IsSDPFeasible ([] : List (WeightedEdge 2)) (0 : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (fun idx => idx.elim0) ∧
    sdpObjective ([] : List (WeightedEdge 2)) (fun idx => idx.elim0) = 0 ∧
    sdpOptimum ([] : List (WeightedEdge 2)) = 0 ∧
    lambdaMax (hamiltonian ([] : List (WeightedEdge 2))) = 0 := by
  have hfeas1 : IsSDPFeasible ([] : List (WeightedEdge 2)) (1 : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (fun idx => idx.elim0) := by
    have h := sdp_feasible_nonempty ([] : List (WeightedEdge 2))
    convert h using 1
    funext idx; exact idx.elim0
  refine ⟨hfeas1, fun h => by have := h.2.1; simp at this, by simp [sdpObjective], ?_, ?_⟩
  · obtain ⟨M, ρ, _, hopt, _⟩ := exists_sdp_optimum ([] : List (WeightedEdge 2))
    rw [← hopt]; simp [sdpObjective]
  · unfold lambdaMax hamiltonian
    have hset : {v : ℝ | ∃ ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
        IsMultiQubitState ρ ∧ v = ((([] : List (WeightedEdge 2)).map
          (fun e => (e.weight : ℂ) • embedTwoQubit e.site1 e.site2 e.proj)).sum * ρ).trace.re} = {0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.map_nil, List.sum_nil,
        Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
      exact ⟨fun ⟨_, _, hv⟩ => hv, fun hv => ⟨productState (n := 2) (fun _ => 0),
        sanity_multiQubit_embedding_and_states.2.2.1, hv⟩⟩
    rw [hset, csSup_singleton]

/-- `stdGauss`, `gaussW`, `gaussX`, `roundedSign`, `unitNormalize`, `roundedDir`, `roundedState`,
    `expectedHamiltonianValue`: both branches of `roundedSign` and `unitNormalize`,
    explicit Gaussian linear forms, probability mass `1`, and expected Hamiltonian evaluation on the
    empty edge list. -/
lemma sanity_gaussian_rounding_defs :
    stdGauss 2 Set.univ = 1 ∧
    roundedSign (-1) = -1 ∧
    roundedSign 0 = 1 ∧
    roundedSign 1 = 1 ∧
    unitNormalize ![3, 4, 0] = ![3 / 5, 4 / 5, 0] ∧
    unitNormalize 0 = ![1, 0, 0] ∧
    gaussW (n := 1) (m := 1) (Matrix.of fun _ _ => (1 : ℝ)) ![7] = 7 ∧
    gaussX (n := 1) (m := 1) (Matrix.of fun _ _ => (2 : ℝ)) 0 ![3] 0 = 6 ∧
    roundedDir (n := 1) (m := 1) (Matrix.of fun _ _ => (1 : ℝ)) 0 ![-1] = ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] ∧
    (roundedState (n := 1) (m := 1) (Matrix.of fun _ _ => (1 : ℝ)) ![1]).trace = 1 ∧
    expectedHamiltonianValue (n := 2) (m := 1) (Matrix.of fun _ _ => (0 : ℝ)) [] = 0 := by
  refine ⟨by unfold stdGauss; simp,
    by unfold roundedSign; norm_num,
    by unfold roundedSign; norm_num,
    by unfold roundedSign; norm_num,
    ?_, ?_,
    by simp [gaussW],
    by simp [gaussX]; norm_num,
    ?_, ?_, ?_⟩
  · funext a
    have hsq : Real.sqrt (∑ k : Fin 3, ((![3, 4, 0] : Fin 3 → ℝ) k) ^ 2) = 5 := by
      rw [show (∑ k : Fin 3, ((![3, 4, 0] : Fin 3 → ℝ) k) ^ 2) = 5 ^ 2 by
        simp [Fin.sum_univ_three]; norm_num, Real.sqrt_sq (by norm_num)]
    have h5 : (5 : ℝ) ≠ 0 := by norm_num
    simp only [unitNormalize, hsq, h5, ↓reduceIte]
    fin_cases a <;> simp
  · funext a
    have h0 : Real.sqrt (∑ k : Fin 3, ((0 : Fin 3 → ℝ) k) ^ 2) = 0 := by simp
    simp only [unitNormalize, h0, ↓reduceIte]
    fin_cases a <;> simp
  · funext a
    have hw : gaussW (n := 1) (m := 1) (Matrix.of fun _ _ => (1 : ℝ)) ![-1] = -1 := by
      simp [gaussW]
    have hx : gaussX (n := 1) (m := 1) (Matrix.of fun _ _ => (1 : ℝ)) 0 ![-1] = fun _ => -1 := by
      funext k; simp [gaussX]
    have hsq : Real.sqrt (∑ _k : Fin 3, ((-1 : ℝ)) ^ 2) = Real.sqrt 3 := by
      rw [show (∑ _k : Fin 3, ((-1 : ℝ)) ^ 2) = 3 by simp [Fin.sum_univ_three]]
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hneg : (-1 : ℝ) < 0 := by norm_num
    simp only [roundedDir, hw, hx, roundedSign, hneg, ↓reduceIte, unitNormalize, hsq, h3]
    fin_cases a <;> simp <;> ring
  · unfold roundedState productState
    simp only [Matrix.trace, Matrix.diag, Fin.prod_univ_one]
    have htr := blochMat_trace (roundedDir (n := 1) (m := 1) (Matrix.of fun _ _ => (1 : ℝ)) 0 ![1])
    rw [Matrix.trace] at htr
    simp only [Matrix.diag, Fin.sum_univ_two] at htr ⊢
    have hsum : ∑ x : Fin 1 → Fin 2, blochMat (roundedDir (n := 1) (m := 1)
        (Matrix.of fun _ _ => (1 : ℝ)) 0 ![1]) (x 0) (x 0) =
        blochMat (roundedDir (n := 1) (m := 1) (Matrix.of fun _ _ => (1 : ℝ)) 0 ![1]) 0 0 +
        blochMat (roundedDir (n := 1) (m := 1) (Matrix.of fun _ _ => (1 : ℝ)) 0 ![1]) 1 1 := by
      have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
        (fun x : Fin 1 → Fin 2 => blochMat (roundedDir (n := 1) (m := 1)
          (Matrix.of fun _ _ => (1 : ℝ)) 0 ![1]) (x 0) (x 0))
        (fun b : Fin 2 => blochMat (roundedDir (n := 1) (m := 1)
          (Matrix.of fun _ _ => (1 : ℝ)) 0 ![1]) b b) (fun _ => rfl)
      rw [heq, Fin.sum_univ_two]
    rw [hsum, htr]
  · unfold expectedHamiltonianValue hamiltonian; simp

/-- `cConst`, `pochhammer`, `fSeriesTerm`, `fIso`, `B1`, `B2`, `B3`, `C1`, `boundB`, `boundC`:
    concrete evaluations and monotonicity checks. -/
lemma sanity_special_functions_and_constants :
    cConst = 8 / (9 * Real.pi) ∧
    pochhammer (1 / 2) 0 = 1 ∧
    pochhammer (1 / 2) 2 = 3 / 4 ∧
    fSeriesTerm (1 / 3) 0 = 1 ∧
    fIso 0 = 0 ∧
    fIso 1 = 1 / 3 ∧
    boundB 1 = B1 ∧ boundB 2 = B2 ∧ boundB 3 = B3 ∧ boundB 4 = 1 ∧
    boundC 1 = C1 ∧ boundC 2 = B2 ∧ boundC 3 = B3 ∧ boundC 4 = 1 ∧
    B1 < C1 ∧ C1 < B2 ∧ B2 < B3 := by
  refine ⟨rfl, rfl, by unfold pochhammer; simp [Finset.prod_range_succ]; norm_num,
    by unfold fSeriesTerm pochhammer; simp, fIso_zero, fIso_one,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    constants_mono.1, constants_mono.2.1, constants_mono.2.2.1⟩

/-- `P2_proj`, `singletVec`, `P3_proj`, `schmidtVec`, `schmidtProj`:
    exact rank and vector-component calibrations. -/
lemma sanity_witness_projectors :
    P2_proj.rank = 2 ∧
    P3_proj.rank = 3 ∧
    (schmidtProj (28 / 197)).rank = 1 ∧
    singletVec (0, 1) = (1 : ℂ) / (Real.sqrt 2 : ℝ) ∧
    singletVec (0, 0) = 0 ∧
    schmidtVec 1 (0, 0) = 1 ∧
    schmidtVec 1 (1, 1) = 0 := by
  obtain ⟨e2, _, _, _, _, hP2, hr2, _, _, _, _, _, _, _, _⟩ := optimal_sharpness_rankTwo
  obtain ⟨e3, _, _, _, _, hP3, hr3, _, _, _, _, _, _, _, _⟩ := optimal_sharpness_rankThree
  obtain ⟨e1, _, _, _, _, hP1, hr1, _, _, _, _, _⟩ := rankOne_strict_separation
  refine ⟨hP2 ▸ hr2, hP3 ▸ hr3, hP1 ▸ hr1, rfl, rfl, ?_, ?_⟩
  · change ((Real.sqrt ((1 + 1) / 2) : ℝ) : ℂ) = 1; norm_num
  · change ((Real.sqrt ((1 - 1) / 2) : ℝ) : ℂ) = 0; norm_num

/-! ## 2. Standalone Negative Calibrations (`¬` / `≠`) for All 39 Non-Abbrev Public Definitions -/

lemma neg_pauli : pauli 0 ≠ pauli 1 := sanity_pauli.2.2

lemma neg_blochMat : ¬ (blochMat ![2, 0, 0]).PosSemidef := sanity_blochMat.2.2.2.2

lemma neg_twoQubitKron : twoQubitKron (pauli 0) (pauli 2) (0, 0) (0, 0) ≠ 1 := by
  rw [sanity_twoQubitKron.2.2]; exact zero_ne_one

lemma neg_IsTwoQubitState : ¬ IsTwoQubitState (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  sanity_IsTwoQubitState.2.2.1

lemma neg_IsTwoQubitProjector :
    ¬ IsTwoQubitProjector (((1 : ℂ) / 2) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :=
  sanity_IsTwoQubitProjector.2.2.2.1

lemma neg_IsStrictlyQuadratic : ¬ IsStrictlyQuadratic (schmidtProj (28 / 197)) :=
  sanity_IsStrictlyQuadratic.2.2

lemma neg_embedTwoQubit :
    embedTwoQubit (n := 3) 0 2 P2_proj ![0, 0, 0] ![0, 1, 0] ≠ 1 / 2 := by
  rw [sanity_multiQubit_embedding_and_states.2.1]; norm_num

lemma neg_productState :
    productState (n := 2) (fun _ => 0) ≠ (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) := by
  intro h
  have htr := congrArg Matrix.trace h
  rw [sanity_multiQubit_embedding_and_states.2.2.1.2, Matrix.trace_one] at htr
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at htr
  norm_num at htr

lemma neg_WeightedEdge : ¬ (∃ _ : WeightedEdge 1, True) := by
  rintro ⟨e, _⟩
  exact e.distinct (Subsingleton.elim e.site1 e.site2)

lemma neg_hamiltonian :
    hamiltonian ([] : List (WeightedEdge 2)) ≠ (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) := by
  intro h
  have h0 := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  rw [sanity_multiQubit_embedding_and_states.2.2.2.2] at h0
  simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h0
  exact zero_ne_one h0

lemma neg_IsMultiQubitState :
    ¬ IsMultiQubitState (0 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :=
  sanity_multiQubit_embedding_and_states.2.2.2.1

lemma neg_lambdaMax : lambdaMax (hamiltonian ([] : List (WeightedEdge 2))) ≠ 1 := by
  rw [sanity_sdp_and_lambdaMax.2.2.2.2]; exact zero_ne_one

lemma neg_IsSDPFeasible :
    ¬ IsSDPFeasible ([] : List (WeightedEdge 2)) (0 : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (fun idx => idx.elim0) :=
  sanity_sdp_and_lambdaMax.2.1

lemma neg_sdpObjective :
    sdpObjective ([] : List (WeightedEdge 2)) (fun idx => idx.elim0) ≠ 1 := by
  rw [sanity_sdp_and_lambdaMax.2.2.1]; exact zero_ne_one

lemma neg_sdpOptimum : sdpOptimum ([] : List (WeightedEdge 2)) ≠ 1 := by
  rw [sanity_sdp_and_lambdaMax.2.2.2.1]; exact zero_ne_one

lemma neg_stdGauss : stdGauss 2 Set.univ ≠ 0 := by
  rw [sanity_gaussian_rounding_defs.1]; exact one_ne_zero

lemma neg_gaussW : gaussW (n := 1) (m := 1) (Matrix.of fun _ _ => (1 : ℝ)) ![7] ≠ 0 := by
  rw [sanity_gaussian_rounding_defs.2.2.2.2.2.2.1]; norm_num

lemma neg_gaussX : gaussX (n := 1) (m := 1) (Matrix.of fun _ _ => (2 : ℝ)) 0 ![3] 0 ≠ 0 := by
  rw [sanity_gaussian_rounding_defs.2.2.2.2.2.2.2.1]; norm_num

lemma neg_roundedSign : roundedSign (-1) ≠ 1 := by
  rw [sanity_gaussian_rounding_defs.2.1]; norm_num

lemma neg_unitNormalize : unitNormalize 0 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  rw [sanity_gaussian_rounding_defs.2.2.2.2.2.1] at h0
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

lemma neg_roundedDir :
    roundedDir (n := 1) (m := 1) (Matrix.of fun _ _ => (1 : ℝ)) 0 ![-1] ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  rw [sanity_gaussian_rounding_defs.2.2.2.2.2.2.2.2.1] at h0
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' h0

lemma neg_roundedState :
    roundedState (n := 1) (m := 1) (Matrix.of fun _ _ => (1 : ℝ)) ![1] ≠ 0 := by
  intro h
  have htr := congrArg Matrix.trace h
  rw [sanity_gaussian_rounding_defs.2.2.2.2.2.2.2.2.2.1, Matrix.trace_zero] at htr
  exact one_ne_zero htr

lemma neg_expectedEdgeValue :
    ¬ (∀ (e : WeightedEdge 2) (L : Matrix (SDPIdx 2) (Fin 7) ℝ), expectedEdgeValue L e = 0) := by
  intro hall
  obtain ⟨e, _, L, ρ, _, _, _, _, _, hde, hae⟩ := strict_rankOne_sharp
  rw [hall e L] at hae
  rcases constants_strict_brackets with ⟨_, _, _, hC1_lo, _, _, _, _, _, _, _, _, _⟩
  have hC1 : 0 < C1 := by linarith
  nlinarith

lemma neg_expectedHamiltonianValue :
    expectedHamiltonianValue (n := 2) (m := 1) (Matrix.of fun _ _ => (0 : ℝ)) [] ≠ 1 := by
  rw [sanity_gaussian_rounding_defs.2.2.2.2.2.2.2.2.2.2]; exact zero_ne_one

lemma neg_cConst : cConst ≠ 0 := by
  rw [sanity_special_functions_and_constants.1]
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Real.pi_pos.ne')

lemma neg_pochhammer : pochhammer (1 / 2) 2 ≠ 0 := by
  rw [sanity_special_functions_and_constants.2.2.1]; norm_num

lemma neg_fSeriesTerm : fSeriesTerm (1 / 3) 0 ≠ 0 := by
  rw [sanity_special_functions_and_constants.2.2.2.1]; exact one_ne_zero

lemma neg_fIso : fIso 1 ≠ 0 := by
  rw [sanity_special_functions_and_constants.2.2.2.2.2.1]; norm_num

lemma neg_B1 : B1 ≠ 1 / 2 := by
  rcases constants_strict_brackets with ⟨hB1, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rw [hB1]; norm_num

lemma neg_B2 : B2 ≠ 1 := by
  rcases constants_strict_brackets with ⟨_, _, _, _, _, _, _, _, hB2_hi, _, _, _, _⟩
  linarith

lemma neg_B3 : B3 ≠ 1 := by
  rcases constants_strict_brackets with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hB3_hi⟩
  linarith

lemma neg_C1 : C1 ≠ B1 := by
  rcases constants_strict_brackets with ⟨_, h1, h2, h3, _, _, _, _, _, _, _, _, _⟩
  linarith

lemma neg_boundB : boundB 1 ≠ boundB 2 := by
  simp only [boundB]
  linarith [constants_mono.1, constants_mono.2.1]

lemma neg_boundC : boundC 1 ≠ boundC 2 := by
  simp only [boundC]
  linarith [constants_mono.2.1]

lemma neg_P2_proj : P2_proj ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h (0, 0)) (1, 1)
  have hL : P2_proj (0, 0) (1, 1) = 1 / 2 := by simp [P2_proj, twoQubitKron, pauli]
  have hR : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (0, 0) (1, 1) = 0 :=
    Matrix.one_apply_ne (by decide)
  rw [hL, hR] at h01
  norm_num at h01

lemma neg_singletVec : singletVec (0, 1) ≠ 0 := by
  rw [sanity_witness_projectors.2.2.2.1]
  exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')

lemma neg_P3_proj : P3_proj ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h (0, 1)) (1, 0)
  have h1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (0, 1) (1, 0) = 0 :=
    Matrix.one_apply_ne (by decide)
  simp only [P3_proj, Matrix.sub_apply, Matrix.of_apply, h1, zero_sub, neg_eq_zero] at h01
  have hne1 : singletVec (0, 1) ≠ 0 := neg_singletVec
  have hne2 : singletVec (1, 0) ≠ 0 := by
    change -((1 : ℂ) / (Real.sqrt 2 : ℝ)) ≠ 0
    exact neg_ne_zero.mpr
      (div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))
  exact mul_ne_zero hne1 (star_ne_zero.mpr hne2) h01

lemma neg_schmidtVec : schmidtVec 1 (0, 0) ≠ 0 := by
  rw [sanity_witness_projectors.2.2.2.2.2.1]; exact one_ne_zero

lemma neg_schmidtProj : schmidtProj 0 ≠ 0 := by
  intro h
  have htr := congrArg Matrix.trace h
  rw [sanity_IsTwoQubitState.2.1.2, Matrix.trace_zero] at htr
  exact one_ne_zero htr

/-! ## 3. Premise-Set Satisfiability Witnesses for All 11 Conditional Compared Theorems -/

lemma witness_exists_sdp_optimum :
    ∃ (n : ℕ) (edges : List (WeightedEdge n)), True := by
  obtain ⟨e, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := optimal_sharpness_rankTwo
  exact ⟨2, [e], trivial⟩

lemma witness_lambdaMax_le_sdpOptimum :
    ∃ (n : ℕ) (edges : List (WeightedEdge n)), True := by
  obtain ⟨e, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := optimal_sharpness_rankTwo
  exact ⟨2, [e], trivial⟩

lemma witness_exists_gram_factor :
    ∃ (n : ℕ) (M : Matrix (SDPIdx n) (SDPIdx n) ℝ) (_ : M.PosSemidef), True :=
  ⟨2, 1, Matrix.PosSemidef.one, trivial⟩

lemma witness_edge_guarantee_general :
    ∃ (n m : ℕ) (edges : List (WeightedEdge n))
      (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (_ : IsSDPFeasible edges M ρ)
      (L : Matrix (SDPIdx n) (Fin m) ℝ) (_ : L * Lᵀ = M)
      (idx : Fin edges.length) (k : ℕ)
      (_ : 1 ≤ k) (_ : k ≤ (edges[idx]).proj.rank), True := by
  obtain ⟨e, M, L, ρ, _, _, hr2, _, _, hfeas, hL, _, _, _, _⟩ := optimal_sharpness_rankTwo
  exact ⟨2, 7, [e], M, fun _ => ρ, hfeas, L, hL, ⟨0, by simp⟩, 2, by decide, by simp [hr2], trivial⟩

lemma witness_edge_guarantee_strict :
    ∃ (n m : ℕ) (edges : List (WeightedEdge n))
      (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (_ : IsSDPFeasible edges M ρ)
      (L : Matrix (SDPIdx n) (Fin m) ℝ) (_ : L * Lᵀ = M)
      (idx : Fin edges.length) (_ : IsStrictlyQuadratic (edges.get idx).proj)
      (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ (edges.get idx).proj.rank), True := by
  obtain ⟨e, M, L, ρ, _, _, hr2, hsq, _, hfeas, hL, _, _, _, _⟩ := optimal_sharpness_rankTwo
  exact ⟨2, 7, [e], M, fun _ => ρ, hfeas, L, hL, ⟨0, by simp⟩,
    by simp only [List.get_eq_getElem, Fin.val_mk, List.getElem_cons_zero]; exact hsq, 2,
    by decide, by simp only [List.get_eq_getElem, Fin.val_mk, List.getElem_cons_zero, hr2]; exact le_rfl, trivial⟩

lemma witness_hamiltonian_guarantee_general_feasible :
    ∃ (n m : ℕ) (edges : List (WeightedEdge n))
      (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (_ : IsSDPFeasible edges M ρ)
      (L : Matrix (SDPIdx n) (Fin m) ℝ) (_ : L * Lᵀ = M)
      (k : ℕ) (_ : 1 ≤ k) (_ : ∀ e ∈ edges, k ≤ e.proj.rank), True := by
  obtain ⟨e, M, L, ρ, _, _, hr2, _, _, hfeas, hL, _, _, _, _⟩ := optimal_sharpness_rankTwo
  exact ⟨2, 7, [e], M, fun _ => ρ, hfeas, L, hL, 2, by decide,
    fun e' he' => by rw [List.mem_singleton.mp he', hr2], trivial⟩

lemma witness_hamiltonian_guarantee_general_optimal :
    ∃ (n m : ℕ) (edges : List (WeightedEdge n))
      (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (_ : IsSDPFeasible edges M ρ) (_ : sdpObjective edges ρ = sdpOptimum edges)
      (L : Matrix (SDPIdx n) (Fin m) ℝ) (_ : L * Lᵀ = M)
      (k : ℕ) (_ : 1 ≤ k) (_ : ∀ e ∈ edges, k ≤ e.proj.rank), True := by
  obtain ⟨e, M, L, ρ, _, _, hr2, _, _, hfeas, hL, hobj1, hopt1, _, _⟩ := optimal_sharpness_rankTwo
  exact ⟨2, 7, [e], M, fun _ => ρ, hfeas, by rw [hobj1, hopt1], L, hL, 2, by decide,
    fun e' he' => by rw [List.mem_singleton.mp he', hr2], trivial⟩

lemma witness_hamiltonian_guarantee_strict_feasible :
    ∃ (n m : ℕ) (edges : List (WeightedEdge n))
      (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (_ : IsSDPFeasible edges M ρ)
      (L : Matrix (SDPIdx n) (Fin m) ℝ) (_ : L * Lᵀ = M)
      (k : ℕ) (_ : 1 ≤ k) (_ : ∀ e ∈ edges, k ≤ e.proj.rank)
      (_ : ∀ e ∈ edges, IsStrictlyQuadratic e.proj), True := by
  obtain ⟨e, M, L, ρ, _, _, hr2, hsq, _, hfeas, hL, _, _, _, _⟩ := optimal_sharpness_rankTwo
  exact ⟨2, 7, [e], M, fun _ => ρ, hfeas, L, hL, 2, by decide,
    fun e' he' => by rw [List.mem_singleton.mp he', hr2],
    fun e' he' => by rw [List.mem_singleton.mp he']; exact hsq, trivial⟩

lemma witness_hamiltonian_guarantee_strict_optimal :
    ∃ (n m : ℕ) (edges : List (WeightedEdge n))
      (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (_ : IsSDPFeasible edges M ρ) (_ : sdpObjective edges ρ = sdpOptimum edges)
      (L : Matrix (SDPIdx n) (Fin m) ℝ) (_ : L * Lᵀ = M)
      (k : ℕ) (_ : 1 ≤ k) (_ : ∀ e ∈ edges, k ≤ e.proj.rank)
      (_ : ∀ e ∈ edges, IsStrictlyQuadratic e.proj), True := by
  obtain ⟨e, M, L, ρ, _, _, hr2, hsq, _, hfeas, hL, hobj1, hopt1, _, _⟩ := optimal_sharpness_rankTwo
  exact ⟨2, 7, [e], M, fun _ => ρ, hfeas, by rw [hobj1, hopt1], L, hL, 2, by decide,
    fun e' he' => by rw [List.mem_singleton.mp he', hr2],
    fun e' he' => by rw [List.mem_singleton.mp he']; exact hsq, trivial⟩

lemma witness_parekh_thompson_conjectures_3_and_12 :
    ∃ (n m : ℕ) (edges : List (WeightedEdge n))
      (M : Matrix (SDPIdx n) (SDPIdx n) ℝ)
      (ρ : Fin edges.length → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (_ : IsSDPFeasible edges M ρ) (_ : sdpObjective edges ρ = sdpOptimum edges)
      (L : Matrix (SDPIdx n) (Fin m) ℝ) (_ : L * Lᵀ = M)
      (k : ℕ) (_ : k = 1 ∨ k = 2 ∨ k = 3) (_ : ∀ e ∈ edges, k ≤ e.proj.rank), True := by
  obtain ⟨e, M, L, ρ, _, _, hr2, _, _, hfeas, hL, hobj1, hopt1, _, _⟩ := optimal_sharpness_rankTwo
  exact ⟨2, 7, [e], M, fun _ => ρ, hfeas, by rw [hobj1, hopt1], L, hL, 2, Or.inr (Or.inl rfl),
    fun e' he' => by rw [List.mem_singleton.mp he', hr2], trivial⟩

lemma witness_strict_constants_largest :
    ∃ (k : ℕ) (_ : k = 1 ∨ k = 2 ∨ k = 3) (γ : ℝ) (_ : boundC k < γ), True := by
  have hlt : boundC 1 < 1 := by
    simp only [boundC]; linarith [constants_strict_brackets.2.2.2.2.1]
  exact ⟨1, Or.inl rfl, 1, hlt, trivial⟩

/-! ## 3. Concrete Instantiations of Conditional Theorems on Non-Trivial Quantum Instances -/

/-- Concrete instantiation of `C5` (`exists_gram_factor`) on `M = 1`. -/
lemma instantiation_C5_exists_gram_factor :
    (1 : Matrix (SDPIdx 2) (SDPIdx 2) ℝ).PosSemidef ∧
    ∃ L : Matrix (SDPIdx 2) (Fin (1 + 3 * 2)) ℝ, L * Lᵀ = 1 :=
  ⟨Matrix.PosSemidef.one, exists_gram_factor Matrix.PosSemidef.one⟩

/-- Concrete instantiations of `C3`, `C4`, `C8`, `C9`, `C10`, `C11`, `C12` at `k = 2`
    on the rank-2 optimal SDP witness `(P2_proj, P2_proj/2)`. -/
lemma instantiation_conditional_rankTwo :
    ∃ (e : WeightedEdge 2) (M : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (L : Matrix (SDPIdx 2) (Fin 7) ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsSDPFeasible [e] M (fun _ => ρ) ∧
      sdpObjective [e] (fun _ => ρ) = sdpOptimum [e] ∧
      L * Lᵀ = M ∧
      (∀ e' ∈ [e], 2 ≤ e'.proj.rank) ∧
      (∀ e' ∈ [e], IsStrictlyQuadratic e'.proj) ∧
      boundB 2 * (e.proj * ρ).trace.re ≤ expectedEdgeValue L e ∧
      boundC 2 * (e.proj * ρ).trace.re ≤ expectedEdgeValue L e ∧
      boundB 2 * sdpObjective [e] (fun _ => ρ) ≤ expectedHamiltonianValue L [e] ∧
      (boundB 2 * lambdaMax (hamiltonian [e]) ≤ boundB 2 * sdpOptimum [e] ∧
        boundB 2 * sdpOptimum [e] ≤ expectedHamiltonianValue L [e]) ∧
      boundC 2 * sdpObjective [e] (fun _ => ρ) ≤ expectedHamiltonianValue L [e] ∧
      (boundC 2 * lambdaMax (hamiltonian [e]) ≤ boundC 2 * sdpOptimum [e] ∧
        boundC 2 * sdpOptimum [e] ≤ expectedHamiltonianValue L [e]) ∧
      ((653 / 1000 : ℝ) * lambdaMax (hamiltonian [e]) ≤ (653 / 1000 : ℝ) * sdpOptimum [e] ∧
        (653 / 1000 : ℝ) * sdpOptimum [e] ≤ expectedHamiltonianValue L [e]) := by
  obtain ⟨e, M, L, ρ, _, _, hr2, hsq, _, hfeas, hL, hobj1, hopt1, _, _⟩ := optimal_sharpness_rankTwo
  have hopt : sdpObjective [e] (fun _ => ρ) = sdpOptimum [e] := by rw [hobj1, hopt1]
  have hrank : ∀ e' ∈ [e], 2 ≤ e'.proj.rank := fun e' he' => by
    rw [List.mem_singleton.mp he', hr2]
  have hsq_all : ∀ e' ∈ [e], IsStrictlyQuadratic e'.proj := fun e' he' => by
    rw [List.mem_singleton.mp he']; exact hsq
  exact ⟨e, M, L, ρ, hfeas, hopt, hL, hrank, hsq_all,
    edge_guarantee_general hfeas hL ⟨0, by simp⟩ (by decide) (by simp [hr2]),
    by
      have h := edge_guarantee_strict hfeas hL ⟨0, by simp⟩
        (by simp only [List.get_eq_getElem, Fin.val_mk, List.getElem_cons_zero]; exact hsq)
        (k := 2) (by decide)
        (by simp only [List.get_eq_getElem, Fin.val_mk, List.getElem_cons_zero, hr2]; exact le_rfl)
      simp only [List.get_eq_getElem, Fin.val_mk, List.getElem_cons_zero] at h
      exact h,
    hamiltonian_guarantee_general_feasible hfeas hL (by decide) hrank,
    hamiltonian_guarantee_general_optimal hfeas hopt hL (by decide) hrank,
    hamiltonian_guarantee_strict_feasible hfeas hL (by decide) hrank hsq_all,
    hamiltonian_guarantee_strict_optimal hfeas hopt hL (by decide) hrank hsq_all,
    by
      have h := parekh_thompson_conjectures_3_and_12 [e] hfeas hopt hL (Or.inr (Or.inl rfl)) hrank
      dsimp only at h; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h; exact h⟩

/-- Concrete instantiations for `C9` and `C12` at `k = 3`
    (using the strictly quadratic rank-3 optimal SDP witness `(P3_proj, P3_proj/3)`). -/
lemma instantiation_conditional_rankThree :
    ∃ (e : WeightedEdge 2) (M : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (L : Matrix (SDPIdx 2) (Fin 7) ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsSDPFeasible [e] M (fun _ => ρ) ∧
      sdpObjective [e] (fun _ => ρ) = sdpOptimum [e] ∧
      L * Lᵀ = M ∧
      (∀ e' ∈ [e], 3 ≤ e'.proj.rank) ∧
      (∀ e' ∈ [e], IsStrictlyQuadratic e'.proj) ∧
      (boundB 3 * lambdaMax (hamiltonian [e]) ≤ boundB 3 * sdpOptimum [e] ∧
        boundB 3 * sdpOptimum [e] ≤ expectedHamiltonianValue L [e]) ∧
      ((821 / 1000 : ℝ) * lambdaMax (hamiltonian [e]) ≤ (821 / 1000 : ℝ) * sdpOptimum [e] ∧
        (821 / 1000 : ℝ) * sdpOptimum [e] ≤ expectedHamiltonianValue L [e]) := by
  obtain ⟨e, M, L, ρ, _, _, hr3, hsq, _, hfeas, hL, hobj1, hopt1, _, _⟩ := optimal_sharpness_rankThree
  have hopt : sdpObjective [e] (fun _ => ρ) = sdpOptimum [e] := by rw [hobj1, hopt1]
  have hrank : ∀ e' ∈ [e], 3 ≤ e'.proj.rank := fun e' he' => by
    rw [List.mem_singleton.mp he', hr3]
  have hsq_all : ∀ e' ∈ [e], IsStrictlyQuadratic e'.proj := fun e' he' => by
    rw [List.mem_singleton.mp he']; exact hsq
  exact ⟨e, M, L, ρ, hfeas, hopt, hL, hrank, hsq_all,
    hamiltonian_guarantee_general_optimal hfeas hopt hL (by decide) hrank,
    by
      have h := parekh_thompson_conjectures_3_and_12 [e] hfeas hopt hL (Or.inr (Or.inr rfl)) hrank
      dsimp only at h
      simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at h
      exact h⟩

/-- Concrete instantiations for `C3` and `C12` at `k = 1`
    (non-strict rank-1 edge `schmidtProj (28/197)` with an optimizer obtained via
    `exists_sdp_optimum` + `exists_gram_factor`). -/
lemma instantiation_conditional_rankOne :
    ∃ (e : WeightedEdge 2) (M : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (L : Matrix (SDPIdx 2) (Fin 7) ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsSDPFeasible [e] M (fun _ => ρ) ∧ L * Lᵀ = M ∧
      1 ≤ e.proj.rank ∧
      boundB 1 * (e.proj * ρ).trace.re ≤ expectedEdgeValue L e ∧
      ∃ (Mopt : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
        (ρopt : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
        (Lopt : Matrix (SDPIdx 2) (Fin 7) ℝ),
        IsSDPFeasible [e] Mopt ρopt ∧
        sdpObjective [e] ρopt = sdpOptimum [e] ∧
        Lopt * Loptᵀ = Mopt ∧
        ((498 / 1000 : ℝ) * lambdaMax (hamiltonian [e]) ≤ (498 / 1000 : ℝ) * sdpOptimum [e] ∧
          (498 / 1000 : ℝ) * sdpOptimum [e] ≤ expectedHamiltonianValue Lopt [e]) := by
  obtain ⟨e, M, L, ρ, _, _, hr1, _, hfeas, hL, _, _⟩ := rankOne_strict_separation
  obtain ⟨Mopt, ρopt, hfeas_opt, hopt, _⟩ := exists_sdp_optimum [e]
  obtain ⟨Lopt, hLopt⟩ := exists_gram_factor hfeas_opt.1
  have hrank : ∀ e' ∈ [e], 1 ≤ e'.proj.rank := fun e' he' => by
    rw [List.mem_singleton.mp he', hr1]
  exact ⟨e, M, L, ρ, hfeas, hL, by omega,
    edge_guarantee_general hfeas hL ⟨0, by simp⟩ le_rfl (by simp [hr1]),
    Mopt, ρopt, Lopt, hfeas_opt, hopt, hLopt,
    by
      have h := parekh_thompson_conjectures_3_and_12 [e] hfeas_opt hopt hLopt (Or.inl rfl) hrank
      dsimp only at h; simp only [↓reduceIte] at h; exact h⟩

/-- Premise-set satisfiability witness AND concrete instantiation for `C14` (`strict_constants_largest`):
    for `k = 1`, `γ = 1 > C1` satisfies `boundC 1 < 1` and yields a strictly quadratic rank-1 edge
    with `expectedEdgeValue L e < 1 * d_e`. -/
lemma instantiation_C14_strict_constants_largest :
    (1 = 1 ∨ 1 = 2 ∨ 1 = 3) ∧
    boundC 1 < 1 ∧
    ∃ (e : WeightedEdge 2) (M : Matrix (SDPIdx 2) (SDPIdx 2) ℝ)
      (L : Matrix (SDPIdx 2) (Fin 7) ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      e.weight = 1 ∧ e.proj.rank = 1 ∧ IsStrictlyQuadratic e.proj ∧
      IsSDPFeasible [e] M (fun _ => ρ) ∧ L * Lᵀ = M ∧
      0 < (e.proj * ρ).trace.re ∧
      expectedEdgeValue L e < 1 * (e.proj * ρ).trace.re := by
  have hlt : boundC 1 < 1 := by
    simp only [boundC]; linarith [constants_strict_brackets.2.2.2.2.1]
  exact ⟨Or.inl rfl, hlt, strict_constants_largest (Or.inl rfl) hlt⟩

end QuantumGaussianRounding.Sanity
