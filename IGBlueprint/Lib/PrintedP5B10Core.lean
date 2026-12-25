import IGBlueprint.Lib.PrintedP5Read

/-!
# IG IV, Theorem 1.7, last part: the core for two lines from its strong form

`offPairCore_of_read` averages the strong form `OffPairRead` over the pair of integers, as
`offStopCore_of_read` does for one line. Three points are new. In the whole plane the second integer
vanishes, so its conditional law given the record is carried by the pairs with second entry zero. The
variance of the field is a measurable function of the record of both lines; for this the set of the
two lines is written before its closure is taken. For almost every sample this closure is the union of
the closure of the whole second line and the stopped first line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

/-! ### Curves which move -/

/-- A curve moves if and only if it leaves its starting point at some rational time. -/
private theorem nontrivial_iff (c : Curve) : c.Nontrivial ↔ ∃ q : ℚ, c.run q ≠ c.run 0 := by
  constructor
  · intro h
    have h' : c.trace.Nontrivial := h
    obtain ⟨s, hs⟩ : ∃ s : ℝ, c.run s ≠ c.run 0 := by
      by_contra hne
      refine Set.not_nontrivial_singleton (x := c.run 0) (h'.mono fun y hy => ?_)
      have hy' : y ∈ c.run '' unitInterval := hy
      obtain ⟨t, -, rfl⟩ := hy'
      by_contra hn
      exact hne ⟨t, hn⟩
    have hU : IsOpen (c.run ⁻¹' {c.run 0}ᶜ) :=
      isOpen_compl_singleton.preimage (N17_2Window.continuous_run c)
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨s, hs⟩
    exact ⟨q, hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨_, N9_8.run_mem_trace c q, _, N9_8.run_mem_trace c 0, hq⟩

/-- The curves which move form a measurable set. -/
private theorem measurableSet_nontrivial : MeasurableSet {c : Curve | c.Nontrivial} := by
  have : BorelSpace Sph := ⟨rfl⟩
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have e : {c : Curve | c.Nontrivial} = ⋃ q : ℚ, {c : Curve | c.run q = c.run 0}ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff]
    exact nontrivial_iff c
  rw [e]
  exact MeasurableSet.iUnion fun q =>
    (measurableSet_eq_fun (N1_1.measurable_run (q : ℝ)) (N1_1.measurable_run 0)).compl

/-! ### The set of both lines, before the closure -/

/-- The points of all recorded pieces of the second line, together with the stopped first line if it
has moved. Its closure is the set of the two lines. -/
private def pairSet (D : (ℚ → Option Curve) × Curve) : Set ℂ :=
  (⋃ q : ℚ, ⋃ c ∈ D.1 q, offSet c) ∪ offHit D.2

/-- A set of optional values is measurable as soon as its present values form a measurable set.
The proof is the one of the same statement in the project file on evaluations of records. -/
private theorem optionSet_measurable {α : Type} [MeasurableSpace α] {S : Set (Option α)}
    (h : MeasurableSet (some ⁻¹' S)) : MeasurableSet S := by
  have hsome : MeasurableSet (some '' (some ⁻¹' S) : Set (Option α)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, h, rfl⟩)
  have hnone : MeasurableSet ({none} : Set (Option α)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  by_cases h0 : none ∈ S
  · have e : S = some '' (some ⁻¹' S) ∪ {none} := by
      ext o; cases o <;> simp [h0]
    exact (congrArg MeasurableSet e).mpr (hsome.union hnone)
  · have e : S = some '' (some ⁻¹' S) := by
      ext o; cases o <;> simp [h0]
    exact (congrArg MeasurableSet e).mpr hsome

private theorem measurableSet_option_disjoint {C : Set ℂ} (hC : IsClosed C) :
    MeasurableSet {o : Option Curve | ∀ c ∈ o, Disjoint (offSet c) C} := by
  refine optionSet_measurable ?_
  have e : (some ⁻¹' {o : Option Curve | ∀ c ∈ o, Disjoint (offSet c) C}) =
      {c : Curve | Disjoint (offSet c) C} := by
    ext c
    simp
  rw [e]
  exact measurableSet_disjoint_offSet hC

/-- Whether the set of both lines misses a closed set is read measurably from the record. -/
private theorem measurableSet_disjoint_pairSet {C : Set ℂ} (hC : IsClosed C) :
    MeasurableSet {D : (ℚ → Option Curve) × Curve | Disjoint (pairSet D) C} := by
  have h2 : MeasurableSet {c : Curve | Disjoint (offHit c) C} := by
    have e : {c : Curve | Disjoint (offHit c) C} =
        {c : Curve | c.Nontrivial}ᶜ ∪ {c : Curve | Disjoint (offSet c) C} := by
      ext c
      by_cases hc : c.Nontrivial <;> simp [offHit, hc]
    rw [e]
    exact measurableSet_nontrivial.compl.union (measurableSet_disjoint_offSet hC)
  have e : {D : (ℚ → Option Curve) × Curve | Disjoint (pairSet D) C} =
      (⋂ q : ℚ, (fun D : (ℚ → Option Curve) × Curve => D.1 q) ⁻¹'
        {o : Option Curve | ∀ c ∈ o, Disjoint (offSet c) C}) ∩
      Prod.snd ⁻¹' {c : Curve | Disjoint (offHit c) C} := by
    ext D
    simp only [pairSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, disjoint_union_left,
      disjoint_iUnion_left]
  rw [e]
  exact (MeasurableSet.iInter fun q => (measurableSet_option_disjoint hC).preimage
    ((measurable_pi_apply q).comp measurable_fst)).inter (h2.preimage measurable_snd)

/-- For a continuous first line the closure of the set of both lines is the closure of the second line
together with the stopped first line. -/
private theorem closure_pairSet {a : OffRay} (ha : Continuous a.u) (R : ℚ → Option Curve) (s : ℝ) :
    closure (pairSet (R, offStopped a s)) = offWhole R ∪ offHit (offStopped a s) := by
  have h2 : closure (offHit (offStopped a s)) = offHit (offStopped a s) := by
    unfold offHit
    split_ifs
    · exact (isClosed_offSet ha s).closure_eq
    · exact closure_empty
  show closure ((⋃ q : ℚ, ⋃ c ∈ R q, offSet c) ∪ offHit (offStopped a s)) = _
  rw [closure_union, h2, offWhole]

/-! ### Averaging over the pair of integers -/

/-- **The strong form for two lines gives the core for two lines.** -/
theorem offPairCore_of_read (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
    (hr : OffPairRead b p u₁ u₂ v₁ v₂) : OffPairCore b p u₁ u₂ v₁ v₂ := by
  intro F₁ F₂ hF₁ hF₂ Ω _ P h hP hh a₁ a₂ τ hτ hpos H S
  obtain ⟨K, hK, hK0, hr⟩ := hr F₁ F₂ hF₁ hF₂ P h hP hh τ hτ hpos
  obtain ⟨ν, M, hν, hM, hval, hlaw⟩ := hr
  set J : Ω → ℤ × ℤ := fun x => (if 0 < τ x then (K (h x)).1 else 0, (K (h x)).2) with hJd
  have hH : AEMeasurable H P := hν.1
  have hJ : AEMeasurable J P := hν.2.1
  have hc : Given P H J (condDistrib J H P) := N30_4Fin.given_cond hH hJ
  have heq : ∀ᵐ x ∂P, ν (H x) = condDistrib J H P (H x) :=
    N27_1Fin.given_unique hν hc (N26_1Fin.stdAe_std _)
  refine ⟨hH, fun D => condDistrib J H P D, M, (condDistrib J H P).measurable, hM, ?_, ?_, ?_⟩
  · by_cases hU : b.U = ⊤
    · -- In the whole plane the second integer is zero, so the pairs with another second entry are
      -- not charged by its conditional law.
      have hB : MeasurableSet {k : ℤ × ℤ | k.2 ≠ 0} := MeasurableSet.of_discrete
      have h6 : ∫⁻ ω in H ⁻¹' univ, condDistrib J H P (H ω) {k : ℤ × ℤ | k.2 ≠ 0} ∂P = 0 := by
        rw [← hc.2.2.2.2 univ _ MeasurableSet.univ hB]
        exact measure_mono_null (fun ω hω => hω.2 (hK0 hU (h ω))) measure_empty
      rw [preimage_univ, Measure.restrict_univ] at h6
      have hm : AEMeasurable (fun ω => condDistrib J H P (H ω) {k : ℤ × ℤ | k.2 ≠ 0}) P :=
        ((Measure.measurable_coe hB).comp (condDistrib J H P).measurable).comp_aemeasurable hH
      filter_upwards [(lintegral_eq_zero_iff' hm).1 h6] with x hx
      exact ⟨inferInstance, fun _ => ae_iff.2 hx⟩
    · exact ae_of_all _ fun x => ⟨inferInstance, fun h => absurd h hU⟩
  · filter_upwards [hval, heq] with x h1 h2
    rw [h2] at h1
    exact h1
  · intro φ hφ
    have hcont : ∀ᵐ x ∂P, Continuous (a₁ x).u := by
      have h1 : ∀ᵐ f ∂P.map h, Continuous (F₁ f).u := by
        rw [hh.2]
        exact hF₁.2.mono fun f hf => hf.1.1.1
      exact ae_of_ae_map hh.1 h1
    have hgr : Measurable fun D : (ℚ → Option Curve) × Curve =>
        greenCov (points b.U \ closure (pairSet D)) φ φ :=
      measurable_green_closure b.U (fun C hC => measurableSet_disjoint_pairSet hC) φ
    have hq : Measurable fun y : ((ℚ → Option Curve) × Curve) × ℤ × ℤ =>
        charGaussian (M y φ) (greenCov (points b.U \ closure (pairSet y.1)) φ φ) :=
      N30_4Fin.measurable_charGaussian ((N30_2Ker.measurable_eval_fld φ).comp hM) (hgr.comp measurable_fst)
    have hle : readSigma P H ≤ readSigma P fun x => (H x, J x) :=
      N42_1Fin.readSigma_mono_of measurable_fst (ae_of_all _ fun _ => rfl)
    have hcl : ∀ᵐ x ∂P, closure (pairSet (H x)) = S (H x) := by
      filter_upwards [hcont] with x h3
      exact closure_pairSet h3 (a₂ x).sample (τ x)
    have h1 : condExp (readSigma P fun x => (H x, J x)) P (fun x => cis (h x φ)) =ᵐ[P]
        fun x => charGaussian (M (H x, J x) φ) (greenCov (points b.U \ closure (pairSet (H x))) φ φ) := by
      filter_upwards [hlaw φ hφ, hcl] with x h2 h3
      rw [h3]
      exact h2
    refine (N30_4Fin.condExp_mix hH hJ hle hq h1).trans ?_
    filter_upwards [hcl] with x h3
    have hb : ∀ c : ℝ, ‖charGaussian c (greenCov (points b.U \ S (H x)) φ φ)‖ =
        ‖charGaussian 0 (greenCov (points b.U \ S (H x)) φ φ)‖ := fun c => by
      unfold charGaussian
      simp [Complex.norm_exp]
    have hi : Integrable (fun k : ℤ × ℤ => charGaussian (M (H x, k) φ)
        (greenCov (points b.U \ S (H x)) φ φ)) (condDistrib J H P (H x)) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable _
        (ae_of_all _ fun k => (hb _).le)
    show _ = ∫ k, _ ∂condDistrib J H P (H x)
    rw [integral_countable hi]
    refine tsum_congr fun k => ?_
    rw [h3]
    exact Complex.real_smul.symm

end IGBlueprint.PrintedP5
