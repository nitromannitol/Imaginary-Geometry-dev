import IGBlueprint.Lib.N78_1FinRul
import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N37_3

/-! Node 78.1: `held_rules` is a consequence of the coupling clause `FlowClause` in `Observed.local_obs`: given the cut and one crossing, the other crossing has the
law of `crossingKernel`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- `Given` passes to a multiple of the measure. -/
theorem given_smul {Ω Z B : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace B] {M : Measure Ω} {F : Ω → Z} {G : Ω → B}
    {K : Z → Measure B} (c : ℝ≥0∞) (h : Given M F G K) : Given (c • M) F G K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hac : c • M ≪ M := Measure.smul_absolutelyContinuous
  refine ⟨h1.mono_ac hac, h2.mono_ac hac, ?_, ?_, fun A U hA hU => ?_⟩
  · rw [Measure.map_smul (hf := h1)]; exact h3.mono_ac Measure.smul_absolutelyContinuous
  · rw [Measure.map_smul (hf := h1)]; exact Measure.ae_smul_measure h4 c
  · rw [Measure.smul_apply, h5 A U hA hU, Measure.restrict_smul, lintegral_smul_measure]

/-- `Given` for the normalized measure is `Given` for the measure. -/
theorem given_normalize {Ω Z B : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace B] {M : Measure Ω} [IsFiniteMeasure M]
    {F : Ω → Z} {G : Ω → B} {K : Z → Measure B} : Given (normalize M) F G K ↔ Given M F G K := by
  refine ⟨fun h => ?_, fun h => given_smul _ h⟩
  by_cases h0 : M = 0
  · subst h0
    refine ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, ?_, ?_, fun A U _ _ => by simp⟩
    · rw [Measure.map_zero]; exact aemeasurable_zero_measure
    · rw [Measure.map_zero]; simp
  · have e : M = M univ • normalize M := by
      unfold normalize
      rw [smul_smul, ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.2 h0) (measure_ne_top M _), one_smul]
    rw [e]
    exact given_smul _ h

/-- The coupling clause gives the conditional law of the moving crossing: the law of the fields under the tests, normalized. -/
theorem given_of_clause {M : Measure OuterTrial} {j : Bool} {ρ : Measure (AnnularCut × Curve)} {κ : AnnularCut × Curve → Measure Curve}
    (hκ : ∀ w, IsProbabilityMeasure (κ w)) (hκm : AEMeasurable (fun w => (κ w).restrict (Tests w.1 w.2 (!j))) ρ)
    (hlaw : ∀ (A : Set (AnnularCut × Curve)) (B : Set Curve), MeasurableSet A → MeasurableSet B →
      M {x | (x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B} = ∫⁻ w in A, κ w (B ∩ Tests w.1 w.2 (!j)) ∂ρ) :
    ∃ K : AnnularCut × Curve → Measure Curve, Given M (fun x => (x.data, pr x.crossing j)) (fun x => pr x.crossing (!j)) K ∧
      M.map (fun x => (x.data, pr x.crossing j)) ≪ ρ ∧
      ∀ᵐ w ∂M.map (fun x => (x.data, pr x.crossing j)), 0 < κ w (Tests w.1 w.2 (!j)) ∧
        K w = normalize ((κ w).restrict (Tests w.1 w.2 (!j))) := by
  set F : OuterTrial → AnnularCut × Curve := fun x => (x.data, pr x.crossing j) with hF
  set G : OuterTrial → Curve := fun x => pr x.crossing (!j) with hG
  have hFm : Measurable F := measurable_trial_data.prodMk ((measurable_pr j).comp measurable_trial_crossing)
  have hGm : Measurable G := (measurable_pr (!j)).comp measurable_trial_crossing
  set μT : AnnularCut × Curve → Measure Curve := fun w => (κ w).restrict (Tests w.1 w.2 (!j)) with hμT
  set m : AnnularCut × Curve → ℝ≥0∞ := fun w => μT w univ with hm
  have hmT : ∀ w, m w = κ w (Tests w.1 w.2 (!j)) := fun w => Measure.restrict_apply_univ _
  have hmm : AEMeasurable m ρ := (Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable hκm
  have hm1 : ∀ w, m w ≠ ∞ := fun w => by
    have := hκ w
    exact measure_ne_top ((κ w).restrict _) _
  set K : AnnularCut × Curve → Measure Curve := fun w =>
    if m w = 0 then Measure.dirac default else (m w)⁻¹ • μT w with hK
  have hKm : AEMeasurable K ρ := by
    refine ⟨fun w => if hmm.mk m w = 0 then Measure.dirac default else (hmm.mk m w)⁻¹ • hκm.mk μT w,
      Measurable.ite (hmm.measurable_mk (measurableSet_singleton 0)) measurable_const ?_, ?_⟩
    · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
      exact hmm.measurable_mk.inv.mul ((Measure.measurable_coe hB).comp hκm.measurable_mk)
    · filter_upwards [hmm.ae_eq_mk, hκm.ae_eq_mk] with w h1 h2
      simp only [hK, h1, h2]
  have hKp : ∀ w, IsProbabilityMeasure (K w) := fun w => by
    simp only [hK]
    split_ifs with h0
    · infer_instance
    · refine ⟨?_⟩
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel h0 (hm1 w)
  have hmK : ∀ w (B : Set Curve), MeasurableSet B → m w * K w B = κ w (B ∩ Tests w.1 w.2 (!j)) := by
    intro w B hB
    rw [← Measure.restrict_apply hB]
    show m w * K w B = μT w B
    by_cases h0 : m w = 0
    · rw [h0, zero_mul]
      exact (le_antisymm (h0 ▸ measure_mono (subset_univ B)) zero_le).symm
    · simp only [hK, if_neg h0, Measure.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (hm1 w), one_mul]
  have hlawF : M.map F = ρ.withDensity m := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hFm hA, withDensity_apply _ hA]
    have h1 := hlaw A univ hA MeasurableSet.univ
    simp only [mem_univ, and_true, univ_inter] at h1
    exact h1.trans (lintegral_congr fun w => (hmT w).symm)
  have hacF : M.map F ≪ ρ := hlawF ▸ withDensity_absolutelyContinuous ρ m
  refine ⟨K, ⟨hFm.aemeasurable, hGm.aemeasurable, hKm.mono_ac hacF, ae_of_all _ hKp, fun A B hA hB => ?_⟩, hacF, ?_⟩
  · have hKB : AEMeasurable (fun w => K w B) (M.map F) :=
      (Measure.measurable_coe hB).comp_aemeasurable (hKm.mono_ac hacF)
    refine (hlaw A B hA hB).trans ?_
    have h2 : ∫⁻ x in F ⁻¹' A, K (F x) B ∂ M = ∫⁻ w in A, K w B ∂ M.map F := by
      rw [Measure.restrict_map hFm hA]
      refine (lintegral_map' (f := fun w => K w B) ?_ hFm.aemeasurable).symm
      rw [← Measure.restrict_map hFm hA]
      exact hKB.restrict
    rw [h2, hlawF, restrict_withDensity hA,
      lintegral_withDensity_eq_lintegral_mul₀ (g := fun w => K w B) hmm.restrict
        (((Measure.measurable_coe hB).comp_aemeasurable hKm).restrict)]
    exact lintegral_congr fun w => (hmK w B hB).symm
  · rw [hlawF]
    refine (ae_withDensity_iff' hmm).2 (ae_of_all _ fun w hw => ⟨?_, ?_⟩)
    · rw [← hmT]; exact pos_iff_ne_zero.2 hw
    · simp only [hK, if_neg hw]; rfl

/-- The path with its field has the law `paired` when it is the flow line of a field with the law of the word. -/
theorem paired_of_graph {ν : Measure Curve} {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) {G : Curve → HField} {c : Curve → Curve}
    (hG : HasLawOn ν G (w.field q)) (hc : ∀ᵐ B ∂ν, c B = graphPath q w (G B)) : HasLawOn ν (fun B => (c B, G B)) (paired q w) := by
  obtain ⟨hm, hg⟩ := Lib.N15_6.fieldGraph_graphPath hq hw
  have hm2 : Measurable fun g : HField => (graphPath q w g, g) := hm.prodMk measurable_id
  have hae : (fun B => (c B, G B)) =ᵐ[ν] fun B => (graphPath q w (G B), G B) := hc.mono fun B hB => by
    show (c B, G B) = _
    rw [hB]
  refine ⟨(hm2.comp_aemeasurable hG.1).congr hae.symm, ?_⟩
  rw [Measure.map_congr hae]
  have e : ν.map (fun B => (graphPath q w (G B), G B)) = (ν.map G).map fun g => (graphPath q w g, g) :=
    (AEMeasurable.map_map_of_aemeasurable hm2.aemeasurable hG.1).symm
  rw [e, hG.2, ← Lib.N37_3.paired_snd hq hw, Measure.map_map hm2 measurable_snd]
  conv_rhs => rw [← Measure.map_id (μ := paired q w)]
  exact Measure.map_congr (hg.mono fun x hx => Prod.ext hx rfl)

/-- The chamber clauses and a positive test give `crossingKernel`. -/
theorem kernel_of_flow {I : AnnularCut} {p : PairParameters} (hp : p.good) {A : Curve} {s : Bool} {ν : Measure Curve} [IsProbabilityMeasure ν]
    (h : FlowPart I p A s ν) (h0 : 0 < ν (Tests I A s)) : I.crossingKernel p A s (normalize (ν.restrict (Tests I A s))) := by
  obtain ⟨⟨G, h1, h2⟩, h3, h4, h5⟩ := h
  exact ⟨ν, inferInstance, ⟨G, fun D hD => paired_of_graph hp.1.1 (h1 D hD).1 (h1 D hD).2.1 (h1 D hD).2.2, h2⟩, h3, h4, h5, h0, rfl⟩

/-- **`held_rules`.** -/
theorem heldRules : HeldRules := by
  intro p P J hp hP u hu hJ δ hδ e S D j
  obtain ⟨Q, -, -, hQ, ρ, κ, hκ, hκm, hlaw, hflow⟩ := (hδ.local_obs J hJ e S D).1 j
  obtain ⟨K, hK, hac, hKe⟩ := given_of_clause (M := onSuccess (S.R δ u D)) hκ hκm fun A B hA hB => by
    rw [← hlaw A B hA hB, ← hQ]
    exact Measure.restrict_apply' measurableSet_trial_test
  refine ⟨K, given_smul _ hK, ?_⟩
  have h1 : ∀ᵐ w ∂(onSuccess (S.R δ u D)).map (fun x => (x.data, pr x.crossing j)), w.1.crossingKernel p w.2 (!j) (K w) := by
    filter_upwards [hKe, hac.ae_le hflow] with w h2 h3
    have := hκ w
    rw [h2.2]
    exact kernel_of_flow hp (h3 h2.1) h2.1
  unfold normalize
  rw [Measure.map_smul (hf := hK.1)]
  exact Measure.ae_smul_measure h1 _

end IGBlueprint.E3
