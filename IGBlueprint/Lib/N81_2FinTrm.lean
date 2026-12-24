import IGBlueprint.Lib.N81_2FinTrmA

/-!
# Node 81.2, `TerminalFromObservation` from 77.2

Taken over from `81.2/Root81_2Terminal.lean` of the other group (lines 1614 to 1750), text and names unchanged; what the library has already is left out.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root812
attribute [-instance] curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- PIECE of 81.2: the early terminal stubs are read from the outer observation. 77.2 may be used. -/
theorem terminalFromObservation (h77 : T77_2) : TerminalFromObservation := by
  intro p hp P hP s t R hbase hends
  haveI := hP.1
  have hmap := hbase.2.1
  have htest := hbase.2.2.1.2.1
  have hfull := IGBlueprint.P34.measurable_trial_full
  have hobs := IGBlueprint.P34.measurable_trial_observation
  have htm := IGBlueprint.P34.measurable_trial_test
  haveI : IsFiniteMeasure R := ⟨by
    have h : (R.map OuterTrial.full) univ = R univ := by
      rw [Measure.map_apply hfull MeasurableSet.univ, preimage_univ]
    rw [← h, hmap]
    exact measure_lt_top _ _⟩
  set μ := onSuccess R with hμ
  haveI : IsFiniteMeasure μ := by rw [hμ]; unfold onSuccess; infer_instance
  -- the paths
  have hPgood : ∀ᵐ y ∂P, y.1 ∈ properCurves ∧ stubGeometry (invertedReverse y.1) := by
    have h2 : ∀ᵐ x ∂P.map directedReverse, stubGeometry x.1 ∧ stubGeometry x.2 :=
      (h77 p P hp hP true).1
    have hm : Measurable directedReverse :=
      (IGBlueprint.P34.measurable_invertedReverse.comp measurable_fst).prodMk
        (IGBlueprint.P34.measurable_invertedReverse.comp measurable_snd)
    filter_upwards [hP.2.1, ae_of_ae_map hm.aemeasurable h2] with y h1 h3
    exact ⟨h1.1, h3.1⟩
  obtain ⟨N0, hN0, hN0m, hN00⟩ := exists_measurable_superset_of_null (ae_iff.1 hPgood)
  set T : Set DirectedPair := N0ᶜ with hT
  have hTm : MeasurableSet T := hN0m.compl
  have hTgood : ∀ y ∈ T, y.1 ∈ properCurves ∧ stubGeometry (invertedReverse y.1) :=
    fun y hy => by_contra fun h => hy (hN0 h)
  have hle : μ.map OuterTrial.full ≤ P := by
    refine (Measure.map_mono Measure.restrict_le_self hfull).trans ?_
    rw [hmap]
    exact Measure.restrict_le_self
  have hfullT : μ (OuterTrial.full ⁻¹' N0) = 0 := by
    rw [← Measure.map_apply hfull hN0m]
    exact le_antisymm ((hle N0).trans hN00.le) zero_le'
  -- success
  have hsucc : ∀ᵐ x ∂μ, (IGBlueprint.P34.lineG x.observation, invertedReverse x.full.1) ∈
      IGBlueprint.P34.shareSet := by
    have h1 : ∀ᵐ x ∂μ, x.test = true ↔ x.success := ae_restrict_of_ae htest
    have h2 : ∀ᵐ x ∂μ, x.test = true := ae_restrict_mem (htm (measurableSet_singleton true))
    filter_upwards [h1, h2, hends] with x a b c
    exact IGBlueprint.P34.share_of_success (a.1 b) c
  -- the joint law of the observation and the paths
  set J : OuterTrial → OuterObservation × DirectedPair := fun x => (x.observation, x.full) with hJ
  have hJm : Measurable J := hobs.prodMk hfull
  set ρ := μ.map J with hρ
  set f : OuterObservation × DirectedPair → Curve × Curve :=
    fun z => (IGBlueprint.P34.lineG z.1, invertedReverse z.2.1) with hf
  have hfm : Measurable f := (IGBlueprint.P34.measurable_lineG.comp measurable_fst).prodMk
    (IGBlueprint.P34.measurable_invertedReverse.comp measurable_snd.fst)
  have hfJ : Measurable (f ∘ J) := hfm.comp hJm
  have hnull : NullMeasurableSet IGBlueprint.P34.shareSet (μ.map (f ∘ J)) :=
    IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic _ IGBlueprint.P34.analytic_shareSet
  have h0 : μ.map (f ∘ J) IGBlueprint.P34.shareSetᶜ = 0 := by
    rw [Measure.map_apply₀ hfJ.aemeasurable hnull.compl]
    exact ae_iff.1 hsucc
  obtain ⟨N1, hN1, hN1m, hN10⟩ := exists_measurable_superset_of_null h0
  set W : Set (OuterObservation × DirectedPair) := (Prod.snd ⁻¹' N0 ∪ f ⁻¹' N1)ᶜ with hW
  have hWm : MeasurableSet W := ((measurable_snd hN0m).union (hfm hN1m)).compl
  have hWae : ∀ᵐ z ∂ρ, z ∈ W := by
    rw [ae_iff]
    change ρ Wᶜ = 0
    rw [hW, compl_compl]
    refine measure_union_null ?_ ?_
    · rw [hρ, Measure.map_apply hJm (measurable_snd hN0m)]
      exact hfullT
    · rw [hρ, Measure.map_apply hJm (hfm hN1m)]
      rw [Measure.map_apply hfJ hN1m] at hN10
      exact hN10
  have hWgood : ∀ M y, (M, y) ∈ W → y.1 ∈ properCurves ∧ stubGeometry (invertedReverse y.1) ∧
      (IGBlueprint.P34.lineG M, invertedReverse y.1) ∈ IGBlueprint.P34.shareSet := by
    intro M y h
    have h1 : y ∈ T := fun c => h (Or.inl c)
    refine ⟨(hTgood y h1).1, (hTgood y h1).2, by_contra fun c => h (Or.inr ?_)⟩
    exact hN1 c
  -- disintegration
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  have h2 : ∀ᵐ M ∂ρ.fst, ∀ᵐ y ∂ρ.condKernel M, (M, y) ∈ W := by
    rw [← hdis] at hWae
    exact Measure.ae_ae_of_ae_compProd hWae
  set F : ℕ → DirectedPair → Curve := fun l y =>
    IGBlueprint.Lib.N77_5RayMeas.prefMap (-(l : ℝ)) (invertedReverse y.1) with hF
  have hFm : ∀ l, Measurable (F l) := fun l =>
    (IGBlueprint.Lib.N77_5RayMeas.measurable_prefMap _).comp
      (IGBlueprint.P34.measurable_invertedReverse.comp measurable_fst)
  choose g hgm hg using fun l => IGBlueprint.P34.exists_atom_reader ρ.condKernel (hFm l)
  refine ⟨g, hgm, ?_⟩
  set V : Set (OuterObservation × DirectedPair) := {z | ∀ᶠ l in atTop, F l z.2 = g l z.1} with hV
  have hVm : MeasurableSet V := by
    have h : V = ⋃ L : ℕ, ⋂ l : ℕ, ⋂ _ : L ≤ l, {z | F l z.2 = g l z.1} := by
      ext z
      simp only [hV, mem_setOf_eq, eventually_atTop, mem_iUnion, mem_iInter, ge_iff_le]
    rw [h]
    exact MeasurableSet.iUnion fun L => MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((hFm l).comp measurable_snd) ((hgm l).comp measurable_fst)
  have hVae : ∀ᵐ z ∂ρ, z ∈ V := by
    rw [← hdis]
    refine (Measure.ae_compProd_iff hVm).2 ?_
    filter_upwards [h2] with M hM
    filter_upwards [hM] with y hy
    have hagree : ∀ᵐ y' ∂ρ.condKernel M, ∀ᶠ l in atTop, F l y' = F l y := by
      filter_upwards [hM] with y' hy'
      obtain ⟨a1, a2, a3⟩ := hWgood M y' hy'
      obtain ⟨b1, b2, b3⟩ := hWgood M y hy
      have c1 := IGBlueprint.P34.proper_inv a1
      have c2 := IGBlueprint.P34.proper_inv b1
      have h := IGBlueprint.P34.early_prefix_of_share c1 c2 a2 b2 a3 b3
      have hl : Tendsto (fun l : ℕ => -(l : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      filter_upwards [hl.eventually h] with l e
      simp only [hF]
      rw [IGBlueprint.Lib.N77_5RayMeas.prefMap_eq c1 a2,
        IGBlueprint.Lib.N77_5RayMeas.prefMap_eq c2 b2]
      exact e
    filter_upwards [IGBlueprint.P34.eventually_majority hagree] with l hl
    exact (hg l M _ hl).symm
  have hμV : ∀ᵐ x ∂μ, J x ∈ V := ae_of_ae_map hJm.aemeasurable hVae
  have hμT : ∀ᵐ x ∂μ, x.full ∈ T := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hfullT
    exact not_not.1 hx
  filter_upwards [hμV, hμT] with x h1 h3
  obtain ⟨l₀, h⟩ := eventually_atTop.1 h1
  refine ⟨l₀, fun l hl => ?_⟩
  have a := hTgood _ h3
  have e := h l hl
  simp only [hF, hJ] at e
  rw [IGBlueprint.Lib.N77_5RayMeas.prefMap_eq (IGBlueprint.P34.proper_inv a.1) a.2] at e
  exact e

end IGBlueprint.Root812
