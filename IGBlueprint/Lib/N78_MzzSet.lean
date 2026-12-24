import IGBlueprint.Lib.N78_MxvTop
import IGBlueprint.Lib.N78_MxyMea

/-!
# Node 78.1, `EventStep`: the measure part

`image_full`: the image of a set of full mass under a function to a standard space holds a Borel set of full mass (the source space of the function need not be standard).
`Dat`: what is read of a trial: the pair, success, the level, the end of the stub, the two auxiliaries. `dat_aem`: it is a.e. measurable in the pair and the rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzz
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- **The image of a set of full mass holds a Borel set of full mass.** -/
theorem image_full {Z V Ω : Type} [MeasurableSpace Z] [MeasurableSpace V] [StandardBorelSpace V] [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → Z} (hY : AEMeasurable Y μ) {F : Z → V} (hF : AEMeasurable F (μ.map Y)) {G₀ : Set Z} (h : ∀ᵐ ω ∂μ, Y ω ∈ G₀) :
    ∃ V₁ : Set V, MeasurableSet V₁ ∧ V₁ ⊆ F '' G₀ ∧ ∀ᵐ z ∂μ.map Y, F z ∈ V₁ := by
  have hFY : AEMeasurable (fun ω => F (Y ω)) μ := hF.comp_aemeasurable hY
  obtain ⟨f, hf, hfe⟩ := id hFY
  obtain ⟨Ω₁, hm, hin, hae⟩ := N78_Mxv.good_set (h.and hfe)
  have hA : Ana fun v : V => ∃ ω : Ω, ω ∈ Ω₁ ∧ f ω = v :=
    Ana.ex (P := fun w : V × Ω => w.2 ∈ Ω₁ ∧ f w.2 = w.1) (.of_meas (measurableSet_setOfPred.1
      ((measurable_snd hm).inter (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst))))
  obtain ⟨V₁, hsub, hV, hVe⟩ := (hA.null (μ.map f)).exists_measurable_subset_ae_eq
  have h1 : ∀ᵐ ω ∂μ, F (Y ω) ∈ V₁ := by
    filter_upwards [hae, hfe, ae_of_ae_map hf.aemeasurable (Filter.eventuallyEqSet_iff.1 hVe)] with ω a1 a2 a3
    rw [a2]; exact a3.2 ⟨ω, a1, rfl⟩
  refine ⟨V₁, hV, fun v hv => ?_, ?_⟩
  · obtain ⟨ω, a1, a2⟩ := hsub hv
    obtain ⟨b1, b2⟩ := hin ω a1
    exact ⟨Y ω, b1, b2.trans a2⟩
  · have h2 : ∀ᵐ ω ∂μ, hF.mk F (Y ω) ∈ V₁ := by
      filter_upwards [h1, ae_of_ae_map hY hF.ae_eq_mk] with ω a1 a2
      rw [← a2]; exact a1
    filter_upwards [(ae_map_iff hY (hF.measurable_mk hV)).2 h2, hF.ae_eq_mk] with z a1 a2
    rw [a2]; exact a1

/-- A function which does not depend on the mark. -/
theorem drop_mark {Z T : Type} [MeasurableSpace Z] [MeasurableSpace T] {M : Measure Z} [IsFiniteMeasure M] {f : Z → T}
    (h : AEMeasurable (fun r : Z × ℝ => f r.1) (M.prod (volume.restrict (Ioo (0 : ℝ) 1)))) : AEMeasurable f M := by
  obtain ⟨g, hg, hge⟩ := h
  have hne : (volume.restrict (Ioo (0:ℝ) 1)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; simp
  have h1 := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := volume.restrict (Ioo (0:ℝ) 1)) (ν := M)).quasiMeasurePreserving.ae hge)
  have : (ae (volume.restrict (Ioo (0:ℝ) 1))).NeBot := ae_neBot.2 hne
  obtain ⟨v, hv⟩ := h1.exists
  exact ⟨fun z => g (z, v), hg.comp (measurable_id.prodMk measurable_const), hv⟩

/-- The space of what is read of a trial. -/
abbrev Rd := DirectedPair × ((Bool × ℕ × Sph) × (Curve × Curve))

/-- What is read of a trial: the pair, success, the level, the end of the stub, the two auxiliaries. -/
def Dat (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (z : DirectedPair × (Ray × Ray)) : Rd :=
  (z.1, ((trialMap e δ u D z.1 z.2 0).test, cutLevel u D (obs e δ z.1 z.2), (wOf e δ u D j z.1 z.2).1.stub.finish), (aux e z.1 z.2 false, aux e z.1 z.2 true))

/-- The auxiliary of a side. -/
def ax (b : Bool) (v : Rd) : Curve := if b then v.2.2.2 else v.2.2.1

theorem ax_dat {e : Exp} {δ : Decor} {u D : ℝ} {j b : Bool} {z : DirectedPair × (Ray × Ray)} : ax b (Dat e δ u D j z) = aux e z.1 z.2 b := by
  cases b <;> rfl

theorem ax_meas (b : Bool) : Measurable (ax b) := by
  cases b
  · exact measurable_snd.snd.fst
  · exact measurable_snd.snd.snd

theorem rd_std : StandardBorelSpace Rd := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 : StandardBorelSpace DirectedPair := inferInstanceAs (StandardBorelSpace (Curve × Curve))
  have i3 : StandardBorelSpace Sph := inferInstance
  infer_instance

/-- **What is read of a trial is a.e. measurable.** -/
theorem dat_aem {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)} (s : E3.Setting p P e κ) {u : ℝ} (hu : SingleTips P u)
    {δ : Decor} (hδ : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (D : ℝ) (j : Bool) : AEMeasurable (Dat e δ u D j) (P ⊗ₘ κ) := by
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  have h1 := E3.trialMap_aem N78_TrlFin.baseMeas N78_TrlFin.auxMeas N78_TrlFin.cutGoodMeas N78_TrlFin.cutMeas N78_TrlFin.crossingMeas N78_TrlFin.auxTrialMeas u hu s δ hδ hf D
  have ho : Measurable fun x : OuterTrial => (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test) := comap_measurable _
  have hI : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) := comap_measurable _
  have hg : Measurable fun x : OuterTrial => (x.test, cutLevel u D x.observation, (cxW j x).1.stub.finish) :=
    ho.snd.snd.snd.snd.snd.snd.prodMk (((level_meas u D).comp ho.fst).prodMk ((N1_1.measurable_run 1).comp (hI.snd.fst.comp (N78_Mxv.measurable_cxW j).fst)))
  have h2 := hg.comp_aemeasurable h1
  have h3 : AEMeasurable (fun z : DirectedPair × (Ray × Ray) =>
      ((trialMap e δ u D z.1 z.2 0).test, cutLevel u D (obs e δ z.1 z.2), (wOf e δ u D j z.1 z.2).1.stub.finish)) (P ⊗ₘ κ) := by
    refine drop_mark (h2.congr (.of_forall fun r => ?_))
    have e1 : (trialMap e δ u D r.1.1 r.1.2 r.2).test = (trialMap e δ u D r.1.1 r.1.2 0).test := by unfold trialMap; split_ifs <;> rfl
    have e2 : (trialMap e δ u D r.1.1 r.1.2 r.2).observation = obs e δ r.1.1 r.1.2 := by unfold trialMap; split_ifs <;> rfl
    show ((trialMap e δ u D r.1.1 r.1.2 r.2).test, cutLevel u D (trialMap e δ u D r.1.1 r.1.2 r.2).observation, (cxW j (trialMap e δ u D r.1.1 r.1.2 r.2)).1.stub.finish) = _
    rw [e1, e2, N78_Mxf.cxW_trial]
  exact measurable_fst.aemeasurable.prodMk (h3.prodMk ((N78_TrlFin.auxMeas p P e κ s false).prodMk (N78_TrlFin.auxMeas p P e κ s true)))

end IGBlueprint.Lib.N78_Mzz
