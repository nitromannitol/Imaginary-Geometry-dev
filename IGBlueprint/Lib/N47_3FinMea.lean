import IGBlueprint.Lib.N47_3FinRet
import IGBlueprint.Lib.N47_2FinLawOut
import IGBlueprint.Lib.N47_2FinWal

/-!
# Node 47.3, `MeasStep`

**`measStep : MeasStep`**: the event that a word is available with its tip in an open set, and the path of a program there, are measurable. The path
is the limit of the stages of the run, which are measurable by node 42.1 (`inv_runL`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- Restricting before or after a map. -/
theorem aem_pull {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] {μ : Measure Ω} {f : Ω → Ω'} (hf : Measurable f)
    {B : Set Ω'} (hB : NullMeasurableSet B (μ.map f)) {G : Ω' → X} (hG : AEMeasurable G ((μ.map f).restrict B)) :
    AEMeasurable (fun ω => G (f ω)) (μ.restrict (f ⁻¹' B)) := by
  obtain ⟨t, -, ht, hte⟩ := hB.exists_measurable_superset_ae_eq
  rw [← Measure.restrict_congr_set hte, Measure.restrict_map hf ht] at hG
  have h1 := hG.comp_measurable hf
  have h2 : f ⁻¹' t =ᵐ[μ] f ⁻¹' B := (ae_of_ae_map hf.aemeasurable hte : _)
  rw [Measure.restrict_congr_set h2] at h1
  exact h1

variable {K : ℝ} {w : Word} {d : Candidate} {V : BoundaryPlan} {P : SphereMap}

/-- The slit as a function of the field in which it runs. -/
abbrev run0 (d : Candidate) (K : ℝ) (w : Word) (h : HField) : Outward := Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h

/-- The law of the field in which the slit runs. -/
abbrev law0 (d : Candidate) (K : ℝ) (w : Word) : Measure HField := ((d.profile K w).moved d.x).law

/-- The path of a plan at the tip of the slit, in the field of the slit. -/
def pth (K : ℝ) (w : Word) (d : Candidate) (V : BoundaryPlan) (P : SphereMap) (h : HField) : Curve :=
  (Outward.result (dual K) ((run0 d K w h).stepMean (dual K)) (after V (run0 d K w h).log) (run0 d K w h).state.h).state.past.map
    (P ∘ (run0 d K w h).state.chart)

theorem tip_null (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) {A : Set Sph} (hA : MeasurableSet A) :
    NullMeasurableSet {h | (run0 d K w h).insideTip ∧ (run0 d K w h).state.past.finish ∈ A} (law0 d K w) := by
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have h1 := N43_3Fin.measurable_finish.comp_aemeasurable hI.mo.past
  have h2 : AEMeasurable (fun h => ((run0 d K w h).state.past.finish, (run0 d K w h).log)) (law0 d K w) := h1.prodMk hI.mo.log
  exact (h2.nullMeasurableSet_preimage meas_tipSet).inter (h1.nullMeasurableSet_preimage hA)

theorem aem_pth (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) (hV : V.valid) (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2)
    (hP : ContinuousOn P (closure half)) :
    AEMeasurable (pth K w d V P) ((law0 d K w).restrict {h | (run0 d K w h).state.done = false}) := by
  have hk := dual_flowing hK
  have hb := moved_valid (profile_valid d K w) d.x
  have : IsProbabilityMeasure (law0 d K w) := prob_law hk hb
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have hG := slit_permitsV hK hw hd hV hVa
  have hE := inv_live hI
  set Q := (law0 d K w).restrict {h | (run0 d K w h).state.done = false} with hQ
  have hac : Q ≪ law0 d K w := Measure.restrict_le_self.absolutelyContinuous
  have hl : ∀ᵐ h ∂Q, (run0 d K w h).state.done = false := ae_restrict_mem₀ hE
  have hgeo : ∀ᵐ h ∂Q, Geo (run0 d K w h).state.chart (run0 d K w h).state.past := by
    filter_upwards [hac.ae_le hI.same, hac.ae_le hI.sst, hl] with ω e1 e2 e3
    rw [e1.f, e1.q]
    exact (e2.conf (e1.done.symm.trans e3)).1.geo
  have hpath := inv_pathL hk hV hI hG
  have key : ∀ m, AEMeasurable (fun h => (runL (dual K) V (run0 d K w h) m).state.past.map (P ∘ (run0 d K w h).state.chart)) Q := fun m => by
    refine aemeasurable_mapCurve (hgeo.mono fun h h1 => hP.comp h1.cont h1.maps) (fun p hp => ?_) (inv_runL hk hV hI hG m).1.past ?_
    · exact aemeasurable_at (F := fun _ => P) isClosed_closure.measurableSet (Eventually.of_forall fun _ => hP) (fun _ _ => aemeasurable_const)
        ((hI.mo.chart p hp).mono_ac hac) (hgeo.mono fun h h1 => h1.maps hp)
    · filter_upwards [hac.ae_le hpath, hl] with ω e1 e2 using ((e1 e2).st m).tame.sub
  let := upgradeStandardBorel Curve
  refine aemeasurable_of_tendsto_metrizable_ae atTop key ?_
  filter_upwards [hl, hac.ae_le hpath] with ω e1 e2
  have e3 := e2 e1
  have hu := (after_valid hV (run0 d K w ω).log).2.2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (bound ((run0 d K w ω).stepMean (dual K)) (after V (run0 d K w ω).log))] with m hm
  unfold pth
  show _ = (Outward.atStage (dual K) ((run0 d K w ω).stepMean (dual K)) (after V (run0 d K w ω).log) (run0 d K w ω).state.h m).state.past.map _
  rw [atStage_ended hm (ended_bound hk hu e3), result_eq hk hu e3]

/-- **MeasStep.** -/
theorem measStep : MeasStep := by
  intro D K w u p d hc hd
  have hK : 4 < K := by linarith [hc.hK]
  obtain ⟨hPc, hPi, hPb, hPp⟩ := placeStep d u hc.hu hd.1 hd.2.1
  obtain ⟨hs, hsm⟩ := slit_law (K := K) (by linarith) hc.hw.1.1 d hd.1 hd.2.1
  have hsm' : (w.field K).map (slitField d K) = law0 d K w := hsm
  have hqm : Measure.QuasiMeasurePreserving (slitField d K) (w.field K) (law0 d K w) := ⟨hs, by rw [hsm']⟩
  refine ⟨fun N hN => ?_, ?_⟩
  · have hA : MeasurableSet (half ∩ d.place u ⁻¹' N) := ((hPc.mono subset_closure).isOpen_inter_preimage N1_1.isOpen_half hN).measurableSet
    have h1 := (tip_null hK hc.hw hd hA).preimage hqm
    convert h1 using 1
    ext g
    exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · have h1 := aem_pth hK hc.hw hd (PV_valid hc hd) (PV_angles hc) hPc
    obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hc.hw hd
    have hE : NullMeasurableSet {h | (run0 d K w h).state.done = false} (law0 d K w) := inv_live hI
    rw [← hsm'] at h1 hE
    have h2 := aem_pull hs hE h1
    have hav : NullMeasurableSet {g | d.available K w g} (w.field K) := by
      have h3 := (tip_null hK hc.hw hd MeasurableSet.univ).preimage hqm
      convert h3 using 1
      ext g; exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
    have hF := ae_fine hc hd
    have h3 : AEMeasurable (fun g => pth K w d (PV p D d u) (d.place u) (slitField d K g)) ((w.field K).restrict {g | d.available K w g}) := by
      refine h2.mono_measure ?_
      refine Measure.restrict_mono_ae ?_
      filter_upwards [hF] with g a1 a2 using (a1 a2).live
    refine h3.congr ?_
    filter_upwards [(ae_restrict_iff'₀ hav).2 hF] with g a1
    unfold HitProgram.path
    rw [result_of_atStep hc.hu hd a1.st a1.live a1.mv a1.path]
    rfl

end IGBlueprint.Lib.N47_3Fin
