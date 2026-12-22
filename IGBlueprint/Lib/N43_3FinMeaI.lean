import IGBlueprint.Lib.N43_3FinMeaH
import IGBlueprint.Lib.N43_3FinRstDefs
import IGBlueprint.Lib.N43_3FinMeaB
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N28_2FinFam
import IGBlueprint.Lib.N10_7FinPce

/-!
# Node 43.3: the second stage is a measurable function of the field

`secondMeas`: on the event of a wrong landing the outgoing word, the stopped stage and its image in the slit chart are
measurable functions of the field, from `VertexStep`, `PositiveStep` and `RestartStep`. `measStep_from`: the two arms.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR decR_encR)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A property of the regular stages of the outgoing word passes to the field in the slit. -/
theorem reg_stage {Q : Measure HField} [IsFiniteMeasure Q] {k : ℝ} (hk : flowing k) {R : HField → Ray}
    {G : HField → HField} {W : Ray → Word} {v : HField → Word} (hG : Given Q R G fun γ => (W γ).field k)
    (hv : AEMeasurable v Q) (he : ∀ᵐ h ∂Q, v h = W (R h) ∧ decR (encR (R h)) = R h ∧ (v h).ready) :
    ∀ᵐ h ∂Q, sampleStage (k, v h, G h) ∈ N8_1Fin.Reg := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hF : AEMeasurable (fun h => encR (R h)) Q := measurable_encR.comp_aemeasurable hG.1
  have hc : Measurable fun w : Word => (w.left, w.right) := comap_measurable _
  have hd : Measurable fun p : Marks × Marks => Word.mk p.1 p.2 := N42_1Fin.measurable_word measurable_fst measurable_snd
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor (N26_1Fin.stdAe_std Q) hF hv hc hd (ae_of_all _ fun _ => rfl) he
    fun x hx y hy e => by
      rw [hx.1, hy.1, ← hx.2.1, ← hy.2.1]
      exact congrArg (fun c => W (decR c)) e
  have hE : MeasurableSet {p : Ray × HField | sampleStage (k, g (encR p.1), p.2) ∈ N8_1Fin.Reg} :=
    N8_1Fin.measurableSet_reg.preimage ((N10_7Fin.measurable_sample k).comp
      ((hg.comp (measurable_encR.comp measurable_fst)).prodMk measurable_snd))
  have h1 := N8_1Fin.ae_of_given hG hE (by
    filter_upwards [he, hge] with h h1 h2
    have h3 := N40_1Fin.ae_sample hk h1.2.2 (N8_1Fin.ae_reg ⟨hk.1, hk.2.le⟩ h1.2.2)
    rw [← h1.1]
    filter_upwards [h3] with y hy
    show sampleStage (k, g (encR (R h)), y) ∈ N8_1Fin.Reg
    rw [← h2]; exact hy)
  filter_upwards [h1, hge] with h h2 h3
  have h4 : sampleStage (k, g (encR (R h)), G h) ∈ N8_1Fin.Reg := h2
  rw [← h3] at h4; exact h4

theorem cont_invM (l : ArmSlit) : Continuous l.invM :=
  (continuous_translate _).comp (N6_3.iso_exchange.continuous.comp (continuous_translate _))

/-- **The image of a random curve in the slit chart is measurable.** -/
theorem aem_chart {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {l L : Ω → ArmSlit} (hL : Nice L)
    (hag : ∀ᵐ ω ∂Q, Agree (l ω) (L ω)) (hf : ∀ᵐ ω ∂Q, ContinuousOn (l ω).f (closure half)) {c : Ω → Curve}
    (hc : AEMeasurable c Q) (ht : ∀ᵐ ω ∂Q, (c ω).trace ⊆ closure half) : AEMeasurable (fun ω => (c ω).map (l ω).chart) Q := by
  refine N42_1Fin.aemeasurable_mapCurve (F := fun ω => (l ω).chart) ?_ (fun p hp => ?_) hc ht
  · filter_upwards [hf] with ω hω
    exact hω.comp (cont_invM _).continuousOn (maps_invM _)
  · have g1 : Measurable fun ω : Ω => ((ω, p) : Ω × Sph) := measurable_id.prodMk measurable_const
    have h1 := (measurable_id (α := Ω)).prodMk ((mea_invM hL.o).comp g1)
    exact ⟨_, hL.f.comp h1, hag.mono fun ω hω => hω.chart hp⟩

/-- The event of a wrong landing of negative cumulative. -/
theorem null_wrong {K : ℝ} (hK : 8 ≤ K) (w : Word) {z : ℂ} (hz : z ∈ H) :
    NullMeasurableSet {h | Wrong (inp K w z h)} (w.unsigned K).law := by
  have hx : AEMeasurable (fun h => (inp K w z h).x) (w.unsigned K).law := aem_land hK hz .left
  have e : {h | Wrong (inp K w z h)} = {h | 0 < (inp K w z h).x} ∩ {h | w.cum .right |(inp K w z h).x| < 0} := by
    ext h
    refine and_congr_right fun h1 => ?_
    show w.cum .right (inp K w z h).x < 0 ↔ w.cum .right |(inp K w z h).x| < 0
    rw [abs_of_pos h1]
  rw [e]
  exact (nullMeasurableSet_lt aemeasurable_const hx).inter
    (nullMeasurableSet_lt ((mea_cum w .right).comp_aemeasurable hx) aemeasurable_const)

/-- **The stopped stage and its image** are measurable when the slit chart and the stage are. -/
theorem aem_stop {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {a : Ω → ArmInput} {l L : Ω → ArmSlit} (hL : Nice L)
    (hag : ∀ᵐ ω ∂Q, Agree (l ω) (L ω)) (hf : ∀ᵐ ω ∂Q, ContinuousOn (l ω).f (closure half))
    (hst : AEMeasurable (fun ω => (l ω).stage (a ω)) Q) (hreg : ∀ᵐ ω ∂Q, (l ω).stage (a ω) ∈ N8_1Fin.Reg)
    (hl : ∀ᵐ ω ∂Q, IsLeast ((l ω).matchTimes (a ω)) ((l ω).hit (a ω))) :
    ∃ Z : Ω → Stage, Measurable Z ∧ (∀ᵐ ω ∂Q, (l ω).second (a ω) = Z ω) ∧ AEMeasurable (fun ω => (l ω).tail (a ω)) Q := by
  obtain ⟨Z, hZ, hZe⟩ := exists_stop hst.measurable_mk (mea_q hL.o)
  have hsec : ∀ᵐ ω ∂Q, (l ω).second (a ω) = Z ω := by
    filter_upwards [hst.ae_eq_mk, hag, hreg, hl] with ω h1 h2 h3 h4
    have h5 := hZe ω (h1 ▸ h3) ((l ω).hit (a ω)) (by
      rw [← h1, ← h2.q]; exact h4)
    rw [h5, ← h1]; rfl
  have hpath : ∀ᵐ ω ∂Q, ((l ω).second (a ω)).path = Curve.ofRaw (PathMeasurable.raw (Z ω)) ∧
      ((l ω).second (a ω)).path.trace ⊆ closure half := by
    filter_upwards [hsec, hreg] with ω h1 h2
    have h3 := path_stopped h2 ((l ω).hit (a ω))
    rw [← h1]; exact h3
  have hpm : AEMeasurable (fun ω => ((l ω).second (a ω)).path) Q :=
    ⟨_, PathMeasurable.measurable_path'.comp hZ, hpath.mono fun _ h => h.1⟩
  exact ⟨Z, hZ, hsec, aem_chart hL hag hf hpm (hpath.mono fun _ h => h.2)⟩

/-- **The stage in the slit is measurable**, and regular. -/
theorem aem_slitStage {Q : Measure HField} [IsFiniteMeasure Q] {k : ℝ} (hk : flowing k) {R : HField → Ray}
    {G : HField → HField} {a : HField → ArmInput} {l : HField → ArmSlit} (ha : ∀ h, (a h).k = k) {W : Ray → Word}
    (hG : Given Q R G fun γ => (W γ).field k) (hw : AEMeasurable (fun h => (l h).word (a h)) Q)
    (hr : ∀ᵐ h ∂Q, decR (encR (R h)) = R h) (hready : ∀ᵐ h ∂Q, ((l h).word (a h)).ready)
    (he : ∀ᵐ h ∂Q, W (R h) = (l h).word (a h) ∧ G h = (l h).actual (a h)) :
    AEMeasurable (fun h => (l h).stage (a h)) Q ∧ ∀ᵐ h ∂Q, (l h).stage (a h) ∈ N8_1Fin.Reg := by
  have h1 := reg_stage hk hG hw (by filter_upwards [he, hr, hready] with h e1 e2 e3 using ⟨e1.1.symm, e2, e3⟩)
  have h2 : ∀ᵐ h ∂Q, sampleStage (k, (l h).word (a h), G h) = (l h).stage (a h) := he.mono fun h e => by
    unfold ArmSlit.stage; rw [e.2, ha]
  exact ⟨((N10_7Fin.measurable_sample k).comp_aemeasurable (hw.prodMk hG.2.1)).congr h2,
    by filter_upwards [h1, h2] with h e1 e2 using e2 ▸ e1⟩

/-- **The second stage is measurable.** -/
theorem secondMeas (hV : VertexStep) (hP : PositiveStep) (hR : RestartStep) : SecondMeas := by
  intro K w z hK hw hz
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hk := dual_flowing hK
  have hb := steps_valid K w
  have hprob : IsProbabilityMeasure (w.unsigned K).law := N43_2Fin.isProb_law hk.1 hb
  have hE := null_wrong hK w hz
  obtain ⟨W, T, hG, hWT⟩ := hR K w z hK hw hz
  have hArc := (ae_restrict_iff'₀ hE).2 ((Rst.ae_arc hV hK hw hz).mono fun h hh => hh.2)
  have hSec := (ae_restrict_iff'₀ hE).2 (hP K w z ∅ hK hw hz)
  have hfst := (aem_initial (w := w) hK hz .left).mono_measure (Measure.restrict_le_self (s := {h | Wrong (inp K w z h)}))
  have hgood := ae_restrict_of_ae (s := {h | Wrong (inp K w z h)})
    ((N43_2Fin.ae_rg_half (θ := Side.θ .left) hk.1 hb hz).mono fun h hh => decR_encR fun n => (hh.adm n).good)
  have key : ∀ (a : HField → ArmInput), (∀ h, a h = inp K w z h) → ∀ Q : Measure HField,
      Q = (w.unsigned K).law.restrict {h | Wrong (inp K w z h)} →
      ∃ (W : HField → Word) (Y : HField → Stage) (c : HField → Curve), Measurable W ∧ Measurable Y ∧ Measurable c ∧
        ∀ᵐ h ∂Q, (a h).slit.word (a h) = W h ∧ (a h).slit.second (a h) = Y h ∧ (a h).slit.tail (a h) = c h := by
    intro a ha Q hQ
    have hfin : IsFiniteMeasure Q := by rw [hQ]; infer_instance
    have e1 : ∀ h, (a h).K = K := fun h => by rw [ha]; rfl
    have e2 : ∀ h, (a h).w = w := fun h => by rw [ha]; rfl
    have e3 : ∀ h, (a h).z = z := fun h => by rw [ha]; rfl
    have hSec' : ∀ᵐ h ∂Q, Second (a h) ∅ := by rw [hQ]; exact hSec.mono fun h hh => by rw [ha]; exact hh
    have hArc' : ∀ᵐ h ∂Q, Arc (a h) := by rw [hQ]; exact hArc.mono fun h hh => by rw [ha]; exact hh
    have hfst' : AEMeasurable (fun h => (a h).first) Q := by
      rw [hQ]; exact hfst.congr (ae_of_all _ fun h => by show _ = (a h).first; rw [ha]; rfl)
    have hA : ∀ᵐ h ∂Q, Arc (a h) ∧ (a h).slit.valid (a h) := by
      filter_upwards [hArc', hSec'] with h h1 h2 using ⟨h1, h2.valid⟩
    have hword : AEMeasurable (fun h => (a h).slit.word (a h)) Q :=
      aem_slitWord (l := fun h => (a h).slit) (inp K w z 0) e1 e2 e3 hfst' hA (hSec'.mono fun _ h => h.steps)
    obtain ⟨L, hL, hag⟩ := exists_nice (l := fun h => (a h).slit) e3 hfst' hA
    have hst := aem_slitStage (Q := Q) (a := a) (l := fun h => (a h).slit) hk.1 (fun h => by
        show dual (a h).K = _; rw [e1]) (hQ ▸ hG) hword (hQ ▸ hgood) (hSec'.mono fun _ h => h.ready) (by
      rw [hQ]
      refine hWT.mono fun h hh => ⟨?_, ?_⟩
      · rw [ha]; exact hh.2
      · rw [ha]; exact congrArg (fun l : ArmSlit => l.actual (inp K w z h)) hh.1)
    obtain ⟨Z, hZ, h1, h2⟩ := aem_stop (l := fun h => (a h).slit) (a := a) hL hag (hA.mono fun _ h => h.2.1.2) hst.1 hst.2
      (hSec'.mono fun _ h => h.least)
    refine ⟨hword.mk _, Z, h2.mk _, hword.measurable_mk, hZ, h2.measurable_mk, ?_⟩
    filter_upwards [hword.ae_eq_mk, h1, h2.ae_eq_mk] with h g1 g2 g3 using ⟨g1, g2, g3⟩
  obtain ⟨W', Y, c, h1, h2, h3, h4⟩ := key (inp K w z) (fun _ => rfl) _ rfl
  exact ⟨W', Y, c, h1, h2, h3, (ae_restrict_iff'₀ hE).1 h4⟩

/-- **The two arms are functions of the field**, from the open steps of the node. -/
theorem measStep_from (hV : VertexStep) (hG : GapStep) (hM : MirrorStep) (hE : ExchangeStep) (hP : PositiveStep)
    (hR : RestartStep) (h43 : Frozen43_2) : MeasStep :=
  measStep_of h43 hV hG hM hE (secondMeas hV hP hR)

end IGBlueprint.Lib.N43_3Fin
