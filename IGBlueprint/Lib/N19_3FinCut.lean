import IGBlueprint.Lib.N19_3FinArc
import IGBlueprint.Lib.N19_3FinCouple

/-!
# Node 19.3: the coupling at the cut point `-1`

`cut_of`: the step `CutStep` from the step `KidStep` on the words of the pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (starPath)
open IGBlueprint.Lib.CoupledOn (CoupledOn coupledOn_bind)
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK)
open IGBlueprint.Lib.N17_2Raw (E32)
open IGBlueprint.Lib.N17_1Fin (parts tn mob_tn tn_mark tn_zero tn_pole)
open IGBlueprint.Lib.N19_1Rep (ccl maps_chart Good3 Fit)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "cl" => closure (half : Set Sph)

variable {K ε : ℝ} {m : ℕ} {g : SphereMap} {w v : Word}

theorem mate_symm (h : Mate K w v) : Mate K v w := by
  obtain ⟨J, hJ, hr⟩ := h.read
  refine ⟨h.fillR, h.posR, h.fillL, h.posL, {r | r⁻¹ ∈ J}, hJ.preimage inv_injective.injOn, fun s r h0 hn => ?_⟩
  have h1 := hr s r⁻¹ (inv_pos.2 h0) hn
  rw [inv_inv] at h1
  linarith

/-- The kernel along the second coordinate. -/
theorem map_snd_bind {A Y Z : Type} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure A)
    [SFinite μ] (κ : Kernel A Y) [IsMarkovKernel κ] {Φ : Y → Z} (hΦ : Measurable Φ) :
    ((μ ⊗ₘ κ).map Prod.snd).map Φ = μ.bind fun a => (κ a).map Φ := by
  have hm : Measurable fun a => (κ a).map Φ := (Measure.measurable_map Φ hΦ).comp κ.measurable
  ext S hS
  have h1 : MeasurableSet (Prod.snd ⁻¹' (Φ ⁻¹' S) : Set (A × Y)) := measurable_snd (hΦ hS)
  rw [Measure.map_apply hΦ hS, Measure.map_apply measurable_snd (hΦ hS), Measure.compProd_apply h1,
    Measure.bind_apply hS hm.aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [Measure.map_apply hΦ hS]
  rfl

theorem map_bind_comp {A B Z : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z] (μ : Measure A)
    {R : A → B} (hR : Measurable R) {f : B → Measure Z} (hf : Measurable f) :
    (μ.map R).bind f = μ.bind fun a => f (R a) := by
  ext S hS
  have h : Measurable fun a => f (R a) := hf.comp hR
  rw [Measure.bind_apply hS hf.aemeasurable, Measure.bind_apply hS h.aemeasurable]
  exact lintegral_map ((Measure.measurable_coe hS).comp hf) hR

/-- The physical coordinate, from the coordinate of the arc. -/
def turnT : SphereMap := tn ∘ tn

theorem mob_turnT : N16_1Fin.Mob turnT := mob_tn.comp mob_tn

/-- **The chord from its two parts.** -/
theorem law_two (hK : 4 < K) (hv : v.filling K) (hp : AEMeasurable parts (chordal K v)) (hg : ContinuousOn g cl) :
    inChart g (chordal K v) = ((chordal K v).map parts).map fun z => mapK (g ∘ turnT) (z.1.join z.2) := by
  have hG : ContinuousOn (g ∘ turnT) cl := hg.comp mob_turnT.cont.continuousOn mob_turnT.closed
  have m2 : Measurable fun z : Curve × Curve => mapK (g ∘ turnT) (z.1.join z.2) :=
    (measurable_mapK hG).comp CurveMeas.measurable_join
  rw [AEMeasurable.map_map_of_aemeasurable m2.aemeasurable hp]
  refine Measure.map_congr ?_
  filter_upwards [N19_1Cor.fill_facts hK hv, N3_2.ae_trace (by linarith) hv.1.1] with c hc ht
  show c.map g = mapK (g ∘ turnT) ((parts c).1.join (parts c).2)
  have h1 : (c.map tn).trace ⊆ cl := by
    rw [N6_3Fin.map_trace_of mob_tn.cont]
    rintro _ ⟨z, hz, rfl⟩; exact mob_tn.closed (ht hz)
  rw [← (N19_1Rep.facts_cut hc).2.1, mapK_of h1,
    N17_2Chart.map_map ccl ccl ht mob_tn.cont.continuousOn mob_tn.closed hG]
  exact N17_2Chart.map_congr ht fun z _ => (congrArg g (N17_3Fin.tn_cube z)).symm

/-- **The reversed reflected chord from its two parts.** -/
theorem law_one (hK : 4 < K) (hw : w.filling K) (hp : AEMeasurable parts (chordal K w)) (hg : ContinuousOn g cl) :
    inChart g ((chordal K w).map starPath) =
      ((chordal K w).map parts).map fun z => backK ((g ∘ turnT) ∘ stripMirror) (z.1.join z.2) := by
  have hsm : MapsTo stripMirror cl cl := fun z hz => (MapsTo.closure (fun _ h => N15_8Fin.sm_half h) N15_8Fin.sm_cont) hz
  have hG : ContinuousOn (g ∘ turnT) cl := hg.comp mob_turnT.cont.continuousOn mob_turnT.closed
  have hH : ContinuousOn ((g ∘ turnT) ∘ stripMirror) cl := hG.comp N15_8Fin.sm_cont.continuousOn hsm
  have han : MapsTo antiExchange cl cl := fun z hz => N3_2.mapsTo_antiExchange hz
  have ht0 := N3_2.ae_trace (by linarith : 0 < K) hw.1.1
  have hst : ∀ c : Curve, c.trace ⊆ cl → (starPath c).trace ⊆ cl := fun c hc => by
    show (c.rev.map antiExchange).trace ⊆ cl
    rw [N6_3Fin.map_trace_of N3_2.continuous_antiExchange]
    rintro _ ⟨z, hz, rfl⟩
    exact han (N17_2Raw.trace_rev_subset isClosed_closure hc hz)
  have hst' : ∀ᵐ c ∂(chordal K w).map starPath, c.trace ⊆ cl :=
    (ae_map_iff N3_2.measurable_starPath.aemeasurable (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2
      (ht0.mono hst)
  have m1 := N17_2Chart.aemeasurable_map ccl hg hst'
  have m2 : Measurable fun z : Curve × Curve => backK ((g ∘ turnT) ∘ stripMirror) (z.1.join z.2) :=
    (measurable_backK hH).comp CurveMeas.measurable_join
  unfold inChart
  rw [AEMeasurable.map_map_of_aemeasurable m2.aemeasurable hp,
    AEMeasurable.map_map_of_aemeasurable m1 N3_2.measurable_starPath.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [N19_1Cor.fill_facts hK hw, ht0] with c hc ht
  show (c.rev.map antiExchange).map g = (mapK ((g ∘ turnT) ∘ stripMirror) ((parts c).1.join (parts c).2)).rev
  have h1 : (c.map tn).trace ⊆ cl := by
    rw [N6_3Fin.map_trace_of mob_tn.cont]
    rintro _ ⟨z, hz, rfl⟩; exact mob_tn.closed (ht hz)
  have h2 : c.rev.trace ⊆ cl := N17_2Raw.trace_rev_subset isClosed_closure ht
  rw [← (N19_1Rep.facts_cut hc).2.1, mapK_of h1,
    N17_2Chart.map_map ccl ccl ht mob_tn.cont.continuousOn mob_tn.closed hH,
    N3_2.rev_map ccl ht (hH.comp mob_tn.cont.continuousOn mob_tn.closed),
    N17_2Chart.map_map ccl ccl h2 N3_2.continuous_antiExchange.continuousOn han hg]
  refine N17_2Chart.map_congr h2 fun z _ => congrArg g ?_
  show antiExchange z = tn (tn (stripMirror (tn z)))
  rw [N17_3Fin.tnn_sm, N17_3Fin.tn_cube]

theorem turnT_zero : turnT (pt 0) = realPt (-1) := by show tn (tn (pt 0)) = _; rw [tn_zero, tn_pole]
theorem turnT_pole : turnT pole = pt 0 := by show tn (tn pole) = _; rw [tn_pole, tn_mark]
theorem turnT_mark : turnT (realPt (-1)) = pole := by show tn (tn (realPt (-1))) = _; rw [tn_mark, tn_zero]

/-- **The coupling at the cut point.** -/
theorem cut_of (kid : KidStep) : CutStep := by
  intro K hK ε hε m hC w v hM g hg f1 f2
  have hK4 : 4 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hgc := nice_cont hg
  have hsm : MapsTo stripMirror cl cl := fun z hz => (MapsTo.closure (fun _ h => N15_8Fin.sm_half h) N15_8Fin.sm_cont) hz
  set G : SphereMap := g ∘ turnT with hGd
  have hG : ContinuousOn G cl := hgc.comp mob_turnT.cont.continuousOn mob_turnT.closed
  have hH : ContinuousOn (G ∘ stripMirror) cl := hG.comp N15_8Fin.sm_cont.continuousOn hsm
  have hsc : Measurable fun c : Curve => c.map stripMirror := N61_1.measurable_cmap N15_8Fin.sm_cont
  have hinv : ∀ a : Curve, (a.map stripMirror).map stripMirror = a := fun a => by
    rw [N15_8Fin.map_comp N15_8Fin.sm_cont N15_8Fin.sm_cont]
    exact N15_8Fin.map_ident a fun z => N15_8Fin.sm_invol z
  obtain ⟨κ, hκ, p1, j1, j2, j3⟩ := law_step K hK w hM.fillL
  obtain ⟨κ', hκ', p1', l1, l2, l3⟩ := law_step K hK v hM.fillR
  have ha : arcLaw K v = (arcLaw K w).map fun c => c.map stripMirror := arc_step K hK v w (mate_symm hM)
  have m1 : Measurable fun z : Curve × Curve => backK (G ∘ stripMirror) (z.1.join z.2) :=
    (measurable_backK hH).comp CurveMeas.measurable_join
  have m2 : Measurable fun z : Curve × Curve => mapK G (z.1.join z.2) :=
    (measurable_mapK hG).comp CurveMeas.measurable_join
  have b2 : Measurable fun b => (κ' b).map fun z : Curve × Curve => mapK G (z.1.join z.2) :=
    (Measure.measurable_map _ m2).comp κ'.measurable
  have l3' := Measure.ae_ae_of_ae_compProd l3
  rw [law_one hK4 hM.fillL (N19_1Rep.joint_law hK hM.fillL).1 hgc,
    law_two hK4 hM.fillR (N19_1Rep.joint_law hK hM.fillR).1 hgc, ← j1, ← l1, ← hGd, map_snd_bind _ _ m1,
    map_snd_bind _ _ m2]
  rw [ha] at l2 l3' ⊢
  rw [map_bind_comp _ hsc b2]
  have hnice : ∀ {f : SphereMap} {V : Region} {p q : Sph}, StripChart f V p q → V ⊆ half → Nice (G ∘ f) :=
    fun {f V p q} hf hV => by
      obtain ⟨h1, h2⟩ := strip_post mob_turnT hf hV
      have h3 : Nice (g ∘ (turnT ∘ f)) := nice_comp hg h1 h2
      exact h3
  refine coupledOn_bind (N17_2Raw.isClosed_E32 ε (m + 1)) _ _ _ ((Measure.measurable_map _ m1).comp κ.measurable)
    (b2.comp hsc) (Eventually.of_forall fun a => ⟨?_, ?_⟩) ?_
  · exact (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
  · exact (Measure.isProbabilityMeasure_map_iff m2.aemeasurable).2 inferInstance
  filter_upwards [j2, Measure.ae_ae_of_ae_compProd j3, ae_of_ae_map hsc.aemeasurable l2,
    ae_of_ae_map hsc.aemeasurable l3'] with a ⟨μ, ν, i1, i2, e1, q1, q2⟩ g1 ⟨μ', ν', i3, i4, e2, q3, q4⟩ g2
  rw [e1] at g1 ⊢
  rw [e2] at g2 ⊢
  have o1 : Occurs w a := by obtain ⟨z, hz⟩ := g1.exists; exact ⟨_, _, hz⟩
  have o2 : Occurs v (a.map stripMirror) := by obtain ⟨z, hz⟩ := g2.exists; exact ⟨_, _, hz⟩
  have n1 : ∀ᵐ p ∂μ, Good3 w a p := (Measure.ae_ae_of_ae_prod g1).mono fun p hp => by
    obtain ⟨q, hq⟩ := hp.exists; exact hq.1
  have n2 : ∀ᵐ p ∂μ', Good3 v (a.map stripMirror) p := (Measure.ae_ae_of_ae_prod g2).mono fun p hp => by
    obtain ⟨q, hq⟩ := hp.exists; exact hq.1
  obtain ⟨h, U, u, u', hU, hh, hu, r1, r2⟩ := kid K hK w v hM a o1 o2 μ ν' i1 n1 q1 q4
  obtain ⟨h', U', y, y', hU', hh', hy, r3, r4⟩ := kid K hK v w (mate_symm hM) (a.map stripMirror) o2
    (by rw [hinv]; exact o1) μ' ν i3 n2 q3 (by rw [hinv]; exact q2)
  obtain ⟨s1, s2⟩ := strip_refl hh hU
  obtain ⟨s3, s4⟩ := strip_refl hh' hU'
  refine pair_couple hH hG (g1.mono fun z hz => hz.2.meet) (g2.mono fun z hz => hz.2.meet) ?_ ?_ ?_ ?_
  · show ε / 32 ≤ sdist (g (turnT (stripMirror (realPt (-1))))) (g (turnT (stripMirror (pt 0))))
    rw [N15_8Fin.sm_mark, N15_8Fin.sm_zero, turnT_pole, turnT_zero, CurveBorel.sdist_comm]
    exact f1
  · show ε / 32 ≤ sdist (g (turnT (stripMirror (pt 0)))) (g (turnT (stripMirror pole)))
    rw [N15_8Fin.sm_zero, N15_8Fin.sm_pole, turnT_zero, turnT_mark]
    exact f2
  · rw [r4, r3]
    have h1 := kid_couple (h := refl h') hK0 hC (mate_symm hy) s3.1.1.2 (maps_chart s3 s4) hG
      (by rw [refl_refl]; exact hnice hh' hU')
    rwa [refl_refl] at h1
  · rw [r1, r2]
    exact kid_couple hK0 hC hu hh.1.1.2 (maps_chart hh hU) hG (hnice s1 s2)

end IGBlueprint.Lib.N19_3Fin
