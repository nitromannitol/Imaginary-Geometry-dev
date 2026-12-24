import IGBlueprint.Lib.N78_Myq
import IGBlueprint.Lib.N78_MyqDet
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N11_4SsrFlt
import IGBlueprint.Lib.N79_1ConPair
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# Node 78.1, `HeadStep`: the Markov property of one line at a stop, with the field

`headStep : N78_Mxw.HeadStep`. Without a stop (`head_none`) the chart is the identity and the statement is node 4.1. With a stop the line is cut before the lifetime of its stage; the
chart, word and argument of the head are those of the stage (`N78_MyqDet`), the rest is the lifted future, and one decoder for all words reads it from the active field (`law_part`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Myq
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mxw IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N7_3Fin (Facts)

attribute [-instance] IGBlueprint.curveTopology

/-! ### Without a stop -/

theorem arg_none (y : Curve) : Lift H (localCoord (headChart none y)) (headArg none y) ∧ EqOn (headArg none y) (fun _ => 0) H :=
  arg_spec (S := none) (y := y) (N37_3.lift_id H) tendsto_const_nhds

theorem frame_none (q : ℝ) (y : Curve) (h : HField) : inFrame q (headChart none y) (headArg none y) h = h := by
  have h1 : inFrame q (headChart none y) (headArg none y) h = pullAdd hWin id (fun _ => 0) h :=
    N42_1Fin.pullAdd_congr (fun _ _ => rfl) (fun z hz => by show -chi q * headArg none y z = 0; rw [(arg_none y).2 hz, mul_zero]) h
  rw [h1, N21_2.pullAdd_id_restrict le_rfl, N21_2.restrictField_self]

theorem ok_none {w : Word} (hw : w.ready) : HeadOK w (Curve.const (pt 0)) (headChart none (Curve.const (pt 0))) (headArg none (Curve.const (pt 0)))
    (headWord none w (Curve.const (pt 0))) := by
  have hf : (Curve.const (pt 0)).finish = pt 0 := N7_3Base.curve_const_run _ _
  have ht : (Curve.const (pt 0)).trace = {pt 0} := N7_3Base.curve_trace_const _
  have h0 : (0 : ℂ) ∉ H := by simp [H, QuantumZipper.H]
  have he : H \ (Curve.const (pt 0)).finiteTrace = H := by
    refine sdiff_eq_left.2 (Set.disjoint_left.2 fun z hz h1 => h0 ?_)
    have h2 : pt z ∈ (Curve.const (pt 0)).trace := h1
    rw [ht] at h2
    rw [← OnePoint.coe_injective (mem_singleton_iff.1 h2)]
    exact hz
  have hI : Complex.I ∈ H := by simp [H, QuantumZipper.H]
  refine ⟨Or.inr rfl, N7_3Base.curve_const_run _ _, ?_, hw, fun s => (ite_eq_left hf).symm, hf.symm, rfl, ⟨Complex.I, he.symm ▸ hI, ?_⟩, (arg_none _).1⟩
  · rw [ht, singleton_subset_iff]
    exact N1_1.pt_mem_cl (by simp)
  · have hc : IsPreconnected H := (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected
    rw [he, hc.connectedComponentIn hI]
    exact N11_4Ssr.Flt.ext_id

theorem head_none {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ready) : ∃ c : HField → Curve,
    (∀ᵐ h ∂w.field q, let X := graphPath q w h
      let y := Stop.head none X
      goes none X → HeadOK w y (headChart none y) (headArg none y) (headWord none w y) ∧
        (c h).start = pt 0 ∧ (c h).trace ⊆ closure half ∧ (c h).map (headChart none y) = Stop.rest none X) ∧
    ∀ N : Nest, N.valid → ∃ Γ : Curve → Fld N.middle.inside → Curve, ∀ᵐ h ∂w.field q, let X := graphPath q w h
      let y := Stop.head none X
      goes none X → atOpening N q (headWord none w y) (Γ y) ∧
        Γ y (restrictField N.middle.inside (inFrame q (headChart none y) (headArg none y) h)) = (c h).through N.inner.edge.trace := by
  obtain ⟨f, -, hp, key⟩ := exists_stage hq.1 hw
  have hst := key (fun p => (graphPath q w p.2).start = pt 0 ∧ (graphPath q w p.2).trace ⊆ closure half) (by
    have h1 := (N15_6.fieldGraph_graphPath hq.1 hw.1).2
    have h2 := (N37_3.aemeasurable_pathPair hq.1 hw.1)
    filter_upwards [ae_of_ae_map h2 h1, ae_of_ae_map h2 (N4_1.ae_paired_geom hq.1 hw.1)] with x a b
    rw [show graphPath q w x.2 = _ from a]
    exact b)
  refine ⟨graphPath q w, ?_, fun N hN => ?_⟩
  · filter_upwards [hst] with h a
    intro _ _ _
    exact ⟨ok_none hw, a.1, a.2, IGBlueprint.StartFree.map_id_curve _⟩
  · obtain ⟨G, hG⟩ := N37_3.exists_atOpening hq.1 hw hN
    refine ⟨fun _ => G, ?_⟩
    have h1 : ∀ᵐ p ∂paired q w, G (restrictField N.middle.inside p.2) = (graphPath q w p.2).through N.inner.edge.trace := by
      filter_upwards [hG.2, (N15_6.fieldGraph_graphPath hq.1 hw.1).2] with p a b
      rw [a, show graphPath q w p.2 = _ from b]
    have h2 := key (fun p => G (restrictField N.middle.inside p.2) = (graphPath q w p.2).through N.inner.edge.trace)
      (ae_of_ae_map (N37_3.aemeasurable_pathPair hq.1 hw.1) h1)
    filter_upwards [h2] with h a
    intro X y _
    refine ⟨hG, ?_⟩
    rw [frame_none]
    exact a

/-! ### With a stop -/

/-- The cut of a stage on which the stop is live, with the tip in the open half plane. -/
theorem cut_of {w : Word} {S : PrefixStop} (hS : S.Valid) (h0 : c0 ∉ S.hits) {a : Stage} (hF : Facts w a) (hR : N42_1Fin.Reg w a) (hr : N11_4Gate.Rat w a)
    (hG : a ∈ N10_6Fin.Gd) (hl : a.path ∈ S.live) (ht : (S.cut a.path).finish ∈ half) :
    ∃ t : ℝ≥0, Cut w a t ∧ Ev S a t ∧ a.segment t = S.cut a.path := by
  have hE := (N11_4Gate.live_iff_ES hS h0 hG).1 hl
  obtain ⟨h1, h2, h3, -⟩ := N10_6Fin.ES_spec hS hE
  have hpos := N11_4Gate.Tm_pos hS h0 hE
  have hfin : (a.segment (N10_6Fin.Tm S a)).finish = pt (a.η (N10_6Fin.Tm S a)) := by
    obtain ⟨d, hd⟩ := (N8_2Fin.Pre.of_facts hF).exists_cuts hpos h1
    have hL : N7_4.ZipConj.LiveStage a (N10_6Fin.Tm S a) := ⟨hF.gen, hF.frozen.1, hF.zero, hpos, h1.le⟩
    rw [hd.tip, hL.closed.2.2.2.1]
  have hH : a.η (N10_6Fin.Tm S a) ∈ H := by
    rw [← h3, hfin] at ht
    obtain ⟨z, hz, e⟩ := ht
    exact OnePoint.coe_injective e ▸ hz
  exact ⟨_, ⟨hF, hR, hr, N10_6Fin.Gd.gst hG, hpos, h1, hH⟩, ⟨h2, h1, h3, hH⟩, h3⟩

theorem head_some {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ready) {S : PrefixStop} (hS : S.Valid) (h0 : c0 ∉ S.hits) : ∃ c : HField → Curve,
    (∀ᵐ h ∂w.field q, let X := graphPath q w h
      let y := Stop.head (some S) X
      goes (some S) X → HeadOK w y (headChart (some S) y) (headArg (some S) y) (headWord (some S) w y) ∧
        (c h).start = pt 0 ∧ (c h).trace ⊆ closure half ∧ (c h).map (headChart (some S) y) = Stop.rest (some S) X) ∧
    ∀ N : Nest, N.valid → ∃ Γ : Curve → Fld N.middle.inside → Curve, ∀ᵐ h ∂w.field q, let X := graphPath q w h
      let y := Stop.head (some S) X
      goes (some S) X → atOpening N q (headWord (some S) w y) (Γ y) ∧
        Γ y (restrictField N.middle.inside (inFrame q (headChart (some S) y) (headArg (some S) y) h)) = (c h).through N.inner.edge.trace := by
  obtain ⟨f, -, hp, key⟩ := exists_stage hq.1 hw
  have hst : ∀ᵐ a ∂stageLaw q w, Facts w a ∧ N42_1Fin.Reg w a ∧ N11_4Gate.Rat w a ∧ a ∈ N10_6Fin.Gd := by
    filter_upwards [N8_2Fin.ae_stage ⟨hq.1, hq.2.le⟩ hw, N40_1Fin.ae_reg hq hw, N11_4Gate.ae_rat hq.1 hw.1, N10_6Fin.ae_Gd hq.1 hw.1] with a a1 a2 a3 a4
    exact ⟨a1, a2.1, a3, a4⟩
  rw [← N15_6.coupled_fst hq.1 hw.1] at hst
  have hgood := key _ (ae_of_ae_map measurable_fst.aemeasurable hst)
  -- the cut of the stage of the field
  have hcut : ∀ᵐ h ∂w.field q, goes (some S) (graphPath q w h) → ∃ t : ℝ≥0, Cut w (f h) t ∧ Ev S (f h) t ∧
      (f h).segment t = Stop.head (some S) (graphPath q w h) := by
    filter_upwards [hgood, hp] with h ⟨a1, a2, a3, a4⟩ e hg
    rw [← e] at hg ⊢
    obtain ⟨t, b1, b2, b3⟩ := cut_of hS h0 a1 a2 a3 a4 hg.1 hg.2
    exact ⟨t, b1, b2, b3.trans (ite_eq_left hg.1.1).symm⟩
  refine ⟨fun h => (f h).liftedFuture (Classical.epsilon fun t => Cut w (f h) t ∧ Ev S (f h) t ∧ (f h).segment t = Stop.head (some S) (graphPath q w h)), ?_, fun N hN => ?_⟩
  · have h1 := key _ (law_part hq.1 hw hS (A := univ) MeasurableSet.univ fun _ _ => Eventually.of_forall fun _ => mem_univ _)
    filter_upwards [hcut, h1, hp, hgood] with h a1 a2 e _
    intro X y hg
    obtain ⟨b1, b2, b3⟩ := Classical.epsilon_spec (a1 hg)
    set t := Classical.epsilon fun t => Cut w (f h) t ∧ Ev S (f h) t ∧ (f h).segment t = Stop.head (some S) (graphPath q w h)
    obtain ⟨c1, c2⟩ := (a2 t b2).1
    have hpre : ((f h).segment t).Prefix (f h).path := by rw [b2.2.2.1]; exact (hS.2.2 _ b2.1).1
    have b4 : y = (f h).segment t := b3.symm
    rw [b4]
    refine ⟨b1.ok S hpre c1 c2, b1.rest.1, b1.rest.2.1, b1.rest.2.2.trans ?_⟩
    rw [b2.2.2.1, e]
    rfl
  · obtain ⟨G, hG, hat⟩ := exists_decoder hq.1 hN
    have hE : IsClosed N.inner.edge.trace := N9_8.isClosed_trace _
    have hA : MeasurableSet {x : Word × (Curve × HField) | G (x.1, restrictField N.middle.inside x.2.2) = x.2.1.through N.inner.edge.trace} :=
      measurableSet_eq_fun (hG.comp (measurable_fst.prodMk ((N37_3.measurable_restrict_middle hN).comp (measurable_snd.comp measurable_snd))))
        ((N37_3.measurable_through hE).comp (measurable_fst.comp measurable_snd))
    have h1 := key _ (law_part hq.1 hw hS hA fun u hu => (hat u hu).2)
    refine ⟨fun y f => G (headWord (some S) w y, f), ?_⟩
    filter_upwards [hcut, h1] with h a1 a2
    intro X y hg
    obtain ⟨b1, b2, b3⟩ := Classical.epsilon_spec (a1 hg)
    set t := Classical.epsilon fun t => Cut w (f h) t ∧ Ev S (f h) t ∧ (f h).segment t = Stop.head (some S) (graphPath q w h)
    obtain ⟨⟨c1, -⟩, c2⟩ := a2 t b2
    have hwd : headWord (some S) w ((f h).segment t) = (f h).reword w t := b1.word.symm
    have b4 : y = (f h).segment t := b3.symm
    rw [b4, b1.frame S q h, hwd]
    exact ⟨hat _ c1, c2⟩

/-- **`HeadStep`.** -/
theorem headStep : HeadStep := by
  intro q hq w hw S hS
  cases S with
  | none => exact head_none hq hw
  | some S => exact head_some hq hw hS.1 hS.2

end IGBlueprint.Lib.N78_Myq
