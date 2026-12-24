import IGBlueprint.Lib.N11_4SdoPkt
import IGBlueprint.Lib.N11_4SdpDefs
import IGBlueprint.Lib.N14_1Between
import IGBlueprint.Lib.N12_2FinCut
import IGBlueprint.Lib.N11_4SdyVal
import IGBlueprint.Lib.N11_4RdnCore

/-!
# Node 11.4, `CarryStep`: the lanes of the two walks

`lane₁`: the pocket beside the middle, for the first walk. `lane₂`: the domain between the first walk and the middle, read from the top, for the
second walk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal

namespace IGBlueprint.Lib.N11_4Sca

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdp IGBlueprint.Lib.N7_4
open IGBlueprint.Lib.N11_4Sda (pch Beside)
open IGBlueprint.Lib.N9_3Fin (Rim)
open IGBlueprint.Lib.N10_7Fin (rim_trace)

theorem ot_eq {c : Curve} (hc : c.Simple) : c.openTrace = c.trace \ {c.start, c.finish} := by
  rw [trace_eq_ends_union_openTrace c, union_diff_left]
  refine (disjoint_left.2 ?_ : Disjoint c.openTrace {c.start, c.finish}).sdiff_eq_left.symm
  rintro _ ⟨r, hr, rfl⟩ (h | h)
  · exact hr.1.ne' (hc ⟨hr.1.le, hr.2.le⟩ ⟨le_rfl, zero_le_one⟩ h)
  · exact hr.2.ne (hc ⟨hr.1.le, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ h)

theorem ot_rev {c : Curve} (hc : c.Simple) : c.rev.openTrace = c.openTrace := openTrace_rev_curve hc

theorem ot_out (e : End) {c : Curve} (hc : c.Simple) : (e.outward c).openTrace = c.openTrace := by
  cases e
  · rfl
  · exact ot_rev hc

/-- The bank of a chart from its trace. -/
theorem bank_eq {φ : SphereMap} {t : Side} {c : Curve} (hf : ContinuousOn φ (closure half)) (hi : InjOn φ (closure half)) (hc : c.Simple)
    (h0 : φ (pt 0) = c.start) (hp : φ pole = c.finish) (h : φ '' Rim t = c.trace) : (alongRay t).map φ = c ∧ bank φ t = c.openTrace := by
  have hr : (alongRay t).trace ⊆ closure half := by rw [rim_trace]; exact N9_3Fin.rim_sub t
  obtain ⟨h1, h2, h3, h4⟩ := map_ends_and_openTrace isClosed_closure.isCompact hr hf hi (N11_4Sdy.ray_simple t)
  have e : (alongRay t).map φ = c := N6_4.eq_of_trace h1 hc (by rw [N19_2.trace_map_eq hr hf, rim_trace, h])
    (by rw [h2, N14_1.alongRay_start, h0]) (by rw [h3, N14_1.alongRay_finish, hp])
  refine ⟨e, ?_⟩
  rw [← e, h4, N14_1.alongRay_openTrace]; rfl

variable {A : Scheme} {Φ : Strand A} {x y a : Curve} {v : Wall}

/-- **The lane of the first walk.** -/
theorem lane₁ (hi : Φ.i = true) (hx : Middle x) :
    Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (chartSide Φ.i Φ.s) (pch Φ.s x) (pch Φ.s x '' half) := by
  have L := N11_4Sdo.lane_up (y := y) hi hx
  have ea : Φ.a = .bottom := by unfold Strand.a; rw [hi]; rfl
  have eb : Φ.b = .top := by unfold Strand.b; rw [hi]; rfl
  have ee : eta Φ.i Φ.s y = alongRay Φ.s := by unfold eta; rw [hi]; rfl
  have ec : chartSide Φ.i Φ.s = Φ.s := by unfold chartSide; rw [hi]; rfl
  obtain ⟨r1, r2⟩ := N11_4Sdo.pch_rim hx Φ.s
  have g : pch Φ.s x pole = pole := by rw [L.goal, eb]; exact N17_2Ends.exchange_pt_zero
  have b1 := bank_eq (t := Φ.s) (c := alongRay Φ.s) L.chart.2 L.inj (N11_4Sdy.ray_simple _) (by rw [L.base, N14_1.alongRay_start, ea]; rfl)
    (by rw [g, N14_1.alongRay_finish])
    (by rw [r1, rim_trace])
  have b2 := bank_eq (t := Φ.s.opp) (c := x) L.chart.2 L.inj hx.2.1 (by rw [L.base, hx.1.1, ea]; rfl) (by rw [g, hx.1.2.1]) r2
  rw [ee, ec]
  refine ⟨by rw [ea]; rfl, N11_4Sdy.ray_simple _, N11_4Sdy.ray_half _, hx, ?_, L.chart, L.inj, L.sub, N11_4Sdo.pch_comp hx Φ.s, L.base, ?_, ?_, b1.2, b2.2⟩
  · refine disjoint_left.2 fun p hp h => ?_
    rw [rim_trace] at hp
    exact N11_4Sgs.rim_not_half hp (hx.2.2 h)
  · rw [L.goal, eb, ea]; exact N17_2Ends.exchange_pt_zero
  · rw [b1.1, ea]; rfl

/-- **The lane of the second walk.** -/
theorem lane₂ (hi : Φ.i = false) (hx : Middle x) (B : Beside Φ.s Φ.u x y a v) (hs : y.Simple) (hy : halfChord y) :
    Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (chartSide Φ.i Φ.s) (N11_4Sge.thr Φ.s x a) (N11_4Sge.thr Φ.s x a '' half) := by
  have L := N11_4Sdo.lane_down hi hx B
  have ea : Φ.a = .top := by unfold Strand.a; rw [hi]; rfl
  have eb : Φ.b = .bottom := by unfold Strand.b; rw [hi]; rfl
  have ee : eta Φ.i Φ.s y = y := by unfold eta; rw [hi]; rfl
  have ec : chartSide Φ.i Φ.s = Φ.s.opp := by unfold chartSide; rw [hi]; rfl
  obtain ⟨r1, r2⟩ := N11_4Sdo.pch_rim hx Φ.s
  have S := N11_4Sdo.side_bes B
  have fx := freeChord_of_middle hx Φ.s
  have hcx : ContinuousOn (pch Φ.s x) (closure half) := (N11_4Sge.chart_ext fx).2
  have hix : InjOn (pch Φ.s x) (closure half) := (N11_4Sdo.lane_up (Φ := { Φ with i := true }) (y := y) rfl hx).inj
  have ty : pch Φ.s x '' a.trace = y.trace := by rw [← B.map, N19_2.trace_map_eq B.chord.2.2 hcx]
  have x1 : exchange '' Rim Φ.s.opp = Rim Φ.s := N10_7Fin.exch_rim Φ.s
  have x2 : exchange '' Rim Φ.s = Rim Φ.s.opp := by have := N10_7Fin.exch_rim Φ.s.opp; rwa [N9_3Fin.opp_opp] at this
  have t1 : N11_4Sge.thr Φ.s x a '' Rim Φ.s.opp = y.trace := by
    unfold N11_4Sge.thr
    rw [image_comp, image_comp, x1, N10_7Fin.side_image S]; exact ty
  have t2 : N11_4Sge.thr Φ.s x a '' Rim Φ.s = x.trace := by
    unfold N11_4Sge.thr
    rw [image_comp, image_comp, x2, N10_7Fin.rim_free S]; exact r2
  have yr : y.rev.Simple := N12_2Fin.out_simple (e := .top) hs
  have xr : x.rev.Simple := N12_2Fin.out_simple (e := .top) hx.2.1
  have base : N11_4Sge.thr Φ.s x a (pt 0) = pole := L.base.trans (by rw [ea]; exact N11_4Sdj.turn_zero End.top)
  have g : N11_4Sge.thr Φ.s x a pole = pt 0 := L.goal.trans (by rw [eb]; exact N11_4Sdj.turn_zero End.bottom)
  have b1 := bank_eq (t := Φ.s.opp) (c := y.rev) L.chart.2 L.inj yr (by rw [N7_4.start_rev_curve, hy.2.1]; exact base) (g.trans (hy.1.symm.trans (N7_4.finish_rev_curve y).symm)) (by rw [N11_4Rdn.trace_rev']; exact t1)
  have b2 := bank_eq (t := Φ.s) (c := x.rev) L.chart.2 L.inj xr (by rw [N7_4.start_rev_curve, hx.1.2.1]; exact base) (g.trans (hx.1.1.symm.trans (N7_4.finish_rev_curve x).symm)) (by rw [N11_4Rdn.trace_rev']; exact t2)
  have hcomp := L.comp
  rw [N11_4Sdo.flk_union, N11_4Sdo.flk_down hi] at hcomp
  rw [ee, ec]
  refine ⟨by rw [ea]; show Φ.s.opp.opp = _; exact N9_3Fin.opp_opp _, hs, hy, hx, ?_, L.chart, L.inj, L.sub, hcomp, L.base, ?_, ?_, ?_, ?_⟩
  · refine disjoint_left.2 fun p hp h => ?_
    have hp' := hp
    rw [← ty] at hp'
    obtain ⟨q, hq, e⟩ := hp'
    have h1 : p ∈ x.trace := by rw [trace_eq_ends_union_openTrace]; exact Or.inr h
    rw [← r2] at h1
    obtain ⟨q', hq', e'⟩ := h1
    have e1 : q = q' := hix (B.chord.2.2 hq) (N9_3Fin.rim_sub _ hq') (e.trans e'.symm)
    rw [ot_eq hx.2.1] at h
    have z1 : pch Φ.s x (pt 0) = pt 0 := (N11_4Sge.chart_ext fx).2 |> fun _ => (incident_stripChart_free fx.1 fx.2.1 fx.2.2).1.2.1
    have z2 : pch Φ.s x pole = pole := (incident_stripChart_free fx.1 fx.2.1 fx.2.2).1.2.2
    rcases hq' with rfl | rfl | h2
    · exact h.2 (Or.inl (by rw [← e', z1, hx.1.1]))
    · exact h.2 (Or.inr (by rw [← e', z2]; exact hx.1.2.1.symm))
    · exact disjoint_left.1 B.off hq (e1 ▸ h2)
  · refine L.goal.trans ?_
    rw [eb, ea]
    exact ((N11_4Sdj.turn_zero End.bottom).trans (by rw [← N17_2Ends.exchange_pt_zero]; exact (N3_2.exchange_exchange _).symm))
  · rw [ea]; exact b1.1
  · exact b1.2.trans (ot_rev hs)
  · rw [N9_3Fin.opp_opp]; exact b2.2.trans (ot_rev hx.2.1)

end IGBlueprint.Lib.N11_4Sca
