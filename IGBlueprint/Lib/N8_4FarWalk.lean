import IGBlueprint.Lib.N8_4FarRay
import IGBlueprint.Lib.N8_1_WalkValue
import IGBlueprint.Lib.N8_1_TravelSub
import IGBlueprint.Lib.N8_1_ValueLimit
import IGBlueprint.Lib.N8_2ArcStable
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N8_2CodeCont
import IGBlueprint.Lib.N7_4RootMarks

/-!
# Node 8.4: the walk of a pass past one extra far mark

A pass whose word carries one more mark far to the right on the walking side follows the pass
without that mark: a connector to a nearer site keeps the far mark, and when no nearer site is
left, the connector to the mark followed by the ray is the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_4

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric N8_2Up
open IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
open IGBlueprint.Lib.N8_1StageAlign IGBlueprint.Lib.N8_2CodeCont
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode translateCode rawLine)

/-- The weight of the far mark: it brings the right total down to `-2`. -/
def farWeight (w : Word) : ℝ := -2 - w.total .right

/-- The cursor whose word has the extra mark at `L` on the right. -/
def farCur (L : ℝ) (p : CodedCursor) : CodedCursor :=
  (p.1, farRight p.2.1 L (farWeight p.2.1), p.2.2.1, p.2.2.2)

theorem total_farRight_right (w : Word) (L c : ℝ) :
    (farRight w L c).total .right = w.total .right + c := by
  rw [N8_2Totals.total_eq', N8_2Totals.total_eq', N8_2Up.atSide_right', N8_2Up.atSide_right']
  simp [farRight]

theorem total_far (w : Word) (L : ℝ) : (farRight w L (farWeight w)).total .right = -2 := by
  rw [total_farRight_right]
  unfold farWeight
  ring

theorem farWeight_ne {w : Word} (ht : -2 < w.total .right) : farWeight w ≠ 0 := by
  unfold farWeight
  intro h
  linarith

theorem ordered_farRight {w : Word} (hw : w.ordered) {L c : ℝ} (hR : ∀ p ∈ w.right, p.1 ≤ L)
    (hL : 0 < L) : (farRight w L c).ordered := by
  have h := N8_2FarCum.ordered_farLeft (N15_3.ordered_swap hw) (x := -L) (c := c) (fun p hp => by
    simp only [Word.swap, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact neg_le_neg (hR q hq)) (neg_lt_zero.2 hL)
  rw [← swap_farRight] at h
  have h' := N15_3.ordered_swap h
  rwa [N6_4.swap_swap'] at h'

theorem sites_farRight (w : Word) (L c : ℝ) :
    (farRight w L c).sites .right = insert L (w.sites .right) := by
  ext x
  simp only [Word.sites, N8_2Up.atSide_right', farRight, Set.mem_setOf_eq,
    Set.mem_insert_iff, List.mem_append, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨b, h | ⟨h, -⟩⟩
    · exact Or.inr ⟨b, h⟩
    · exact Or.inl h
  · rintro (h | ⟨b, h⟩)
    · exact ⟨c, Or.inr ⟨h, rfl⟩⟩
    · exact ⟨b, Or.inl h⟩

theorem sites_inter_farRight (w : Word) {L c : ℝ} (hL : 0 < L) :
    (farRight w L c).sites .right ∩ Side.right.ray =
      insert L (w.sites .right ∩ Side.right.ray) := by
  have h : L ∈ Side.right.ray := by
    show 0 < Side.right.sign * L
    simpa [Side.sign] using hL
  rw [sites_farRight, Set.insert_inter_of_mem h]

theorem finite_right (w : Word) : (w.sites .right ∩ Side.right.ray).Finite :=
  (finite_sites .right w).subset inter_subset_left

theorem mem_right_of_site {w : Word} {x : ℝ} (hx : x ∈ w.sites .right) :
    ∃ p ∈ w.right, p.1 = x := by
  obtain ⟨b, hb⟩ := hx
  rw [N8_2Up.atSide_right'] at hb
  exact ⟨(x, b), hb, rfl⟩

theorem connectX_far {w : Word} {L c : ℝ} (hL : 0 < L) (hR : ∀ p ∈ w.right, p.1 < L)
    (hE : (w.sites .right ∩ Side.right.ray).Nonempty) :
    connectX .right (farRight w L c) = connectX .right w ∧
      connectX .right w < L ∧ connectX .right w ∈ Side.right.ray := by
  set E := w.sites .right ∩ Side.right.ray with hEdef
  have hpos : ∀ x ∈ E, 0 < x := fun x hx => by
    simpa [Side.ray, Side.sign] using hx.2
  have habs : abs '' E = E := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [abs_of_pos (hpos y hy)]
    · intro hx
      exact ⟨x, hx, abs_of_pos (hpos x hx)⟩
  have hmem : sInf E ∈ E := hE.csInf_mem (finite_right w)
  have hlt : sInf E < L := by
    obtain ⟨p, hp, h⟩ := mem_right_of_site hmem.1
    exact h ▸ hR p hp
  have hx : connectX .right w = sInf E := by
    unfold connectX
    rw [← hEdef, habs]
    simp [Side.sign]
  refine ⟨?_, hx ▸ hlt, hx ▸ hmem.2⟩
  have hins : abs '' insert L E = insert L E := by
    rw [image_insert_eq, habs, abs_of_pos hL]
  rw [hx]
  unfold connectX
  rw [sites_inter_farRight w hL, ← hEdef, hins,
    csInf_insert (finite_right w).bddBelow hE, min_eq_right hlt.le]
  simp [Side.sign]

theorem connectX_far_empty {w : Word} {L c : ℝ} (hL : 0 < L)
    (hE : w.sites .right ∩ Side.right.ray = ∅) : connectX .right (farRight w L c) = L := by
  unfold connectX
  rw [sites_inter_farRight w hL, hE]
  simp [Side.sign, abs_of_pos hL]

theorem marks_right_lt {w : Word} (hw : w.ordered) {L : ℝ} (hL : 0 < L)
    (hR : ∀ p ∈ w.right, p.1 < L) : ∀ p ∈ w.left, p.1 < L := by
  intro p hp
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
  have h := hw.2.1 i
  change (w.left.get i).1 ≤ 0 at h
  rw [hi] at h
  exact lt_of_le_of_lt h hL

/-- The far word after the connector to a nearer site. -/
theorem root_far {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ordered)
    (ht : -2 < w.total .right) {L x : ℝ} (hL : 0 < L) (hR : ∀ p ∈ w.right, p.1 < L)
    (hx : x < L) :
    (farRight w L (farWeight w)).atNewRoot k x =
      farRight (w.atNewRoot k x) (L - x) (farWeight (w.atNewRoot k x)) := by
  rw [atNewRoot_farRight hk.1 w (farWeight_ne ht) hL hx (marks_right_lt hw hL hR) hR]
  unfold farWeight
  rw [N8_2Totals.total_atNewRoot hk.1 hw x .right]

/-- One walk step of the far cursor, when a nearer site is left. -/
theorem afterWalk_far {k : ℝ} (hk : ordinary k) {p : CodedCursor} (hw : p.2.1.ordered)
    (ht : -2 < p.2.1.total .right) {L : ℝ} (hL : 0 < L) (hR : ∀ q ∈ p.2.1.right, q.1 < L)
    (hE : (p.2.1.sites .right ∩ Side.right.ray).Nonempty) :
    afterWalk k .right (farCur L p) =
      farCur (L - connectX .right p.2.1) (afterWalk k .right p) := by
  obtain ⟨hx, hxL, -⟩ := connectX_far (c := farWeight p.2.1) hL hR hE
  have hne : ¬(farRight p.2.1 L (farWeight p.2.1)).sites .right ∩ Side.right.ray = ∅ := by
    rw [sites_inter_farRight _ hL]
    exact (insert_nonempty _ _).ne_empty
  have hfar : (farRight p.2.1 L (farWeight p.2.1)).ordered :=
    ordered_farRight hw (fun q hq => (hR q hq).le) hL
  unfold afterWalk farCur
  simp only [hne, hE.ne_empty, ↓reduceIte]
  rw [hx, N42_1UpdateExact.root_eq hfar, N42_1UpdateExact.root_eq hw, root_far hk hw ht hL hR hxL]

theorem passValue_done {k : ℝ} (hk : ordinary k) (s : Side) (N : ℕ) (f : CodedCursor → ℝ)
    {p : CodedCursor} (hd : p.2.2.1 = true) : passValue k s N f p = f p := by
  haveI : IsProbabilityMeasure (p.2.1.field k) := isProbabilityMeasure_word_field hk.1 p.2.1
  unfold passValue runTest
  simp only [N8_2Arc.iterate_done k s N (p, _) hd, integral_const, probReal_univ, one_smul]

theorem continuous_chart (F : C(N42_1ChartRead.K, Sph)) : Continuous (N8_2CodeCont.foldChart F) :=
  N8_2CodeCont.continuous_foldChart F

theorem chart_eq (F : C(N42_1ChartRead.K, Sph)) (z : N42_1ChartRead.K) :
    F z = N8_2CodeCont.foldChart F z := by
  unfold N8_2CodeCont.foldChart N42_1ChartRead.eval
  simp only [Function.comp_apply, foldS_eqOn z.2, id_eq, z.2, ↓reduceDIte, Subtype.coe_eta]

theorem mapCurve_chart (F : C(N42_1ChartRead.K, Sph)) {c : Curve} (hc : c.trace ⊆ closure half) :
    mapCurve F c = c.map (N8_2CodeCont.foldChart F) :=
  N42_1RecordOperations.mapCurve_eq (continuous_chart F).continuousOn (chart_eq F) hc

theorem mapCurve_translate (F : C(N42_1ChartRead.K, Sph)) (L : ℝ) {c : Curve}
    (hc : c.trace ⊆ closure half) :
    mapCurve (compCode (F, translateCode L)) c = mapCurve F (c.map (translate (L : ℂ))) := by
  have htc : Continuous (translate (L : ℂ)) := N5_2.continuous_translate _
  have hmaps : ∀ z ∈ closure half, translate (L : ℂ) z ∈ closure half := fun z hz =>
    N5_2L.translate_closure (by simp : ((L : ℂ)).im = 0) hz
  have h1 : mapCurve (compCode (F, translateCode L)) c =
      c.map (N8_2CodeCont.foldChart F ∘ translate (L : ℂ)) := by
    refine N42_1RecordOperations.mapCurve_eq ((continuous_chart F).comp htc).continuousOn
      (fun z => ?_) hc
    rw [N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps L)]
    exact chart_eq F _
  have hc' : (c.map (translate (L : ℂ))).trace ⊆ closure half := by
    rw [N7_1C.trace_map _ htc]
    rintro _ ⟨z, hz, rfl⟩
    exact hmaps z (hc hz)
  rw [h1, mapCurve_chart F hc']
  exact (N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) htc.continuousOn
    (mapsTo_univ _ _) (continuous_chart F).continuousOn).symm

/-- The last connector, to the far mark, followed by the ray from there is the ray. -/
theorem last_two_pieces (F : C(N42_1ChartRead.K, Sph)) {L : ℝ} (hL : 0 < L) (q : Curve)
    (hq : q.finish = N8_2CodeCont.foldChart F (pt 0)) :
    (q.join (mapCurve F (Curve.ofRaw (rawLine L)))).join
        (mapCurve (compCode (F, translateCode L)) (alongRay .right)) =
      q.join (mapCurve F (alongRay .right)) := by
  have htc : Continuous (translate (L : ℂ)) := N5_2.continuous_translate _
  have hcF := continuous_chart F
  have hA : (linePiece 0 L).trace ⊆ closure half := N7_4.linePiece_trace_sub_closure_half 0 L
  have hRt : (alongRay .right).trace ⊆ closure half := N7_4.alongRay_trace_sub_closure_half .right
  have hB : ((alongRay .right).map (translate (L : ℂ))).trace ⊆ closure half := by
    rw [N7_1C.trace_map _ htc]
    rintro _ ⟨z, hz, rfl⟩
    exact N5_2L.translate_closure (by simp : ((L : ℂ)).im = 0) (hRt hz)
  have hz : pt 0 = realPt 0 := by simp [realPt]
  have hAB : (linePiece 0 L).finish = ((alongRay .right).map (translate (L : ℂ))).start := by
    rw [N7_4.linePiece_finish, N6_3OpeningSegment.map_start htc, N7_4.alongRay_start,
      translate_zero]
  rw [mapCurve_translate F L hRt, N42_1RecordOperations.linePiece_eq, mapCurve_chart F hA,
    mapCurve_chart F hB, mapCurve_chart F hRt]
  have hqa : q.finish = ((linePiece 0 L).map (N8_2CodeCont.foldChart F)).start := by
    rw [N6_3OpeningSegment.map_start hcF, N7_4.linePiece_start, hq, hz]
  have hab : ((linePiece 0 L).map (N8_2CodeCont.foldChart F)).finish =
      (((alongRay .right).map (translate (L : ℂ))).map (N8_2CodeCont.foldChart F)).start := by
    rw [N6_3PieceCoupling.map_finish _ hcF, N6_3OpeningSegment.map_start hcF, hAB]
  rw [N8_2Arc.join_assoc hqa hab,
    ← N7_4.map_join_eq isCompact_univ (subset_univ _) (subset_univ _) hcF.continuousOn hAB,
    segment_join_shift hL]

/-- The data a far cursor needs: a live pass cursor at its tip with all right marks below `L`. -/
structure FarReady (k : ℝ) (p : CodedCursor) (L : ℝ) : Prop where
  good : PassWordOK k .right p.2.1
  total : -2 < p.2.1.total .right
  live : p.2.2.1 = false
  pos : 0 < L
  below : ∀ q ∈ p.2.1.right, q.1 < L

theorem FarReady.farGood {k : ℝ} {p : CodedCursor} {L : ℝ} (h : FarReady k p L) :
    PassWordOK k .right (farCur L p).2.1 := by
  refine ⟨ordered_farRight h.good.1 (fun q hq => (h.below q hq).le) h.pos, fun r hr => ?_⟩
  have h2 := h.good.2 r hr
  rw [N8_2Up.cum_eq'] at h2 ⊢
  exact h2

/-- **The last walk.** With no nearer site left, two walk steps of the far cursor do what one
step of the cursor does. -/
theorem value_far_ray {k : ℝ} (hk : ordinary k) {p : CodedCursor} {L : ℝ} (h : FarReady k p L)
    (hr : ¬p.2.1.ready) (hfr : ¬(farCur L p).2.1.ready)
    (hE : p.2.1.sites .right ∩ Side.right.ray = ∅)
    (htip : p.2.2.2.finish = N8_2CodeCont.foldChart p.1 (pt 0))
    {φ : Curve → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ c, |φ c| ≤ C) (M N : ℕ) :
    passValue k .right (N + 2) (arcTest φ) (farCur L p) =
      passValue k .right (M + 1) (arcTest φ) p := by
  have hf := measurable_arcTest hφ
  have hfb : ∀ c : CodedCursor, |arcTest φ c| ≤ C := fun c => hb _
  have hfar : (farRight p.2.1 L (farWeight p.2.1)).ordered := h.farGood.1
  have hne : (farCur L p).2.1.sites .right ∩ Side.right.ray = {L} := by
    show (farRight p.2.1 L (farWeight p.2.1)).sites .right ∩ Side.right.ray = {L}
    rw [sites_inter_farRight _ h.pos, hE, insert_empty_eq]
  have hcx : connectX .right (farRight p.2.1 L (farWeight p.2.1)) = L :=
    connectX_far_empty h.pos hE
  set w' := (farRight p.2.1 L (farWeight p.2.1)).atNewRoot k L with hw'def
  have h1 : afterWalk k .right (farCur L p) =
      (compCode (p.1, translateCode L), w', false,
        p.2.2.2.join (mapCurve p.1 (Curve.ofRaw (rawLine L)))) := by
    have hne' : ¬(farCur L p).2.1.sites .right ∩ Side.right.ray = ∅ := by
      rw [hne]
      exact (singleton_nonempty L).ne_empty
    unfold afterWalk
    rw [if_neg hne']
    show (compCode (p.1, translateCode (connectX .right (farRight p.2.1 L (farWeight p.2.1)))),
      N42_1RootCode.root k (farRight p.2.1 L (farWeight p.2.1))
        (connectX .right (farRight p.2.1 L (farWeight p.2.1))), false,
      p.2.2.2.join (mapCurve p.1 (Curve.ofRaw (rawLine
        (connectX .right (farRight p.2.1 L (farWeight p.2.1))))))) = _
    rw [hcx, N42_1UpdateExact.root_eq hfar]
  have hconn := connect_ok hk (s := .right) h.farGood hfr (by
    rw [hne]; exact singleton_nonempty L)
  have hxx : Side.right.sign * sInf (abs '' ((farCur L p).2.1.sites .right ∩ Side.right.ray)) =
      L := by
    rw [hne, image_singleton, csInf_singleton, abs_of_pos h.pos]
    simp [Side.sign]
  have hgood' : PassWordOK k .right w' := by
    have h0 := hconn.1
    rw [hxx] at h0
    exact h0
  have hright : ∃ a : ℝ, w'.right = [(0, a)] := by
    have hsorted : ((PiecewiseConstantBoundaryData.jumpSet
        ((farRight p.2.1 L (farWeight p.2.1)).heights k)
        (farRight p.2.1 L (farWeight p.2.1)).breaks).filter (L < ·)) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun y hy => not_lt.2 ?_
      have hy' := (Finset.mem_filter.1 hy).1
      rcases (mem_breaks_farRight _ _ _ _).1 hy' with rfl | hyb
      · exact le_rfl
      · exact (breaks_lt h.pos (marks_right_lt h.good.1 h.pos h.below) h.below y hyb).le
    have e := N8_2NewRoot.word_right ((farRight p.2.1 L (farWeight p.2.1)).heights k)
      (farRight p.2.1 L (farWeight p.2.1)).breaks k L 0
    rw [hsorted] at e
    simp only [Finset.sort_empty, List.map_nil] at e
    exact ⟨_, e⟩
  obtain ⟨a, ha⟩ := hright
  have hE' : w'.sites .right ∩ Side.right.ray = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨q, hq, hqx⟩ := mem_right_of_site hx.1
    rw [ha, List.mem_singleton] at hq
    subst hq
    have h0 : 0 < x := by simpa [Side.ray, Side.sign] using hx.2
    exact h0.ne hqx
  have htot : w'.total .right = -2 := by
    rw [hw'def, N8_2Totals.total_atNewRoot hk.1 hfar L .right, total_far]
  have ha2 : a = -2 := by
    rw [← htot, N8_2Totals.total_eq']
    show a = (w'.right.map Prod.snd).sum
    simp [ha]
  have hr' : ¬w'.ready := by
    rintro ⟨-, hthr⟩
    apply hthr
    refine Or.inr ?_
    have key : (∑ i ∈ Finset.univ.filter (fun i : Fin w'.right.length => (w'.right.get i).1 = 0),
        (w'.right.get i).2) = (w'.right.map fun q => if q.1 = 0 then q.2 else 0).sum := by
      rw [Finset.sum_filter]
      exact N8_2Wall.sum_get w'.right fun q => if q.1 = 0 then q.2 else 0
    refine key.trans_le ?_
    simp [ha, ha2]
  have h2 : afterWalk k .right (afterWalk k .right (farCur L p)) =
      (compCode (p.1, translateCode L), w', true,
        (p.2.2.2.join (mapCurve p.1 (Curve.ofRaw (rawLine L)))).join
          (mapCurve (compCode (p.1, translateCode L)) (alongRay .right))) := by
    rw [h1]
    unfold afterWalk
    rw [if_pos hE']
  have h3 : afterWalk k .right p =
      (p.1, p.2.1, true, p.2.2.2.join (mapCurve p.1 (alongRay .right))) := by
    unfold afterWalk
    rw [if_pos hE]
  have hstep1 : passValue k .right (N + 2) (arcTest φ) (farCur L p) =
      passValue k .right (N + 1) (arcTest φ) (afterWalk k .right (farCur L p)) :=
    WalkValue hk h.farGood (show (farCur L p).2.2.1 = false from h.live) hfr (N + 1) hf hC hfb
  have hstep2 : passValue k .right (N + 1) (arcTest φ) (afterWalk k .right (farCur L p)) =
      passValue k .right N (arcTest φ) (afterWalk k .right (afterWalk k .right (farCur L p))) := by
    refine WalkValue hk ?_ ?_ ?_ N hf hC hfb
    · rw [h1]; exact hgood'
    · rw [h1]
    · rw [h1]; exact hr'
  rw [hstep1, hstep2, passValue_done hk _ _ _ (by rw [h2]),
    WalkValue hk h.good h.live hr M hf hC hfb, passValue_done hk _ _ _ (by rw [h3]), h2, h3]
  show φ _ = φ _
  rw [last_two_pieces p.1 h.pos p.2.2.2 htip]

end IGBlueprint.Lib.N8_4
