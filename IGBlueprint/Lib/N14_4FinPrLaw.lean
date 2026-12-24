import IGBlueprint.Lib.N14_4FinPrRead
import IGBlueprint.Lib.N14_1ShoreRead

/-!
# Node 14.4: the two shore laws read in the pocket (part 1a of `hPair`)

`law_read`: a chordal law in a chart `F`, which is `f ∘ G` up to a dilation, read in `f` is the chordal law in the chart `G`
for the dilated word. `shoreL`, `shoreR`: the two shore laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinPr
open IGBlueprint IGBlueprint.Lib.N14_4 IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem)

variable {a b c d : Curve} {f F G : SphereMap} {k r : ℝ} {u : Word}

theorem law_read (hk : 0 < k) (hu : u.ordered) (hf : Emb f) (h0 : f (pt 0) = pt 0) (hG : Emb G) (hr : 0 < r)
    (he : EqOn F ((f ∘ G) ∘ N17_2Chart.aff r 0) (closure half)) :
    (chordIn F k u).map (rd f) = chordIn G k (N61_1.wdil r u) := by
  rw [← N17_2Chart.dilation_eq] at he
  have hu' := N61_1.ordered_wdil hr hu
  have hfG := (hf.comp hG).cont
  rw [chordIn, N14_1.inChart_dilated_word hk hu hr hfG he, inChart, AEMeasurable.map_map_of_aemeasurable]
  · refine Measure.map_congr ?_
    filter_upwards [N3_2.ae_trace hk hu'] with x hx
    have hs : (x.map G).trace ⊆ closure half := N17_2Comp.trace_map_subset isCompact_K hx hG.cont hG.maps isClosed_closure
    have e1 : x.map (f ∘ G) = (x.map G).map f :=
      (N17_2Chart.map_map isCompact_K isCompact_K hx hG.cont hG.maps hf.cont).symm
    have h2 := (mapOnTrace_inverse (hf.strip h0)).1 (x.map G) hs
    show rd f (x.map (f ∘ G)) = x.map G
    rw [e1]
    rw [mapOnTrace_apply hs] at h2
    exact h2
  · exact (measurable_mapOnTrace (isCompact_K.image_of_continuousOn hf.cont)
      (N14_1.continuousOn_inverseOn isCompact_K hf.cont hf.inj)).aemeasurable
  · exact N14_1.aemeasurable_map_chordal hk hu' hfG

/-- The chart between `c` and `b`, by the chart between the left wall and the read curve. -/
theorem chart_left (h : OrderedPair c b) : Emb (betweenChart (alongRay .left) (rd (rgt c) b)) ∧ ∃ r : ℝ, 0 < r ∧
    EqOn (betweenChart c b) ((rgt c ∘ betweenChart (alongRay .left) (rd (rgt c) b)) ∘ N17_2Chart.aff r 0) (closure half) := by
  have B := btw_right (lft_of h)
  have P := pull_rgt h
  have hb : Rgt (rd (rgt c) b) := ⟨P.chord, P.simple, off_left h⟩
  have L := btw_left hb
  have hc : Btw c b (rgt c ∘ betweenChart (alongRay .left) (rd (rgt c) b)) := by
    refine ⟨B.emb.comp L.emb, ?_, ?_, ?_⟩
    · exact (congrArg (rgt c) L.zero).trans B.zero
    · rw [bank, image_comp]
      refine (congrArg _ (L.left.trans (ray_open_trace .left))).trans B.left
    · rw [bank, image_comp]
      exact (congrArg _ L.right).trans P.opn
  exact ⟨L.emb, N13_1Fin.btw_unique (N13_1Fin.btw_of_usable h.1) hc⟩

/-- The word without marks. -/
theorem nil_ordered : (⟨[], []⟩ : Word).ordered := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- **Part 1a, the left curve of the pair.** -/
theorem shoreL : ShoreL := by
  intro k w c a b hk hw h1 h2 h3
  have B := btw_right (lft_of h2)
  obtain ⟨hG, r, hr, he⟩ := chart_left h2
  exact law_read (u := ⟨[], []⟩) hk nil_ordered B.emb B.zero hG hr he

/-- The place of a mark in the composed chart. -/
theorem mark_read {G : SphereMap} (hf : Emb f) (hfb : bank f .right = Side.right.physicalRay)
    (hFb : bank F .right = Side.right.physicalRay) (hG : Emb G) (hr : 0 < r)
    (he : EqOn F ((f ∘ G) ∘ N17_2Chart.aff r 0) (closure half)) {x : ℝ} (hx : 0 ≤ x) :
    r * (if x = 0 then 0 else preMark F .right (realPt x)) =
      if (if x = 0 then 0 else preMark f .right (realPt x)) = 0 then 0
      else preMark G .right (realPt (if x = 0 then 0 else preMark f .right (realPt x))) := by
  have ex : ∀ {g : SphereMap}, bank g .right = Side.right.physicalRay → 0 < x →
      preMark g .right (realPt x) ∈ Side.right.ray ∧ g (realPt (preMark g .right (realPt x))) = realPt x := by
    intro g hg hx
    have hm : realPt x ∈ bank g .right := by rw [hg]; exact ⟨x, by show 0 < (1 : ℝ) * x; linarith, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hm
    exact Classical.epsilon_spec (p := fun y => y ∈ Side.right.ray ∧ g (realPt y) = realPt x) ⟨y, hy, e⟩
  rcases hx.eq_or_lt with rfl | hx
  · simp
  obtain ⟨p1, p2⟩ := ex hfb hx
  obtain ⟨q1, q2⟩ := ex hFb hx
  set y := preMark f .right (realPt x)
  set t := preMark F .right (realPt x)
  have hy : 0 < y := by simpa [Side.ray, Side.sign] using p1
  have ht : 0 < t := by simpa [Side.ray, Side.sign] using q1
  rw [ite_eq_right hx.ne', ite_eq_right hx.ne', ite_eq_right hy.ne']
  have h1 : G (realPt (r * t)) = realPt y := by
    refine hf.inj (hG.maps (realPt_mem _)) (realPt_mem _) ?_
    rw [p2, ← q2, he (realPt_mem t), Function.comp_apply, N13_1Fin.aff_real]; rfl
  obtain ⟨s1, s2⟩ := Classical.epsilon_spec (p := fun z => z ∈ Side.right.ray ∧ G (realPt z) = realPt y)
    ⟨r * t, by show 0 < (1 : ℝ) * (r * t); rw [one_mul]; exact mul_pos hr ht, h1⟩
  exact N7_3Fin.realPt_inj (hG.inj (realPt_mem _) (realPt_mem _) (h1.trans s2.symm))

/-- The chart right of `a`, by the chart right of the read curve, and the words. -/
theorem chart_right {w : Word} (hw : w.ordered) (h1 : OrderedPair c a) (h3 : Lft a) :
    Emb (rgt (rd (rgt c) a)) ∧ (⟨[], w.rechart (rgt a) .right⟩ : Word).ordered ∧ ∃ r : ℝ, 0 < r ∧
    EqOn (rgt a) ((rgt c ∘ rgt (rd (rgt c) a)) ∘ N17_2Chart.aff r 0) (closure half) ∧
    N61_1.wdil r (⟨[], w.rechart (rgt a) .right⟩ : Word) = ⟨[], (pw w (rgt c)).rechart (rgt (rd (rgt c) a)) .right⟩ := by
  have B := btw_right (lft_of h1)
  have P := pull_rgt h1
  have hl : Lft (rd (rgt c) a) := ⟨P.chord, P.simple, off_right h1 h3.off⟩
  have L := btw_right hl
  have A := btw_right h3
  have hray := ray_open_trace .right
  have hc : Btw a (alongRay .right) (rgt c ∘ rgt (rd (rgt c) a)) := by
    refine ⟨B.emb.comp L.emb, ?_, ?_, ?_⟩
    · exact (congrArg (rgt c) L.zero).trans B.zero
    · rw [bank, image_comp]
      exact (congrArg _ L.left).trans P.opn
    · rw [bank, image_comp]
      exact (congrArg _ (L.right.trans hray)).trans B.right
  obtain ⟨r, hr, he⟩ := N13_1Fin.btw_unique A hc
  have hA := A.right.trans hray
  refine ⟨L.emb, N14_1.ordered_rechart_right (A.emb.strip A.zero) hA hw, r, hr, he, ?_⟩
  refine congrArg (Word.mk []) ?_
  show (w.right.map _).map _ = (w.right.map _).map _
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun m hm => Prod.ext ?_ rfl
  exact mark_read B.emb (B.right.trans hray) hA L.emb hr he (N14_1.right_nonneg hw hm)

/-- **Part 1a, the right curve of the pair.** -/
theorem shoreR : ShoreR := by
  intro k w c a b hk hw h1 h2 h3
  have B := btw_right (lft_of h1)
  obtain ⟨hG, ho, r, hr, he, hwd⟩ := chart_right hw h1 (lft_of h3)
  have e := law_read hk ho B.emb B.zero hG hr he
  rw [hwd] at e
  exact e

end IGBlueprint.Lib.N14_4FinPr
