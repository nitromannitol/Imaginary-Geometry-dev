import IGBlueprint.Lib.N77_5FinPrdFlwPts
import IGBlueprint.Lib.N77_5FinPrdCnt
import IGBlueprint.Lib.N77_2FinScl
import IGBlueprint.Lib.N14_1

/-!
# 77.5, the law given the first path: the map of a lens to the sphere

`lens_cont`: it is continuous on the closed half-plane. `ends_off`: inside it does not show the ends. `nice_ae`: a path with the chordal
law of the pair word does not come back to a place which shows an end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd

/-- The packed plane with its two ends. -/
def Pk : Set Sph := ({pt (-1)} ∪ {pt 1}) ∪ range packed

theorem line_sub {b : Passage} (hb : N34_3.ProperLine b) : b.packedLine.trace ⊆ Pk :=
  (N34_3.packedLine_trace_sub hb).trans (union_subset_union_right _ (image_subset_range _ _))

theorem lens_maps {a : Passage} (ha : a.line) {l : Lens} (hl : l.incident a (a.translate 1)) : MapsTo l.chart (closure half) Pk := by
  have h0 := N77_5Tips.properLine_of_line ha
  have h1 := N77_5Tips.translate_line h0 1
  obtain ⟨⟨-, hin, -, -, -⟩, -, w1, w2, w3, w4⟩ := hl
  have sub : ∀ b : Passage, N34_3.ProperLine b → ∀ x y, b.packedLine.precedes x y → (b.packedLine.between x y).openTrace ⊆ Pk :=
    fun b hb x y hp => ((image_mono Ioo_subset_Icc_self).trans (N15_8Fin.between_sub hp)).trans (line_sub hb)
  intro z hz
  rcases N11_4.closure_half_cases hz with rfl | ⟨u, hu, rfl⟩
  · exact line_sub h0 w1.2.1
  rcases hu.eq_or_lt with h | h
  · have e : u = ((u.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h])
    rcases lt_trichotomy u.re 0 with h2 | h2 | h2
    · refine sub _ h1 _ _ w2 ?_
      rw [w4]
      exact ⟨pt u, ⟨u.re, by simp [Side.ray, Side.sign, h2], congrArg pt e.symm⟩, rfl⟩
    · have : pt u = pt 0 := by rw [e, h2]; rfl
      rw [this]; exact line_sub h0 w1.1
    · refine sub _ h0 _ _ w1 ?_
      rw [w3]
      exact ⟨pt u, ⟨u.re, by simp [Side.ray, Side.sign, h2], congrArg pt e.symm⟩, rfl⟩
  · obtain ⟨y, -, hy⟩ := hin (show pt u ∈ half from ⟨u, h, rfl⟩)
    exact .inr ⟨y, hy⟩

theorem lens_cont {a : Passage} (ha : a.line) {l : Lens} (hl : l.incident a (a.translate 1)) : ContinuousOn (lensMap l) (closure half) := by
  have h := N34_3.continuousOn_expPacked_gap univ
  rw [image_univ] at h
  exact h.comp hl.1.2.2.1 (lens_maps ha hl)

/-- The curve below a line is the curve of the pair. A point of the line shows a point of it. -/
theorem show_trace {a : Passage} {X : Curve} (ha : a.lifts X) {x : Sph} (hx : x ∈ a.packedLine.trace) : expPacked x ∈ X.trace := by
  have h0 := N77_5Tips.properLine_of_line ha.1
  obtain ⟨g, hg, hgv⟩ := N77_5Tips.lift_raw h0 ha.2
  rw [N34_3.packedLine_eq h0, N4_7Dim.trace_ofRaw] at hx
  obtain ⟨u, rfl⟩ := hx
  rw [hg, N4_7Dim.trace_ofRaw]
  exact ⟨u, hgv u⟩

/-- The interior of a lens shows no point of the first path. -/
theorem half_off {a b : Passage} {X Y : Curve} (h : orderedLifts a b (X, Y)) {l : Lens} (hl : l.incident a (a.translate 1)) {z : Sph}
    (hz : z ∈ half) : lensMap l z ∉ X.trace := by
  obtain ⟨y, hy, e⟩ := hl.1.2.1 hz
  have e1 : lensMap l z = pt (Complex.exp y) := by
    show expPacked (l.chart z) = _
    rw [← e, N34_3.expPacked_packed_gap]
  rw [e1]
  intro hm
  obtain ⟨s, hs⟩ := N77_5Tips.mem_trace_lift (N77_5Tips.properLine_of_line h.1.1) h.1.2 (Complex.exp_ne_zero _) hm
  have hc := N77_2Fin.core_of_ordered h
  exact (N29_5Fin.bijOn_gap hc.lf (N77_1Fin.Lin.below hc)).mapsTo (N77_1Fin.Lin.dom_sub hl hy) (mem_insert_of_mem _ ⟨a.pos s, ⟨s, rfl⟩, hs⟩)

/-- The ends of a lens show points of the first path. -/
theorem ends_mem {a : Passage} {X : Curve} (ha : a.lifts X) {l : Lens} (hl : l.incident a (a.translate 1)) :
    lensMap l (pt 0) ∈ X.trace ∧ lensMap l pole ∈ X.trace :=
  ⟨show_trace ha hl.2.2.1.1, show_trace ha hl.2.2.1.2.1⟩

theorem nice_ae {p : PairParameters} (hp : p.good) {a b : Passage} {X Y : Curve} (h : orderedLifts a b (X, Y)) {l : Lens}
    (hl : l.incident a (a.translate 1)) :
    ∀ᵐ c ∂chordal p.q p.word, ∀ z ∈ c.trace, lensMap l z = lensMap l (pt 0) ∨ lensMap l z = lensMap l pole → z = pt 0 ∨ z = pole := by
  have hcnt : {x : ℝ | x ≠ 0 ∧ (lensMap l (realPt x) = lensMap l (pt 0) ∨ lensMap l (realPt x) = lensMap l pole)}.Countable := by
    refine (Countable.preimage ((lens_countable h.1.1 hl (lensMap l (pt 0))).union (lens_countable h.1.1 hl (lensMap l pole)))
      (fun x y h => N7_3Fin.realPt_inj h : Function.Injective realPt)).mono fun x hx => ?_
    exact hx.2.imp (fun e => ⟨N7_3Fin.realPt_mem x, e⟩) fun e => ⟨N7_3Fin.realPt_mem x, e⟩
  have h1 := (ae_ball_iff hcnt).2 fun x hx => N77_5Tips.word_null p hp hx.1
  filter_upwards [h1, N3_2.ae_trace hp.1.1 (N3_2.ordered_adj p.left p.right)] with c h2 h3 z hz he
  rcases N7_3Fin.closed_cases (h3 hz) with h4 | h4 | ⟨x, rfl⟩
  · have := half_off h hl h4
    exact absurd (he.elim (fun e => e ▸ (ends_mem h.1 hl).1) fun e => e ▸ (ends_mem h.1 hl).2) this
  · exact .inr h4
  · by_cases hx : x = 0
    · left; rw [hx]; rfl
    · exact absurd hz (h2 x ⟨hx, he⟩)

end IGBlueprint.Lib.N77_5FinPrd.Flw
