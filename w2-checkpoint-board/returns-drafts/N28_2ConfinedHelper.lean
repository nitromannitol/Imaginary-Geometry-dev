import IGBlueprint.Lib.N28_2OrdinaryRecruit
import IGBlueprint.Lib.N28_2LocalClock
import IGBlueprint.Lib.N4_7Dim

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The finite trace of an actual continuous directed time segment is
its physical image on that closed interval. -/
theorem interval_piece_finiteTrace {a : Passage} {r t : ℝ} (hrt : r < t)
    (ha : ContinuousOn a.pos (Icc r t)) : (a.piece r t).finiteTrace = a.pos '' Icc r t := by
  let p := intervalRaw a hrt.le ha
  rw [intervalRaw_piece a hrt.le ha]
  ext z
  change pt z ∈ (Curve.ofRaw p).trace ↔ z ∈ a.pos '' Icc r t
  rw [N4_7Dim.trace_ofRaw]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨intervalTime r t x,intervalTime_mem hrt.le x,OnePoint.coe_injective hx⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨intervalCoord r t x,?_⟩
    change pt (a.pos (intervalTime r t (intervalCoord r t x))) = pt (a.pos x)
    rw [intervalTime_coord hrt hx]

/-- The earlier history of a confined helper stays in the same physical
window through the entire matched fresh interval, provided the
receiver's short interval stays there. -/
theorem confinedHelper_full_history {a b : Passage} {k r u v : ℝ} {O : Set ℂ}
    (ha : ContinuousOn a.pos (Icc r v)) (hru : r < u) (huv : u < v)
    (hO : a.pos '' Icc r v ⊆ O) (h : a.confinedHelper b k r u v O) :
    ∃ s ∈ Ioo r u, ∃ t w, b.freshInterval t w ∧ a.agreesOn b k s v t w ∧ b.earlier w ⊆ O := by
  obtain ⟨s,hs,t,ht,w,hw,htw,hearly,hag,hfresh,hdis⟩ := h
  have hsv : s < v := hs.2.trans huv
  have hsub : Icc s v ⊆ Icc r v := Icc_subset_Icc_left hs.1.le
  have htrace : b.pos '' Icc t w = a.pos '' Icc s v := by
    rw [← interval_piece_finiteTrace htw (freshInterval_continuous hfresh),
      ← interval_piece_finiteTrace hsv (ha.mono hsub),hag.1]
  have hArc : b.pos '' Icc t w ⊆ O := by rw [htrace]; exact (image_mono hsub).trans hO
  have hclosed : IsClosed (b.earlier t ∪ b.pos '' Icc t w) :=
    isClosed_closure.union ((isCompact_Icc.image_of_continuousOn (freshInterval_continuous hfresh)).isClosed)
  have hsub' : b.pos '' (b.I ∩ Iic w) ⊆ b.earlier t ∪ b.pos '' Icc t w := by
    rintro _ ⟨q,hq,rfl⟩
    rcases le_or_gt q t with hqt | hqt
    · exact Or.inl (subset_closure ⟨q,⟨hq.1,hqt⟩,rfl⟩)
    · exact Or.inr ⟨q,⟨hqt.le,hq.2⟩,rfl⟩
  exact ⟨s,hs,t,w,hfresh,hag,(closure_minimal hsub' hclosed).trans (union_subset hearly hArc)⟩

end IGBlueprint.Lib.N28_2
