import IGBlueprint.Lib.N14_4FinPrLaw
import IGBlueprint.Lib.N14_1FinTstMea

/-!
# Node 14.4: curves pushed into the pocket right of a curve (the converse of `PairRd`)

`push_one`: a right curve of the half-plane, pushed by a chart of the region right of `c`, is ordered against `c`.
`push_pair`: an ordered pair stays ordered. `read_push`: reading gives the curve back. `trans_pair`: the order is transitive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinEx
open IGBlueprint IGBlueprint.Lib.N14_4 IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N14_4FinPr
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem)

variable {a b c d x : Curve} {f : SphereMap}

/-- The push of a chord. -/
theorem push_pull (hf : Emb f) (h0 : f (pt 0) = pt 0) (hc : halfChord x) (hs : x.Simple) :
    halfChord (x.map f) ∧ (x.map f).Simple ∧ (x.map f).openTrace = f '' x.openTrace ∧
      (x.map f).trace ⊆ f '' closure half ∧ rd f (x.map f) = x := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := N14_1.map_inj isCompact_K hc.2.2 hf.cont hf.inj hs
  have ht : (x.map f).trace ⊆ f '' closure half := by rw [m5]; exact image_mono hc.2.2
  refine ⟨⟨?_, ?_, ht.trans hf.maps.image_subset⟩, m1, m2, ht, ?_⟩
  · refine m3.trans ?_
    rw [show x.run 0 = pt 0 from hc.1, h0]
  · refine m4.trans ?_
    rw [show x.run 1 = pole from hc.2.1, hf.inf]
  · have h := (mapOnTrace_inverse (hf.strip h0)).1 x hc.2.2
    rw [mapOnTrace_apply hc.2.2] at h
    exact h

/-- A point of the closed half-plane which is no end and not on the left wall. -/
theorem off_cases (hx : Rgt x) {p : Sph} (hp : p ∈ x.openTrace) : p ∈ half ∨ p ∈ Side.right.physicalRay := by
  rcases N7_3Fin.closed_cases (open_sub hx.chord hp) with h | rfl | ⟨y, rfl⟩
  · exact Or.inl h
  · exact absurd rfl (open_ends hx.chord hx.simple hp).2
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact absurd ⟨y, by show 0 < (-1 : ℝ) * y; linarith, rfl⟩ (disjoint_left.1 hx.off hp)
    · exact absurd N7_3Fin.realPt_zero (open_ends hx.chord hx.simple hp).1
    · exact Or.inr ⟨y, by show 0 < (1 : ℝ) * y; linarith, rfl⟩

/-- A chart right of `c` keeps a right curve off the left wall. -/
theorem push_off (B : Btw c (alongRay .right) f) (hx : Rgt x) : Disjoint (f '' x.openTrace) Side.left.physicalRay := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ h
  rcases off_cases hx hp with h1 | h1
  · obtain ⟨y, -, e⟩ := h
    exact N7_3Fin.realPt_not_half y (e ▸ B.emb.up h1)
  · have h2 : f p ∈ Side.right.physicalRay := by
      rw [← ray_open_trace .right, ← B.right]; exact ⟨p, h1, rfl⟩
    exact disj_rays .right h2 h

/-- **A pushed right curve is right of `c`.** -/
theorem push_one (hc : Lft c) (B : Btw c (alongRay .right) f) (hx : Rgt x) : OrderedPair c (x.map f) := by
  obtain ⟨p1, p2, p3, -, -⟩ := push_pull B.emb B.zero hx.chord hx.simple
  have L := btw_left hx
  have hE := B.emb.comp L.emb
  have h0 : (f ∘ betweenChart (alongRay .left) x) (pt 0) = pt 0 := (congrArg f L.zero).trans B.zero
  have hS := hE.strip h0
  refine ⟨⟨hc.chord, p1, hc.simple, p2, _, hE.up.image_subset, f ∘ betweenChart (alongRay .left) x, ?_⟩, ?_, hc.off, ?_⟩
  · refine ⟨?_, p1.1.trans hc.chord.1.symm, p1.2.1.trans hc.chord.2.1.symm, ?_, ?_⟩
    · change StripChart _ _ c.start c.finish
      rw [hc.chord.1, hc.chord.2.1]; exact hS
    · rw [bank, image_comp]
      exact (congrArg _ (L.left.trans (ray_open_trace .left))).trans B.left
    · rw [bank, image_comp]
      exact (congrArg _ L.right).trans p3.symm
  · show Disjoint c.openTrace (x.map f).openTrace
    rw [p3, ← B.left]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have := B.emb.inj (open_sub hx.chord hq) (ray_sub _ hp) e
    exact disjoint_left.1 hx.off hq (this ▸ hp)
  · show Disjoint (x.map f).openTrace _
    rw [p3]; exact push_off B hx

/-- **A pushed ordered pair is ordered.** -/
theorem push_pair (B : Btw c (alongRay .right) f) (h : OrderedPair a b) : OrderedPair (a.map f) (b.map f) := by
  have hb := rgt_of h
  obtain ⟨p1, p2, p3, -, -⟩ := push_pull B.emb B.zero h.1.1 h.1.2.2.1
  obtain ⟨q1, q2, q3, -, -⟩ := push_pull B.emb B.zero hb.chord hb.simple
  have A := N13_1Fin.btw_of_usable h.1
  have hE := B.emb.comp A.emb
  have h0 : (f ∘ betweenChart a b) (pt 0) = pt 0 := (congrArg f A.zero).trans B.zero
  have hS := hE.strip h0
  refine ⟨⟨p1, q1, p2, q2, _, hE.up.image_subset, f ∘ betweenChart a b, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, q1.1.trans p1.1.symm, q1.2.1.trans p1.2.1.symm, ?_, ?_⟩
    · change StripChart _ _ (a.map f).start (a.map f).finish
      rw [p1.1, p1.2.1]; exact hS
    · rw [bank, image_comp]
      exact (congrArg _ A.left).trans p3.symm
    · rw [bank, image_comp]
      exact (congrArg _ A.right).trans q3.symm
  · show Disjoint (a.map f).openTrace (b.map f).openTrace
    rw [p3, q3]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have := B.emb.inj (open_sub hb.chord hq) (open_sub h.1.1 hp) e
    exact disjoint_left.1 h.2.1 hp (this ▸ hq)
  · show Disjoint (a.map f).openTrace _
    rw [p3, ← ray_open_trace .right, ← B.right]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have := B.emb.inj (ray_sub _ hq) (open_sub h.1.1 hp) e
    exact disjoint_left.1 h.2.2.1 hp (this ▸ hq)
  · show Disjoint (b.map f).openTrace _
    rw [q3]; exact push_off B hb

/-- **The order is transitive**: `c` between `d` and `b`. -/
theorem trans_pair (h1 : OrderedPair d c) (h2 : OrderedPair c b) : OrderedPair d b := by
  have hc := middle_of h1 h2
  have B := btw_right (lft_of h1)
  have S := middle_side1 hc .left
  change N7_3Fin.Side1 .left c (incident c Side.right.sign) at S
  have L := left_closure h1 hc
  have hs : Shield .left c d := ⟨h1.1.1, h1.1.2.2.1, disjoint_left.2 fun q hq hqa => ?_, L⟩
  · obtain ⟨y, hy, s1, s2, -⟩ := mid_of h2.1
    have hb : b.trace ⊆ closure (onSphere (incident c Side.right.sign).dom) := s2.sub.trans (s1.far hy S)
    have hsub : b.trace ⊆ rgt d '' closure half :=
      hb.trans ((hs.far hc (side_right (lft_of h1))).trans (closure_right (lft_of h1)))
    have P := pull_of B.emb B.zero h2.1.2.1 h2.1.2.2.2.1 hsub
    have hR : Rgt (rd (rgt d) b) := by
      refine ⟨P.chord, P.simple, disjoint_left.2 fun p hp hr => ?_⟩
      have e1 : rgt d p ∈ b.openTrace := by rw [← P.opn]; exact ⟨p, hp, rfl⟩
      have e2 : rgt d p ∈ d.openTrace := by rw [← B.left]; exact ⟨p, hr, rfl⟩
      have e3 := pockets_meet hc .left (L (N14_1.openTrace_subset_trace d e2)) (hb (N14_1.openTrace_subset_trace b e1))
      rcases trace_split c e3 with h | h | h
      · exact disjoint_left.1 h1.2.1 e2 h
      · exact (open_ends h1.1.1 h1.1.2.2.1 e2).1 (h.trans hc.1.1)
      · exact (open_ends h1.1.1 h1.1.2.2.1 e2).2 (h.trans hc.1.2.1)
    have := push_one (lft_of h1) B hR
    rwa [show (rd (rgt d) b).map (rgt d) = b from P.back] at this
  · rcases trace_split d hq with h | h | h
    · exact disjoint_left.1 h1.2.1 h hqa
    · exact (open_ends hc.1 hc.2.1 hqa).1 (h.trans h1.1.1.1)
    · exact (open_ends hc.1 hc.2.1 hqa).2 (h.trans h1.1.1.2.1)

end IGBlueprint.Lib.N14_4FinEx
