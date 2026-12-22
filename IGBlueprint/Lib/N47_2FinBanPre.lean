import IGBlueprint.Lib.N47_2FinBanGap
import IGBlueprint.Lib.N47_2FinCovMap

/-!
# Node 47.2: the frontier order gives a band

`band_pre`: the gaps of the two walks are the disks of a band whose path is the chord. `band_closed`: the closed band is closed. A point
of the half-plane off the walks and off the gaps, or a real point off the walks, has a neighbourhood off the band; near a real point the
half-plane is on the right of the right walk or on the left of the left walk (`beside`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14

local notation "I" => unitInterval
local notation "QH" => QuantumZipper.H

variable {Y : Curve} {Z : BankPair} {C : Chamber} {p : Sph}

/-- The gaps of the two walks. -/
def gaps (Z : BankPair) : Set Chamber := {C | C.gap (Z .left) (Z .right)}

theorem gap_disk (h : frontierOrder (Z .left) (Z .right) Y) (hC : C ∈ gaps Z) : C ∈ Z.disks := by
  obtain ⟨f, hf, hl, hr⟩ := gap_fits h hC
  obtain ⟨-, -, h1, h2, -⟩ := hC
  refine ⟨⟨h1.2.1, h2.2.1⟩, ⟨h1.1, h2.1⟩, fun s => ?_, f, hf, fun s => ?_⟩
  · cases s; exacts [h1, h2]
  · cases s; exacts [hl, hr]

theorem gap_sub (hC : C ∈ gaps Z) : C.U ⊆ half ∧ Disjoint C.U Z.rim := by
  obtain ⟨-, ⟨V, ⟨z, -, -, -, rfl⟩, hU⟩, -⟩ := hC
  rw [hU]
  constructor
  · rintro _ ⟨w, hw, rfl⟩; exact ⟨w, (connectedComponentIn_subset _ _ hw).1, rfl⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ h
    exact (connectedComponentIn_subset _ _ hw).2 (h.elim (fun h => Or.inr h) fun h => Or.inl h)

/-- **The band of the chord.** -/
theorem band_pre (h : frontierOrder (Z .left) (Z .right) Y) (h0 : Y.start = pole) (h1 : Y.finish = pt 0) : Pre Z (gaps Z) Y := by
  have h' := h
  obtain ⟨hL, hR, hhL, hhR, ho, ht, huniq, htil, hbL, hbR, hpr, honce, hin⟩ := h'
  have hs : ∀ s, (Z s).Simple := by rintro (_ | _); exacts [hL, hR]
  have hfit : gaps Z ⊆ Z.disks := fun C hC => gap_disk h hC
  refine ⟨fun s => ⟨hs s, ?_, ?_⟩, ho, ht, ?_, ?_, htil, ?_, hpr, honce, hin, hfit⟩
  · rw [h1]; cases s; exacts [hhL.1, hhR.1]
  · rw [h0]; cases s; exacts [hhL.2.1, hhR.2.1]
  · rintro s z ⟨hz, hzc⟩
    have hzr : z ∈ Z.rim := by cases s; exacts [Or.inl hz, Or.inr hz]
    have hzY : z ∈ Y.trace := by cases s; exacts [hbL.1 hz, hbR.1 hz]
    obtain ⟨C, ⟨hC, hcl, -⟩, -⟩ := hin z ⟨hzY, hzc⟩
    have hd := hfit hC
    have hfr : z ∈ frontier C.U := by
      obtain ⟨f, hf, -⟩ := hd.2.2.2
      rw [hf.1.1.1.2.1.1.frontier_eq]
      exact ⟨hcl, fun h2 => disjoint_left.1 (gap_sub hC).2 h2 hzr⟩
    refine ⟨C, ⟨hC, ?_⟩, fun B hB => ?_⟩
    · rcases front_cases hd hfr with rfl | rfl | ⟨s', h2⟩
      · exact absurd hd.2.1 hzc
      · exact absurd hd.1 hzc
      · have : s' = s := by_contra fun h3 => hzc (contact_of (across_sub hd (open_sub _ h2)) hz h3)
        exact this ▸ h2
    · -- the same edge
      have h2 : z ∈ (Z.across C s).openTrace := by
        rcases front_cases hd hfr with rfl | rfl | ⟨s', h2⟩
        · exact absurd hd.2.1 hzc
        · exact absurd hd.1 hzc
        · have : s' = s := by_contra fun h3 => hzc (contact_of (across_sub hd (open_sub _ h2)) hz h3)
          exact this ▸ h2
      exact edge_unique hs ho (hfit hB.1) hd hB.2 h2
  · intro C hC B hB hne
    by_contra hn
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hn
    obtain ⟨V, hV, hU⟩ := hC.2.1
    obtain ⟨W, hW, hU'⟩ := hB.2.1
    have hVW : V = W := by
      obtain ⟨z, hz, -, -, rfl⟩ := hV
      obtain ⟨w, hw, -, -, rfl⟩ := hW
      rw [hU] at hx; rw [hU'] at hx'
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨v', hv', e⟩ := hx'
      obtain rfl : v' = v := OnePoint.coe_injective e
      rw [connectedComponentIn_eq hv, connectedComponentIn_eq hv']
    subst hVW
    exact hne ((huniq V hV).unique ⟨hC, hU⟩ ⟨hB, hU'⟩)
  · rintro (_ | _); exacts [hbL, hbR]

/-- A component of the half-plane off the walks is in the band or on a side. -/
theorem beside (h : frontierOrder (Z .left) (Z .right) Y) {z : ℂ} (hz : z ∈ QH) (hn : pt z ∉ ⋃ C ∈ gaps Z, C.U) (hr : pt z ∉ Z.rim) :
    z ∈ rightSideOf (Z .right).finiteTrace ∨ z ∈ leftSideOf (Z .left).finiteTrace := by
  by_contra hc
  push Not at hc
  have hz' : z ∈ QH \ ((Z .right).finiteTrace ∪ (Z .left).finiteTrace) := ⟨hz, fun h1 => hr (h1.elim Or.inr Or.inl)⟩
  obtain ⟨C, ⟨hC, hU⟩, -⟩ := h.2.2.2.2.2.2.1 _ ⟨z, hz', hc.1, hc.2, rfl⟩
  exact hn (mem_biUnion hC (hU ▸ mem_image_of_mem _ (mem_connectedComponentIn hz')))

theorem side_free (h : frontierOrder (Z .left) (Z .right) Y) {z : ℂ}
    (hz : z ∈ rightSideOf (Z .right).finiteTrace ∨ z ∈ leftSideOf (Z .left).finiteTrace) : pt z ∉ (⋃ C ∈ gaps Z, C.U) ∪ Z.rim := by
  have hw := walls h
  rintro (h1 | h1)
  · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
    obtain ⟨V, hV, hU⟩ := hC.2.1
    rw [hU] at h2
    obtain ⟨w, hw', e⟩ := h2
    obtain rfl : w = z := OnePoint.coe_injective e
    rcases hz with hz | hz
    · exact disjoint_left.1 (ExtMillerSheffieldIG1.disjoint_right_of_mem_between hV) hw' hz
    · exact disjoint_left.1 (ExtMillerSheffieldIG1.disjoint_left_of_mem_between hV) hw' hz
  · rcases hz with hz | hz <;> rcases h1 with h1 | h1
    · exact disjoint_left.1 hw.right h1 hz
    · exact hz.1.2 h1
    · exact hz.1.2 h1
    · exact disjoint_left.1 hw.left h1 hz

/-- Near a real point off the walks the half-plane is on a side. -/
theorem real_near (h : frontierOrder (Z .left) (Z .right) Y) {x : ℝ} (hx : realPt x ∉ Z.rim) : ∃ δ > 0,
    (∀ z ∈ ball (x : ℂ) δ, pt z ∉ Z.rim) ∧ ∀ z ∈ ball (x : ℂ) δ ∩ QH,
      z ∈ rightSideOf (Z .right).finiteTrace ∨ z ∈ leftSideOf (Z .left).finiteTrace := by
  obtain ⟨-, -, hhL, hhR, -⟩ := h
  have hc : IsClosed (pt ⁻¹' Z.rim) := ((N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)).preimage OnePoint.continuous_coe
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hc.isOpen_compl (x : ℂ) hx
  refine ⟨δ, hδ, fun z hz => hb hz, fun z hz => ?_⟩
  have hb1 : ∀ c : Curve, c.trace ⊆ Z.rim → ball (x : ℂ) δ ∩ c.finiteTrace = ∅ := fun c hc => by
    rw [← disjoint_iff_inter_eq_empty]; exact disjoint_left.2 fun w hw h1 => hb hw (hc h1)
  have h0 : x ≠ 0 := by
    rintro rfl
    refine hx (Or.inl ?_)
    rw [N7_3Fin.realPt_zero, ← run_zero hhL]; exact run_mem _ mem0
  rcases h0.lt_or_gt with h1 | h1
  · exact Or.inr (GW4BarrierSelf.mem_leftSideOf_of_near h1 (fun h2 => hx (Or.inl h2)) (hb1 _ subset_union_left) hz)
  · exact Or.inl (GW4BarrierSelf.mem_rightSideOf_of_near h1 (fun h2 => hx (Or.inr h2)) (hb1 _ subset_union_right) hz)

/-- **The closed band is closed.** -/
theorem band_closed (h : frontierOrder (Z .left) (Z .right) Y) : IsClosed ((⋃ C ∈ gaps Z, C.U) ∪ Z.rim) := by
  have hh := h
  obtain ⟨-, -, hhL, hhR, -⟩ := hh
  have hrc : IsClosed Z.rim := (N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)
  have hrs : Z.rim ⊆ closure half := union_subset hhL.2.2 hhR.2.2
  have hsub : (⋃ C ∈ gaps Z, C.U) ∪ Z.rim ⊆ closure half :=
    union_subset (iUnion₂_subset fun C hC => (gap_sub hC).1.trans subset_closure) hrs
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  by_cases hpc : p ∈ closure half
  · rcases N5_2Fin.closure_half_cases' hpc with ⟨z, hz, rfl⟩ | rfl | ⟨x, rfl⟩
    · have hs := beside h hz (fun h1 => hp (Or.inl h1)) fun h1 => hp (Or.inr h1)
      have key : ∀ c : Curve, IsOpen (pt '' connectedComponentIn (QH \ c.finiteTrace) z) := fun c =>
        OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.isOpen_H.sdiff (closed_fin c)).connectedComponentIn
      rcases hs with hs | hs
      · refine mem_of_superset ((key (Z .right)).mem_nhds (mem_image_of_mem _ (mem_connectedComponentIn hs.1))) ?_
        rintro _ ⟨w, hw, rfl⟩
        exact side_free h (Or.inl (comp_right hs hw))
      · refine mem_of_superset ((key (Z .left)).mem_nhds (mem_image_of_mem _ (mem_connectedComponentIn hs.1))) ?_
        rintro _ ⟨w, hw, rfl⟩
        exact side_free h (Or.inr (comp_left hs hw))
    · exact absurd (Or.inr (Or.inl (run_one hhL ▸ run_mem _ mem1))) hp
    · obtain ⟨δ, hδ, hb, hs⟩ := real_near h fun h1 => hp (Or.inr h1)
      refine mem_of_superset ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self hδ))) ?_
      rintro _ ⟨w, hw, rfl⟩ h1
      rcases h1 with h1 | h1
      · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
        obtain ⟨v, hv, e⟩ := (gap_sub hC).1 h2
        obtain rfl : v = w := OnePoint.coe_injective e
        exact side_free h (hs _ ⟨hw, hv⟩) (Or.inl h1)
      · exact hb w hw h1
  · exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hpc) (compl_subset_compl.2 hsub)

end IGBlueprint.Lib.N47_2Fin
