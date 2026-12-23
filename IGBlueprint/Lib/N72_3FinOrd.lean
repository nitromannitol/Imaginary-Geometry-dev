import IGBlueprint.Lib.N72_3FinKnd

/-!
# Node 72.3: the whole path fills the joined band in order

`orderedJ`: the joined pair is `ordered` by the whole path; `enclosesJ`: it encloses the whole path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem first_run disk_closed edge_times edge_free prec_iff disk_ne contact_on front_cases)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim band_closed south_out)
open IGBlueprint.Lib.N60_4Fin (ft Bk ft_inj ft_mem)
open IGBlueprint.Lib.N64_8Fin (Bas once_of times_in)
open IGBlueprint.Lib.N64_5Fin

local notation "I" => unitInterval

namespace Pair

variable {K : ℝ} {e : Prop} {r r' : Radial} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R Y : Curve} {Z : BankPair} {q n θ s v : ℝ} {V C D B : Chamber}
  {z w : Sph} (h : Pair K e r r' t E W X R Y Z q V)

section
include h

theorem Y_cl (hw : w ∈ Y.trace) : w ∈ closure half := h.root.sub hw

/-- A point of the new path on the old band is on the image of the segment from the foot to the root. -/
theorem new_old (hw : w ∈ Y.trace) (hW : E w ∈ W.closed) : ∃ y ∈ Icc q 0, w = realPt y := by
  obtain ⟨y, hy, rfl⟩ := h.common (h.Y_cl hw) hW
  exact ⟨y, h.closed_real hy (h.root.cover hw), rfl⟩

theorem seg_V {y : ℝ} (hy : y ∈ Icc q 0) : realPt y ∈ closure V.U := frontier_subset_closure (h.root.base ⟨y, hy, rfl⟩)

theorem corner_W (hC : C ∈ W.disks) (hz : z ∈ closure C.U) (hc : z ∈ W.contacts) : z = C.leave ∨ z = C.enter := (Bas.of_ordered h.hW).corner hC hz hc

/-- A point of the band from the root which is not a contact of the walls is in the closure of a disk. -/
theorem root_disk (hw : w ∈ (filled Z q).closed) (hc : w ∉ Z.contacts) : ∃ B ∈ insert V Z.disks, w ∈ closure B.U := by
  rcases hw with h1 | h1
  · obtain ⟨B, hB, h2⟩ := mem_iUnion₂.1 h1
    exact ⟨B, h.root.split ▸ hB, subset_closure h2⟩
  · obtain ⟨s, h2⟩ : ∃ s, w ∈ (filled Z q s).trace := h1.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    by_cases h3 : w ∈ realPt '' Icc q 0
    · obtain ⟨y, hy, rfl⟩ := h3
      exact ⟨V, mem_insert _ _, h.seg_V hy⟩
    have h4 : w ∉ (filled Z q).contacts := fun h5 => by
      have h6 := h5.2
      rw [h.fr_trace] at h6
      exact h6.elim (fun h7 => hc ⟨h5.1, h7⟩) h3
    obtain ⟨v, hv, rfl⟩ := h2
    obtain ⟨B, hB, h5⟩ := h.root.weak.edge s v hv h4
    exact ⟨B, h.root.split ▸ hB, (N64_8Fin.across_front hB s (image_mono Ioo_subset_Icc_self h5)).1⟩

end

section
variable (hk : Two (whole X Y E) X Y E θ) (hn : AtFoot E W q n)

/-- The points of the segment are visited by the old path not before the foot. -/
theorem seg_time (h : Pair K e r r' t E W X R Y Z q V) (hn : AtFoot E W q n) {y : ℝ} (hy : y ∈ Icc q 0) :
    E (realPt y) ∈ (W .right).trace ∧ ft X (E (realPt q)) ≤ ft X (E (realPt y)) := by
  have h1 : E (realPt y) ∈ (W .right).run '' Icc 0 n := by rw [hn.img]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨u, hu, eu⟩ := h1
  have huI : u ∈ I := ⟨hu.1, hu.2.trans (nI hn).2⟩
  have h2 : E (realPt y) ∈ (W .right).trace := eu ▸ run_mem _ huI
  refine ⟨h2, ?_⟩
  rw [← h.bkW.prec h2 (AtFoot.on hn), ← eu, ← hn.run]
  exact (prec_iff (h.hW.1 .right).1 huI (nI hn)).2 hu.2

theorem seg_tail (h : Pair K e r r' t E W X R Y Z q V) (hn : AtFoot E W q n) {y : ℝ} (hy : y ∈ Icc q 0) (ht : E (realPt y) ∈ (W .right).run '' Icc n 1) :
    y = q := by
  obtain ⟨h1, h2⟩ := h.seg_time hn hy
  have h3 := (h.tail_iff hn h1).1 ht
  exact real_inj (h.old.inj (real_cl _) (real_cl _) (ft_inj (h.bank_X _ h1) (h.bank_X _ (AtFoot.on hn)) (le_antisymm h3 h2)))

include h hk hn

/-- **Each contact is visited once.** -/
theorem onceJ (hs : s ∈ I) (hc : (whole X Y E).run s ∈ (join E Z W n).contacts) : s = ft (whole X Y E) ((whole X Y E).run s) := by
  refine le_antisymm ?_ (ft_le hs)
  rcases le_total s θ with h1 | h1
  · obtain ⟨v, hv, ev, hi⟩ := hk.old_time ⟨hs.1, h1⟩
    have hX : (whole X Y E).run s ∈ X.trace := ev ▸ run_mem _ hv
    rcases h.con_cases hn hc with ⟨w, hw, e1⟩ | ⟨h2, -⟩
    · exact absurd (e1 ▸ hX) (h.con_offX hw)
    · rw [(hi _ hX).2, ev]
      exact (once_of h.hW hv (ev ▸ h2)).le
  · obtain ⟨v, hv, ev, hi⟩ := hk.new_time ⟨h1, hs.2⟩
    have hY := run_mem Y hv
    rcases h.con_cases hn hc with ⟨w, hw, e1⟩ | ⟨h2, h3⟩
    · have e2 := h.old.inj (h.wall_cl _ hw.1) (h.Y_cl hY) (e1.trans ev)
      rw [e2] at hw
      rw [ev, (hi _ hY (h.con_offX hw)).2]
      exact (h.root.once v hv hw).le
    · exfalso
      rw [ev] at h2 h3
      obtain ⟨y, hy, e2⟩ := h.new_old hY (bank_closed h2.1)
      rw [e2] at h2 h3
      rw [h.seg_tail hn hy h3] at h2
      exact h.foot h2.1

/-- **The visits of the closure of a disk are between its entrance and its exit.** -/
theorem intervalJ (hC : C ∈ (join E Z W n).disks) (hs : s ∈ I) (hc : (whole X Y E).run s ∉ (join E Z W n).contacts)
    (hz : (whole X Y E).run s ∈ closure C.U) : s ∈ Icc (ft (whole X Y E) C.enter) (ft (whole X Y E) C.leave) := by
  have hb := h.bkA hk hn
  have hB := h.basJ hk hn
  have hlt := hb.lt hC
  have ne1 : (whole X Y E).run s ≠ C.leave := fun e1 => hc (e1 ▸ hC.2.1)
  have ne2 : (whole X Y E).run s ≠ C.enter := fun e1 => hc (e1 ▸ hC.1)
  by_cases hl : C.leave ∈ X.trace
  · -- an old disk
    obtain ⟨hCW, ht⟩ := h.old_kind hk hn hC hl
    have he := h.bank_X _ hCW.1.1
    have hcW : (whole X Y E).run s ∉ W.contacts := fun h1 => (h.corner_W hCW hz h1).elim ne1 ne2
    rcases le_total s θ with h1 | h1
    · obtain ⟨v, hv, ev, hi⟩ := hk.old_time ⟨hs.1, h1⟩
      rw [ev] at hz hcW
      have h2 := times_in h.hW hCW hv hcW hz
      exact ⟨(hi _ he).1.2 h2.1, (hi _ hl).2.2 h2.2⟩
    · exfalso
      obtain ⟨v, hv, ev, -⟩ := hk.new_time ⟨h1, hs.2⟩
      rw [ev] at hz hcW ne1 ne2
      have hcl : E (Y.run v) ∈ W.closed := disk_closed hCW hz
      obtain ⟨y, hy, e2⟩ := h.new_old (run_mem Y hv) hcl
      rw [e2] at hz hcW ne1 ne2
      obtain ⟨h2, h3⟩ := h.seg_time hn hy
      rcases (Bas.of_ordered h.hW).cases hCW hz with h4 | h4 | h4 | ⟨s', -, -, h5⟩
      · exact disjoint_left.1 ((Bas.of_ordered h.hW).clean hCW) h4 (rim_of h2)
      · exact ne1 h4
      · exact ne2 h4
      · exact absurd h5 (not_lt.2 (ht.trans h3))
  by_cases he : C.enter ∈ X.trace
  · -- the joined disk
    have hlY := hk.ft_new (hb.sub hC.2.1.1) hl
    have heX := hk.ft_old he
    have hec : C.enter ∈ W.contacts ∧ ft X C.enter ≤ ft X (E (realPt q)) := by
      rcases h.con_cases hn hC.1 with ⟨w, hw, e1⟩ | ⟨h1, h2⟩
      · exact absurd (e1 ▸ he) (h.con_offX hw)
      · exact ⟨h1, (h.tail_iff hn h1.2).1 h2⟩
    rcases le_total s θ with h1 | h1
    · refine ⟨?_, h1.trans hlY.le⟩
      obtain ⟨v, hv, ev, hi⟩ := hk.old_time ⟨hs.1, h1⟩
      rw [(hi _ he).1]
      by_contra h2
      push Not at h2
      have hvX := run_mem X hv
      by_cases hcW : X.run v ∈ W.contacts
      · have h3 : ¬ ft X (X.run v) ≤ ft X (E (realPt q)) := fun h4 => hc (ev ▸ h.con_old hn hcW.1 ((h.tail_iff hn hcW.2).2 h4))
        rw [← once_of h.hW hv hcW] at h3
        exact h3 (h2.le.trans hec.2)
      · obtain ⟨D, hD, h3⟩ := (Bas.of_ordered h.hW).exists_disk (h.X_closed hvX) hcW
        have h4 := times_in h.hW hD hv hcW h3
        have h5 := h.bkW.free hD hec.1 (lt_of_le_of_lt (show ft X D.enter ≤ v from h4.1) h2)
        have h6 := h.old_disk hk hn hD (h5.trans hec.2)
        have h7 := hB.uniq h6 hC hc (ev ▸ h3) hz
        exact hl (h7 ▸ h.bank_X _ hD.2.1.1)
    · refine ⟨heX.2.trans h1, ?_⟩
      obtain ⟨v, hv, ev, hi⟩ := hk.new_time ⟨h1, hs.2⟩
      obtain ⟨w, hw, ew⟩ := h.con_img hn hC.2.1 hl
      have hY := run_mem Y hv
      rw [← ew, (hi _ (h.wall_Y .left hw.1) (h.con_offX hw)).2]
      have hcZ : Y.run v ∉ Z.contacts := fun h2 => hc (ev ▸ h.con_new hn h2)
      obtain ⟨B, hBm, h3⟩ := h.root_disk (h.root.cover hY) hcZ
      rcases hBm with rfl | hBm
      · exact (h.root.inV v hv hcZ h3).trans (h.V_free hw)
      · exfalso
        have h4 : (whole X Y E).run s ∈ closure (B.image E).U := by
          show _ ∈ closure (E '' B.U)
          rw [h.img_closure (h.Z_half hBm), ev]; exact mem_image_of_mem _ h3
        have h5 := hB.uniq hC (h.img_disk hk hn hBm) hc hz h4
        rw [h5] at he
        exact h.con_offX hBm.1 he
  · -- an image
    obtain ⟨B, hBm, rfl⟩ := h.new_kind hk hn hC he
    have hz' : (whole X Y E).run s ∈ E '' closure B.U := by rw [← h.img_closure (h.Z_half hBm)]; exact hz
    obtain ⟨w, hw, ew⟩ := hz'
    have hwc := closure_mono (h.Z_half hBm) hw
    rcases le_total s θ with h1 | h1
    · exfalso
      obtain ⟨v, hv, ev, -⟩ := hk.old_time ⟨hs.1, h1⟩
      obtain ⟨y, hy, rfl⟩ := h.common hwc (by rw [ew, ev]; exact h.X_closed (run_mem _ hv))
      exact h.disk_real hBm hy hw
    · obtain ⟨v, hv, ev, hi⟩ := hk.new_time ⟨h1, hs.2⟩
      have e2 := h.old.inj hwc (h.Y_cl (run_mem Y hv)) (ew.trans ev)
      rw [e2] at hw
      have h2 := h.root.inC B hBm v hv (fun h2 => hc (ev ▸ h.con_new hn h2)) hw
      exact ⟨(hi _ (h.wall_Y .left hBm.1.1) he).1.2 h2.1, (hi _ (h.wall_Y .left hBm.2.1.1) hl).2.2 h2.2⟩

/-- **The joined band is ordered by the whole path.** -/
theorem orderedJ : (join E Z W n).ordered (whole X Y E) := by
  obtain ⟨-, -, -, -, b5, -⟩ := h.boundsJ hk hn
  exact N64_8Fin.ordered_of_times (h.basJ hk hn) b5 (h.whole_in hk hn) (fun s hs hc => h.onceJ hk hn hs hc) fun C hC s hs hc hz => h.intervalJ hk hn hC hs hc hz

theorem enclosesJ : (join E Z W n).encloses (whole X Y E) := by
  obtain ⟨-, -, b3, -⟩ := h.boundsJ hk hn
  refine ⟨h.orderedJ hk hn, b3, h.joined_cl hn, fun C hC => ?_⟩
  exact N57_2Fin.open_half (N57_2Fin.disk_open hC) fun z hz => h.joined_cl hn (Or.inl (mem_iUnion₂.2 ⟨C, hC, hz⟩))

end

end Pair

end IGBlueprint.Lib.N72_3Fin
