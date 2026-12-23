import IGBlueprint.Lib.N72_3FinCon

/-!
# Node 72.3: the three kinds of disks of the joined band

`old_kind`: a disk whose exit is on the old path is an old disk. `new_kind`: a disk whose entrance is not on the old path is the image of a disk of the walls.
`disk_real`: the closure of a disk of the walls has no point on the segment `[-1, 0]`. `basJ`: the joined pair as a base of `ordered_of_times`.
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
open IGBlueprint.Lib.N64_8Fin (Bas)
open IGBlueprint.Lib.N64_5Fin

local notation "I" => unitInterval

theorem finish_join {a b : Curve} (h : a.finish = b.start) : (a.join b).finish = b.finish := by
  rw [WindSwap.join_eq h, N4_3Rep.finish_ofRaw, N7_3Fin.pj_apply]
  norm_num [Curve.finish]

namespace Pair

variable {K : ℝ} {e : Prop} {r r' : Radial} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R Y : Curve} {Z : BankPair} {q n θ : ℝ} {V C D B : Chamber}
  {z w : Sph} (h : Pair K e r r' t E W X R Y Z q V)

section
include h

theorem Z_sub (hB : B ∈ Z.disks) : B ∈ (filled Z q).disks := by rw [h.root.split]; exact mem_insert_of_mem _ hB
theorem Z_half (hB : B ∈ Z.disks) : B.U ⊆ half := h.root.disks B (h.Z_sub hB)

theorem img_closure {U : Set Sph} (hU : U ⊆ half) : closure (E '' U) = E '' closure U := by
  have hc := h.Ec.mono (closure_mono hU)
  exact subset_antisymm (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed) hc.image_closure

/-- **The disks of the walls stay away from the segment.** -/
theorem disk_real {y : ℝ} (hB : B ∈ Z.disks) (hy : y ∈ Icc (-1 : ℝ) 0) : realPt y ∉ closure B.U := fun h1 => by
  have hc : realPt y ∉ Z.contacts := fun h2 =>
    h.z0 (((h.wall_real (s := .left) hy h2.1).trans h.root.endL) ▸ h2.2)
  rcases front_cases hB (show realPt y ∈ frontier B.U from ⟨h1, fun h2 => real_off y (h.Z_half hB (interior_subset h2))⟩) with h2 | h2 | ⟨s, h2⟩
  · exact hc (h2 ▸ hB.2.1)
  · exact hc (h2 ▸ hB.1)
  · obtain ⟨l, hl, u, hu, hlu, e1, e2, e3⟩ := edge_times (h.root.walls s).2.1 hB
    rw [e3] at h2
    obtain ⟨v, hv, ev⟩ := h2
    have hvI : v ∈ I := ⟨hl.1.trans hv.1.le, hv.2.le.trans hu.2⟩
    have h3 := h.wall_real hy (ev ▸ run_mem (Z s) hvI)
    exact (hv.2.trans_le hu.2).ne ((h.root.walls s).2.1 hvI mem1 (ev.trans h3))

theorem V_not : V ∉ Z.disks := fun hB => h.z0 (h.root.enter ▸ hB.1.2)

end

section
variable (hk : Two (whole X Y E) X Y E θ) (hn : AtFoot E W q n)
include h

theorem whole_ends : (whole X Y E).start = pole ∧ (whole X Y E).finish = pt 0 := by
  obtain ⟨a1, a2⟩ := h.Y_ends
  exact ⟨(N64_6Fin.join_start _ _ (h.old.finish.trans a1.symm)).trans h.old.start, (finish_join (h.old.finish.trans a1.symm)).trans a2⟩

include hk hn

theorem whole_in : (whole X Y E).trace ⊆ (join E Z W n).closed := by
  rw [(h.joined hn).2.1]
  refine hk.trace.trans (union_subset (h.X_closed.trans subset_union_right) ((image_mono h.root.cover).trans subset_union_left))

theorem boundsJ : (join E Z W n).bounds (whole X Y E) := by
  obtain ⟨j1, -, j3⟩ := h.joined hn
  obtain ⟨a1, a2⟩ := h.whole_ends
  refine bounds_of j1 j3 (fun h1 => south_out (h.joined_cl hn h1)) (((h.J_facts hn).1 .left).2.1.trans a2.symm) (((h.J_facts hn).1 .left).2.2.trans a1.symm)
    (union_subset (h.J_sub hk hn .left) (h.J_sub hk hn .right)) (h.whole_in hk hn)

theorem basJ : Bas (join E Z W n) (whole X Y E) := by
  obtain ⟨b1, -, -, b4, -, -, -, b8, b9, b10⟩ := h.boundsJ hk hn
  exact ⟨h.bkA hk hn, b1, b8, b9, b10, b4⟩

/-- **A disk whose exit is old is an old disk.** -/
theorem old_kind (hC : C ∈ (join E Z W n).disks) (hX : C.leave ∈ X.trace) : C ∈ W.disks ∧ ft X C.leave ≤ ft X (E (realPt q)) := by
  have hbW : Bk (whole X Y E) W := ⟨fun s => (h.hW.1 s).1, fun s => (h.dnW hk s).back fun z hz => hk.subX (h.bank_X s hz)⟩
  obtain ⟨-, tL, tR⟩ := h.J_facts hn
  have ht : ft X C.leave ≤ ft X (E (realPt q)) := by
    rcases h.con_cases hn hC.2.1 with ⟨w, hw, e1⟩ | ⟨h1, h2⟩
    · exact absurd (e1 ▸ hX) (h.con_offX hw)
    · exact (h.tail_iff hn h1.2).1 h2
  refine ⟨N60_4Fin.disk_same (t := ft (whole X Y E) C.leave) (h.bkA hk hn) hbW (fun s z hzA hz hs => ?_) (fun s z _ hz hs => ?_) hC le_rfl, ht⟩
  · refine h.side_old hn hs ?_
    by_contra hX'
    exact absurd (hz.trans (hk.ft_old hX).2) (not_le.2 (hk.ft_new hzA hX'))
  · cases s
    · rw [tL]; exact Or.inr hs
    · rw [tR]
      exact Or.inr ((h.tail_iff hn hs).2 (((hk.le_old (h.bank_X _ hs) hX).1 hz).trans ht))

omit hk in
/-- A contact off the old path is an image. -/
theorem con_img (hz : z ∈ (join E Z W n).contacts) (hX : z ∉ X.trace) : ∃ w ∈ Z.contacts, E w = z := by
  rcases h.con_cases hn hz with h1 | ⟨h1, -⟩
  exacts [h1, absurd (h.bank_X _ h1.1) hX]

/-- **A disk whose entrance is new is an image.** -/
theorem new_kind (hC : C ∈ (join E Z W n).disks) (hX : C.enter ∉ X.trace) : ∃ B ∈ Z.disks, C = B.image E := by
  have hb := h.bkA hk hn
  have hlt := hb.lt hC
  obtain ⟨a, ha, ea⟩ := h.con_img hn hC.1 hX
  obtain ⟨l, hl, u, hu, hlu, e1, e2, e3⟩ := edge_times (((h.J_facts hn).1 .left).1) hC
  have hz : (join E Z W n .left).run ((l + u) / 2) ∈ ((join E Z W n).across C .left).openTrace := by
    rw [e3]; exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  set z := (join E Z W n .left).run ((l + u) / 2) with hzd
  obtain ⟨z1, z2, z3⟩ := (hb.mem_edge hC).1 hz
  have he := hk.ft_new (hb.sub hC.1.1) hX
  have hzX : z ∉ X.trace := fun h1 => absurd (hk.ft_old h1).2 (not_le.2 (he.trans z2))
  obtain ⟨w, hw, ew⟩ := h.side_new hn z1 hzX
  have hzc : z ∉ (join E Z W n).contacts := fun h1 => absurd z3 (not_lt.2 (hb.free hC h1 z2))
  have hwc : w ∉ Z.contacts := fun h1 => hzc (ew ▸ h.con_new hn h1)
  have hwf : w ∉ (filled Z q).contacts := fun h1 => by
    have h2 := h1.2
    rw [h.fr_trace] at h2
    rcases h2 with h2 | ⟨y, hy, ey⟩
    · exact hwc ⟨hw, h2⟩
    · have h3 := h.wall_real (s := .left) ⟨h.q1.le.trans hy.1, hy.2⟩ (ey ▸ hw)
      rw [ey, h.root.endL] at h3
      refine hzX ?_
      rw [← ew, h3, ← h.W0 .left]
      exact h.bank_X _ (run_mem _ mem0)
  obtain ⟨v, hv, ev⟩ := hw
  obtain ⟨B, hB, h4⟩ := h.root.weak.edge .left v hv (by rw [show (filled Z q .left).run v = w from ev]; exact hwf)
  rw [show (filled Z q .left).run v = w from ev] at h4
  rw [h.root.split] at hB
  rcases hB with rfl | hB
  · exfalso
    have hbz := h.bkZ
    obtain ⟨l', hl', f1, f2⟩ := h.V_edge .left
    rw [f2] at h4
    obtain ⟨v', hv', ev'⟩ := h4
    have hv'I : v' ∈ I := ⟨hl'.1.trans hv'.1.le, hv'.2.le⟩
    have h5 : ft Y w ≤ ft Y B.leave := by
      rw [← hbz.prec (s := .left) h.V_leave.1 (ev ▸ run_mem _ hv), ← ev', ← f1]
      exact (prec_iff (h.root.walls .left).2.1 ⟨hl'.1, hl'.2.le⟩ hv'I).2 hv'.1.le
    have hwY := h.wall_Y .left (ev ▸ run_mem _ hv)
    have h6 := (hk.lt_new (h.wall_Y .left ha.1) hwY (ea ▸ hX) (ew ▸ hzX)).1 (by rw [ea, ew]; exact z2)
    exact absurd (h.V_free ha) (not_le.2 (h6.trans_le h5))
  · refine ⟨B, hB, (h.basJ hk hn).uniq hC (h.img_disk hk hn hB) hzc ?_ ?_⟩
    · exact (N64_8Fin.across_front hC .left (image_mono Ioo_subset_Icc_self hz)).1
    · have h5 := (N64_8Fin.across_front (h.Z_sub hB) .left (image_mono Ioo_subset_Icc_self h4)).1
      show z ∈ closure (E '' B.U)
      rw [h.img_closure (h.Z_half hB), ← ew]
      exact mem_image_of_mem _ h5

end

end Pair

end IGBlueprint.Lib.N72_3Fin
