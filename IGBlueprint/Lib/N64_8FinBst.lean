import IGBlueprint.Lib.N64_8FinBsa

/-!
# Node 64.8: the joined band is ordered by the whole path

`band_once`: the whole path visits a contact of the joined band once. `band_inter`: it visits the other points of the closure of a disk between the
entrance and the exit of the disk. `bandStep`: the step `BandStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 first_run contact_on contact_of pre_of_ordered)
open IGBlueprint.Lib.N60_4Fin (ft Bk ft_inj ft_mem)
open IGBlueprint.Lib.N64_6Fin (Base Pts Clk Mb Nb)
open IGBlueprint.Fusion (Y q Z newPart)
open IGBlueprint.Fusion (intrinsic inclusion old oldBanks p y retained changed back betweenJoins)
open IGBlueprint.BankPair (bounds)

local notation "I" => unitInterval

variable {d : Fusion} {θ m r s : ℝ} {z w : Sph} {C : Chamber}

theorem disk_closure {Z : BankPair} (hC : C ∈ Z.disks) : closure C.U ⊆ Z.closed :=
  closure_minimal (fun _ hz => Or.inl (mem_iUnion₂.2 ⟨C, hC, hz⟩)) (N57_2Fin.band_closed Z)

section
variable (h : Base d) (hp : Pts d m r) (hk : Clk d θ)
include h hp hk

theorem joined_bas : Bas (N64_6Fin.joined d) (N64_6Fin.X d) := by
  obtain ⟨b1, -, -, b4, -, -, -, b8, b9, b10⟩ := h.glue.2.2.2.2.2.2.2.1
  exact ⟨N64_6Fin.joined_bk h hp hk, b1, b8, b9, b10, b4⟩

omit hp in
theorem path_closed : (N64_6Fin.X d).trace ⊆ (N64_6Fin.joined d).closed := by
  rw [h.glue.2.2.2.2.2.2.2.2.2.2.1]
  rintro _ ⟨s, hs, rfl⟩
  rcases le_or_gt s θ with h1 | h1
  · obtain ⟨v, hv, e, -⟩ := old_time hk ⟨hs.1, h1⟩
    rw [e]; exact Or.inr (h.old_closed (run_mem _ hv))
  · obtain ⟨v, hv, e, -⟩ := new_time h hk ⟨h1.le, hs.2⟩
    rw [e]; exact Or.inl (h.glue.2.2.2.2.2.2.2.2.2.2.2 (mem_image_of_mem _ (N47_2Fin.trace_closed (pre_of_ordered h.inn.1) (run_mem _ hv))))

/-- **A contact is visited once.** -/
theorem band_once (hs : s ∈ I) (hz : (N64_6Fin.X d).run s ∈ (N64_6Fin.joined d).contacts) : s = ft (N64_6Fin.X d) ((N64_6Fin.X d).run s) := by
  have M := N64_6Fin.exists_mid h hp hk
  have hle := ft_run (X := N64_6Fin.X d) hs
  rcases M.cases _ hz with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · have hθ : θ < s := M.pTime.trans_le (c1.trans hle)
    have hzo : (N64_6Fin.X d).run s ∉ (old d).trace := fun ho => absurd (M.pTime.trans_le c1) (not_lt.2 (hk.ft_old ho).2)
    obtain ⟨w, hw, ew, -⟩ := N64_6Fin.con_new h hp hz hzo
    obtain ⟨v, hv, e, ht⟩ := new_time h hk ⟨hθ.le, hs.2⟩
    have hwY := (N64_6Fin.inner_bk h).sub hw.1
    have e1 : (Y d).run v = w := h.incl_inj (h.Y_cl (run_mem _ hv)) (h.Y_cl hwY) (e.symm.trans ew.symm)
    have e2 := once_of h.inn.1 hv (by rw [e1]; exact hw)
    rw [e1] at e2
    have h1 := ht w hwY (by rw [ew]; exact hzo)
    rw [ew] at h1
    exact le_antisymm (h1.2.2 e2.le) hle
  · have hzO : (N64_6Fin.X d).run s ∈ (oldBanks d).contacts := contact_of (Pts.ret_old h hp c2.1) c2.2 (N64_6Fin.side_ne d)
    rcases le_or_gt s θ with hθ | hθ
    · obtain ⟨v, hv, e, ht⟩ := old_time hk ⟨hs.1, hθ⟩
      have e2 := once_of h.oldShape.2.1.1 hv (by rw [← e]; exact hzO)
      rw [← e] at e2
      exact le_antisymm ((ht _ (h.old_sub _ hzO.1)).2.2 e2.le) hle
    · obtain ⟨v, hv, e, -⟩ := new_time h hk ⟨hθ.le, hs.2⟩
      have hb := in_back h (h.old_closed (h.old_sub _ hzO.1)) ⟨_, N47_2Fin.trace_closed (pre_of_ordered h.inn.1) (run_mem _ hv), e.symm⟩
      have := N64_6Fin.back_ret h hb c2.1
      exact absurd (this ▸ c2.2) h.foot

/-- **The other points of the closure of a disk are visited between the entrance and the exit.** -/
theorem band_inter (hC : C ∈ (N64_6Fin.joined d).disks) (hs : s ∈ I) (hc : (N64_6Fin.X d).run s ∉ (N64_6Fin.joined d).contacts)
    (hz : (N64_6Fin.X d).run s ∈ closure C.U) : s ∈ C.interval (N64_6Fin.X d) := by
  have M := N64_6Fin.exists_mid h hp hk
  have O := N64_6Fin.old_bk h hk
  have J := N64_6Fin.inner_bk h
  have BJ := joined_bas h hp hk
  have BO := Bas.of_ordered h.oldShape.2.1.1
  have BI := Bas.of_ordered h.inn.1
  have hle := ft_run (X := N64_6Fin.X d) hs
  have hYc := N47_2Fin.trace_closed (pre_of_ordered h.inn.1)
  rcases le_or_gt (ft (N64_6Fin.X d) C.leave) (ft (N64_6Fin.X d) (q d)) with k | k
  · -- an old disk
    obtain ⟨o1, -, -⟩ := N64_6Fin.early_kind h hp hk hC k
    rcases le_or_gt s θ with hθ | hθ
    · obtain ⟨v, hv, e, ht⟩ := old_time hk ⟨hs.1, hθ⟩
      have hcO : (N64_6Fin.X d).run s ∉ (oldBanks d).contacts := fun hcc =>
        (BO.corner o1 hz hcc).elim (fun e => hc (by rw [e]; exact hC.2.1)) fun e => hc (by rw [e]; exact hC.1)
      have h1 := times_in h.oldShape.2.1.1 o1 hv (by rw [← e]; exact hcO) (by rw [← e]; exact hz)
      exact ⟨(ht _ (h.old_sub .left o1.1.1)).1.2 h1.1, (ht _ (h.old_sub .left o1.2.1.1)).2.2 h1.2⟩
    · exfalso
      obtain ⟨v, hv, e, -⟩ := new_time h hk ⟨hθ.le, hs.2⟩
      have hb := in_back h (disk_closure o1 hz) ⟨_, hYc (run_mem _ hv), e.symm⟩
      have h1 := late_back h hp hk hb
      have hr : (N64_6Fin.X d).run s ∈ (oldBanks d).rim := by
        have := back_side h hb
        cases hS : Fusion.side d <;> rw [hS] at this
        exacts [Or.inl this, Or.inr this]
      rcases BJ.cases hC hz with h2 | h2 | h2 | ⟨_, -, -, h2⟩
      · exact disjoint_left.1 (BO.clean o1) h2 hr
      · exact hc (by rw [h2]; exact hC.2.1)
      · exact hc (by rw [h2]; exact hC.1)
      · exact lt_irrefl _ ((h1.trans_lt h2).trans_le k)
  rcases le_or_gt (ft (N64_6Fin.X d) (p d)) (ft (N64_6Fin.X d) C.enter) with k2 | k2
  · -- an intrinsic disk
    have hlt := BJ.bk.lt hC
    obtain ⟨B, hB, rfl, -⟩ := N64_6Fin.late_kind h hp hk hC k2
    have hBh : closure B.U ⊆ closure half := closure_mono (h.inn.2.2.2 B hB)
    obtain ⟨x, hx, ex⟩ : (N64_6Fin.X d).run s ∈ inclusion d '' closure B.U :=
      closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (h.incl_cont.mono hBh)).isClosed hz
    rcases le_or_gt s θ with hθ | hθ
    · exfalso
      obtain ⟨v, hv, e, -⟩ := old_time hk ⟨hs.1, hθ⟩
      have ho : (N64_6Fin.X d).run s ∈ (old d).trace := by rw [e]; exact run_mem _ hv
      have hb := in_back h (h.old_closed ho) ⟨x, disk_closure hB hx, ex⟩
      obtain ⟨x', hx', ex'⟩ := back_front h hb
      have hn : (N64_6Fin.X d).run s ∉ (B.image (inclusion d)).U := by
        rintro ⟨x₂, hx₂, e₂⟩
        have h3 := h.inn.2.2.2 B hB hx₂
        have h4 : x₂ = x' := h.incl_inj (subset_closure h3) (N64_6Fin.front_cl hx') (e₂.trans ex'.symm)
        rw [N1_1.isOpen_half.frontier_eq] at hx'
        exact hx'.2 (h4 ▸ h3)
      have h3 := (BJ.range hC hz hn).1
      exact absurd (M.pTime.trans_le (k2.trans h3)) (not_lt.2 (hk.ft_old ho).2)
    · obtain ⟨v, hv, e, ht⟩ := new_time h hk ⟨hθ.le, hs.2⟩
      have e1 : (Y d).run v = x := h.incl_inj (h.Y_cl (run_mem _ hv)) (hBh hx) (e.symm.trans ex.symm)
      have off : ∀ {z}, ft (N64_6Fin.X d) (p d) ≤ ft (N64_6Fin.X d) z → z ∉ (old d).trace := fun h1 h2 =>
        absurd (M.pTime.trans_le h1) (not_lt.2 (hk.ft_old h2).2)
      have hcI : (Y d).run v ∉ (intrinsic d).contacts := fun hcc => by
        rw [e1] at hcc
        rcases BI.corner hB hx hcc with e2 | e2
        · exact hc (by rw [← ex, e2]; exact hC.2.1)
        · exact hc (by rw [← ex, e2]; exact hC.1)
      have h1 := times_in h.inn.1 hB hv hcI (by rw [e1]; exact hx)
      exact ⟨(ht _ (J.sub hB.1.1) (off k2)).1.2 h1.1, (ht _ (J.sub hB.2.1.1) (off (k2.trans hlt.le))).2.2 h1.2⟩
  · -- the joining disk
    have hJ : betweenJoins d C := by
      refine N64_6Fin.q_disk h hp hk hC ?_ k
      rcases M.cases _ hC.1 with h3 | h3
      · exact absurd h3.1 (not_le.2 k2)
      · exact h3.1.trans_lt M.yTime
    have hoff := N64_6Fin.offStep d h C hJ
    show ft (N64_6Fin.X d) C.enter ≤ s ∧ s ≤ ft (N64_6Fin.X d) C.leave
    rw [hJ.2.1, hJ.2.2]
    constructor
    · by_contra hlt
      have hlt := not_le.1 hlt
      have hq : s ≤ ft (N64_6Fin.X d) (q d) := (hlt.trans M.yTime).le
      obtain ⟨v, hv, e, ht⟩ := old_time hk ⟨hs.1, hq.trans M.qTime⟩
      have hcO : (N64_6Fin.X d).run s ∉ (oldBanks d).contacts := fun hcc =>
        hc ⟨old_joined h hp hk hcc.1 (hle.trans hq), old_joined h hp hk hcc.2 (hle.trans hq)⟩
      obtain ⟨D, hD, d1⟩ := BO.exists_disk (h.old_closed (by rw [e]; exact run_mem _ hv)) hcO
      have h1 := times_in h.oldShape.2.1.1 hD hv (by rw [← e]; exact hcO) (by rw [← e]; exact d1)
      have t1 := (ht _ (h.old_sub .left hD.1.1)).1.2 h1.1
      have yO : y d ∈ (oldBanks d).contacts := contact_of (Pts.ret_old h hp M.yIn.1) M.yIn.2 (N64_6Fin.side_ne d)
      have t2 := O.free hD yO (t1.trans_lt hlt)
      have e2 := BJ.uniq hC (old_disk h hp hk hD (t2.trans M.yTime.le)) hc hz d1
      exact hoff.1 (e2 ▸ hD)
    · by_contra hlt
      have hlt := not_le.1 hlt
      obtain ⟨v, hv, e, ht⟩ := new_time h hk ⟨(M.pTime.trans hlt).le, hs.2⟩
      obtain ⟨p', hp', ep, tp⟩ := N64_6Fin.con_new h hp M.pCon M.pOld
      have hpY := J.sub hp'.1
      have hpo : inclusion d p' ∉ (old d).trace := by rw [ep]; exact M.pOld
      have t0 : ft (Y d) p' < v := by
        by_contra h1
        have := (ht p' hpY hpo).2.2 (not_lt.1 h1)
        rw [ep] at this
        exact absurd hlt (not_lt.2 this)
      have hcI : (Y d).run v ∉ (intrinsic d).contacts := fun hcc => by
        have e2 := once_of h.inn.1 hv hcc
        refine hc ?_
        rw [e]
        exact N64_6Fin.new_con h hp hcc (tp.trans (t0.le.trans e2.le))
      obtain ⟨D, hD, d1⟩ := BI.exists_disk (hYc (run_mem _ hv)) hcI
      have h1 := times_in h.inn.1 hD hv hcI d1
      have t1 : ft (Y d) p' ≤ ft (Y d) D.enter := by
        by_contra h2
        exact absurd (J.free hD hp' (not_le.1 h2)) (not_le.2 (t0.trans_le h1.2))
      have o1 := inner_off h hp hpY hpo hD.1 t1
      have o2 := inner_off h hp hpY hpo hD.2.1 (t1.trans (J.lt hD).le)
      have hI := N64_6Fin.img_disk h hp hk hD (tp.trans t1) o1 o2
      have hDh : closure D.U ⊆ closure half := closure_mono (h.inn.2.2.2 D hD)
      have h3 : (N64_6Fin.X d).run s ∈ closure (D.image (inclusion d)).U := by
        rw [e]; exact (h.incl_cont.mono hDh).image_closure (mem_image_of_mem _ d1)
      exact hoff.2 D hD (BJ.uniq hC hI hc hz h3)

end

/-- **The joined band is ordered by the whole path.** -/
theorem bandStep : BandStep := by
  intro d h
  obtain ⟨m, r, hp⟩ := N64_6Fin.exists_pts h
  obtain ⟨θ, hk⟩ := N64_6Fin.exists_clk h
  exact ordered_of_times (joined_bas h hp hk) h.glue.2.2.2.2.2.2.2.1.2.2.2.2.1 (path_closed h hk) (fun _ hs => band_once h hp hk hs)
    fun _ hC _ hs => band_inter h hp hk hC hs

end IGBlueprint.Lib.N64_8Fin
