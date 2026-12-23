import IGBlueprint.Lib.N66_1FinTms
import IGBlueprint.Lib.N57_2FinHol
import IGBlueprint.Lib.N54_1FinHit

/-!
# Node 66.1: the glued banks are ordered (deterministic, end)

`joined_ordered`, `joined_encloses`: the glued banks are ordered and enclose the lift.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (first_run run_mem front_cases across_sub open_sub walk_closed disk_ne prec_iff contact_on contact_of pre_of_ordered trace_closed front_rim disk_closed)
open IGBlueprint.Lib.N60_4Fin (ft ft_mem ft_inj Bk disk_same)
open IGBlueprint.Fusion (old rPlus Γ oldBanks)
open IGBlueprint.Fusion (intrinsic)
open IGBlueprint.Lib.N64_6Fin (Base Clk Pts Mid Mb)
open IGBlueprint.Fusion (Y newPart ahead T q)
open IGBlueprint.Fusion (X inclusion retained back lap p y betweenJoins)

local notation "I" => unitInterval

variable {d : Fusion} {θ m r : ℝ} {z : Sph}

section
variable (h : Base d) (hp : Pts d m r) (hk : Clk d θ)
include h hp hk

/-- The last contact before the joint, in the intrinsic cover. -/
theorem exists_p : ∃ w ∈ (intrinsic d).contacts, inclusion d w = p d ∧ ft (Y d) ((Mb d).run m) ≤ ft (Y d) w ∧ 0 < ft (Y d) w := by
  have M := N64_6Fin.exists_mid h hp hk
  obtain ⟨w, w1, w2, w3⟩ := N64_6Fin.con_new h hp M.pCon M.pOld
  refine ⟨w, w1, w2, w3, lt_of_le_of_ne (ft_mem _ _).1 fun e => M.pOld ?_⟩
  have : w = pole := by
    rw [← first_run ((ord_bk h.inn.1).sub w1.1), show (Y d).firstTime {w} = 0 from e.symm]; exact h.start
  rw [← w2, this, h.incl_pole]; exact h.Z_old h.plus_Z

/-- Later intrinsic contacts are off the old path. -/
theorem inner_off {w x : Sph} (hw0 : 0 < ft (Y d) w) (hx : x ∈ (intrinsic d).contacts) (hle : ft (Y d) w ≤ ft (Y d) x) :
    inclusion d x ∉ (old d).trace := fun ho => by
  have := Pts.opp_off h hp (z := inclusion d x) (by rw [Pts.opp_trace h hp]; exact ⟨x, contact_on _ hx, rfl⟩) ho
  rw [← h.incl_pole] at this
  have e := h.incl_inj (h.bank_cl _ hx.1) N17_2Chart.pole_mem this
  have e1 : ft (Y d) x ≤ 0 := by rw [e, ← h.start]; exact N4_1.firstTime_le N47_2Fin.mem0 rfl
  linarith

/-- The image of the closure of a disk. -/
theorem clos_img {B : Chamber} (hB : B ∈ (intrinsic d).disks) : closure (B.image (inclusion d)).U = inclusion d '' closure B.U := by
  have hs : closure B.U ⊆ closure half := (disk_closed hB).trans h.inn.2.2.1
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) ((h.incl_cont.mono hs).image_closure)
  exact (isClosed_closure.isCompact.image_of_continuousOn (h.incl_cont.mono hs)).isClosed

/-- **All visits of a point of a disk are during its passage.** -/
theorem disk_times {C : Chamber} (hC : C ∈ (N64_6Fin.joined d).disks) (hz : z ∈ closure C.U) (hn : z ∉ (N64_6Fin.joined d).contacts) {t : ℝ} (ht : t ∈ (X d).times z) :
    ft (X d) C.enter ≤ t ∧ t ≤ ft (X d) C.leave := by
  have M := N64_6Fin.exists_mid h hp hk
  have oldO := h.oldShape.2.1.1
  have K := N64_6Fin.joined_bk h hp hk
  have hOb := N64_6Fin.old_bk h hk
  have hb : N64_6Fin.bounds (N64_6Fin.joined d) (X d) := h.glue.2.2.2.2.2.2.2.1
  obtain ⟨p', p1, p2, p3, p4⟩ := exists_p h hp hk
  have hpY := (ord_bk h.inn.1).sub p1.1
  have hyO : y d ∈ (oldBanks d).contacts := contact_of (Pts.ret_old h hp M.yIn.1) M.yIn.2 (N64_6Fin.side_ne d)
  have hyo : y d ∈ (old d).trace := h.old_sub _ hyO.1
  have hyq : ft (X d) (y d) < ft (X d) (q d) := M.yTime
  -- before `y`
  have before : t < ft (X d) (y d) → ∃ D ∈ (N64_6Fin.joined d).disks, z ∈ closure D.U ∧ ft (X d) D.enter ≤ t ∧ t ≤ ft (X d) D.leave := fun hty => by
    have hle : t ≤ θ := (hty.trans hyq).le.trans M.qTime
    obtain ⟨v, hv, e, hx⟩ := time_old hk ht.1 hle
    rw [ht.2] at e
    have hzo : z ∈ (old d).trace := e ▸ run_mem _ hv
    have hfz : ft (X d) z ≤ t := N4_1.firstTime_le ht.1 ht.2
    by_cases hzc : z ∈ (oldBanks d).contacts
    · refine absurd (contact_of ?_ ?_ (N64_6Fin.side_ne d)) hn
      · rw [Pts.side_trace h hp]; exact Or.inr (to_ret h hp hk (contact_on _ hzc) (hfz.trans (hty.trans hyq).le))
      · rw [Pts.oppo_trace h hp]; exact Or.inr (contact_on _ hzc)
    · obtain ⟨D, ⟨hD, h2, h3⟩, -⟩ := (pre_of_ordered oldO).inside z ⟨hzo, hzc⟩
      have h4 := h3 ⟨hv, e.symm⟩
      have a1 : ft (X d) D.enter ≤ t := (hx _ (h.old_sub _ hD.1.1)).1.1 h4.1
      have a2 : t ≤ ft (X d) D.leave := (hx _ (h.old_sub _ hD.2.1.1)).2.1 h4.2
      have a3 : ft (X d) D.leave ≤ ft (X d) (y d) := hOb.free hD hyO (a1.trans_lt hty)
      refine ⟨D, disk_same (t := ft (X d) (q d)) hOb K (fun s z hz ht' hz' => ?_) (fun s z hz ht' hz' => ?_) hD (a3.trans hyq.le), h2, a1, a2⟩
      · rcases N64_6Fin.side_cases d s with rfl | rfl
        · rw [Pts.side_trace h hp]; exact Or.inr (to_ret h hp hk hz' ht')
        · rw [Pts.oppo_trace h hp]; exact Or.inr hz'
      · have ho : z ∈ (old d).trace := by by_contra h3; exact absurd (hk.ft_new hz h3) (not_lt.2 (ht'.trans M.qTime))
        rcases N64_6Fin.side_cases d s with rfl | rfl
        · rw [Pts.side_trace h hp] at hz'
          rcases hz' with h2 | h2
          · rw [Pts.arm_off h hp h2 ho]; exact Pts.ret_old h hp (Pts.q_ret h hp)
          · exact Pts.ret_old h hp h2
        · rw [Pts.oppo_trace h hp] at hz'
          rcases hz' with h2 | h2
          · rw [Pts.opp_off h hp h2 ho]; exact h.plus_Z
          · exact h2
  -- after `p`
  have after : ft (X d) (p d) < t → ∃ D ∈ (N64_6Fin.joined d).disks, z ∈ closure D.U ∧ ft (X d) D.enter ≤ t ∧ t ≤ ft (X d) D.leave := fun hty => by
    have hle : θ ≤ t := (M.pTime.trans hty).le
    obtain ⟨v, hv, e, hx⟩ := time_new h hk ht.1 hle
    rw [ht.2] at e
    have hpv : ft (Y d) p' ≤ v := (hx p' hpY (by rw [p2]; exact M.pOld)).1.2 (by rw [p2]; exact hty.le)
    have wY := run_mem (Y d) hv
    by_cases hwc : (Y d).run v ∈ (intrinsic d).contacts
    · refine absurd ?_ hn
      rw [e]
      have h2 := ord_once h.inn.1 hwc ⟨hv, rfl⟩
      exact N64_6Fin.new_con h hp hwc (p3.trans (h2 ▸ hpv))
    · obtain ⟨B, ⟨hB, h2, h3⟩, -⟩ := (pre_of_ordered h.inn.1).inside _ ⟨wY, hwc⟩
      have h4 := h3 ⟨hv, rfl⟩
      have hBk := ord_bk h.inn.1
      have a0 : ft (Y d) p' ≤ ft (Y d) B.enter := by
        by_contra hlt
        have h5 := hBk.free hB p1 (not_le.1 hlt)
        have h6 : v = ft (Y d) B.leave := le_antisymm h4.2 (h5.trans hpv)
        exact hwc (by rw [h6, first_run (hBk.sub hB.2.1.1)]; exact hB.2.1)
      have o1 := inner_off h hp hk p4 hB.1 a0
      have o2 := inner_off h hp hk p4 hB.2.1 (a0.trans (hBk.lt hB).le)
      refine ⟨_, N64_6Fin.img_disk h hp hk hB (p3.trans a0) o1 o2, ?_, ?_, ?_⟩
      · rw [clos_img h hp hk hB, e]; exact ⟨_, h2, rfl⟩
      · exact (hx _ (hBk.sub hB.1.1) o1).1.1 h4.1
      · exact (hx _ (hBk.sub hB.2.1.1) o2).2.1 h4.2
  have fin : (∃ D ∈ (N64_6Fin.joined d).disks, z ∈ closure D.U ∧ ft (X d) D.enter ≤ t ∧ t ≤ ft (X d) D.leave) → ft (X d) C.enter ≤ t ∧ t ≤ ft (X d) C.leave := by
    rintro ⟨D, hD, h1, h2⟩
    rwa [one_disk hb hC hD hn hz h1]
  by_cases ht1 : t < ft (X d) (y d)
  · exact fin (before ht1)
  by_cases ht2 : ft (X d) (p d) < t
  · exact fin (after ht2)
  have ht1 := not_lt.1 ht1
  have ht2 := not_lt.1 ht2
  have hrim : z ∉ C.U → ft (X d) C.enter ≤ ft (X d) z ∧ ft (X d) z ≤ ft (X d) C.leave := fun hU => by
    rcases front_cases hC (by rw [(N60_4Fin.disk_open hC).frontier_eq]; exact ⟨hz, hU⟩) with rfl | rfl | ⟨s, h2⟩
    · exact ⟨(K.lt hC).le, le_rfl⟩
    · exact ⟨le_rfl, (K.lt hC).le⟩
    · obtain ⟨-, h3, h4⟩ := (K.mem_edge hC).1 h2; exact ⟨h3.le, h4.le⟩
  rcases N64_6Fin.kindStep d h C hC with hJ | hO | ⟨B, hB, hCB, -⟩
  · rw [hJ.2.1, hJ.2.2]; exact ⟨ht1, ht2⟩
  · -- an old disk
    obtain ⟨hCO, -, -⟩ := hO
    have c1 : ft (X d) C.leave ≤ ft (X d) (y d) := by
      by_contra hlt
      have hlt := not_le.1 hlt
      rcases M.cases _ hC.2.1 with h3 | h3
      · exact absurd (M.pTime.trans_le h3.1) (not_lt.2 (hk.ft_old (h.old_sub _ hCO.2.1.1)).2)
      · exact absurd h3.1 (not_le.2 hlt)
    rcases le_total t θ with hle | hle
    · obtain ⟨v, hv, e, hx⟩ := time_old hk ht.1 hle
      rw [ht.2] at e
      have h2 := visit_in oldO hCO hz ⟨hv, e.symm⟩
      exact ⟨(hx _ (h.old_sub _ hCO.1.1)).1.1 h2.1, (hx _ (h.old_sub _ hCO.2.1.1)).2.1 h2.2⟩
    · exfalso
      obtain ⟨v, hv, e, -⟩ := time_new h hk ht.1 hle
      rw [ht.2] at e
      have h2 := new_old h hp hk hv (by rw [← e]; exact disk_closed hCO hz)
      rw [← e] at h2
      have h3 := back_side h h2
      have h4 : z ∉ C.U := fun hU => disjoint_left.1 (off_rim oldO.2.2.2.2.2.2.2.2.2.2.2.2 hCO) hU (N57_2Fin.rim_of h3)
      have h5 := (hrim h4).2.trans c1
      have h6 := N64_6Fin.back_ret h h2 (to_ret h hp hk h3 (h5.trans hyq.le))
      exact absurd (h6 ▸ h5) (not_le.2 hyq)
  · -- an intrinsic disk
    have hBk := ord_bk h.inn.1
    have eE : inclusion d B.enter = C.enter := by rw [hCB]; rfl
    have eL : inclusion d B.leave = C.leave := by rw [hCB]; rfl
    have hEY := hBk.sub hB.1.1
    have hLY := hBk.sub hB.2.1.1
    have o1 : inclusion d B.enter ∉ (old d).trace := by
      rw [eE]; exact con_off h hp hk hC.1 (ft_mem (Y d) B.enter) (by rw [first_run hEY]; exact eE)
    have o2 : inclusion d B.leave ∉ (old d).trace := by
      rw [eL]; exact con_off h hp hk hC.2.1 (ft_mem (Y d) B.leave) (by rw [first_run hLY]; exact eL)
    rw [hCB, clos_img h hp hk hB] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hwc : w ∈ closure half := (disk_closed hB).trans h.inn.2.2.1 hw
    rcases le_total t θ with hle | hle
    · exfalso
      obtain ⟨v, hv, e, -⟩ := time_old hk ht.1 hle
      rw [ht.2] at e
      have hzo : inclusion d w ∈ (old d).trace := e ▸ run_mem _ hv
      by_cases hU : inclusion d w ∈ C.U
      · have h2 : inclusion d w ∈ (back d).trace := by
          rw [← h.glue.2.2.2.2.2.2.2.2.2.1]
          exact ⟨h.glue.2.2.2.2.2.2.2.2.2.2.2 ⟨_, disk_closed hB hw, rfl⟩, h.old_closed hzo⟩
        -- the lap is on the boundary, the disk is not
        rw [hCB] at hU
        obtain ⟨w', hw', e'⟩ := hU
        have h3 : w' = w := h.incl_inj (subset_closure (h.inn.2.2.2 B hB hw')) hwc e'
        have h4 : w ∈ half := h3 ▸ h.inn.2.2.2 B hB hw'
        have hc : (N64_6Fin.lapArc (N64_6Fin.lapOf (N64_6Fin.foot d)) 0).trace ⊆ closure half := by
          rw [(N64_6Fin.lapArc_trace _ _).1]; rintro _ ⟨x, -, rfl⟩; exact N64_6Fin.front_cl (N64_6Fin.lapAt_front x)
        rw [show (back d).trace = _ from N54_1Fin.trace_map_on (h.up_cont.mono hc), (N64_6Fin.lapArc_trace _ _).1] at h2
        obtain ⟨_, ⟨x, -, rfl⟩, e2⟩ := h2
        have h5 : (Fusion.side d).toRight (N64_6Fin.lapAt x) = w := h.incl_inj (N63_6Fin.toRight_cl _ (N64_6Fin.front_cl (N64_6Fin.lapAt_front x))) hwc e2
        have h6 := (N1_1.isOpen_half.frontier_eq ▸ N64_6Fin.lapAt_front x).2
        refine h6 ?_
        exact (N63_6Fin.toRight_half (Fusion.side d) _).1 (h5 ▸ h4)
      · have h2 := (hrim hU).1
        rw [← eE] at h2
        exact absurd ((hk.ft_new (hk.mem_new h hEY) o1).trans_le h2) (not_lt.2 (hk.ft_old hzo).2)
    · obtain ⟨v, hv, e, hx⟩ := time_new h hk ht.1 hle
      rw [ht.2] at e
      have h2 : (Y d).run v = w := h.incl_inj (h.Y_cl (run_mem _ hv)) hwc e.symm
      have h3 := visit_in h.inn.1 hB hw ⟨hv, h2⟩
      rw [← eE, ← eL]
      exact ⟨(hx _ hEY o1).1.1 h3.1, (hx _ hLY o2).2.1 h3.2⟩

end

/-- **The glued banks are ordered.** -/
theorem joined_ordered (h : Base d) : (N64_6Fin.joined d).ordered (X d) := by
  obtain ⟨m, r, hp⟩ := N64_6Fin.exists_pts h
  obtain ⟨θ, hk⟩ := N64_6Fin.exists_clk h
  have hb : N64_6Fin.bounds (N64_6Fin.joined d) (X d) := h.glue.2.2.2.2.2.2.2.1
  refine ordered_of_times hb (N64_6Fin.joined_bk h hp hk).back ?_ (fun z hz t ht => con_times h hp hk hz ht) (N57_2Fin.band_closed _)
    fun C hC z hz hn t ht => disk_times h hp hk hC hz hn ht
  rw [hb.2.2.1]
  exact fun z hz hz' => connectedComponentIn_subset _ _ hz' hz

/-- **The glued banks enclose the lift.** -/
theorem joined_encloses (h : Base d) : (N64_6Fin.joined d).encloses (X d) := by
  have hb : N64_6Fin.bounds (N64_6Fin.joined d) (X d) := h.glue.2.2.2.2.2.2.2.1
  have hcl : (N64_6Fin.joined d).closed ⊆ closure half := h.glue.2.2.2.2.2.2.2.2.1
  exact ⟨joined_ordered h, hb.2.2.1, hcl, fun C hC => N57_2Fin.open_half (N60_4Fin.disk_open hC) fun w hw => hcl (Or.inl (mem_iUnion₂.2 ⟨C, hC, hw⟩))⟩

end IGBlueprint.Lib.N66_1Fin
