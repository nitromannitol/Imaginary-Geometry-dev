import IGBlueprint.Lib.N64_8FinBnd

/-!
# Node 64.8: the clocks of the joined band

`old_time`, `new_time`: a time of the whole path is a time of the old path, or of the image of the intrinsic path, with the order of the first visits.
`late_back`: a common point of the two bands is on the matching old side, not visited before the foot. `inner_off`: the contacts of the intrinsic band
visited after `p d` are off the old path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 first_run prec_iff contact_on contact_of pre_of_ordered trace_closed walk_closed)
open IGBlueprint.Lib.N60_4Fin (ft Bk ft_inj ft_mem)
open IGBlueprint.Lib.N64_6Fin (Base Pts Clk Mb Nb InnerKind OldKind)
open IGBlueprint.Fusion (Y q Z newPart ahead T foot up)
open IGBlueprint (lapOf)
open IGBlueprint.Fusion (intrinsic inclusion old oldBanks p y retained changed back lap betweenJoins rPlus)
open IGBlueprint (lapArc lapAt)
open IGBlueprint.BankPair (bounds)

local notation "I" => unitInterval

variable {d : Fusion} {θ m r s : ℝ} {z w : Sph} {C : Chamber}

theorem old_time (hk : Clk d θ) (hs : s ∈ Icc 0 θ) : ∃ v ∈ I, (N64_6Fin.X d).run s = (old d).run v ∧ ∀ w ∈ (old d).trace,
    (ft (N64_6Fin.X d) w ≤ s ↔ ft (old d) w ≤ v) ∧ (s ≤ ft (N64_6Fin.X d) w ↔ v ≤ ft (old d) w) := by
  have h0 := hk
  obtain ⟨-, τ, τ', r1, -⟩ := hk
  refine ⟨τ s, r1.mem hs, (r1.run s hs).symm, fun w hw => ?_⟩
  have h1 := h0.ft_old hw
  rw [show ft (old d) w = _ from r1.first (h0.old_sub hw) h1, r1.le_iff h1 hs, r1.le_iff hs h1]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem new_time (h : Base d) (hk : Clk d θ) (hs : s ∈ Icc θ 1) : ∃ v ∈ I, (N64_6Fin.X d).run s = inclusion d ((Y d).run v) ∧
    ∀ w ∈ (Y d).trace, inclusion d w ∉ (old d).trace →
      (ft (N64_6Fin.X d) (inclusion d w) ≤ s ↔ ft (Y d) w ≤ v) ∧ (s ≤ ft (N64_6Fin.X d) (inclusion d w) ↔ v ≤ ft (Y d) w) := by
  have h0 := hk
  obtain ⟨σ, hσ⟩ := h.seen
  obtain ⟨-, τ, τ', -, r1⟩ := hk
  obtain ⟨v, hv, e⟩ := hσ.surj (r1.mem hs)
  refine ⟨v, hv, by rw [← r1.run s hs, ← e, hσ.run v hv], fun w hw ho => ?_⟩
  have h1 := h0.mem_new h hw
  have h2 : ft (N64_6Fin.X d) (inclusion d w) ∈ Icc θ 1 := ⟨(h0.ft_new h1 ho).le, (ft_mem _ _).2⟩
  have h3 : τ' (ft (N64_6Fin.X d) (inclusion d w)) = σ (ft (Y d) w) := (r1.first h1 h2).symm.trans (hσ.first hw)
  rw [← r1.le_iff h2 hs, ← r1.le_iff hs h2, h3, ← e, hσ.mono.le_iff_le (ft_mem _ _) hv, hσ.mono.le_iff_le hv (ft_mem _ _)]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem ft_run {X : Curve} (hs : s ∈ I) : ft X (X.run s) ≤ s := N4_1.firstTime_le hs rfl

section
variable (h : Base d) (hp : Pts d m r)
include h hp

omit hp in
/-- The part of the lap before the foot is on the matching old side. -/
theorem back_side (hz : z ∈ (back d).trace) : z ∈ (oldBanks d (Fusion.side d)).trace := by
  obtain ⟨-, -, -, l4, l5, -, -, l8, -, -⟩ := h.glue.2.2.1
  have hlp := h.glue.2.2.2.2.1
  have hc : ∀ b : ℝ, (N64_6Fin.lapArc (N64_6Fin.lapOf (foot d)) b).trace ⊆ closure half := fun b => by
    rw [(N64_6Fin.lapArc_trace _ _).1]; rintro _ ⟨x, -, rfl⟩; exact N64_6Fin.front_cl (N64_6Fin.lapAt_front x)
  have e1 : ∀ b : ℝ, ((N64_6Fin.lapArc (N64_6Fin.lapOf (foot d)) b).map (up d)).start = up d (N64_6Fin.lapAt (N64_6Fin.lapOf (foot d))) := fun b =>
    (N7_4Fin.map_facts' (h.up_cont.mono (hc b))).1.trans (congrArg _ (N64_6Fin.lapArc_trace _ _).2.1)
  have hb : (back d).rev.finish = (ahead d).start := (N60_4Fin.part_finish _ _ _).trans ((e1 0).trans (e1 (-1)).symm)
  rw [l8, N7_3Fin.trace_join (l4.trans l5.symm)]
  refine Or.inl ?_
  rw [hlp, N7_3Fin.trace_join hb]
  exact Or.inl (by rw [N14_1.trace_rev_eq]; exact hz)

omit hp in
/-- The points of the lap are on the frontier of the half-plane of the intrinsic band. -/
theorem back_front (hz : z ∈ (back d).trace) : ∃ x ∈ frontier half, inclusion d x = z := by
  have hc : ∀ b : ℝ, (N64_6Fin.lapArc (N64_6Fin.lapOf (foot d)) b).trace ⊆ closure half := fun b => by
    rw [(N64_6Fin.lapArc_trace _ _).1]; rintro _ ⟨x, -, rfl⟩; exact N64_6Fin.front_cl (N64_6Fin.lapAt_front x)
  rw [show (back d).trace = _ from (N7_4Fin.map_facts' (h.up_cont.mono (hc 0))).2.2, (N64_6Fin.lapArc_trace _ _).1] at hz
  obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hz
  have h1 := N64_6Fin.lapAt_front x
  refine ⟨(Fusion.side d).toRight (N64_6Fin.lapAt x), ?_, rfl⟩
  rw [N1_1.isOpen_half.frontier_eq] at h1 ⊢
  exact ⟨N63_6Fin.toRight_cl _ h1.1, fun h2 => h1.2 ((N63_6Fin.toRight_half _ _).1 h2)⟩

omit hp in
theorem in_back (h1 : z ∈ (oldBanks d).closed) (h2 : z ∈ inclusion d '' (intrinsic d).closed) : z ∈ (back d).trace := by
  rw [← h.glue.2.2.2.2.2.2.2.2.2.1]
  exact ⟨h.glue.2.2.2.2.2.2.2.2.2.2.2 h2, h1⟩

/-- **A common point of the two bands is not visited before the foot.** -/
theorem late_back (hk : Clk d θ) (hz : z ∈ (back d).trace) : ft (N64_6Fin.X d) (q d) ≤ ft (N64_6Fin.X d) z := by
  obtain ⟨t, ht, rfl⟩ := back_side h hz
  rcases le_or_gt r t with h1 | h1
  · have h2 : (oldBanks d (Fusion.side d)).run t ∈ (retained d).trace := by rw [Pts.ret_trace h hp]; exact ⟨t, ⟨h1, ht.2⟩, rfl⟩
    rw [N64_6Fin.back_ret h hz h2]
  · have := hk.old_dn h (Fusion.side d) ht (Pts.rI hp) h1
    dsimp only at this
    rw [hp.retRun] at this
    exact this.le

/-- The early points of the old sides are on the joined sides. -/
theorem old_joined (hk : Clk d θ) {s : Side} (hz : z ∈ (oldBanks d s).trace) (ht : ft (N64_6Fin.X d) z ≤ ft (N64_6Fin.X d) (q d)) :
    z ∈ (N64_6Fin.joined d s).trace := by
  rcases N64_6Fin.side_cases d s with rfl | rfl
  · rw [Pts.side_trace h hp, Pts.ret_trace h hp]
    obtain ⟨t, ht', rfl⟩ := hz
    refine Or.inr ⟨t, ⟨not_lt.1 fun hlt => ?_, ht'.2⟩, rfl⟩
    have := hk.old_dn h (Fusion.side d) ht' (Pts.rI hp) hlt
    dsimp only at this
    rw [hp.retRun] at this
    exact absurd this (not_lt.2 ht)
  · rw [Pts.oppo_trace h hp]; exact Or.inr hz

/-- **An old disk with an early exit is a disk of the joined band.** -/
theorem old_disk (hk : Clk d θ) (hC : C ∈ (oldBanks d).disks) (ht : ft (N64_6Fin.X d) C.leave ≤ ft (N64_6Fin.X d) (q d)) :
    C ∈ (N64_6Fin.joined d).disks := by
  have M := N64_6Fin.exists_mid h hp hk
  have hold : ∀ {z}, z ∈ (N64_6Fin.X d).trace → ft (N64_6Fin.X d) z ≤ ft (N64_6Fin.X d) (q d) → z ∈ (old d).trace := fun h1 h2 => by
    by_contra h3; exact absurd (hk.ft_new h1 h3) (not_lt.2 (h2.trans M.qTime))
  refine N60_4Fin.disk_same (t := ft (N64_6Fin.X d) (q d)) (N64_6Fin.old_bk h hk) (N64_6Fin.joined_bk h hp hk)
    (fun s z _ ht hz' => old_joined h hp hk hz' ht) (fun s z hz ht hz' => ?_) hC ht
  have ho := hold hz ht
  rcases N64_6Fin.side_cases d s with rfl | rfl
  · rw [Pts.side_trace h hp] at hz'
    rcases hz' with h2 | h2
    · rw [Pts.arm_off h hp h2 ho]; exact Pts.ret_old h hp (Pts.q_ret h hp)
    · exact Pts.ret_old h hp h2
  · rw [Pts.oppo_trace h hp] at hz'
    rcases hz' with h2 | h2
    · rw [Pts.opp_off h hp h2 ho]; exact h.plus_Z
    · exact h2

/-- **The contacts of the intrinsic band visited after `p d` are off the old path.** -/
theorem inner_off {p' : Sph} (h1 : p' ∈ (Y d).trace) (h2 : inclusion d p' ∉ (old d).trace) (hw : w ∈ (intrinsic d).contacts)
    (ht : ft (Y d) p' ≤ ft (Y d) w) : inclusion d w ∉ (old d).trace := fun hw' => by
  have := Pts.opp_off h hp (z := inclusion d w) (by rw [Pts.opp_trace h hp]; exact ⟨w, contact_on _ hw, rfl⟩) hw'
  rw [← h.incl_pole] at this
  have e := h.incl_inj (h.bank_cl _ hw.1) N17_2Chart.pole_mem this
  have e1 : ft (Y d) w ≤ 0 := by rw [e, ← h.start]; exact N4_1.firstTime_le mem0 rfl
  have e2 : ft (Y d) p' = ft (Y d) w := le_antisymm ht (e1.trans (ft_mem _ _).1)
  exact h2 (by rw [ft_inj h1 ((N64_6Fin.inner_bk h).sub hw.1) e2]; exact hw')

end

end IGBlueprint.Lib.N64_8Fin
