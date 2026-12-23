import IGBlueprint.Lib.N64_6FinGap

/-!
# Node 64.6: the other disks are old or intrinsic

`kindStep : KindStep`, `offStep : OffStep`. A disk visited before the foot is a disk of the old pair (`N60_4Fin.disk_same`); a disk visited after `p d` is the image
of the intrinsic disk whose arc contains a point of its arc (`img_disk`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 first_run prec_iff contact_on contact_of pre_of_ordered Emb strip_img disk_ne)
open IGBlueprint.Lib.N60_4Fin (part_start part_finish part_tr part_all ft Bk ft_inj ft_mem disk_same)

local notation "I" => unitInterval

variable {d : Fusion} {θ m r : ℝ} {z w : Sph} {C B : Chamber}

theorem inner_bk (h : Base d) : Bk (Y d) (intrinsic d) := ⟨fun s => (h.walk s).1, h.inn.1.2.2.2.2.2.2.1⟩

theorem emb_inn (h : Base d) : Emb (inclusion d) (intrinsic d) (intrinsic d).disks := by
  obtain ⟨-, -, -, h4, h5, h6, -, h8, -⟩ := h.emb
  refine ⟨h4.mono h.inn.2.2.1, h5.mono h.inn.2.2.1, fun C hC hp => ?_, fun C hC z hz => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨z, -, e⟩ := h.inn.2.2.2 C hC hp; exact OnePoint.coe_ne_infty z e
  · obtain ⟨z', -, e'⟩ := h6 (h.inn.2.2.2 C hC hz); exact OnePoint.coe_ne_infty z' (e'.trans e)
  · obtain ⟨z', hz', e'⟩ := h.inn.2.2.2 C hC hz
    have : z' = z := OnePoint.coe_injective e'
    subst this
    exact (h8 _ hz').differentiableAt ((isOpen_lt continuous_const Complex.continuous_im : IsOpen H).mem_nhds hz')

section
variable (h : Base d) (hp : Pts d m r)
include h hp

omit h in
theorem foot_mem : (Mb d).run m ∈ (intrinsic d (Fusion.side d)).trace := run_mem _ (Pts.mI hp)

/-- Off the old path, the joined sides come from the intrinsic sides, before the foot. -/
theorem mem_new {s : Side} (hz : z ∈ (joined d s).trace) (ho : z ∉ (old d).trace) :
    ∃ w ∈ (intrinsic d s).trace, inclusion d w = z ∧ (s = Fusion.side d → ft (Y d) ((Mb d).run m) ≤ ft (Y d) w) := by
  rcases side_cases d s with rfl | rfl
  · rw [Pts.side_trace h hp, Pts.arm_trace h hp] at hz
    rcases hz with ⟨_, ⟨t, ht, rfl⟩, rfl⟩ | hz
    · have htI : t ∈ I := ⟨ht.1, ht.2.trans hp.hm.2.le⟩
      refine ⟨_, run_mem _ htI, rfl, fun _ => ?_⟩
      exact ((inner_bk h).prec (run_mem _ htI) (foot_mem hp)).1 ((prec_iff (h.walk _).1 htI (Pts.mI hp)).2 ht.2)
    · exact absurd (h.old_sub _ (Pts.ret_old h hp hz)) ho
  · rw [Pts.oppo_trace h hp, Pts.opp_trace h hp] at hz
    rcases hz with ⟨w, hw, rfl⟩ | hz
    · exact ⟨w, hw, rfl, fun e => absurd e.symm (side_ne d)⟩
    · exact absurd (h.Z_old hz) ho

theorem new_mem {s : Side} (hw : w ∈ (intrinsic d s).trace) (ht : ft (Y d) ((Mb d).run m) ≤ ft (Y d) w) : inclusion d w ∈ (joined d s).trace := by
  rcases side_cases d s with rfl | rfl
  · rw [Pts.side_trace h hp, Pts.arm_trace h hp]
    have h1 := ((inner_bk h).prec hw (foot_mem hp)).2 ht
    obtain ⟨t, htI, rfl⟩ := hw
    exact Or.inl ⟨_, ⟨t, ⟨htI.1, (prec_iff (h.walk _).1 htI (Pts.mI hp)).1 h1⟩, rfl⟩, rfl⟩
  · rw [Pts.oppo_trace h hp, Pts.opp_trace h hp]
    exact Or.inl ⟨w, hw, rfl⟩

theorem new_con (hw : w ∈ (intrinsic d).contacts) (ht : ft (Y d) ((Mb d).run m) ≤ ft (Y d) w) : inclusion d w ∈ (joined d).contacts :=
  ⟨new_mem h hp hw.1 ht, new_mem h hp hw.2 ht⟩

theorem con_new (hz : z ∈ (joined d).contacts) (ho : z ∉ (old d).trace) :
    ∃ w ∈ (intrinsic d).contacts, inclusion d w = z ∧ ft (Y d) ((Mb d).run m) ≤ ft (Y d) w := by
  obtain ⟨w, hw, e, h1⟩ := mem_new h hp (contact_on (Fusion.side d) hz) ho
  obtain ⟨w', hw', e', -⟩ := mem_new h hp (contact_on (Fusion.side d).opp hz) ho
  have : w' = w := h.incl_inj (h.bank_cl _ hw') (h.bank_cl _ hw) (e'.trans e.symm)
  subst this
  exact ⟨w', contact_of hw hw' (side_ne d), e, h1 rfl⟩

variable (hk : Clk d θ)
include hk

/-- **An intrinsic disk before the foot is a disk of the joined pair.** -/
theorem img_disk (hB : B ∈ (intrinsic d).disks) (h1 : ft (Y d) ((Mb d).run m) ≤ ft (Y d) B.enter) (ho : inclusion d B.enter ∉ (old d).trace)
    (ho' : inclusion d B.leave ∉ (old d).trace) : B.image (inclusion d) ∈ (joined d).disks := by
  have K := joined_bk h hp hk
  have J := inner_bk h
  have hlt := J.lt hB
  have he := new_con h hp hB.1 h1
  have hl := new_con h hp hB.2.1 (h1.trans hlt.le)
  have hb1 := J.sub hB.1.1
  have hb2 := J.sub hB.2.1.1
  have hX := (hk.lt_new h hb1 hb2 ho ho').2 hlt
  have hpr : ∀ s, (joined d s).precedes (inclusion d B.leave) (inclusion d B.enter) := fun s => (K.prec (contact_on s hl) (contact_on s he)).2 hX.le
  have hne : inclusion d B.leave ≠ inclusion d B.enter := fun e => hX.ne' (congrArg _ e)
  obtain ⟨f, hf, hfb⟩ := hB.2.2.2
  refine ⟨he, hl, hpr, _, strip_img (pre_of_ordered h.inn.1) (emb_inn h) hB hf, fun s => ?_⟩
  have e0 : bank (inclusion d ∘ f) s = inclusion d '' bank f s := image_comp _ _ _
  rw [e0, hfb s]
  ext z
  rw [show (joined d).across (B.image (inclusion d)) s = (joined d s).between (inclusion d B.leave) (inclusion d B.enter) from rfl, K.mem_open (hpr s) hne]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨w1, w2, w3⟩ := (J.mem_edge hB).1 hw
    have hwY := J.sub w1
    have hwo : inclusion d w ∉ (old d).trace := fun hw' => by
      rcases side_cases d s with rfl | rfl
      · have := Pts.arm_off h hp (z := inclusion d w) (by
          have h2 := ((prec_iff (h.walk (Fusion.side d)).1 (N4_1.firstTime_mem _ {w}) (Pts.mI hp)).1 (by
            rw [first_run w1]; exact (J.prec w1 (foot_mem hp)).2 (h1.trans w2.le)))
          rw [Pts.arm_trace h hp]
          exact ⟨w, ⟨_, ⟨(N4_1.firstTime_mem _ _).1, h2⟩, first_run w1⟩, rfl⟩) hw'
        rw [hp.foot] at this
        have e := h.incl_inj (h.bank_cl _ w1) (h.bank_cl _ (foot_mem hp)) this
        exact absurd (h1.trans_lt w2) (by rw [e]; exact lt_irrefl _)
      · have := Pts.opp_off h hp (z := inclusion d w) (by rw [Pts.opp_trace h hp]; exact ⟨w, w1, rfl⟩) hw'
        rw [← h.incl_pole] at this
        have e := h.incl_inj (h.bank_cl _ w1) N17_2Chart.pole_mem this
        have e1 : ft (Y d) w ≤ 0 := by
          rw [e, ← h.start]; exact N4_1.firstTime_le mem0 rfl
        exact absurd (((ft_mem _ _).1).trans_lt w2) (not_lt.2 e1)
    exact ⟨new_mem h hp w1 (h1.trans w2.le), (hk.lt_new h hb1 hwY ho hwo).2 w2, (hk.lt_new h hwY hb2 hwo ho').2 w3⟩
  · rintro ⟨z1, z2, z3⟩
    have hzo : z ∉ (old d).trace := fun hz => absurd ((hk.ft_new (hk.mem_new h hb1) ho).trans z2) (not_lt.2 (hk.ft_old hz).2)
    obtain ⟨w, w1, rfl, -⟩ := mem_new h hp z1 hzo
    have hwY := J.sub w1
    exact ⟨w, (J.mem_edge hB).2 ⟨w1, (hk.lt_new h hb1 hwY ho hzo).1 z2, (hk.lt_new h hwY hb2 hzo ho').1 z3⟩, rfl⟩

/-- A disk visited after `p d`. -/
theorem late_kind (hC : C ∈ (joined d).disks) (hle : ft (X d) (p d) ≤ ft (X d) C.enter) : InnerKind d C := by
  have M := exists_mid h hp hk
  have K := joined_bk h hp hk
  have J := inner_bk h
  have hClt := K.lt hC
  have off : ∀ {z}, ft (X d) (p d) ≤ ft (X d) z → z ∉ (old d).trace := fun h1 h2 => absurd (M.pTime.trans_le h1) (not_lt.2 (hk.ft_old h2).2)
  obtain ⟨x, hx, ex, tx⟩ := con_new h hp hC.1 (off hle)
  obtain ⟨x', hx', ex', tx'⟩ := con_new h hp hC.2.1 (off (hle.trans hClt.le))
  have hox : inclusion d x ∉ (old d).trace := by rw [ex]; exact off hle
  have hox' : inclusion d x' ∉ (old d).trace := by rw [ex']; exact off (hle.trans hClt.le)
  have hxY := J.sub hx.1
  have hxY' := J.sub hx'.1
  -- a point of the arc of `C`
  obtain ⟨z, hz⟩ : ∃ z, z ∈ ((joined d).across C (Fusion.side d)).openTrace := by
    have hs := K.simple (Fusion.side d)
    obtain ⟨a, ha, ea⟩ := contact_on (Fusion.side d) hC.2.1
    obtain ⟨b, hb, eb⟩ := contact_on (Fusion.side d) hC.1
    have hab : a < b := by
      refine ((prec_iff hs ha hb).1 (by rw [ea, eb]; exact hC.2.2.1 _)).lt_of_ne fun e => disk_ne hC ?_
      rw [← ea, ← eb, e]
    have hc : (a + b) / 2 ∈ I := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
    have hd := joined_dn h hp hk (Fusion.side d)
    refine ⟨(joined d (Fusion.side d)).run ((a + b) / 2), (K.mem_edge hC).2 ⟨run_mem _ hc, ?_, ?_⟩⟩
    · rw [← eb]; exact hd hc hb (by linarith)
    · rw [← ea]; exact hd ha hc (by linarith)
  obtain ⟨z1, z2, z3⟩ := (K.mem_edge hC).1 hz
  have hzo := off (hle.trans z2.le)
  obtain ⟨w, w1, ew, tw⟩ := mem_new h hp z1 hzo
  have tw := tw rfl
  have hwo : inclusion d w ∉ (old d).trace := by rw [ew]; exact hzo
  have hwY := J.sub w1
  have k1 : ft (Y d) x < ft (Y d) w := (hk.lt_new h hxY hwY hox hwo).1 (by rw [ex, ew]; exact z2)
  have k2 : ft (Y d) w < ft (Y d) x' := (hk.lt_new h hwY hxY' hwo hox').1 (by rw [ex', ew]; exact z3)
  have free : ∀ v ∈ (intrinsic d).contacts, ft (Y d) x < ft (Y d) v → ft (Y d) v < ft (Y d) x' → False := fun v hv v1 v2 => by
    have hvY := J.sub hv.1
    have c1 := new_con h hp hv (tx.trans v1.le)
    have hvo : inclusion d v ∉ (old d).trace := fun ho => by
      rcases M.cases _ c1 with c2 | c2
      · exact off c2.1 ho
      · have := Pts.opp_off h hp (z := inclusion d v) (by rw [Pts.opp_trace h hp]; exact ⟨v, contact_on _ hv, rfl⟩) ho
        rw [← h.incl_pole] at this
        have e := h.incl_inj (h.bank_cl _ hv.1) N17_2Chart.pole_mem this
        have e1 : ft (Y d) v ≤ 0 := by rw [e, ← h.start]; exact N4_1.firstTime_le mem0 rfl
        exact absurd (((ft_mem _ _).1).trans_lt v1) (not_lt.2 e1)
    have d1 := (hk.lt_new h hxY hvY hox hvo).2 v1
    have d2 := (hk.lt_new h hvY hxY' hvo hox').2 v2
    rw [ex] at d1; rw [ex'] at d2
    exact absurd d2 (not_lt.2 (K.free hC c1 d1))
  have hwn : w ∉ (intrinsic d).contacts := fun hw => free w hw k1 k2
  obtain ⟨B, ⟨hB, hwB⟩, -⟩ := h.inn.1.2.2.2.1 _ w ⟨w1, hwn⟩
  obtain ⟨-, b1, b2⟩ := (J.mem_edge hB).1 hwB
  have be : B.enter = x := by
    refine ft_inj (J.sub hB.1.1) hxY (le_antisymm (not_lt.1 fun hlt => free _ hB.1 hlt (b1.trans k2)) (not_lt.1 fun hlt => ?_))
    exact absurd ((J.free hB hx hlt).trans_lt k1) (not_lt.2 b2.le)
  have bl : B.leave = x' := by
    refine ft_inj (J.sub hB.2.1.1) hxY' (le_antisymm (J.free hB hx' (b1.trans k2)) (not_lt.1 fun hlt => ?_))
    exact free _ hB.2.1 (k1.trans b2) hlt
  have hI := img_disk h hp hk hB (by rw [be]; exact tx) (by rw [be]; exact hox) (by rw [bl]; exact hox')
  have hzc : z ∉ (joined d).contacts := fun hc => absurd z3 (not_lt.2 (K.free hC hc z2))
  have hb : bounds (joined d) (X d) := h.glue.2.2.2.2.2.2.2.1
  have hu := (hb.2.2.2.2.2.2.2.2.1 _ _ ⟨z1, hzc⟩).unique ⟨hC, hz⟩ ⟨hI, (K.mem_edge hI).2 ⟨z1, by
    show ft (X d) (inclusion d B.enter) < _; rw [be, ex]; exact z2, by show _ < ft (X d) (inclusion d B.leave); rw [bl, ex']; exact z3⟩⟩
  refine ⟨B, hB, hu, ?_⟩
  rw [hu]
  refine hk.piece_new h ⟨J.sub hB.1.1, J.sub hB.2.1.1, (J.lt hB).le⟩ (by rw [be]; exact hox) (by rw [bl]; exact hox') ?_
  rw [be, bl, ex, ex']; exact hClt.le

/-- A disk visited before the foot. -/
theorem early_kind (hC : C ∈ (joined d).disks) (hle : ft (X d) C.leave ≤ ft (X d) (q d)) : OldKind d C := by
  have M := exists_mid h hp hk
  have K := joined_bk h hp hk
  have hOb := old_bk h hk
  have hold : ∀ {z}, z ∈ (X d).trace → ft (X d) z ≤ ft (X d) (q d) → z ∈ (old d).trace := fun h1 h2 => by
    by_contra h3; exact absurd (hk.ft_new h1 h3) (not_lt.2 (h2.trans M.qTime))
  have h1 : C ∈ (oldBanks d).disks := by
    refine disk_same (t := ft (X d) (q d)) K hOb (fun s z hz ht hz' => ?_) (fun s z hz ht hz' => ?_) hC hle
    · have ho := hold hz ht
      rcases side_cases d s with rfl | rfl
      · rw [Pts.side_trace h hp] at hz'
        rcases hz' with h2 | h2
        · rw [Pts.arm_off h hp h2 ho]; exact Pts.ret_old h hp (Pts.q_ret h hp)
        · exact Pts.ret_old h hp h2
      · rw [Pts.oppo_trace h hp] at hz'
        rcases hz' with h2 | h2
        · rw [Pts.opp_off h hp h2 ho]; exact h.plus_Z
        · exact h2
    · rcases side_cases d s with rfl | rfl
      · rw [Pts.side_trace h hp, Pts.ret_trace h hp]
        obtain ⟨t, ht', rfl⟩ := hz'
        refine Or.inr ⟨t, ⟨not_lt.1 fun hlt => ?_, ht'.2⟩, rfl⟩
        have := hk.old_dn h (Fusion.side d) ht' (Pts.rI hp) hlt
        dsimp only at this
        rw [hp.retRun] at this
        exact absurd this (not_lt.2 ht)
      · rw [Pts.oppo_trace h hp]; exact Or.inr hz'
  refine ⟨h1, fun e => ?_, ?_⟩
  · have := hk.old_dn h (Fusion.side d) mem0 (Pts.rI hp) hp.hr.1
    dsimp only at this
    rw [hp.retRun, show (oldBanks d (Fusion.side d)).run 0 = _ from (h.oldWalk _).2.1, ← e] at this
    exact absurd this (not_lt.2 hle)
  · exact hk.piece_old (h.old_sub _ h1.1.1) (h.old_sub _ h1.2.1.1) (K.lt hC).le

end

/-- **Every other disk is old or intrinsic.** -/
theorem kindStep : KindStep := by
  intro d h C hC
  obtain ⟨m, r, hp⟩ := exists_pts h
  obtain ⟨θ, hk⟩ := exists_clk h
  have M := exists_mid h hp hk
  by_cases h1 : ft (X d) C.leave ≤ ft (X d) (q d)
  · exact Or.inr (Or.inl (early_kind h hp hk hC h1))
  · by_cases h2 : ft (X d) (p d) ≤ ft (X d) C.enter
    · exact Or.inr (Or.inr (late_kind h hp hk hC h2))
    · refine Or.inl (q_disk h hp hk hC ?_ (not_le.1 h1))
      rcases M.cases _ hC.1 with h3 | h3
      · exact absurd h3.1 h2
      · exact h3.1.trans_lt M.yTime

/-- The part of the lap before the foot meets the retained part only in the foot. -/
theorem back_ret (h : Base d) (hz : z ∈ (back d).trace) (hz' : z ∈ (retained d).trace) : z = q d := by
  obtain ⟨-, -, l3, l4, l5, l6, -, l8, l9, -⟩ := h.glue.2.2.1
  have hlp := h.glue.2.2.2.2.1
  have hc : ∀ b : ℝ, (lapArc (lapOf (foot d)) b).trace ⊆ closure half := fun b => by
    rw [(lapArc_trace _ _).1]; rintro _ ⟨x, -, rfl⟩; exact front_cl (lapAt_front x)
  have e1 : ∀ b : ℝ, ((lapArc (lapOf (foot d)) b).map (up d)).start = up d (lapAt (lapOf (foot d))) := fun b =>
    (N7_4Fin.map_facts' (h.up_cont.mono (hc b))).1.trans (congrArg _ (lapArc_trace _ _).2.1)
  have hb : (back d).rev.finish = (ahead d).start := (part_finish _ _ _).trans ((e1 0).trans (e1 (-1)).symm)
  have hrev : (back d).rev.trace = (back d).trace := N14_1.trace_rev_eq _
  have hq : (back d).rev.finish = q d := by
    obtain ⟨m, r, hp⟩ := exists_pts h
    have haT : (ahead d).finish = (T d).start := by
      have := N60_4Fin.part_finish (lap d) 0 1
      obtain ⟨κ, hκ, j1, j2⟩ := N60_4Fin.join_split hb
      rw [← hlp] at j2
      rw [← j2, part_finish]; exact l4.trans l5.symm
    rw [hb, ← (Pts.ret_ends h hp).1]; exact (join_start _ _ haT).symm
  have haT : (ahead d).finish = (T d).start := by
    obtain ⟨κ, hκ, j1, j2⟩ := N60_4Fin.join_split hb
    rw [← hlp] at j2
    rw [← j2, part_finish]; exact l4.trans l5.symm
  have hlt : (lap d).trace = (back d).rev.trace ∪ (ahead d).trace := by rw [hlp]; exact N7_3Fin.trace_join hb
  have key : z ∈ (ahead d).trace → z = q d := fun ha => by
    rw [← hq]; exact meet_join (by rw [← hlp]; exact l9) hb (hrev ▸ hz) ha
  rw [show (retained d).trace = _ from N7_3Fin.trace_join haT] at hz'
  rcases hz' with h1 | h1
  · exact key h1
  · have h2 := meet_join (by rw [← l8]; exact (h.oldWalk _).1) (l4.trans l5.symm) (hlt ▸ Or.inl (hrev ▸ hz)) h1
    refine key ?_
    rw [h2, l4, ← l5, ← haT]; exact run_mem _ mem1

/-- **The joining disk is new.** -/
theorem offStep : OffStep := by
  intro d h C hC
  obtain ⟨m, r, hp⟩ := exists_pts h
  obtain ⟨θ, hk⟩ := exists_clk h
  have M := exists_mid h hp hk
  refine ⟨fun hO => M.pOld (hC.2.2 ▸ h.old_sub .left hO.2.1.1), fun B hB e => ?_⟩
  have e1 : inclusion d B.enter = y d := by rw [← hC.2.1, e]; rfl
  have h1 : y d ∈ (back d).trace := by
    rw [← h.glue.2.2.2.2.2.2.2.2.2.1]
    exact ⟨h.glue.2.2.2.2.2.2.2.2.2.2.2 ⟨_, N47_2Fin.walk_closed .left hB.1.1, e1⟩, h.old_closed (h.Z_old M.yIn.2)⟩
  exact M.yq (back_ret h h1 M.yIn.1)

end IGBlueprint.Lib.N64_6Fin
