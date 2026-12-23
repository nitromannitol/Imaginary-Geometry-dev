import IGBlueprint.Lib.N64_6FinTim

/-!
# Node 64.6: the joined pair is run backwards

`joined_bk`: the two joined sides are simple and run backwards on the whole path. `mem_new`, `new_mem`: off the old path, the joined sides are the images of the
parts of the intrinsic sides before the foot.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen pre_of_ordered trace_closed walk_closed rim_trace run_mem mem0 mem1 first_run prec_iff)
open IGBlueprint.Lib.N60_4Fin (join_split part_start part_finish part_tr part_all ft Bk ft_inj ft_mem)
open IGBlueprint.Lib.N57_2Fin (Rest exists_rest simple_move)

local notation "I" => unitInterval

variable {d : Fusion} {θ m r : ℝ} {z : Sph} {U V : Curve}

/-- The two parts of a simple join meet only in the common point. -/
theorem meet_join (hs : (U.join V).Simple) (h : U.finish = V.start) (h1 : z ∈ U.trace) (h2 : z ∈ V.trace) : z = U.finish := by
  obtain ⟨κ, hκ, j1, j2⟩ := join_split h
  rw [← j1, part_tr _ le_rfl hκ.1 hκ.2] at h1
  rw [← j2, part_tr _ hκ.1 hκ.2 le_rfl] at h2
  obtain ⟨a, ha, rfl⟩ := h1
  obtain ⟨b, hb, e⟩ := h2
  have : b = a := hs ⟨hκ.1.trans hb.1, hb.2⟩ ⟨ha.1, ha.2.trans hκ.2⟩ e
  subst this
  exact (congrArg (U.join V).run (le_antisymm ha.2 hb.1)).trans ((part_finish _ 0 κ).symm.trans (congrArg Curve.finish j1))

theorem side_cases (d : Fusion) (s : Side) : s = Fusion.side d ∨ s = (Fusion.side d).opp := by
  cases s <;> cases Fusion.side d <;> simp [Side.opp]

theorem side_ne (d : Fusion) : Fusion.side d ≠ (Fusion.side d).opp := by cases Fusion.side d <;> decide

theorem joined_side (d : Fusion) : joined d (Fusion.side d) = (newPart d .right).join (retained d) := by
  have e1 : orient (Fusion.side d) (Fusion.side d) = .right := by cases Fusion.side d <;> rfl
  show (newPart d (orient _ _)).join ((orient _ _).select _ _) = _
  rw [e1]; rfl

theorem joined_opp (d : Fusion) : joined d (Fusion.side d).opp = (newPart d .left).join (Z d) := by
  have e1 : orient (Fusion.side d) (Fusion.side d).opp = .left := by cases Fusion.side d <;> rfl
  show (newPart d (orient _ _)).join ((orient _ _).select _ _) = _
  rw [e1]; rfl

section
variable (h : Base d) (hp : Pts d m r)
include h hp

omit h in
theorem Pts.mI : m ∈ I := Ioo_subset_Icc_self hp.hm
omit h in
theorem Pts.rI : r ∈ I := Ioo_subset_Icc_self hp.hr

theorem Pts.armPart : ∃ τ σ, Rest (Mb d) ((Mb d).part 0 m) 0 m τ ∧ Seen ((Mb d).part 0 m) (newPart d .right) (inclusion d) σ := by
  obtain ⟨n1, -, -⟩ := h.walk (Fusion.side d)
  obtain ⟨τ, hτ⟩ := exists_rest (simple_move n1) mem0 (Pts.mI hp) hp.hm.1
  have hc : ((Mb d).part 0 m).trace ⊆ closure half := hτ.trace_sub.trans (h.bank_cl _)
  obtain ⟨σ, hσ⟩ := exists_seen (h.incl_cont.mono hc) (h.incl_inj.mono hc)
  rw [← hp.arm] at hσ
  exact ⟨τ, σ, hτ, hσ⟩

theorem Pts.oppPart : ∃ σ, Seen (Nb d) (newPart d .left) (inclusion d) σ := by
  have hc : (Nb d).trace ⊆ closure half := h.bank_cl _
  obtain ⟨σ, hσ⟩ := exists_seen (h.incl_cont.mono hc) (h.incl_inj.mono hc)
  rw [← hp.opp] at hσ
  exact ⟨σ, hσ⟩

theorem Pts.retPart : ∃ τ, Rest (oldBanks d (Fusion.side d)) (retained d) r 1 τ := by
  obtain ⟨n1, -, -⟩ := h.oldWalk (Fusion.side d)
  obtain ⟨τ, hτ⟩ := exists_rest (simple_move n1) (Pts.rI hp) mem1 hp.hr.2
  rw [hp.ret] at hτ
  exact ⟨τ, hτ⟩

theorem Pts.arm_trace : (newPart d .right).trace = inclusion d '' ((Mb d).run '' Icc 0 m) := by
  obtain ⟨τ, σ, h1, h2⟩ := Pts.armPart h hp
  rw [h2.trace, h1.trace]

theorem Pts.opp_trace : (newPart d .left).trace = inclusion d '' (Nb d).trace := by
  obtain ⟨σ, h2⟩ := Pts.oppPart h hp
  exact h2.trace

theorem Pts.ret_trace : (retained d).trace = (oldBanks d (Fusion.side d)).run '' Icc r 1 := by
  obtain ⟨τ, h2⟩ := Pts.retPart h hp
  exact h2.trace

theorem Pts.arm_ends : (newPart d .right).start = pt 0 ∧ (newPart d .right).finish = q d := by
  have hc : ((Mb d).part 0 m).trace ⊆ closure half := by
    obtain ⟨τ, σ, h1, h2⟩ := Pts.armPart h hp
    exact h1.trace_sub.trans (h.bank_cl _)
  have h1 := N7_4Fin.map_facts' (h.incl_cont.mono hc)
  rw [hp.arm]
  refine ⟨h1.1.trans ?_, h1.2.1.trans ?_⟩
  · show inclusion d (((Mb d).part 0 m).start) = _
    rw [part_start, show (Mb d).run 0 = pt 0 from (h.walk _).2.1, h.incl_zero]
  · show inclusion d (((Mb d).part 0 m).finish) = _
    rw [part_finish, hp.foot]

theorem Pts.opp_ends : (newPart d .left).start = pt 0 ∧ (newPart d .left).finish = rPlus d := by
  have h1 := N7_4Fin.map_facts' (h.incl_cont.mono (h.bank_cl (Fusion.side d).opp))
  rw [hp.opp]
  exact ⟨h1.1.trans ((congrArg _ (h.walk _).2.1).trans h.incl_zero), h1.2.1.trans ((congrArg _ (h.walk _).2.2).trans h.incl_pole)⟩

theorem Pts.ret_ends : (retained d).start = q d ∧ (retained d).finish = pole := by
  rw [← hp.ret, part_start, part_finish]
  exact ⟨hp.retRun, (h.oldWalk _).2.2⟩

theorem Pts.zero_off : pt 0 ∉ (old d).trace := fun hz => hp.hm.1.ne (hp.armOff 0 ⟨le_rfl, hp.hm.1.le⟩ (by
  rwa [show (Mb d).run 0 = pt 0 from (h.walk _).2.1, h.incl_zero]))

theorem Pts.ret_old : (retained d).trace ⊆ (oldBanks d (Fusion.side d)).trace := by
  rw [Pts.ret_trace h hp]; exact image_mono (Icc_subset_Icc_left hp.hr.1.le)

theorem Pts.q_ret : q d ∈ (retained d).trace := (Pts.ret_ends h hp).1 ▸ run_mem _ mem0

theorem Pts.q_old : q d ∈ (old d).trace := h.old_sub _ (Pts.ret_old h hp (Pts.q_ret h hp))

theorem Pts.arm_off (hz : z ∈ (newPart d .right).trace) (ho : z ∈ (old d).trace) : z = q d := by
  rw [Pts.arm_trace h hp] at hz
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz
  rw [hp.armOff t ht ho, hp.foot]

theorem Pts.opp_off (hz : z ∈ (newPart d .left).trace) (ho : z ∈ (old d).trace) : z = rPlus d := by
  rw [Pts.opp_trace h hp] at hz
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz
  rw [hp.oppOff t ht ho, show (Nb d).run 1 = pole from (h.walk _).2.2, h.incl_pole]

theorem Pts.plus_ret : rPlus d ∉ (retained d).trace := fun hz => by
  rw [Pts.ret_trace h hp] at hz
  obtain ⟨t, ht, e⟩ := hz
  obtain ⟨n1, n2, -⟩ := h.oldWalk (Fusion.side d)
  exact (hp.hr.1.trans_le ht.1).ne' (n1 ⟨hp.hr.1.le.trans ht.1, ht.2⟩ mem0 (e.trans n2.symm))

omit hp in
theorem Base.plus_Z : rPlus d ∈ (Z d).trace := (h.oldWalk (Fusion.side d).opp).2.1 ▸ run_mem _ mem0

omit hp in
theorem Base.Z_old : (Z d).trace ⊆ (old d).trace := h.old_sub _

theorem Pts.side_trace : (joined d (Fusion.side d)).trace = (newPart d .right).trace ∪ (retained d).trace := by
  rw [joined_side]; exact N7_3Fin.trace_join ((Pts.arm_ends h hp).2.trans (Pts.ret_ends h hp).1.symm)

theorem Pts.oppo_trace : (joined d (Fusion.side d).opp).trace = (newPart d .left).trace ∪ (Z d).trace := by
  rw [joined_opp]; exact N7_3Fin.trace_join ((Pts.opp_ends h hp).2.trans (h.oldWalk _).2.1.symm)

variable (hk : Clk d θ)
include hk

theorem Pts.arm_dn : Dn (ft (X d)) (newPart d .right) := by
  obtain ⟨τ, σ, h1, h2⟩ := Pts.armPart h hp
  exact Dn.map h2 (Dn.part h1 (hk.arm_dn h _ (Pts.mI hp) hp.armOff))

theorem Pts.ret_dn : Dn (ft (X d)) (retained d) := by
  obtain ⟨τ, h1⟩ := Pts.retPart h hp
  exact Dn.part h1 ((hk.old_dn h _).mono (Icc_subset_Icc_left hp.hr.1.le))

/-- **The first times go down on the joined sides.** -/
theorem joined_dn (s : Side) : Dn (ft (X d)) (joined d s) := by
  have hq0 : pt 0 ≠ q d := fun e => Pts.zero_off h hp (e ▸ Pts.q_old h hp)
  rcases side_cases d s with rfl | rfl
  · rw [joined_side]
    obtain ⟨a1, a2⟩ := Pts.arm_ends h hp
    obtain ⟨b1, b2⟩ := Pts.ret_ends h hp
    refine Dn.join (a2.trans b1.symm) (by rw [a1, a2]; exact hq0) (by
      rw [b1, b2]; exact fun e => h.foot (e ▸ (h.oldWalk (Fusion.side d).opp).2.2 ▸ run_mem _ mem1)) ?_ ?_
    · exact Pts.arm_dn h hp hk
    · exact Pts.ret_dn h hp hk
  · rw [joined_opp]
    obtain ⟨a1, a2⟩ := Pts.opp_ends h hp
    obtain ⟨n1, n2, n3⟩ := h.oldWalk (Fusion.side d).opp
    refine Dn.join (a2.trans n2.symm) (by rw [a1, a2]; exact h.plus_ne.symm) (fun e => zero_ne_one (n1 mem0 mem1 e)) ?_ (hk.old_dn h _)
    obtain ⟨σ, h2⟩ := Pts.oppPart h hp
    exact Dn.map h2 (hk.arm_dn h _ mem1 hp.oppOff)

theorem joined_sub (s : Side) : (joined d s).trace ⊆ (X d).trace := by
  rcases side_cases d s with rfl | rfl
  · rw [Pts.side_trace h hp, Pts.arm_trace h hp]
    refine union_subset ?_ (((Pts.ret_old h hp).trans (h.old_sub _)).trans hk.old_sub)
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact hk.mem_new h ((h.inn.1.2.2.2.2.2.2.1 _).1 (run_mem _ ⟨ht.1, ht.2.trans hp.hm.2.le⟩))
  · rw [Pts.oppo_trace h hp, Pts.opp_trace h hp]
    refine union_subset ?_ (h.Z_old.trans hk.old_sub)
    rintro _ ⟨x, hx, rfl⟩
    exact hk.mem_new h ((h.inn.1.2.2.2.2.2.2.1 _).1 hx)

theorem joined_bk : Bk (X d) (joined d) :=
  ⟨fun s => (joined_dn h hp hk s).simple, fun s => (joined_dn h hp hk s).back (joined_sub h hp hk s)⟩

omit hp in
theorem old_bk : Bk (X d) (oldBanks d) :=
  ⟨fun s => (h.oldWalk s).1, fun s => (hk.old_dn h s).back ((h.old_sub s).trans hk.old_sub)⟩

end

end IGBlueprint.Lib.N64_6Fin
