import IGBlueprint.Lib.N64_6FinBkw
import IGBlueprint.Lib.N4_6ClosedHit

/-!
# Node 64.6: the gap between the two contacts

`gapStep : GapStep`. The contacts of the joined pair are those of the new parts, all visited after `p d`, and those of the old parts, all visited before `y d`
(`con_cases`). The foot lies between, on one side only, so one disk leaves at `p d` and enters at `y d`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 first_run prec_iff contact_on contact_of)
open IGBlueprint.Lib.N60_4Fin (part_start part_finish part_tr part_all ft Bk ft_inj ft_mem)

local notation "I" => unitInterval

variable {d : Fusion} {θ m r : ℝ} {z : Sph} {C : Chamber}

theorem trace_cl (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

/-- The last point of a curve in a closed set. -/
theorem last_in {A : Curve} {E : Set Sph} (hE : IsClosed E) (hA : A.Simple) (h : (A.trace ∩ E).Nonempty) :
    A.run (sSup (A.inRegion E)) ∈ A.trace ∩ E ∧ ∀ x ∈ A.trace ∩ E, A.precedes x (A.run (sSup (A.inRegion E))) := by
  have hc : IsCompact (A.inRegion E) := isCompact_Icc.inter_right (hE.preimage (N17_2Window.continuous_run A))
  have hn : (A.inRegion E).Nonempty := by
    obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := h
    exact ⟨t, ht, h2⟩
  have h1 := hc.sSup_mem hn
  refine ⟨⟨run_mem _ h1.1, h1.2⟩, ?_⟩
  rintro _ ⟨⟨t, ht, rfl⟩, h2⟩
  exact (prec_iff hA ht h1.1).2 (le_csSup hc.bddAbove ⟨ht, h2⟩)

/-- The first point of a curve in a closed set. -/
theorem first_in {A : Curve} {E : Set Sph} (hE : IsClosed E) (hA : A.Simple) (h : (A.trace ∩ E).Nonempty) :
    (A.through E).finish ∈ A.trace ∩ E ∧ ∀ x ∈ A.trace ∩ E, A.precedes (A.through E).finish x := by
  have h1 : A.run (A.firstTime E) ∈ E := N4_6ClosedHit.first_hits hE (not_disjoint_iff_nonempty_inter.2 h)
  have h0 := N4_1.firstTime_mem A E
  have e : (A.through E).finish = A.run (A.firstTime E) := part_finish _ _ _
  rw [e]
  refine ⟨⟨run_mem _ h0, h1⟩, ?_⟩
  rintro _ ⟨⟨t, ht, rfl⟩, h2⟩
  exact (prec_iff hA h0 ht).2 (N4_1.firstTime_le ht h2)

/-- The two contacts next to the foot, and the contacts of the joined pair. -/
structure Mid (d : Fusion) (θ : ℝ) : Prop where
  pIn : p d ∈ (newPart d .right).trace ∩ (newPart d .left).trace
  pLast : ∀ x ∈ (newPart d .right).trace ∩ (newPart d .left).trace, (newPart d .right).precedes x (p d)
  yIn : y d ∈ (retained d).trace ∩ (Z d).trace
  yq : y d ≠ q d
  pOld : p d ∉ (old d).trace
  pTime : θ < ft (X d) (p d)
  qTime : ft (X d) (q d) ≤ θ
  yTime : ft (X d) (y d) < ft (X d) (q d)
  pCon : p d ∈ (joined d).contacts
  yCon : y d ∈ (joined d).contacts
  cases : ∀ z ∈ (joined d).contacts, (ft (X d) (p d) ≤ ft (X d) z ∧ z ∈ (newPart d .right).trace ∩ (newPart d .left).trace) ∨
    (ft (X d) z ≤ ft (X d) (y d) ∧ z ∈ (retained d).trace ∩ (Z d).trace)

section
variable (h : Base d) (hp : Pts d m r)
include h hp

theorem con_iff : z ∈ (joined d).contacts ↔ z ∈ (newPart d .right).trace ∩ (newPart d .left).trace ∨ z ∈ (retained d).trace ∩ (Z d).trace := by
  have e : z ∈ (joined d).contacts ↔ z ∈ (joined d (Fusion.side d)).trace ∧ z ∈ (joined d (Fusion.side d).opp).trace :=
    ⟨fun hz => ⟨contact_on _ hz, contact_on _ hz⟩, fun hz => contact_of hz.1 hz.2 (side_ne d)⟩
  rw [e, Pts.side_trace h hp, Pts.oppo_trace h hp]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd (Pts.arm_off h hp h1 (h.Z_old h2) ▸ h2) h.foot
    · exact absurd (Pts.opp_off h hp h2 (h.old_sub _ (Pts.ret_old h hp h1)) ▸ h1) (Pts.plus_ret h hp)
    · exact Or.inr ⟨h1, h2⟩
  · rintro (h1 | h1)
    · exact ⟨Or.inl h1.1, Or.inl h1.2⟩
    · exact ⟨Or.inr h1.1, Or.inr h1.2⟩

theorem exists_mid (hk : Clk d θ) : Mid d θ := by
  have hA := Pts.arm_dn h hp hk
  have hR := Pts.ret_dn h hp hk
  have hAX : (newPart d .right).trace ⊆ (X d).trace := by
    have := joined_sub h hp hk (Fusion.side d)
    rw [Pts.side_trace h hp] at this; exact subset_union_left.trans this
  have hRo : (retained d).trace ⊆ (old d).trace := (Pts.ret_old h hp).trans (h.old_sub _)
  obtain ⟨p1, p2⟩ := last_in (A := newPart d .right) (trace_cl (newPart d .left)) hA.simple
    ⟨pt 0, (Pts.arm_ends h hp).1 ▸ run_mem _ mem0, (Pts.opp_ends h hp).1 ▸ run_mem _ mem0⟩
  obtain ⟨y1, y2⟩ := first_in (A := retained d) (trace_cl (Z d)) hR.simple
    ⟨pole, (Pts.ret_ends h hp).2 ▸ run_mem _ mem1, (h.oldWalk (Fusion.side d).opp).2.2 ▸ run_mem _ mem1⟩
  change p d ∈ _ at p1
  change ∀ x ∈ _, (newPart d .right).precedes x (p d) at p2
  change y d ∈ _ at y1
  change ∀ x ∈ _, (retained d).precedes (y d) x at y2
  have hpo : p d ∉ (old d).trace := fun ho => by
    have e1 := Pts.arm_off h hp p1.1 ho
    have e2 := Pts.opp_off h hp p1.2 ho
    exact Pts.plus_ret h hp (e2 ▸ e1 ▸ Pts.q_ret h hp)
  have hyq : y d ≠ q d := fun e => h.foot (e ▸ y1.2)
  have hAb := hA.back hAX
  have hRb := hR.back (hRo.trans hk.old_sub)
  have hq := Pts.q_ret h hp
  have hqX := hk.old_sub (hRo hq)
  refine ⟨p1, p2, y1, hyq, hpo, hk.ft_new (hAX p1.1) hpo, (hk.ft_old (hRo hq)).2, ?_, (con_iff h hp).2 (Or.inl p1), (con_iff h hp).2 (Or.inr y1), fun z hz => ?_⟩
  · refine lt_of_le_of_ne ?_ fun e => hyq (ft_inj (hk.old_sub (hRo y1.1)) hqX e)
    refine ((hRb.2 _ hq _ y1.1).1 ?_).2.2
    obtain ⟨t, ht, e⟩ := y1.1
    rw [← e, ← (Pts.ret_ends h hp).1]
    exact (prec_iff hR.simple mem0 ht).2 ht.1
  · rcases (con_iff h hp).1 hz with h1 | h1
    · exact Or.inl ⟨((hAb.2 _ h1.1 _ p1.1).1 (p2 z h1)).2.2, h1⟩
    · exact Or.inr ⟨((hRb.2 _ y1.1 _ h1.1).1 (y2 z h1)).2.2, h1⟩

theorem q_free (hk : Clk d θ) : q d ∈ (joined d (Fusion.side d)).trace \ (joined d).contacts := by
  have M := exists_mid h hp hk
  refine ⟨by rw [Pts.side_trace h hp]; exact Or.inr (Pts.q_ret h hp), fun hq => ?_⟩
  rcases M.cases _ hq with h1 | h1
  · exact absurd (h1.1.trans M.qTime) (not_le.2 M.pTime)
  · exact absurd h1.1 (not_le.2 M.yTime)

/-- The disk whose arc contains the foot. -/
theorem q_disk (hk : Clk d θ) (hC : C ∈ (joined d).disks) (h1 : ft (X d) C.enter < ft (X d) (q d)) (h2 : ft (X d) (q d) < ft (X d) C.leave) :
    betweenJoins d C := by
  have M := exists_mid h hp hk
  have B := joined_bk h hp hk
  have hl : ft (X d) (p d) ≤ ft (X d) C.leave := by
    rcases M.cases _ hC.2.1 with h3 | h3
    · exact h3.1
    · exact absurd (h2.trans_le h3.1) (not_lt.2 M.yTime.le)
  have he : ft (X d) C.enter ≤ ft (X d) (y d) := by
    rcases M.cases _ hC.1 with h3 | h3
    · exact absurd (h3.1.trans_lt h1) (not_lt.2 (M.qTime.trans M.pTime.le))
    · exact h3.1
  refine ⟨hC, ?_, ?_⟩
  · refine ft_inj (B.sub hC.1.1) (B.sub M.yCon.1) (le_antisymm he (not_lt.1 fun hlt => ?_))
    exact absurd ((B.free hC M.yCon hlt).trans_lt M.yTime) (not_lt.2 h2.le)
  · refine ft_inj (B.sub hC.2.1.1) (B.sub M.pCon.1) (le_antisymm (B.free hC M.pCon ?_) hl)
    exact h1.trans_le (M.qTime.trans M.pTime.le)

end

/-- **The gap between the two contacts.** -/
theorem gapStep : GapStep := by
  intro d h
  obtain ⟨m, r, hp⟩ := exists_pts h
  obtain ⟨θ, hk⟩ := exists_clk h
  have M := exists_mid h hp hk
  have B := joined_bk h hp hk
  have hq := q_free h hp hk
  have hb : bounds (joined d) (X d) := h.glue.2.2.2.2.2.2.2.1
  refine ⟨M.pIn, M.pLast, M.yIn, M.yq, ?_, B.back⟩
  obtain ⟨C, ⟨hC, hqC⟩, hu⟩ := hb.2.2.2.2.2.2.2.2.1 _ _ hq
  obtain ⟨-, q1, q2⟩ := (B.mem_edge hC).1 hqC
  refine ⟨C, q_disk h hp hk hC q1 q2, fun C' hC' => hu C' ⟨hC'.1, (B.mem_edge hC'.1).2 ⟨hq.1, ?_, ?_⟩⟩⟩
  · rw [hC'.2.1]; exact M.yTime
  · rw [hC'.2.2]; exact M.qTime.trans_lt M.pTime

end IGBlueprint.Lib.N64_6Fin
