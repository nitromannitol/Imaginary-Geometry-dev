import IGBlueprint.Lib.N63_8FinDefs
import IGBlueprint.Lib.N62_3FinLaw
import IGBlueprint.Lib.N63_9FinMat

/-!
# Node 63.8: the assembly

`goal_of`: 63.8 from the steps of `N63_8FinDefs.lean` and the first clause of 63.7 at `K = 16/3`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_3Fin (nums k_eq c_eq jump_eq index_of jumps_one jumps_two)

/-- **The ray lands**, read from 63.7. -/
theorem landed_of (h7 : Used63_7) : N62_3Fin.LandedStep := by
  filter_upwards [h7] with h h1 using (h1 .right).1.1.1.1

/-- **63.8 from the steps** and the first clause of 63.7. -/
theorem goal_of (hH : HalfStep) (hL : LowStep) (hR : RightStep) (hW : WrongStep) (h7 : Used63_7) : Goal := by
  have hland := landed_of h7
  obtain ⟨hB, -⟩ := hH hland
  obtain ⟨hl, hp, -, -⟩ := nums
  have key : ∀ᵐ h ∂cornerLaw,
      let a := cornerTest h
      let b := nat h
      b.jumpLaw ∧ b.c = 0 ∧ b.index = a.index-1 ∧ b.jumps = a.jumps ∧
      (succeeds h .right ↔ a.jumps = (0,lam 3)) ∧
      (succeeds h .left ↔ a.jumps = (lam 3,0)) ∧
      (∀ e, succeeds h e ↔ a.jump e = lam 3) ∧
      b.turns = 0 ∧ b.forwardWeight b.chosen = -1 ∧
      completed b = rootPhysical (16/3) .right Complex.I h .right := by
    filter_upwards [h7, hL, hW hland, hland, N62_3Fin.knownStep.1] with h a1 a2 a3 a4 a5
    obtain ⟨b1, b2, -, b4, b5, b6, -, b8⟩ := a1 .right
    have b1 : (cornerTest h).jumpLaw := b1
    have b2 : (nat h).jumpLaw := b2
    have b4 : (cornerTest h).c = (nat h).c + period (dual (16/3)) := b4
    have b5 : (cornerTest h).index = (nat h).index + 1 := b5
    have b6 : (cornerTest h).jumps = (nat h).jumps := b6
    have b8 : completed (nat h) = rootPhysical (16/3) .right Complex.I h .right := b8
    have T := a2 b1.1.1
    have S := (a5 a4).2
    have S' : N62_7Fin.Slit (nat h).stem Complex.I (nat h).x (nat h).port (nat h).seam := by
      rw [← T.stem, ← T.x, ← T.seam, ← (funext fun s => T.port s : (cornerTest h).port = (nat h).port)]; exact S
    obtain ⟨j1, j2⟩ := jump_eq h
    have hyes : ∀ e : Side, (nat h).index = e.select 1 0 → succeeds h e := fun e he =>
      (hR h e T b5 he S S').trans b8
    have hiff : ∀ e, succeeds h e ↔ (cornerTest h).jump e = lam 3 := fun e => by
      rcases index_of b1 with hi | hi <;> rw [hi] at j1 j2 <;> cases e
      · have h0 : (cornerTest h).jump .left = 0 := by rw [j1]; push_cast; ring
        exact ⟨fun hs => absurd hs (a3 _ h0), fun hj => absurd (h0.symm.trans hj) hl.ne⟩
      · exact ⟨fun _ => by rw [j2]; push_cast; ring, fun _ => hyes .right (by show _ = (0:ℤ); omega)⟩
      · exact ⟨fun _ => by rw [j1]; push_cast; ring, fun _ => hyes .left (by show _ = (1:ℤ); omega)⟩
      · have h0 : (cornerTest h).jump .right = 0 := by rw [j2]; push_cast; ring
        exact ⟨fun hs => absurd hs (a3 _ h0), fun hj => absurd (h0.symm.trans hj) hl.ne⟩
    have hpair : ∀ e : Side, (cornerTest h).jump e = lam 3 ↔ (cornerTest h).jumps = e.select (lam 3, 0) (0, lam 3) := fun e => by
      rcases index_of b1 with hi | hi
      · have h1 := jumps_one hi
        have h2 : (cornerTest h).jump .left = 0 := congrArg Prod.fst h1
        have h3 : (cornerTest h).jump .right = lam 3 := congrArg Prod.snd h1
        rw [h1]
        cases e
        · rw [h2]; exact ⟨fun h => absurd h hl.ne, fun h => absurd (congrArg Prod.fst h) hl.ne⟩
        · exact ⟨fun _ => rfl, fun _ => h3⟩
      · have h1 := jumps_two hi
        have h2 : (cornerTest h).jump .left = lam 3 := congrArg Prod.fst h1
        have h3 : (cornerTest h).jump .right = 0 := congrArg Prod.snd h1
        rw [h1]
        cases e
        · exact ⟨fun _ => rfl, fun _ => h2⟩
        · rw [h3]; exact ⟨fun h => absurd h hl.ne, fun h => absurd (congrArg Prod.snd h) hl.ne⟩
    have hch : ∃ e : Side, (nat h).index = e.select 1 0 := by
      rcases index_of b1 with hi | hi
      · exact ⟨.right, by show _ = (0:ℤ); omega⟩
      · exact ⟨.left, by show _ = (1:ℤ); omega⟩
    obtain ⟨e, he⟩ := hch
    obtain ⟨c1, c2, -⟩ := N63_9Fin.chosen_eq e he
    have hje : (nat h).jump e = lam 3 := by
      have h1 := (hiff e).1 (hyes e he)
      cases e
      · exact (congrArg Prod.fst b6).symm.trans h1
      · exact (congrArg Prod.snd b6).symm.trans h1
    have hk : (nat h).k = 3 := N62_3Fin.dual_c
    refine ⟨b2, ?_, by omega, b6.symm, (hiff .right).trans (hpair .right), (hiff .left).trans (hpair .left), hiff, c2, ?_, b8⟩
    · rw [N62_3Fin.dual_c, hp, c_eq] at b4; linarith
    · rw [c1, b2.2.2.2.2 e, hje, hk, div_self hl.ne']; norm_num
  refine ⟨hB, ?_, key⟩
  rw [← hB.2]
  refine measure_congr ?_
  filter_upwards [key, hland, N62_3Fin.knownStep.1] with h a1 a2 a3
  obtain ⟨-, -, -, -, a4, -⟩ := a1
  refine propext ⟨fun (h1 : ¬ succeeds h .right) => ?_, fun (h1 : (cornerTest h).jumps = _) (h2 : succeeds h .right) => ?_⟩
  · rcases index_of (a3 a2).1 with hi | hi
    · exact absurd (a4.2 (jumps_one hi)) h1
    · exact jumps_two hi
  · rw [a4.1 h2] at h1; exact hl.ne (congrArg Prod.fst h1)

end IGBlueprint.Lib.N63_8Fin
