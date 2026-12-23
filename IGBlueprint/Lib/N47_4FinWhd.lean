import IGBlueprint.Lib.N47_4FinDefs
import IGBlueprint.Lib.N47_3FinRet
import IGBlueprint.Lib.N47_3FinOne

/-!
# Node 47.4, `HeadStep`

`iter_ended`, `outcome_at`: a program which has ended stays; its outcome is the state at any stage at which it has ended. `head_run`: two programs with the
same first letter and test have the same states until the first test ends. **`headStep : HeadStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N47_3Fin (Fine ae_fine after after_valid PV PV_valid pre_map run_pre)

variable {D : HitBook} {F : SphereMap} {k K : ℝ} {c : Outward} {w : Word} {u : ℂ} {g : HField} {d : Candidate} {p : HitProgram}

/-! ### Programs which have ended -/

theorem atStep_succ (p : HitProgram) (D : HitBook) (F : SphereMap) (k : ℝ) (c : Outward) (n : ℕ) :
    p.atStep D F k c (n + 1) = p.step D F k (p.atStep D F k c n) := Function.iterate_succ_apply' _ _ _

theorem prog_step_ended {x : Outward} (h : p.ended x) : p.step D F k x = x := ite_eq_left h

theorem iter_ended {m n : ℕ} (hmn : m ≤ n) (h : p.ended (p.atStep D F k c m)) : p.atStep D F k c n = p.atStep D F k c m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [atStep_succ, ih, prog_step_ended h]

theorem result_at {m : ℕ} (h : p.ended (p.atStep D F k c m)) : p.result D F k c = p.atStep D F k c m := by
  have hne : {n | p.ended (p.atStep D F k c n)}.Nonempty := ⟨m, h⟩
  exact (iter_ended (Nat.sInf_le h) (Nat.sInf_mem hne)).symm

theorem outcome_at {m : ℕ} (h : p.ended (p.atStep D (d.chart K w u g) (dual K) (d.slit K w g) m)) :
    p.outcome D K w u g d = p.atStep D (d.chart K w u g) (dual K) (d.slit K w g) m := result_at h

theorem ended_iff (V : HitProgram) (l : WordLog) (x : Outward) : V.ended x ↔ x.ended (after (PV V D d u) l) := by
  unfold HitProgram.ended Outward.ended
  rw [N47_3Fin.after_length, N47_3Fin.planOf_length]

/-- A program on a good sample ends. -/
theorem fine_ends (hF : Fine K w u p D d g) (hK : 4 < K) (hc : Case D K w u p) (hd : d.valid K w) :
    ∃ n, p.ended (p.atStep D (d.chart K w u g) (dual K) (d.slit K w g) n) := by
  obtain ⟨n, -, h2⟩ := hF.outcome hK hc hd
  exact ⟨n, by rw [hF.eq hc.hu hd n, ended_iff (D := D) (d := d) (u := u)]; exact h2⟩

/-- The paths of a program on a good sample grow. -/
theorem fine_pre (hF : Fine K w u p D d g) (hK : 4 < K) (hc : Case D K w u p) (hd : d.valid K w) {m n : ℕ} (hmn : m ≤ n) :
    ((p.atStep D (d.chart K w u g) (dual K) (d.slit K w g) m).state.past.map (d.chart K w u g)).Prefix
      ((p.atStep D (d.chart K w u g) (dual K) (d.slit K w g) n).state.past.map (d.chart K w u g)) := by
  rw [hF.eq hc.hu hd, hF.eq hc.hu hd]
  have h1 : ContinuousOn (d.chart K w u g) (closure half) :=
    (placeStep d u hc.hu hd.1 hd.2.1).1.comp hF.geo.cont hF.geo.maps
  exact pre_map (run_pre (dual_flowing hK) hF.path hmn) (h1.mono (hF.path.st n).tame.sub)

/-! ### The common beginning -/

/-- The program with one letter and one test. -/
abbrev headProg (θ : ℝ) (i : HitName) : HitProgram := ⟨[(θ,i)],none⟩

theorem headProg_letters (θ : ℝ) (i : HitName) : (headProg θ i).letters = [θ] := rfl

theorem head_eq {θ : ℝ} {i : HitName} (h : p.tests.head? = some (θ,i)) : ∃ l, p.tests = (θ,i) :: l := by
  cases h1 : p.tests with
  | nil => rw [h1] at h; simp at h
  | cons a l => rw [h1] at h; simp only [List.head?_cons, Option.some_inj] at h; exact ⟨l, by rw [h]⟩

theorem case_headProg {θ : ℝ} {i : HitName} (hc : Case D K w u p) (h : p.tests.head? = some (θ,i)) : Case D K w u (headProg θ i) := by
  obtain ⟨l, hl⟩ := head_eq h
  refine ⟨hc.hK, hc.hw, hc.hu, hc.hd, fun j r hj => ?_, Or.inl ⟨by simp [HitProgram.letters], fun x hx => ?_⟩⟩
  · obtain ⟨rfl, -⟩ := List.cons.inj hj
    exact hc.hp.1 _ l hl
  · rw [headProg_letters, List.mem_singleton] at hx
    rcases hc.hp.2 with h1 | ⟨s, rfl⟩
    · exact h1.2 x (by rw [hx]; unfold HitProgram.letters; rw [hl]; simp)
    · exact absurd hl (by simp [HitProgram.extreme])

theorem head_run {θ : ℝ} {i : HitName} (h : p.tests.head? = some (θ,i)) (n : ℕ) :
    ∃ m, (headProg θ i).atStep D F k c n = p.atStep D F k c m := by
  suffices h1 : (headProg θ i).atStep D F k c n = p.atStep D F k c n ∨
      ∃ m ≤ n, (headProg θ i).ended ((headProg θ i).atStep D F k c m) ∧ (headProg θ i).atStep D F k c m = p.atStep D F k c m by
    rcases h1 with h1 | ⟨m, hm, h1, h2⟩
    · exact ⟨n, h1⟩
    · exact ⟨m, (iter_ended hm h1).trans h2⟩
  obtain ⟨l, hl⟩ := head_eq h
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih with ih | ⟨m, hm, h1, h2⟩
    swap
    · exact Or.inr ⟨m, hm.trans (Nat.le_succ n), h1, h2⟩
    by_cases he : (headProg θ i).ended ((headProg θ i).atStep D F k c n)
    · exact Or.inr ⟨n, Nat.le_succ n, he, ih⟩
    left
    rw [atStep_succ, atStep_succ, ← ih]
    set x := (headProg θ i).atStep D F k c n
    have h0 : x.state.done ≠ true ∧ x.index = 0 := by
      unfold HitProgram.ended at he
      push Not at he
      refine ⟨by simpa using he.1, ?_⟩
      have := he.2
      rw [headProg_letters] at this
      simpa using this
    have hlp : p.letters = θ :: (l.map Prod.fst ++ p.last.toList) := by unfold HitProgram.letters; rw [hl]; rfl
    have he' : ¬ p.ended x := by
      unfold HitProgram.ended
      rw [h0.2, hlp]
      push Not
      exact ⟨by simpa using h0.1, by simp⟩
    have hi : (headProg θ i).instruction D F x = p.instruction D F x := by
      unfold HitProgram.instruction
      have e1 : (headProg θ i).aim D x.index = p.aim D x.index := by
        unfold HitProgram.aim; rw [h0.2, hl]; rfl
      have e2 : (headProg θ i).letters[x.index]?.getD 0 = p.letters[x.index]?.getD 0 := by rw [h0.2, hlp]; rfl
      rw [e1, e2]
    unfold HitProgram.step
    rw [ite_eq_right he, ite_eq_right he', hi]

/-- **`HeadStep`**: programs with the same first letter and test start in the same way. -/
theorem headStep : HeadStep := by
  intro D K w u p θ i d hc hp hd
  have hK : 4 < K := by linarith [hc.hK]
  have hc1 := case_headProg hc hp
  filter_upwards [ae_fine hc hd, ae_fine hc1 hd] with g h1 h2 ha
  obtain ⟨N, hN⟩ := fine_ends (h2 ha) hK hc1 hd
  obtain ⟨M, hM⟩ := fine_ends (h1 ha) hK hc hd
  obtain ⟨m, hm⟩ := head_run (D := D) (F := d.chart K w u g) (k := dual K) (c := d.slit K w g) hp N
  have h3 := fine_pre (h1 ha) hK hc hd (le_max_left m M)
  rw [iter_ended (le_max_right m M) hM, ← hm] at h3
  unfold HitProgram.path
  rw [outcome_at hN, outcome_at hM]
  exact h3

end IGBlueprint.Lib.N47_4Fin
