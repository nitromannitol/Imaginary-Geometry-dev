import IGBlueprint.S70RangeData
import IGBlueprint.Lib.N70_2Low

/-!
# Node 70.1: the pieces of a realized journey splice to the programs

`assemble_eq`: `J.realized` alone gives `J.assemble p = W p` for every `p` of `lowList`. The proof is the one of `N70_2Low` (there it is private, and `n70_1_of_low` asks
for more than 70.1 needs).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69Join

open IGBlueprint

/-- Two consecutive pieces of a simple curve from the seed. -/
private theorem join_step {c : Curve} (hs : c.Simple) (h0 : c.start = pt 0) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (c.part 0 a).join (c.part a b) = c.part 0 b := by
  rcases eq_or_lt_of_le ha with rfl | ha0
  · have e : c.part 0 0 = Curve.const (pt 0) := by
      rw [Lib.N7_4.part_self_eq_const]
      exact congrArg _ h0
    rw [e]
    refine Lib.N7_3Geometry.const_join_eq ?_
    rw [Lib.N1_1J.part_start]
    exact h0
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have e : c.part a a = Curve.const (c.part 0 a).finish := by
      rw [Lib.N7_4.part_self_eq_const, Lib.N1_1J.part_finish]
    rw [e, Lib.N8_4.join_const_finish]
  have haI : a ∈ unitInterval := ⟨ha, hlt.le.trans hb⟩
  have hbI : b ∈ unitInterval := ⟨ha.trans hab, hb⟩
  have h0I : (0 : ℝ) ∈ unitInterval := by simp
  have hL : 0 < Lib.N1_1.Lc (c.part 0 b) := by
    refine Lib.N1_1.Lc_pos_of_ne ?_
    rw [Lib.N1_1J.part_start, Lib.N1_1J.part_finish]
    exact fun h => (ha0.trans hlt).ne (hs h0I hbI h)
  have h1 : c.run a ≠ c.run b := fun h => hlt.ne (hs haI hbI h)
  rw [← Lib.N1_1J.joinC_eq_join (by rw [Lib.N1_1J.part_finish, Lib.N1_1J.part_start])]
  exact Lib.N27_1.CurveSplit.joinC_prefix_split c ha0 hlt hb hL h1

private theorem join_pieces {c : Curve} (hs : c.Simple) (h0 : c.start = pt 0) (τ : ℕ → ℝ) (m : ℕ)
    (h00 : 0 ≤ τ 0) (hmono : ∀ i < m, τ i ≤ τ (i+1)) (h1 : ∀ i ≤ m, τ i ≤ 1) :
    (List.ofFn fun i : Fin m => c.part (τ i) (τ (i+1))).foldl Curve.join (c.part 0 (τ 0)) =
      c.part 0 (τ m) := by
  have key : ∀ k ≤ m, 0 ≤ τ k ∧
      (List.ofFn fun i : Fin k => c.part (τ i) (τ (i+1))).foldl Curve.join (c.part 0 (τ 0)) =
        c.part 0 (τ k) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨h00, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨hk0, e⟩ := ih (Nat.le_of_succ_le hk)
      have hm := hmono k hk
      refine ⟨hk0.trans hm, ?_⟩
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
      simp only [Fin.val_castSucc, Fin.val_last, List.foldl_cons, List.foldl_nil]
      rw [e]
      exact join_step hs h0 hk0 hm (h1 _ hk)
  exact (key m le_rfl).2

private theorem firstTime_mem (c : Curve) (A : Set Sph) : c.firstTime A ∈ Icc (0 : ℝ) 1 := by
  have hb : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ A}) := by
    refine ⟨0, fun t ht => ?_⟩
    rcases ht with rfl | ht
    · exact zero_le_one
    · exact ht.1.1
  refine ⟨le_csInf (insert_nonempty _ _) fun t ht => ?_, csInf_le hb (mem_insert _ _)⟩
  rcases ht with rfl | ht
  · exact zero_le_one
  · exact ht.1.1

private theorem firstTime_end {c : Curve} (hs : c.Simple) {x : Sph} (h1 : c.finish = x) :
    c.firstTime {x} = 1 := by
  have e : insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ ({x} : Set Sph)} = {1} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_insert _ _))
    rintro t (rfl | ⟨ht, h⟩)
    · rfl
    · exact hs ht (show (1 : ℝ) ∈ unitInterval by simp) ((h : c.run t = x).trans h1.symm)
  unfold Curve.firstTime
  rw [e, csInf_singleton]

/-- **The pieces of a realized journey splice to the program**, for every program of the list. -/
theorem assemble_eq (J : SlitJourney) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) (h : J.realized D K w u g W) (p : HitProgram) (hp : p ∈ lowList D) :
    J.assemble D K u g W p = W p := by
  obtain ⟨⟨hacc, _, hprog, hpass, _⟩, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, hcop, hlink⟩ := hacc
  obtain ⟨hs, hlift, _, _⟩ := hprog p hp
  have h0 : (W p).start = pt 0 := hlift.1
  have h1 : (W p).finish = pole := hlift.2.1
  set n := J.letter.natAbs with hn
  set τ : ℕ → ℝ := fun i =>
    if h : i < n+1 then (W p).firstTime {(J.copies ⟨i, h⟩).source} else 1 with hτ
  have hlast : (J.copies ⟨n, Nat.lt_succ_self _⟩).closing = pole :=
    (hcop ⟨n, Nat.lt_succ_self _⟩).2.2.2.2.2.2.2.1 rfl
  have hclose : ∀ i : Fin (n+1),
      (W p).firstTime {(J.copies i).closing} = τ (i.val+1) := by
    intro i
    by_cases hi : i.val+1 < n+1
    · have h2 := hlink i ⟨i.val+1, hi⟩ rfl
      rw [h2.2]
      simp only [hτ, dif_pos hi]
    · have hin : i = ⟨n, Nat.lt_succ_self _⟩ := Fin.ext (by have := i.isLt; simp only; omega)
      simp only [hτ, dif_neg hi]
      rw [hin, hlast]
      exact firstTime_end hs h1
  have hτ1 : ∀ i, τ i ≤ 1 := by
    intro i
    simp only [hτ]
    split_ifs
    · exact (firstTime_mem _ _).2
    · exact le_rfl
  have hτi : ∀ i : Fin (n+1), τ i.val = (W p).firstTime {(J.copies i).source} := by
    intro i
    exact dif_pos i.isLt
  have hmono : ∀ i < n+1, τ i ≤ τ (i+1) := by
    intro i hi
    have h2 := (hpass p hp ⟨i, hi⟩).1.2.2
    rw [hclose ⟨i, hi⟩, ← hτi ⟨i, hi⟩] at h2
    exact h2
  have hpiece : (J.piece D K u g W p) =
      fun i : Fin (n+1) => (W p).part (τ i.val) (τ (i.val+1)) := by
    funext i
    rw [(hpass p hp i).2.2.2.2]
    unfold Curve.between
    rw [hclose i, hτi i]
  have hτ0 : (W p).through {(J.copies ⟨0, Nat.zero_lt_succ _⟩).source} = (W p).part 0 (τ 0) := by
    show (W p).part 0 ((W p).firstTime {(J.copies ⟨0, Nat.zero_lt_succ _⟩).source}) = _
    rw [← hτi ⟨0, Nat.zero_lt_succ _⟩]
  have hτ00 : 0 ≤ τ 0 := by
    exact le_of_le_of_eq (firstTime_mem _ _).1 (hτi ⟨0, Nat.zero_lt_succ _⟩).symm
  have hend : τ (n+1) = 1 := by simp [hτ]
  show (List.ofFn (J.piece D K u g W p)).foldl Curve.join
    ((W p).through {(J.copies ⟨0, Nat.zero_lt_succ _⟩).source}) = W p
  rw [hpiece, hτ0, join_pieces hs h0 τ (n+1) hτ00 hmono fun i _ => hτ1 i, hend,
    Lib.N1_1.part_zero_one]

end IGBlueprint.Lib.N69Join
