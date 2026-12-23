import IGBlueprint.Lib.N51_2FinLev
import IGBlueprint.Lib.N51_2FinCor

/-!
# Node 51.2: the groups of a finite family of branches

`Fam`: a finite family of curves with targets on an arc, any two of which agree until one of them meets the arc between the two targets.
`same k i j`: the curves `i` and `j` agree until level `k` and have not met the arc between their targets.
`many`: many labels with exits after late splittings give a curve of a high level.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable {ι : Type}

/-- The arc between two targets. -/
def Ar (χ : SphereMap) (x : ι → ℝ) (a : ι × ι) : Set Sph := arc χ (min (x a.1) (x a.2)) (max (x a.1) (x a.2))

theorem Ar_symm (χ : SphereMap) (x : ι → ℝ) (i j : ι) : Ar χ x (i, j) = Ar χ x (j, i) := by
  unfold Ar
  rw [min_comm, max_comm]

theorem Ar_trans (χ : SphereMap) (x : ι → ℝ) (i j m : ι) : Ar χ x (i, m) ⊆ Ar χ x (i, j) ∪ Ar χ x (j, m) := by
  rintro q ⟨y, hy, h⟩
  have hy' : y ∈ uIcc (x i) (x m) := hy
  rcases uIcc_subset_uIcc_union_uIcc (b := x j) hy' with h1 | h1
  · exact Or.inl ⟨y, h1, h⟩
  · exact Or.inr ⟨y, h1, h⟩

/-- A finite family of branches. -/
structure Fam (χ : SphereMap) (F : Set Sph) (x : ι → ℝ) (T : ι → Curve) : Prop where
  inj : Function.Injective x
  cont : Continuous χ
  clF : IsClosed F
  dis : ∀ a, Disjoint (Ar χ x a) F
  cpl : ∀ i j, ∀ t ∈ I, (∀ s ∈ Icc 0 t, (T i).run s ∉ Ar χ x (i, j)) → ((T i).part 0 t).Prefix (T j)
  sid : ∀ i j m k, x j < x i → x i < x m → reach F (Ar χ x) (k + 1) (T i) → Disjoint (cut F (Ar χ x) k (T i)).trace (Ar χ x (i, j)) →
    Disjoint (cut F (Ar χ x) k (T i)).trace (Ar χ x (i, m)) →
    Disjoint (cut F (Ar χ x) (k + 1) (T i)).trace (Ar χ x (i, j)) ∨ Disjoint (cut F (Ar χ x) (k + 1) (T i)).trace (Ar χ x (i, m))
  slf : ∀ k i, reach F (Ar χ x) k (T i) → Disjoint (cut F (Ar χ x) k (T i)).trace (Ar χ x (i, i))
  ini : ∀ i j, Disjoint (cut F (Ar χ x) 0 (T i)).trace (Ar χ x (i, j))

/-- Two curves agree until level `k` and have not met the arc between their targets. -/
def same (χ : SphereMap) (F : Set Sph) (x : ι → ℝ) (T : ι → Curve) (k : ℕ) (i j : ι) : Prop :=
  reach F (Ar χ x) k (T i) ∧ Disjoint (cut F (Ar χ x) k (T i)).trace (Ar χ x (i, j))

namespace Fam
variable [Finite ι] {χ : SphereMap} {F : Set Sph} {x : ι → ℝ} {T : ι → Curve} (H : Fam χ F x T)
include H

omit [Finite ι] in
theorem clQ (a : ι × ι) : IsClosed (Ar χ x a) := isClosed_arc H.cont _ _

theorem cut_eq {k : ℕ} {i j : ι} (h : same χ F x T k i j) : reach F (Ar χ x) k (T j) ∧ cut F (Ar χ x) k (T j) = cut F (Ar χ x) k (T i) := by
  have h1 := H.cpl i j _ (lev_mem (F := F) (Q := Ar χ x) k (T i)) (mis_iff.2 h.2)
  have h2 := reach_part H.clF H.clQ (lev_mem k (T i)) h.1 le_rfl
  have h3 := lev_prefix H.clF H.clQ H.dis h1 h2
  have h4 := lev_prefix H.clF H.clQ H.dis ⟨_, lev_mem (F := F) (Q := Ar χ x) k (T i), rfl⟩ h2
  exact ⟨h3.1, h3.2.trans h4.2.symm⟩

theorem symm {k : ℕ} {i j : ι} (h : same χ F x T k i j) : same χ F x T k j i := by
  obtain ⟨h1, h2⟩ := H.cut_eq h
  exact ⟨h1, by rw [h2, Ar_symm]; exact h.2⟩

theorem trans {k : ℕ} {i j m : ι} (h : same χ F x T k i j) (h' : same χ F x T k j m) : same χ F x T k i m := by
  refine ⟨h.1, Disjoint.mono_right (Ar_trans χ x i j m) (disjoint_union_right.2 ⟨h.2, ?_⟩)⟩
  rw [← (H.cut_eq h).2]
  exact h'.2

omit [Finite ι] in
theorem refl {k : ℕ} {i : ι} (h : reach F (Ar χ x) k (T i)) : same χ F x T k i i := ⟨h, H.slf k i h⟩

theorem down {m k : ℕ} (hmk : m ≤ k) {i j : ι} (h : same χ F x T k i j) : same χ F x T m i j :=
  ⟨reach_anti hmk h.1, h.2.mono_left (cut_cut H.clF H.clQ hmk h.1).2.2⟩

omit [Finite ι] in
theorem step {k : ℕ} {i : ι} (h : reach F (Ar χ x) (k + 1) (T i)) :
    (∀ j, x i < x j → same χ F x T k i j → same χ F x T (k + 1) i j) ∨ ∀ j, x j < x i → same χ F x T k i j → same χ F x T (k + 1) i j := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨m, hm, h3, h4⟩ := h1
  obtain ⟨j, hj, h5, h6⟩ := h2
  rcases H.sid i j m k hj hm h h5.2 h3.2 with h7 | h7
  · exact h6 ⟨h, h7⟩
  · exact h4 ⟨h, h7⟩

/-- **Many labels.** -/
theorem many {ρ : ι → ℕ} (hρ : Function.Injective ρ) (k : ℕ) : ∀ (n : ℕ) (S : Finset ι),
    (∀ i ∈ S, ∀ j ∈ S, ρ i < ρ j → (after (Ar χ x (i, j)) F (T j)).Nonempty) → 2 ^ (k + n + 1) ≤ S.card + 1 →
    ∃ S' ⊆ S, 2 ^ (n + 1) ≤ S'.card + 1 ∧ ∀ i ∈ S', ∀ j ∈ S', same χ F x T k i j := by
  classical
  induction k with
  | zero => exact fun n S _ hS => ⟨S, Finset.Subset.refl _, by simpa using hS, fun i _ j _ => ⟨trivial, H.ini i j⟩⟩
  | succ k ih =>
    intro n S hS hc
    obtain ⟨S', hS', h1, h2⟩ := ih (n + 1) S hS (by rw [show k + (n + 1) + 1 = k + 1 + n + 1 by ring]; exact hc)
    have hpow : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    have hpos : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hne : S'.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i₀, hi₀, hmin⟩ := S'.exists_min_image ρ hne
    have hre : ∀ j ∈ S'.erase i₀, reach F (Ar χ x) (k + 1) (T j) := by
      intro j hj
      have hjS := Finset.mem_of_mem_erase hj
      have h3 : ρ i₀ < ρ j := lt_of_le_of_ne (hmin j hjS) fun h => Finset.ne_of_mem_erase hj (hρ h).symm
      have h4 := h2 j hjS i₀ hi₀
      refine ⟨h4.1, (i₀, j), ?_, hS i₀ (hS' hi₀) j (hS' hjS) h3⟩
      rw [mis_iff, Ar_symm]
      exact h4.2
    set A := (S'.erase i₀).filter fun i => ∀ j, x i < x j → same χ F x T k i j → same χ F x T (k + 1) i j with hA
    set B := (S'.erase i₀).filter fun i => ∀ j, x j < x i → same χ F x T k i j → same χ F x T (k + 1) i j with hB
    have hcov : S'.erase i₀ ⊆ A ∪ B := by
      intro i hi
      rcases H.step (hre i hi) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h⟩)
    have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le A B)
    rw [Finset.card_erase_of_mem hi₀] at hcard
    have hsubA : A ⊆ S' := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hsubB : B ⊆ S' := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hor : 2 ^ (n + 1) ≤ A.card + 1 ∨ 2 ^ (n + 1) ≤ B.card + 1 := by omega
    rcases hor with h | h
    · refine ⟨A, hsubA.trans hS', h, fun i hi j hj => ?_⟩
      have hi1 := Finset.mem_filter.1 hi
      have hj1 := Finset.mem_filter.1 hj
      rcases lt_trichotomy (x i) (x j) with h3 | h3 | h3
      · exact hi1.2 j h3 (h2 i (hsubA hi) j (hsubA hj))
      · rw [← H.inj h3]; exact H.refl (hre i hi1.1)
      · exact H.symm (hj1.2 i h3 (h2 j (hsubA hj) i (hsubA hi)))
    · refine ⟨B, hsubB.trans hS', h, fun i hi j hj => ?_⟩
      have hi1 := Finset.mem_filter.1 hi
      have hj1 := Finset.mem_filter.1 hj
      rcases lt_trichotomy (x i) (x j) with h3 | h3 | h3
      · exact H.symm (hj1.2 i h3 (h2 j (hsubB hj) i (hsubB hi)))
      · rw [← H.inj h3]; exact H.refl (hre i hi1.1)
      · exact hi1.2 j h3 (h2 i (hsubB hi) j (hsubB hj))

/-- A curve of a high level. -/
theorem high {ρ : ι → ℕ} (hρ : Function.Injective ρ) (k : ℕ) (S : Finset ι)
    (hS : ∀ i ∈ S, ∀ j ∈ S, ρ i < ρ j → (after (Ar χ x (i, j)) F (T j)).Nonempty) (hc : 2 ^ (k + 1) ≤ S.card) :
    ∃ i, reach F (Ar χ x) k (T i) := by
  obtain ⟨S', _, h1, h2⟩ := H.many hρ k 0 S hS (hc.trans (Nat.le_succ _))
  have hne : S'.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i, hi⟩ := hne
  exact ⟨i, (h2 i hi i hi).1⟩

end Fam

end IGBlueprint.Lib.N51_2Fin
