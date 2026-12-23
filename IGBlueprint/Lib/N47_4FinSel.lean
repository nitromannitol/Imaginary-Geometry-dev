import IGBlueprint.Lib.N47_4FinStr
import IGBlueprint.Lib.N4_5ZQ

/-!
# Node 47.4: the choice of a candidate

`Sel`: countably many records with nested open sets. `Lrg n j`: the record `j` has the largest open set among the first `n` good ones (the first one with this
set). `Sel.locF`: this event is known from the remainder for tests in the open set of `j`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5ZQ (cb exists_cb)

variable {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Y] {P : Measure Ω} {h : Ω → HField} {m : ℂ → ℝ}

/-- Countably many records with open sets which increase to the open set of a limit. -/
structure Sel (P : Measure Ω) (h : Ω → HField) (m : ℂ → ℝ) (A : ℕ → Set Ω) (ρ : ℕ → Ω → X) (O : X → Set ℂ) (N : ℕ → ℕ → Set Ω)
    (Z : Ω → Y) (OZ : Ω → Set ℂ) (y : X → Y) : Prop where
  sub : ∀ k j, N k j ⊆ A j
  mono : ∀ j, Antitone fun k => N k j
  nullN : ∀ k j, NullMeasurableSet (N k j) P
  nullU : ∀ j q, NullMeasurableSet (A j ∩ {ω | cb q ⊆ O (ρ j ω)}) P
  locN : ∀ k j, Loc P h m (A j) (ρ j) O (N k j)
  locU : ∀ j q, Loc P h m (A j) (ρ j) O {ω | cb q ⊆ O (ρ j ω)}
  loc : ∀ j, ∀ D : Set X, MeasurableSet D → Loc P h m (A j) (ρ j) O (ρ j ⁻¹' D)
  my : Measurable y
  mZ : AEMeasurable Z P
  opn : ∀ᵐ ω ∂P, ∀ j, ω ∈ A j → IsOpen (O (ρ j ω))
  nest : ∀ᵐ ω ∂P, ∀ k i j, ω ∈ N k i → ω ∈ N k j → O (ρ i ω) ⊆ O (ρ j ω) ∨ O (ρ j ω) ⊆ O (ρ i ω)
  inZ : ∀ᵐ ω ∂P, ∀ k j, ω ∈ N k j → O (ρ j ω) ⊆ OZ ω
  late : ∀ᵐ ω ∂P, ∀ k, ∃ j, ω ∈ N k j
  lim : ∀ᵐ ω ∂P, ∀ s : ℕ → ℕ, (∀ᶠ k in atTop, ω ∈ N k (s k)) → Tendsto (fun k => y (ρ (s k) ω)) atTop (𝓝 (Z ω)) ∧
    ∀ M ⊆ OZ ω, IsCompact M → ∀ᶠ k in atTop, M ⊆ O (ρ (s k) ω)

variable {A : ℕ → Set Ω} {ρ : ℕ → Ω → X} {O : X → Set ℂ} {N : ℕ → ℕ → Set Ω} {Z : Ω → Y} {OZ : Ω → Set ℂ} {y : X → Y}

/-- The records `i` and `j` are good and the set of `j` lies in the set of `i`. -/
def Tn (ρ : ℕ → Ω → X) (O : X → Set ℂ) (N : ℕ → ℕ → Set Ω) (k i j : ℕ) : Set Ω := N k i ∩ N k j ∩ {ω | O (ρ j ω) ⊆ O (ρ i ω)}

/-- **The first record with the largest open set** among the first `n` good ones. -/
def Lrg (ρ : ℕ → Ω → X) (O : X → Set ℂ) (N : ℕ → ℕ → Set Ω) (k n j : ℕ) : Set Ω :=
  N k j ∩ {ω | ∀ i < n, ω ∈ N k i → O (ρ i ω) ⊆ O (ρ j ω) ∧ (O (ρ j ω) ⊆ O (ρ i ω) → j ≤ i)}

theorem sub_of_balls {U V : Set ℂ} (hU : IsOpen U) (hh : ∀ q, cb q ⊆ U → cb q ⊆ V) : U ⊆ V := fun z hz => by
  obtain ⟨q, h1, h2⟩ := exists_cb hU hz
  exact hh q h2 (mem_of_mem_nhds h1)

namespace Sel

variable (S : Sel P h m A ρ O N Z OZ y)
include S

theorem tn_null (k i j : ℕ) : NullMeasurableSet (Tn ρ O N k i j) P := by
  have h1 : NullMeasurableSet ((N k i ∩ N k j) \ ⋃ q, (A j ∩ {ω | cb q ⊆ O (ρ j ω)}) \ (A i ∩ {ω | cb q ⊆ O (ρ i ω)})) P :=
    ((S.nullN k i).inter (S.nullN k j)).diff (NullMeasurableSet.iUnion fun q => (S.nullU j q).diff (S.nullU i q))
  refine h1.congr ?_
  filter_upwards [S.opn] with ω a
  refine propext ⟨fun hh => ⟨hh.1, sub_of_balls (a j (S.sub k j hh.1.2)) fun q hq => ?_⟩, fun hh => ⟨hh.1, fun hu => ?_⟩⟩
  · by_contra hn
    exact hh.2 (mem_iUnion.2 ⟨q, ⟨S.sub k j hh.1.2, hq⟩, fun h' => hn h'.2⟩)
  · obtain ⟨q, h2, h3⟩ := mem_iUnion.1 hu
    exact h3 ⟨S.sub k i hh.1.1, fun _ hz => hh.2 (h2.2 hz)⟩

theorem tn_loc (k i j : ℕ) {v : HTest} (hv : OrthonormalTests (one v)) : Known P (observed (Rm v m h)) (Saf (A j) (ρ j) O v ∩ Tn ρ O N k i j) := by
  have h1 := Kn.inter (S.locN k i v hv) (S.locN k j v hv)
  have h2 := Kn.diff h1 (Kn.iUnion fun q => Kn.diff (S.locU j q v hv) (S.locU i q v hv))
  refine Kn.congr h2 ?_
  filter_upwards [S.opn] with ω a
  constructor
  · rintro ⟨h3, ⟨h4, h5⟩, h6⟩
    refine ⟨⟨⟨⟨S.sub k i h4, fun _ hz => h6 (h3.2 hz)⟩, h4⟩, ⟨h3, h5⟩⟩, fun hu => ?_⟩
    obtain ⟨q, h7, h8⟩ := mem_iUnion.1 hu
    exact h8 ⟨⟨S.sub k i h4, fun _ hz => h6 (h3.2 hz)⟩, fun _ hz => h6 (h7.2 hz)⟩
  · rintro ⟨⟨h3, h4⟩, h5⟩
    refine ⟨h4.1, ⟨h3.2, h4.2⟩, sub_of_balls (a j h4.1.1) fun q hq => ?_⟩
    by_contra hn
    exact h5 (mem_iUnion.2 ⟨q, ⟨h4.1, hq⟩, fun h' => hn h'.2⟩)

theorem fst_eq (k n j : ℕ) : ∀ᵐ ω ∂P, ω ∈ Lrg ρ O N k n j ↔
    ω ∈ N k j \ ⋃ i : Fin n, if (i : ℕ) < j then Tn ρ O N k i j else Tn ρ O N k i j \ Tn ρ O N k j i := by
  filter_upwards [S.nest] with ω a
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hu => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    split_ifs at hi with hij
    · exact absurd ((h2 i i.2 hi.1.1).2 hi.2) (not_le.2 hij)
    · exact hi.2 ⟨⟨h1, hi.1.1.1⟩, (h2 i i.2 hi.1.1.1).1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi hNi => ?_⟩
    have h3 : ω ∉ (if i < j then Tn ρ O N k i j else Tn ρ O N k i j \ Tn ρ O N k j i) := fun h' => h2 (mem_iUnion.2 ⟨⟨i, hi⟩, h'⟩)
    by_cases hij : i < j
    · rw [ite_eq_left hij] at h3
      have h4 : ¬ O (ρ j ω) ⊆ O (ρ i ω) := fun h' => h3 ⟨⟨hNi, h1⟩, h'⟩
      exact ⟨(a k i j hNi h1).resolve_right h4, fun h' => absurd h' h4⟩
    · rw [ite_eq_right hij] at h3
      refine ⟨?_, fun _ => not_lt.1 hij⟩
      by_contra h4
      exact h3 ⟨⟨⟨hNi, h1⟩, (a k i j hNi h1).resolve_left h4⟩, fun h' => h4 h'.2⟩

theorem fst_null (k n j : ℕ) : NullMeasurableSet (Lrg ρ O N k n j) P := by
  refine NullMeasurableSet.congr (s := N k j \ ⋃ i : Fin n, if (i : ℕ) < j then Tn ρ O N k i j else Tn ρ O N k i j \ Tn ρ O N k j i) ?_
    ((S.fst_eq k n j).mono fun ω h => propext h.symm)
  refine (S.nullN k j).diff (NullMeasurableSet.iUnion fun i => ?_)
  split_ifs
  exacts [S.tn_null k i j, (S.tn_null k i j).diff (S.tn_null k j i)]

/-- **The choice is a local event.** -/
theorem fst_loc (k n j : ℕ) : Loc P h m (A j) (ρ j) O (Lrg ρ O N k n j) := by
  intro v hv
  have h1 : ∀ i : Fin n, Known P (observed (Rm v m h)) (Saf (A j) (ρ j) O v ∩
      if (i : ℕ) < j then Tn ρ O N k i j else Tn ρ O N k i j \ Tn ρ O N k j i) := fun i => by
    split_ifs
    · exact S.tn_loc k i j hv
    · refine Kn.congr (Kn.diff (S.tn_loc k i j hv) (S.tn_loc k j i hv)) (ae_of_all _ fun ω => ⟨fun a => ⟨⟨a.1, a.2.1⟩, fun b => a.2.2 b.2⟩, fun a =>
        ⟨a.1.1, a.1.2, fun b => a.2 ⟨⟨S.sub k i b.1.2, fun _ hz => a.1.2.2 (a.1.1.2 hz)⟩, b⟩⟩⟩)
  refine Kn.congr (Kn.diff (S.locN k j v hv) (Kn.iUnion h1)) ?_
  filter_upwards [S.fst_eq k n j] with ω a
  constructor
  · rintro ⟨b1, b2⟩
    obtain ⟨b3, b4⟩ := a.1 b2
    refine ⟨⟨b1, b3⟩, fun hu => b4 ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact mem_iUnion.2 ⟨i, hi.2⟩
  · rintro ⟨⟨b1, b2⟩, b3⟩
    refine ⟨b1, a.2 ⟨b2, fun hu => b3 ?_⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact mem_iUnion.2 ⟨i, b1, hi⟩

end Sel

omit mΩ [MeasurableSpace X] in
/-- **Exactly one record is chosen.** -/
theorem fst_unique {k n i j : ℕ} (hi : i < n) (hj : j < n) {ω : Ω} (h1 : ω ∈ Lrg ρ O N k n i) (h2 : ω ∈ Lrg ρ O N k n j) : i = j := by
  obtain ⟨a1, a2⟩ := h1.2 j hj h2.1
  obtain ⟨b1, b2⟩ := h2.2 i hi h1.1
  exact le_antisymm (a2 b1) (b2 a1)

omit mΩ [MeasurableSpace X] in
theorem fst_exists {k n : ℕ} {ω : Ω} (hn : ∀ i j, ω ∈ N k i → ω ∈ N k j → O (ρ i ω) ⊆ O (ρ j ω) ∨ O (ρ j ω) ⊆ O (ρ i ω)) (h1 : ∃ j < n, ω ∈ N k j) :
    ∃ j < n, ω ∈ Lrg ρ O N k n j := by
  classical
  -- a good record with the largest set
  have h2 : ∃ j < n, ω ∈ N k j ∧ ∀ i < n, ω ∈ N k i → O (ρ i ω) ⊆ O (ρ j ω) := by
    induction n with
    | zero => obtain ⟨j, hj, -⟩ := h1; exact absurd hj (Nat.not_lt_zero j)
    | succ n ih =>
      by_cases h3 : ∃ j < n, ω ∈ N k j
      · obtain ⟨j, hj, h4, h5⟩ := ih h3
        by_cases h6 : ω ∈ N k n
        · rcases hn n j h6 h4 with h7 | h7
          · exact ⟨j, hj.trans (Nat.lt_succ_self n), h4, fun i hi hi' => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (fun a => h5 i a hi') fun a => a ▸ h7⟩
          · exact ⟨n, Nat.lt_succ_self n, h6, fun i hi hi' => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (fun a => (h5 i a hi').trans h7) fun a => a ▸ subset_rfl⟩
        · exact ⟨j, hj.trans (Nat.lt_succ_self n), h4, fun i hi hi' => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (fun a => h5 i a hi') fun a => absurd (a ▸ hi') h6⟩
      · obtain ⟨j, hj, h4⟩ := h1
        have hjn : j = n := (Nat.lt_succ_iff_lt_or_eq.1 hj).resolve_left fun a => h3 ⟨j, a, h4⟩
        refine ⟨j, hj, h4, fun i hi hi' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with a | a
        · exact absurd ⟨i, a, hi'⟩ h3
        · rw [a, hjn]
  obtain ⟨h3, h4, h5⟩ := Nat.find_spec h2
  refine ⟨Nat.find h2, h3, h4, fun i hi hi' => ⟨h5 i hi hi', fun h6 => Nat.find_min' h2 ⟨hi, hi', fun l hl hl' => (h5 l hl hl').trans h6⟩⟩⟩

end IGBlueprint.Lib.N47_4Fin
