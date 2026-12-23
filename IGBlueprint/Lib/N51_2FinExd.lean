import IGBlueprint.Lib.N51_2FinLvm
import IGBlueprint.Lib.N51_2FinCor

/-!
# Node 51.2: one more level, seen from the first visit of a new set

Deterministic part: a curve whose cut at level `k` is in `A` and which reaches level `k + 1` visits one of two disjoint closed sets, and
leaves through `F` afterwards.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_4Fin

local notation "I" => unitInterval

variable {α : Type} {F : Set Sph} {Q : α → Set Sph}

/-- The curves in `A` whose missed sets are exactly those with a label in `P`. -/
def missP (Q : α → Set Sph) (P : Set α) (A : Set Curve) : Set Curve := {q | q ∈ A ∧ ∀ a, a ∈ P ↔ Disjoint q.trace (Q a)}

/-- The curves at level `k` with a cut in `A` which do not meet `E'` or `x`. -/
def pre (F : Set Sph) (Q : α → Set Sph) (k : ℕ) (P : Set α) (A : Set Curve) (E' : Set Sph) (x : Sph) : Set Curve :=
  {q | (reach F Q k q ∧ cut F Q k q ∈ missP Q P A) ∧ Disjoint q.trace E' ∧ Disjoint q.trace {x}}

theorem measurable_missP [Finite α] (hQ : ∀ a, IsClosed (Q a)) (P : Set α) {A : Set Curve} (hA : MeasurableSet A) :
    MeasurableSet (missP Q P A) := by
  refine hA.inter ?_
  have e : {q : Curve | ∀ a, a ∈ P ↔ Disjoint q.trace (Q a)} = ⋂ a, {q | a ∈ P ↔ Disjoint q.trace (Q a)} := by
    ext q; simp only [mem_iInter]; rfl
  show MeasurableSet {q : Curve | ∀ a, a ∈ P ↔ Disjoint q.trace (Q a)}
  rw [e]
  refine MeasurableSet.iInter fun a => ?_
  by_cases h : a ∈ P
  · simpa only [h, true_iff] using measurable_disj (hQ a)
  · convert (measurable_disj (hQ a)).compl using 1
    ext q
    show (a ∈ P ↔ Disjoint q.trace (Q a)) ↔ ¬ Disjoint q.trace (Q a)
    simp only [h, false_iff]

theorem first_two {E₁ E₂ : Set Sph} (h1 : IsClosed E₁) (h2 : IsClosed E₂) (hd : Disjoint E₁ E₂) {c : Curve} {s : ℝ} (hs : s ∈ I)
    (h : c.run s ∈ E₁ ∪ E₂) :
    (c.firstTime E₁ ≤ s ∧ c.run (c.firstTime E₁) ∈ E₁ ∧ Disjoint (c.part 0 (c.firstTime E₁)).trace E₂) ∨
      (c.firstTime E₂ ≤ s ∧ c.run (c.firstTime E₂) ∈ E₂ ∧ Disjoint (c.part 0 (c.firstTime E₂)).trace E₁) := by
  have key : ∀ {E₁ E₂ : Set Sph}, IsClosed E₁ → Disjoint E₁ E₂ → c.run s ∈ E₁ → (c.firstTime E₁ ≤ c.firstTime E₂) →
      c.firstTime E₁ ≤ s ∧ c.run (c.firstTime E₁) ∈ E₁ ∧ Disjoint (c.part 0 (c.firstTime E₁)).trace E₂ := by
    intro E₁ E₂ h1 hd h3 h4
    have h5 := run_ft h1 ⟨s, hs, h3⟩
    refine ⟨ft_le' hs h3, h5, ?_⟩
    rw [N49_3Fin.trace_part c (ft_mem _ _), disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ h6
    have h7 := ft_le' ⟨hu.1, hu.2.trans (ft_mem _ _).2⟩ h6
    have h8 : u = c.firstTime E₁ := le_antisymm hu.2 (h4.trans h7)
    rw [h8] at h6
    exact disjoint_left.1 hd h5 h6
  have key' : ∀ {E₁ E₂ : Set Sph}, IsClosed E₁ → IsClosed E₂ → Disjoint E₁ E₂ → c.run s ∈ E₁ →
      (c.firstTime E₁ ≤ s ∧ c.run (c.firstTime E₁) ∈ E₁ ∧ Disjoint (c.part 0 (c.firstTime E₁)).trace E₂) ∨
      (c.firstTime E₂ ≤ s ∧ c.run (c.firstTime E₂) ∈ E₂ ∧ Disjoint (c.part 0 (c.firstTime E₂)).trace E₁) := by
    intro E₁ E₂ h1 h2 hd h3
    rcases le_or_gt (c.firstTime E₁) (c.firstTime E₂) with h4 | h4
    · exact Or.inl (key h1 hd h3 h4)
    · have h5 := ft_le' hs h3
      by_cases h6 : ∃ t ∈ I, c.run t ∈ E₂
      · have h7 := run_ft h2 h6
        refine Or.inr ⟨h4.le.trans h5, h7, ?_⟩
        rw [N49_3Fin.trace_part c (ft_mem _ _), disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ h6
        exact absurd (ft_le' ⟨hu.1, hu.2.trans (ft_mem _ _).2⟩ h6) (not_le.2 (hu.2.trans_lt h4))
      · refine Or.inl ⟨h5, run_ft h1 ⟨s, hs, h3⟩, ?_⟩
        rw [N49_3Fin.trace_part c (ft_mem _ _), disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ h7
        exact h6 ⟨u, ⟨hu.1, hu.2.trans (ft_mem _ _).2⟩, h7⟩
  rcases h with h | h
  · exact key' h1 h2 hd h
  · exact (key' h2 h1 hd.symm h).symm

section Closed
variable [Finite α] (hF : IsClosed F) (hQ : ∀ a, IsClosed (Q a)) (hd : ∀ a, Disjoint (Q a) F)
include hF hQ hd

omit hd in
theorem measurable_pre (k : ℕ) (P : Set α) {A : Set Curve} (hA : MeasurableSet A) {E' : Set Sph} (hE : IsClosed E') (x : Sph) :
    MeasurableSet (pre F Q k P A E' x) :=
  (measurable_lvl hF hQ k (measurable_missP hQ P hA)).inter ((measurable_disj hE).inter (measurable_disj isClosed_singleton))

theorem exit_one {E E' : Set Sph} {P : Set α} {A : Set Curve} {k : ℕ} {c : Curve} {x : Sph} (hE : E ⊆ ⋃ a ∈ P, Q a)
    (hr : reach F Q k c) (hA : cut F Q k c ∈ missP Q P A) {s t : ℝ} (hsx : ∀ u ∈ Icc 0 s, c.run u ≠ x)
    (hst : s ≤ t) (ht : t ≤ 1) (hF' : c.run t ∈ F)
    (h1 : c.firstTime E ≤ s) (h2 : c.run (c.firstTime E) ∈ E) (h3 : Disjoint (c.part 0 (c.firstTime E)).trace E') :
    c ∈ exitIn E (pre F Q k P A E' x) F := by
  have hσ := ft_mem E c
  have h4 : lev F Q k c ≤ c.firstTime E := by
    by_contra h5
    obtain ⟨a, ha, h6⟩ := mem_iUnion₂.1 (hE h2)
    have h7 := mis_iff.2 ((hA.2 a).1 ha)
    exact h7 _ ⟨hσ.1, (not_le.1 h5).le⟩ h6
  have h5 := reach_part hF hQ hσ hr h4
  have h6 := (lev_prefix hF hQ hd ⟨_, hσ, rfl⟩ h5).2
  refine ⟨⟨hits_iff.2 ⟨_, hσ, h2⟩, ⟨h5, ?_⟩, h3, ?_⟩, t, ⟨h1.trans hst, ht⟩, hF'⟩
  · show cut F Q k (c.part 0 (c.firstTime E)) ∈ _
    rw [← h6]; exact hA
  · show Disjoint (c.part 0 (c.firstTime E)).trace {x}
    rw [N49_3Fin.trace_part c hσ, disjoint_singleton_right]
    rintro ⟨u, hu, h7⟩
    exact hsx u ⟨hu.1, hu.2.trans h1⟩ h7

theorem exit_two {P : Set α} {A : Set Curve} {k : ℕ} {c : Curve} {x : Sph} (hx : ∀ t ∈ I, c.run t = x → t = 1) (hxF : x ∉ F)
    (hr : reach F Q (k + 1) c) (hA : cut F Q k c ∈ missP Q P A) : ∃ y ∈ ⋃ a ∈ P, Q a, y ≠ x ∧
    ∀ E₁ E₂ : Set Sph, IsClosed E₁ → IsClosed E₂ → Disjoint E₁ E₂ → E₁ ⊆ ⋃ a ∈ P, Q a → E₂ ⊆ ⋃ a ∈ P, Q a → y ∈ E₁ ∪ E₂ →
      c ∈ exitIn E₁ (pre F Q k P A E₂ x) F ∨ c ∈ exitIn E₂ (pre F Q k P A E₁ x) F := by
  obtain ⟨a, h1, h2, h3, s, hs, h4⟩ := lev_spec hF hQ hr
  have haP : a ∈ P := (hA.2 a).2 (mis_iff.1 h1)
  have hsI : s ∈ I := ⟨hs.1, hs.2.trans h2.2⟩
  have hs1 : c.run s ≠ x := fun h => hxF (by
    have h5 := hx s hsI h
    have h6 : lev F Q (k + 1) c = s := le_antisymm (by rw [h5]; exact h2.2) hs.2
    rw [h6, h] at h3
    exact h3)
  have hsx : ∀ u ∈ Icc 0 s, c.run u ≠ x := fun u hu h => hs1 (by
    have h5 := hx u ⟨hu.1, hu.2.trans hsI.2⟩ h
    have h6 : u = s := le_antisymm hu.2 (by rw [h5]; exact hsI.2)
    rwa [h6] at h)
  refine ⟨c.run s, mem_iUnion₂.2 ⟨a, haP, h4⟩, hs1, fun E₁ E₂ hE1 hE2 hE hE1' hE2' hy => ?_⟩
  rcases first_two hE1 hE2 hE hsI hy with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩
  · exact Or.inl (exit_one hF hQ hd hE1' hr.1 hA hsx hs.2 h2.2 h3 h5 h6 h7)
  · exact Or.inr (exit_one hF hQ hd hE2' hr.1 hA hsx hs.2 h2.2 h3 h5 h6 h7)

theorem pre_level {E E' : Set Sph} {P : Set α} {A : Set Curve} {k : ℕ} {c : Curve} {x : Sph} (h : c ∈ cutIn E (pre F Q k P A E' x)) :
    reach F Q k c ∧ cut F Q k c ∈ missP Q P A := by
  obtain ⟨_, ⟨h1, h2⟩, _⟩ := h
  obtain ⟨h3, h4⟩ := lev_prefix hF hQ hd ⟨_, ft_mem E c, rfl⟩ h1
  exact ⟨h3, by rw [h4]; exact h2⟩

omit hF hQ hd [Finite α] in
theorem pre_disj {E E' : Set Sph} (hE : IsClosed E) (hE' : IsClosed E') {P : Set α} {A : Set Curve} {k : ℕ} {x : Sph} :
    Disjoint (cutIn E (pre F Q k P A E' x)) (cutIn E' (pre F Q k P A E x)) := by
  rw [disjoint_left]
  rintro c ⟨h1, _, h2, _⟩ ⟨h3, _, h4, _⟩
  have h5 := run_ft hE (hits_iff.1 h1)
  have h6 := run_ft hE' (hits_iff.1 h3)
  have h2 : Disjoint (c.part 0 (c.firstTime E)).trace E' := h2
  have h4 : Disjoint (c.part 0 (c.firstTime E')).trace E := h4
  rw [N49_3Fin.trace_part c (ft_mem _ _), disjoint_left] at h2 h4
  rcases le_total (c.firstTime E) (c.firstTime E') with h | h
  · exact h4 ⟨_, ⟨(ft_mem _ _).1, h⟩, rfl⟩ h5
  · exact h2 ⟨_, ⟨(ft_mem _ _).1, h⟩, rfl⟩ h6

end Closed

end IGBlueprint.Lib.N51_2Fin
