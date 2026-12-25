import MoT.Anc6EDef

/-!
# 6.P9, part E: one entry of the sample for each component, the same for all levels (09-marks 312 to 317). No probability.

`Sel n g i`: at the level `-n` the component `g` is sent to the entry `i`. The level does not matter (`Match.same`), so there is one map `e` (`Match.exists_map`).
The proof uses only the order: on each level the image is an initial segment of the entries which reach the level.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S06P9

variable {ι : Type}

/-- `A`: the entries, `lab` their labels; `R n i`, `G n g`: the entry, the component reaches the level `-n`; `rk n g`: the number of `g` on the level `-n`. -/
structure Match (before : ι → ι → Prop) (A : ℕ → Prop) (lab : ℕ → ℝ) (R : ℕ → ℕ → Prop) (G : ℕ → ι → Prop) (Sel : ℕ → ι → ℕ → Prop)
    (rk : ℕ → ι → ℕ) : Prop where
  ex : ∀ n g, G n g → ∃ i, Sel n g i
  spec : ∀ n g i, Sel n g i → A i ∧ R n i ∧ G n g ∧ ∀ m, R m i ↔ G m g
  order : ∀ n g i g' i', Sel n g i → Sel n g' i' → (before g g' ↔ lab i < lab i')
  low : ∀ n g i i', Sel n g i → A i' → R n i' → lab i' < lab i → ∃ g', Sel n g' i'
  rank : ∀ n g i g' i', Sel n g i → Sel n g' i' → before g g' → rk n g < rk n g'
  inj : ∀ i j, A i → A j → lab i = lab j → i = j
  mono : ∀ n m g, n ≤ m → G n g → G m g
  reach : ∀ g, ∃ n, G n g
  mono' : ∀ n m i, n ≤ m → R n i → R m i
  reach' : ∀ i, A i → ∃ n, R n i
  irr : ∀ g, ¬ before g g
  tot : ∀ g g', before g g' ∨ g = g' ∨ before g' g

namespace Match

variable {before : ι → ι → Prop} {A : ℕ → Prop} {lab : ℕ → ℝ} {R : ℕ → ℕ → Prop} {G : ℕ → ι → Prop} {Sel : ℕ → ι → ℕ → Prop} {rk : ℕ → ι → ℕ}
  (M : Match before A lab R G Sel rk)
include M

/-- The entry does not depend on the level. -/
theorem same (n m : ℕ) : ∀ (k : ℕ) (g : ι) (i j : ℕ), rk n g = k → Sel n g i → Sel m g j → i = j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro g i j hk hi hj
    obtain ⟨a1, a2, a3, a4⟩ := M.spec _ _ _ hi
    obtain ⟨b1, b2, b3, b4⟩ := M.spec _ _ _ hj
    rcases lt_trichotomy (lab i) (lab j) with h | h | h
    · obtain ⟨g', hg'⟩ := M.low m g j i hj a1 ((a4 m).2 b3) h
      have hb : before g' g := (M.order _ _ _ _ _ hg' hj).2 h
      obtain ⟨i', hi'⟩ := M.ex n g' (((M.spec _ _ _ hg').2.2.2 n).1 a2)
      have e := ih _ (hk ▸ M.rank _ _ _ _ _ hi' hi hb) g' i' i rfl hi' hg'
      have := (M.order _ _ _ _ _ hi' hi).1 hb
      rw [e] at this
      exact absurd this (lt_irrefl _)
    · exact M.inj _ _ a1 b1 h
    · obtain ⟨g', hg'⟩ := M.low n g i j hi b1 ((b4 n).2 a3) h
      have hb : before g' g := (M.order _ _ _ _ _ hg' hi).2 h
      obtain ⟨j', hj'⟩ := M.ex m g' (((M.spec _ _ _ hg').2.2.2 m).1 b2)
      have e := ih _ (hk ▸ M.rank _ _ _ _ _ hg' hi hb) g' j j' rfl hg' hj'
      have := (M.order _ _ _ _ _ hj' hj).1 hb
      rw [← e] at this
      exact absurd this (lt_irrefl _)

theorem exists_map : ∃ e : ι → ℕ, ∀ n g, G n g → Sel n g (e g) := by
  have h : ∀ g, ∃ i, ∃ n, Sel n g i := fun g => by
    obtain ⟨n, hn⟩ := M.reach g
    obtain ⟨i, hi⟩ := M.ex n g hn
    exact ⟨i, n, hi⟩
  choose e m he using h
  refine ⟨e, fun n g hg => ?_⟩
  obtain ⟨i, hi⟩ := M.ex n g hg
  rwa [← M.same n (m g) _ g i (e g) rfl hi (he g)]

/-- **The components are in the order of the labels, and an entry before one of them is one of them.** -/
theorem embed {e : ι → ℕ} (he : ∀ n g, G n g → Sel n g (e g)) :
    Function.Injective e ∧ (∀ g g', before g g' ↔ lab (e g) < lab (e g')) ∧
      ∀ g i, A i → lab i < lab (e g) → ∃ g', e g' = i ∧ before g' g := by
  have two : ∀ g g', ∃ n, G n g ∧ G n g' := fun g g' => by
    obtain ⟨n, hn⟩ := M.reach g
    obtain ⟨m, hm⟩ := M.reach g'
    exact ⟨max n m, M.mono _ _ _ (le_max_left _ _) hn, M.mono _ _ _ (le_max_right _ _) hm⟩
  have ho : ∀ g g', before g g' ↔ lab (e g) < lab (e g') := fun g g' => by
    obtain ⟨n, h1, h2⟩ := two g g'
    exact M.order n _ _ _ _ (he n g h1) (he n g' h2)
  refine ⟨fun g g' hgg => ?_, ho, fun g i hi hl => ?_⟩
  · rcases M.tot g g' with h | h | h
    · exact absurd ((ho _ _).1 h) (by rw [hgg]; exact lt_irrefl _)
    · exact h
    · exact absurd ((ho _ _).1 h) (by rw [hgg]; exact lt_irrefl _)
  · obtain ⟨n, hn⟩ := M.reach g
    obtain ⟨m, hm⟩ := M.reach' i hi
    have h1 := M.mono _ _ _ (le_max_left n m) hn
    obtain ⟨g₀, h2⟩ := M.low _ g (e g) i (he _ g h1) hi (M.mono' _ _ _ (le_max_right n m) hm) hl
    have e1 : e g₀ = i := M.same _ _ _ g₀ _ _ rfl (he _ g₀ (M.spec _ _ _ h2).2.2.1) h2
    exact ⟨g₀, e1, (ho _ _).2 (by rwa [e1])⟩

end Match

/-- An initial segment of the entries is one of the two sets of `Initial`. -/
theorem initial_of_low {r : RawChain HField} (hpos : ∀ i, (r i).isSome → 0 < lab r i)
    (hinj : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) {J : Set ℕ} (hJ : ∀ i ∈ J, (r i).isSome)
    (hlow : ∀ i ∈ J, ∀ j, (r j).isSome → lab r j < lab r i → j ∈ J) : Anc6.Initial r (⨆ i ∈ J, ENNReal.ofReal (lab r i)) J := by
  set Λ := ⨆ i ∈ J, ENNReal.ofReal (lab r i)
  have hle : ∀ i ∈ J, ENNReal.ofReal (lab r i) ≤ Λ := fun i hi => le_iSup₂ (f := fun i (_ : i ∈ J) => ENNReal.ofReal (lab r i)) i hi
  have hlt : ∀ j, (r j).isSome → ENNReal.ofReal (lab r j) < Λ → j ∈ J := fun j hj h => by
    obtain ⟨i, h1⟩ := lt_iSup_iff.1 h
    obtain ⟨hi, h1⟩ := lt_iSup_iff.1 h1
    exact hlow i hi j hj ((ENNReal.ofReal_lt_ofReal_iff (hpos i (hJ i hi))).1 h1)
  by_cases hm : ∃ i ∈ J, ENNReal.ofReal (lab r i) = Λ
  · obtain ⟨i, hi, e⟩ := hm
    refine Or.inr (Subset.antisymm (fun j hj => ⟨hJ j hj, hle j hj⟩) fun j hj => ?_)
    rcases hj.2.lt_or_eq with h | h
    · exact hlt j hj.1 h
    · rw [← e, ENNReal.ofReal_eq_ofReal_iff (hpos j hj.1).le (hpos i (hJ i hi)).le] at h
      rwa [hinj j i hj.1 (hJ i hi) h]
  · push Not at hm
    exact Or.inl (Subset.antisymm (fun j hj => ⟨hJ j hj, lt_of_le_of_ne (hle j hj) (hm j hj)⟩) fun j hj => hlt j hj.1 hj.2)

end MoT.S06P9
