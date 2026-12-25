import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib
import MoT.S13C0Def

/-!
# 13.M, order: the reading of the lengths along a ray, as a graph; comparison of two readings

`At γ d s i t v`: the point of the wall `s` at the time `t` in the bead `i` is on the open bank `s` of a piece of `d`, and lies at the length `v` from the opening
point. `Matched` is a statement on two such graphs (`matched_iff`). `extend`: if the reading `B` is a part of the increasing reading `V`, dense enough, then a
continuous reading `A` which is matched with `B` is matched with `V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical

namespace MoT.S13M

/-- See the head of the file. -/
def At (γ : ℝ) (d : CutData) (s : Side) (i : ℕ) (t : ℝ) (v : ℝ≥0∞) : Prop :=
  ∃ m x, (d.out m).isSome ∧ 0 < x ∧ d.idx m = i ∧ (d.piece m).u s x = t ∧ bankPos γ d.out s m x = v

/-- Two readings show the same length exactly at the same points. -/
def Same (A B : ℕ → ℝ → ℝ≥0∞ → Prop) : Prop := ∀ i t v i' t' w, A i t v → B i' t' w → ((i = i' ∧ t = t') ↔ v = w)

theorem Same.symm {A B : ℕ → ℝ → ℝ≥0∞ → Prop} (h : Same A B) : Same B A := fun i t v i' t' w hB hA =>
  ⟨fun e => ((h i' t' w i t v hA hB).1 ⟨e.1.symm, e.2.symm⟩).symm, fun e =>
    have := (h i' t' w i t v hA hB).2 e.symm; ⟨this.1.symm, this.2.symm⟩⟩

theorem matched_iff {γ : ℝ} {d e : CutData} {s t : Side} : Matched γ d s e t ↔
    (∀ m x, (d.out m).isSome → 0 < x → bankPos γ d.out s m x < ⊤) ∧ (∀ m x, (e.out m).isSome → 0 < x → bankPos γ e.out t m x < ⊤) ∧
      Same (At γ d s) (At γ e t) := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro h _ _ _ _ _ _ ⟨m, x, hm, hx, rfl, rfl, rfl⟩ ⟨m', y, hm', hy, rfl, rfl, rfl⟩
    exact h m m' x y hm hm' hx hy
  · intro h m m' x y hm hm' hx hy
    exact h _ _ _ _ _ _ ⟨m, x, hm, hx, rfl, rfl, rfl⟩ ⟨m', y, hm', hy, rfl, rfl, rfl⟩

/-- First the bead, then the time. -/
def Before {X : Type} (r : RawChain X) (i : ℕ) (t : ℝ) (i' : ℕ) (t' : ℝ) : Prop := lab r i < lab r i' ∨ (i = i' ∧ t < t')

/-- An increasing reading. -/
structure Inc {X : Type} (r : RawChain X) (G : ℕ → ℝ → ℝ≥0∞ → Prop) : Prop where
  mem : ∀ i t v, G i t v → (r i).isSome ∧ t ∈ Ioo (0 : ℝ) 1
  lt : ∀ i t v i' t' v', G i t v → G i' t' v' → Before r i t i' t' → v < v'
  uniq : ∀ i t v v', G i t v → G i t v' → v = v'

/-- Right and left continuity of a reading. -/
structure Cont (G : ℕ → ℝ → ℝ≥0∞ → Prop) : Prop where
  right : ∀ i t v w, G i t v → v < w → ∃ t' ∈ Ioo t 1, ∀ u v', u ∈ Ioo t t' → G i u v' → v' < w
  left : ∀ i t v w, G i t v → w < v → ∃ t' ∈ Ioo 0 t, ∀ u v', u ∈ Ioo t' t → G i u v' → w < v'

/-- Between any two points there is a point which is on both readings. -/
def Dense {X : Type} (r : RawChain X) (A B : ℕ → ℝ → ℝ≥0∞ → Prop) : Prop :=
  ∀ i t i' t', (r i).isSome → (r i').isSome → t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 → Before r i t i' t' →
    ∃ j u v w, A j u v ∧ B j u w ∧ Before r i t j u ∧ Before r j u i' t'

variable {X : Type} {r : RawChain X} {A V B : ℕ → ℝ → ℝ≥0∞ → Prop}

theorem before_same {i j : ℕ} {t t' u : ℝ} (h : Before r i t j u) (h' : Before r j u i t') : j = i ∧ u ∈ Ioo t t' := by
  rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨e, h'⟩
  · exact (lt_asymm h h').elim
  · subst e; exact (lt_irrefl _ h).elim
  · exact (lt_irrefl _ h').elim
  · exact ⟨rfl, h, h'⟩

theorem extend (hl : S13C0.Labelled r) (hA : Inc r A) (hV : Inc r V) (hBV : ∀ i t v, B i t v → V i t v) (hd : Dense r A B)
    (hc : Cont A) (h : Same A B) : Same A V := by
  -- the common value at a common point
  have com : ∀ {j u v w}, A j u v → B j u w → V j u v := fun {j u v w} a b => (h _ _ _ _ _ _ a b).1 ⟨rfl, rfl⟩ ▸ hBV _ _ _ b
  intro i t v i' t' w ha hv
  obtain ⟨hi, ht⟩ := hA.mem _ _ _ ha
  obtain ⟨hi', ht'⟩ := hV.mem _ _ _ hv
  constructor
  · rintro ⟨rfl, rfl⟩
    rcases lt_trichotomy v w with hlt | e | hlt
    · obtain ⟨t', h1, h2⟩ := hc.right _ _ _ _ ha hlt
      obtain ⟨j, u, v₁, w₁, a, b, h3, h4⟩ := hd i t i t' hi hi ht ⟨ht.1.trans h1.1, h1.2⟩ (.inr ⟨rfl, h1.1⟩)
      obtain ⟨rfl, hu⟩ := before_same h3 h4
      exact (lt_asymm (h2 u v₁ hu a) (hV.lt _ _ _ _ _ _ hv (com a b) h3)).elim
    · exact e
    · obtain ⟨t', h1, h2⟩ := hc.left _ _ _ _ ha hlt
      obtain ⟨j, u, v₁, w₁, a, b, h3, h4⟩ := hd i t' i t hi hi ⟨h1.1, h1.2.trans ht.2⟩ ht (.inr ⟨rfl, h1.2⟩)
      obtain ⟨rfl, hu⟩ := before_same h3 h4
      exact (lt_asymm (h2 u v₁ hu a) (hV.lt _ _ _ _ _ _ (com a b) hv h4)).elim
  · rintro rfl
    by_contra hne
    have tri : Before r i t i' t' ∨ Before r i' t' i t := by
      rcases lt_trichotomy (lab r i) (lab r i') with h1 | h1 | h1
      · exact .inl (.inl h1)
      · obtain rfl := hl i i' hi hi' h1
        rcases lt_trichotomy t t' with h2 | h2 | h2
        · exact .inl (.inr ⟨rfl, h2⟩)
        · exact (hne ⟨rfl, h2⟩).elim
        · exact .inr (.inr ⟨rfl, h2⟩)
      · exact .inr (.inl h1)
    rcases tri with hb | hb
    · obtain ⟨j, u, v₁, w₁, a, b, h3, h4⟩ := hd _ _ _ _ hi hi' ht ht' hb
      exact lt_asymm (hA.lt _ _ _ _ _ _ ha a h3) (hV.lt _ _ _ _ _ _ (com a b) hv h4)
    · obtain ⟨j, u, v₁, w₁, a, b, h3, h4⟩ := hd _ _ _ _ hi' hi ht' ht hb
      exact lt_asymm (hA.lt _ _ _ _ _ _ a ha h4) (hV.lt _ _ _ _ _ _ hv (com a b) h3)

/-- The part of a matched reading is matched. -/
theorem Same.part (h : Same A V) (hBV : ∀ i t v, B i t v → V i t v) : Same A B := fun i t v i' t' w a b => h i t v i' t' w a (hBV _ _ _ b)

end MoT.S13M
