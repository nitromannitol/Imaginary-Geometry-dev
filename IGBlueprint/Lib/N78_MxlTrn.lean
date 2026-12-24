import IGBlueprint.Lib.N78_1FinWrd
import IGBlueprint.Lib.N78_TrlFinLft

/-!
# Node 78.1: the lens of a seed does not see the choice of the lift

`lensProp` asks for a lens between any translate `k` of the two chosen lines. `LensAt e a b j k l`: the clause at the translate `k` of the lines `a`, `b`.

* `lensProp_iff_at`: `lensProp` is `∃ k, LensAt … k`.
* `lensAt_translate`, `exists_translate`: a translation of both lines moves `k` only.
* `lensAt_zero`: a lens at `k` is a lens at `0` of the translated pair, which is again a pair of ordered lifts (`ordered_translate`).
* `one_level`: only one `k` has a lens with the seed. The uniqueness of the lens and its law are in `N78_MxlLaw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxl
open IGBlueprint IGBlueprint.E3 IGBlueprint.SeedM IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- The lens of the seed between the translates `k` of the lines `a` and `b`. -/
def LensAt (e : Exp) (a b : Passage) (j : Bool) (k : ℤ) (l : Lens) : Prop :=
  (if e.side j then l.incident (a.translate k) (b.translate k) else l.incident (b.translate k) (a.translate (k + 1))) ∧
    (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = e.logSeed j) ∧ e.logSeed j ∈ points l.dom

theorem lensProp_iff_at {e : Exp} {x : DirectedPair} {j : Bool} {l : Lens} :
    lensProp e x j l ↔ ∃ k : ℤ, LensAt e (liftA x) (liftB x) j k l := by
  constructor
  · rintro ⟨⟨k, h1⟩, h2⟩; exact ⟨k, h1, h2⟩
  · rintro ⟨k, h1, h2⟩; exact ⟨⟨k, h1⟩, h2⟩

/-! ### Translations -/

theorem translate_zero (a : Passage) : a.translate 0 = a := by
  have h : (a.translate 0).pos = a.pos := deck_zero_comp _
  unfold Passage.translate at h ⊢
  cases a; simp only at h ⊢; rw [h]

theorem translate_translate (a : Passage) (m k : ℤ) : (a.translate m).translate k = a.translate (k + m) := by
  have h : ((a.translate m).translate k).pos = (a.translate (k + m)).pos := deck_comp k m a.pos
  unfold Passage.translate at h ⊢
  cases a; simp only at h ⊢; rw [h]

theorem lifts_translate {a : Passage} {A : Curve} (ha : a.lifts A) (m : ℤ) : (a.translate m).lifts A := by
  obtain ⟨p, -⟩ := proper_of_line ha.1
  have q := proper_deck p m
  refine ⟨⟨ha.1.1, q.cont, q.inj, q.lo, q.hi⟩, ?_⟩
  rw [← ha.2, exp_fun (a := a.translate m) q, exp_fun p]
  refine N1_2.ofFun_congr fun t ht => ?_
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · rw [lineArc_zero, lineArc_zero]
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · rw [lineArc_one, lineArc_one]
  rw [lineArc_mid ⟨h0, h1⟩, lineArc_mid ⟨h0, h1⟩, exp_pk, exp_pk]
  exact congrArg pt (N29_5Fin.exp_deck m _)

theorem ordered_translate {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) (m : ℤ) :
    orderedLifts (a.translate m) (b.translate m) x := by
  refine ⟨lifts_translate h.1 m, lifts_translate h.2.1 m, fun i => ?_⟩
  have h1 := h.2.2 (i + m)
  simp only [translate_translate] at h1 ⊢
  rwa [show i + 1 + m = i + m + 1 by ring]

variable {e : Exp} {a b : Passage} {j : Bool} {l l' : Lens} {k k' m : ℤ} {x : DirectedPair}

/-- **A translation of both lines moves the number of the translate only.** -/
theorem lensAt_translate : LensAt e (a.translate m) (b.translate m) j k l ↔ LensAt e a b j (k + m) l := by
  unfold LensAt
  simp only [translate_translate]
  rw [show k + 1 + m = k + m + 1 by ring]

/-- **`lensProp` does not change when both lines are translated.** -/
theorem exists_translate : (∃ k, LensAt e (a.translate m) (b.translate m) j k l) ↔ ∃ k, LensAt e a b j k l := by
  simp only [lensAt_translate]
  exact ⟨fun ⟨k, h⟩ => ⟨_, h⟩, fun ⟨k, h⟩ => ⟨k - m, by rwa [sub_add_cancel]⟩⟩

/-- **A lens at `k` is the lens at `0` of the translated pair.** -/
theorem lensAt_zero : LensAt e a b j k l ↔ LensAt e (a.translate k) (b.translate k) j 0 l := by
  rw [lensAt_translate, zero_add]

/-! ### Only one translate -/

theorem not_both {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (h1 : z ∈ upSet f) (h2 : z ∈ downSet f) : False := by
  obtain ⟨-, -, hd, -⟩ := hf.sides'
  exact Set.disjoint_left.1 hd h1 h2

/-- The strips between a line and its next translate are disjoint. -/
theorem strip_one {f : ℝ → ℂ} (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) {z : ℂ} (h1 : z ∈ upSet (deck k ∘ f))
    (h2 : z ∈ downSet (deck (k + 1) ∘ f)) (h1' : z ∈ upSet (deck k' ∘ f)) (h2' : z ∈ downSet (deck (k' + 1) ∘ f)) : k = k' := by
  rcases lt_trichotomy k k' with hk | hk | hk
  · exact (not_both (proper_deck hf (k + 1)) ((below_deck hf h (by omega : k + 1 ≤ k')).2 h1') h2).elim
  · exact hk
  · exact (not_both (proper_deck hf (k' + 1)) ((below_deck hf h (by omega : k' + 1 ≤ k)).2 h1) h2').elim

/-- The gap at `k` lies in the strip at `k`. -/
theorem gap_strip {f g : ℝ → ℂ} (h : Core f g) (k : ℤ) :
    upSet (deck k ∘ f) ∩ downSet (deck k ∘ g) ⊆ upSet (deck k ∘ f) ∩ downSet (deck (k + 1) ∘ f) ∧
      upSet (deck k ∘ g) ∩ downSet (deck (k + 1) ∘ f) ⊆ upSet (deck k ∘ f) ∩ downSet (deck (k + 1) ∘ f) := by
  have h1 := below_trans h.lf h.lg h.lo k
  have h2 := below_trans h.lg (proper_deck h.lf 1) h.hi k
  rw [deck_comp] at h2
  exact ⟨fun z hz => ⟨hz.1, h2.1 hz.2⟩, fun z hz => ⟨h1.2 hz.1, hz.2⟩⟩

/-- The seed of a lens at `k` lies in the strip at `k`. -/
theorem seed_strip (h : orderedLifts a b x) (hl : LensAt e a b j k l) :
    e.logSeed j ∈ upSet (deck k ∘ a.pos) ∩ downSet (deck (k + 1) ∘ a.pos) := by
  have hc := gap_strip (core_of_ordered h) k
  obtain ⟨h1, -, h3⟩ := hl
  have key : ∀ c d : Passage, l.incident c d → points l.dom ⊆ c.gapRegion d := by
    intro c d hi
    obtain ⟨q, -, hq⟩ := hi.2.1
    rw [hq]; exact connectedComponentIn_subset _ _
  split_ifs at h1
  · exact hc.1 (key _ _ h1 h3)
  · exact hc.2 (key _ _ h1 h3)

/-- **Only one translate has a lens with the seed.** -/
theorem one_level (h : orderedLifts a b x) (hl : LensAt e a b j k l) (hl' : LensAt e a b j k' l') : k = k' := by
  have hc := core_of_ordered h
  have h1 := seed_strip h hl
  have h2 := seed_strip h hl'
  exact strip_one hc.lf (hc.lo.trans hc.hi) h1.1 h1.2 h2.1 h2.2

end IGBlueprint.Lib.N78_Mxl
