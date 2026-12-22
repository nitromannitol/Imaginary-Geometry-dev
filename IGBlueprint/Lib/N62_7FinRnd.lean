import IGBlueprint.Lib.N62_7FinWrd
import IGBlueprint.Lib.N43_3FinMeaF

/-!
# Node 62.7: random steps

`Rnd E B`: on the event `E` the steps `B` are valid, their values are jointly measurable and their breaks are listed by
measurable points. `Rnd.word`: then the word is measurable. `Rnd.seen`, `Rnd.height`, `Rnd.inter`: the operations which lead
from the slit to the data of a chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω] {E : Set Ω} {B : Ω → Steps}

/-- Random steps which are measurable on an event. -/
structure Rnd (E : Set Ω) (B : Ω → Steps) : Prop where
  valid : ∀ ω ∈ E, (B ω).valid
  val : ∃ f : Ω × ℝ → ℝ, Measurable f ∧ ∀ ω ∈ E, ∀ t, (B ω).value t = f (ω, t)
  brk : ∃ (p : ℕ → Ω → ℝ) (q : ℕ → Set Ω), (∀ j, Measurable (p j)) ∧ (∀ j, MeasurableSet (q j)) ∧
    ∀ ω ∈ E, ∀ y, y ∈ (B ω).changes ↔ ∃ j, ω ∈ q j ∧ p j ω = y

/-- **The word of random steps is measurable.** -/
theorem Rnd.word (h : Rnd E B) (hE : MeasurableSet E) (k : ℝ) :
    ∃ W : Ω → Word, Measurable W ∧ ∀ ω ∈ E, (B ω).word k 0 0 = W ω := by
  obtain ⟨hv, ⟨f, hf, hfe⟩, ⟨p, q, hp, hq, hpq⟩⟩ := h
  let B' : Ω → Steps := fun ω => if ω ∈ E then B ω else ⟨fun _ => 0, ∅⟩
  have e1 : ∀ ω ∈ E, B' ω = B ω := fun ω hω => ite_eq_left hω
  have e2 : ∀ ω ∉ E, B' ω = ⟨fun _ => 0, ∅⟩ := fun ω hω => ite_eq_right hω
  refine ⟨fun ω => (B' ω).word k 0 0, ?_, fun ω hω => by show _ = (B' ω).word k 0 0; rw [e1 ω hω]⟩
  refine N43_3Fin.mea_stepWord (B := B') (p := p) (q := fun j ω => ω ∈ E ∧ ω ∈ q j) (fun ω => ?_) ?_ hp
    (fun j => hE.inter (hq j)) (fun ω y => ?_) k
  · by_cases hω : ω ∈ E
    · rw [e1 ω hω]; exact hv ω hω
    · rw [e2 ω hω]; exact fun y _ => Eventually.of_forall fun _ => rfl
  · have e : (fun x : Ω × ℝ => (B' x.1).value x.2) = fun x => if x.1 ∈ E then f x else 0 := by
      funext x
      by_cases hω : x.1 ∈ E
      · rw [e1 _ hω, ite_eq_left hω]; exact hfe _ hω _
      · rw [e2 _ hω, ite_eq_right hω]
    rw [e]
    exact Measurable.ite (hE.preimage measurable_fst) hf measurable_const
  · by_cases hω : ω ∈ E
    · rw [e1 ω hω, hpq ω hω]; simp [hω]
    · rw [e2 ω hω]; simp [hω]

theorem Rnd.congr {B' : Ω → Steps} (h : Rnd E B) (he : ∀ ω ∈ E, B' ω = B ω) : Rnd E B' := by
  obtain ⟨hv, ⟨f, hf, hfe⟩, ⟨p, q, hp, hq, hpq⟩⟩ := h
  exact ⟨fun ω hω => he ω hω ▸ hv ω hω, ⟨f, hf, fun ω hω t => by rw [he ω hω]; exact hfe ω hω t⟩,
    ⟨p, q, hp, hq, fun ω hω y => by rw [he ω hω]; exact hpq ω hω y⟩⟩

theorem Rnd.height (h : Rnd E B) (u : ℝ) : Rnd E fun ω => (B ω).withHeight u := by
  obtain ⟨hv, ⟨f, hf, hfe⟩, hb⟩ := h
  refine ⟨fun ω hω y hy => ?_, ⟨fun x => f x + u, hf.add_const _, fun ω hω t => ?_⟩, hb⟩
  · filter_upwards [hv ω hω y hy] with z hz
    show (B ω).value z + u = (B ω).value y + u
    rw [hz]
  · show (B ω).value t + u = _
    rw [hfe ω hω]

/-- The steps seen from the point `u` towards the side `s`. -/
def seen (s : Side) (u : ℝ) (b : Steps) : Steps :=
  ⟨fun x => s.sign * b.value (u + s.sign*x), b.changes.image fun x => s.sign*(x-u)⟩

theorem Rnd.seen (h : Rnd E B) (s : Side) {u : Ω → ℝ} (hu : Measurable u) : Rnd E fun ω => seen s (u ω) (B ω) := by
  obtain ⟨hv, ⟨f, hf, hfe⟩, ⟨p, q, hp, hq, hpq⟩⟩ := h
  refine ⟨fun ω hω y hy => ?_, ⟨fun x => s.sign * f (x.1, u x.1 + s.sign * x.2), ?_, fun ω hω t => ?_⟩,
    ⟨fun j ω => s.sign * (p j ω - u ω), q, fun j => ((hp j).sub hu).const_mul _, hq, fun ω hω y => ?_⟩⟩
  · have h1 : u ω + s.sign * y ∉ (B ω).changes := fun h =>
      hy (Finset.mem_image.2 ⟨_, h, by rw [add_sub_cancel_left, sign_cancel]⟩)
    have hc : Continuous fun y : ℝ => u ω + s.sign * y := by fun_prop
    filter_upwards [(hc.tendsto y).eventually (hv ω hω _ h1)] with z hz
    show s.sign * (B ω).value (u ω + s.sign * z) = s.sign * (B ω).value (u ω + s.sign * y)
    rw [hz]
  · refine Measurable.const_mul (hf.comp (measurable_fst.prodMk ?_)) _
    exact (hu.comp measurable_fst).add (measurable_snd.const_mul _)
  · show s.sign * (B ω).value (u ω + s.sign * t) = _
    rw [hfe ω hω]
  · show y ∈ (B ω).changes.image (fun x => s.sign*(x-u ω)) ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, h1, h2⟩ := (hpq ω hω x).1 hx
      exact ⟨j, h1, by show s.sign * (p j ω - u ω) = _; rw [h2]⟩
    · rintro ⟨j, h1, h2⟩
      exact ⟨p j ω, (hpq ω hω _).2 ⟨j, h1, rfl⟩, h2⟩

theorem meas_target : Measurable fun x : ℝ × ℝ => (value (targetMap (-x.1) (realPt x.2))).re := by
  have e : (fun x : ℝ × ℝ => (value (targetMap (-x.1) (realPt x.2))).re) =
      fun x => if x.2 = x.1 then 0 else x.1 * x.2 / (x.1 - x.2) := by
    funext x
    split_ifs with h
    · have h1 : (x.2 : ℂ) = -((-x.1 : ℝ) : ℂ) := by rw [h]; push_cast; ring
      show (value (if (x.2 : ℂ) = -((-x.1 : ℝ) : ℂ) then pole else _)).re = 0
      rw [ite_eq_left h1]
      simp [value, pole]
    · exact target_real h
  rw [e]
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const
    ((measurable_fst.mul measurable_snd).div (measurable_fst.sub measurable_snd))

theorem Rnd.inter (h : Rnd E B) (k : ℝ) {r : Ω → ℝ} (hr : Measurable r) (hr0 : ∀ ω ∈ E, 0 < r ω) :
    Rnd E fun ω => Arrival.intermediate k (r ω) (B ω) := by
  have hv := h.valid
  obtain ⟨-, ⟨f, hf, hfe⟩, ⟨p, q, hp, hq, hpq⟩⟩ := h
  refine ⟨fun ω hω => intermediate_valid (hv ω hω) k (hr0 ω hω),
    ⟨fun x => f (x.1, (value (targetMap (-r x.1) (realPt x.2))).re) - (if r x.1 < x.2 then period k else 0), ?_, fun ω hω t => ?_⟩,
    ⟨fun j => Nat.casesOn j r fun i ω => r ω * p i ω / (p i ω + r ω),
      fun j => Nat.casesOn j univ fun i => q i ∩ {ω | p i ω ≠ -r ω}, fun j => ?_, fun j => ?_, fun ω hω y => ?_⟩⟩
  · have hr1 : Measurable fun x : Ω × ℝ => r x.1 := hr.comp measurable_fst
    refine Measurable.sub (hf.comp (measurable_fst.prodMk (meas_target.comp (hr1.prodMk measurable_snd)))) ?_
    exact Measurable.ite (measurableSet_lt hr1 measurable_snd) measurable_const measurable_const
  · show (B ω).value _ - _ = _
    rw [hfe ω hω]
  · cases j with
    | zero => exact hr
    | succ i => exact (hr.mul (hp i)).div ((hp i).add hr)
  · cases j with
    | zero => exact MeasurableSet.univ
    | succ i => exact (hq i).inter (measurableSet_eq_fun (hp i) hr.neg).compl
  · show y ∈ insert (r ω) (((B ω).changes.erase (-r ω)).image (fun x => r ω*x/(x+r ω))) ↔ _
    rw [Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨0, trivial, rfl⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hx
        obtain ⟨j, h3, h4⟩ := (hpq ω hω x).1 h2
        exact ⟨j+1, ⟨h3, by show p j ω ≠ _; rw [h4]; exact h1⟩, by show r ω * p j ω / (p j ω + r ω) = _; rw [h4]⟩
    · rintro ⟨j, h1, h2⟩
      cases j with
      | zero => exact .inl h2.symm
      | succ i => exact .inr ⟨p i ω, Finset.mem_erase.2 ⟨h1.2, (hpq ω hω _).2 ⟨i, h1.1, rfl⟩⟩, h2⟩

end IGBlueprint.Lib.N62_7Fin
