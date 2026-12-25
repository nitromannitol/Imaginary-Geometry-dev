import MoT.S06P2F
import MoT.S06P2G

/-!
# P5, part V: a countable family of times in one increasing sequence

`vals τ ω` is the set of the finite values of the times `τ i ω`. If they are stopping times then so are the times `nthTime (vals τ ω) k`, the values
in their order. With a constant filtration: if they are measurable then so are the ordered values.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P5

open Anc6 Sk06 S06P2

variable {Ω ι : Type}

/-- The finite values of a family of times. -/
def vals (τ : ι → Ω → WithTop ℝ≥0) (ω : Ω) : Set ℝ≥0 := {t | ∃ i, τ i ω = t}

/-- The time `τ` where `B` holds, else `⊤`. -/
def onSet (B : Set Ω) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 := if ω ∈ B then τ ω else ⊤

theorem onSet_eq {B : Set Ω} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0} : onSet B τ ω = t ↔ ω ∈ B ∧ τ ω = t := by
  unfold onSet
  by_cases h : ω ∈ B
  · simp [h]
  · rw [ite_eq_right h]
    exact ⟨fun e => absurd e WithTop.top_ne_coe, fun e => absurd e.1 h⟩

theorem inf_vals (τ : ι → Ω → WithTop ℝ≥0) (q : ℝ≥0 → Prop) (ω : Ω) :
    inf {t ∈ vals τ ω | q t} = ⨅ i, if ∃ t : ℝ≥0, τ i ω = t ∧ q t then τ i ω else ⊤ := by
  refine le_antisymm (le_iInf fun i => ?_) (le_sInf ?_)
  · by_cases h : ∃ t : ℝ≥0, τ i ω = t ∧ q t
    · rw [ite_eq_left h]
      obtain ⟨t, h1, h2⟩ := h
      rw [h1]; exact inf_le ⟨⟨i, h1⟩, h2⟩
    · rw [ite_eq_right h]; exact le_top
  · rintro _ ⟨t, ⟨⟨i, hi⟩, h2⟩, rfl⟩
    refine (iInf_le _ i).trans ?_
    rw [ite_eq_left ⟨t, hi, h2⟩, hi]

section Stop

variable [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

theorem stop_onSet {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {B : Set Ω} (hB : MeasurableSet[hτ.measurableSpace] B) :
    IsStoppingTime ℱ (onSet B τ) := by
  intro t
  have e : {ω | onSet B τ ω ≤ t} = B ∩ {ω | τ ω ≤ t} := by
    ext ω
    by_cases h : ω ∈ B
    · simp [onSet, h]
    · simp only [onSet, mem_ofPred_eq, mem_inter_iff, h, false_and, iff_false]
      exact not_le.2 (WithTop.coe_lt_top t)
  rw [e]
  exact ((hτ.measurableSet B).1 hB).2 t

theorem stop_nth [Countable ι] [ℱ.IsRightContinuous] {τ : ι → Ω → WithTop ℝ≥0} (hτ : ∀ i, IsStoppingTime ℱ (τ i)) (k : ℕ) :
    IsStoppingTime ℱ fun ω => nthTime (vals τ ω) k := by
  induction k with
  | zero =>
    have e : (fun ω => nthTime (vals τ ω) 0) = fun ω => ⨅ i, τ i ω := by
      funext ω
      have h := inf_vals τ (fun _ => True) ω
      simp only [and_true] at h
      refine Eq.trans h (iInf_congr fun i => ?_)
      by_cases h : ∃ t : ℝ≥0, τ i ω = t
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        by_contra hn
        exact h ⟨_, (WithTop.coe_untop _ (Ne.symm hn)).symm⟩
    rw [e]
    exact IsStoppingTime.iInf hτ
  | succ k ih =>
    have e : (fun ω => nthTime (vals τ ω) (k + 1)) = fun ω => ⨅ i, onSet {ω | τ i ω ≤ nthTime (vals τ ω) k}ᶜ (τ i) ω := by
      funext ω
      refine (inf_vals τ (fun t => nthTime (vals τ ω) k < t) ω).trans (iInf_congr fun i => ?_)
      unfold onSet
      by_cases h : ∃ t : ℝ≥0, τ i ω = t ∧ nthTime (vals τ ω) k < t
      · obtain ⟨t, h1, h2⟩ := h
        rw [ite_eq_left ⟨t, h1, h2⟩, ite_eq_left]
        show ¬ τ i ω ≤ _
        rw [h1]; exact not_le.2 h2
      · rw [ite_eq_right h]
        by_cases h' : ω ∈ {ω | τ i ω ≤ nthTime (vals τ ω) k}ᶜ
        · rw [ite_eq_left h']
          by_contra hn
          have h1 := (WithTop.coe_untop _ (Ne.symm hn)).symm
          refine h ⟨_, h1, ?_⟩
          rw [← h1]; exact not_le.1 h'
        · rw [ite_eq_right h']
    rw [e]
    exact IsStoppingTime.iInf fun i => stop_onSet (hτ i) (IsStoppingTime.measurableSet_le_stopping_time (hτ i) ih).compl

/-- Measurable times are the stopping times of the constant filtration. -/
theorem stop_const {P : Measure Ω} {τ : Ω → WithTop ℝ≥0} (h : Measurable τ) :
    IsStoppingTime (plus P (Filtration.const ℝ≥0 mΩ le_rfl)) τ := fun t => le_plus t _ (h measurableSet_Iic)

theorem measurable_nth [Countable ι] {τ : ι → Ω → WithTop ℝ≥0} (hτ : ∀ i, Measurable (τ i)) (k : ℕ) :
    Measurable fun ω => nthTime (vals τ ω) k :=
  (stop_nth (fun i => stop_const (P := (0 : Measure Ω)) (hτ i)) k).measurable'

end Stop

/-- If `n` different values lie below `T` then so do the first `n` in the order. -/
theorem nth_lt_of_many {A : Set ℝ≥0} (hA : ∀ T : ℝ≥0, {a ∈ A | a < T}.Finite) {T : ℝ≥0} {n : ℕ} (f : Fin n → ℝ≥0) (hf : Function.Injective f)
    (h : ∀ i, f i ∈ A ∧ f i < T) {m : ℕ} (hm : m < n) : nthTime A m < T := by
  by_contra hn
  have h1 : ∀ i, ∃ k : Fin m, nthTime A k = f i := fun i => by
    obtain ⟨k, hk⟩ := exists_nth hA (h i).1
    refine ⟨⟨k, ?_⟩, hk⟩
    by_contra h2
    have h3 := nth_mono hA (not_lt.1 h2)
    rw [hk] at h3
    exact hn (h3.trans_lt (WithTop.coe_lt_coe.2 (h i).2))
  choose g hg using h1
  have h2 : Function.Injective g := fun a b hab => hf (WithTop.coe_injective (by rw [← hg a, ← hg b, hab]))
  have := Fintype.card_le_of_injective g h2
  simp only [Fintype.card_fin] at this
  omega

end MoT.S06P5
