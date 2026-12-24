import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.ConditionalProbability

/-!
# `HarmonicPart` of 79.1: the glued sigma field

`m i` are sub sigma fields, `L` a random index with countably many values, and every event `{L = i}` is, up to a null set,
in `m i`. `glue` is the sigma field of the events which on `{L = i}` are in `m i` up to null sets. The conditional
expectation given `glue` is the one given `m i` on `{L = i}` (`condExp_glue`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N79_1CmnHar

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Every event `{L = i}` is in `m i` up to a null set. -/
def Read (P : Measure Ω) (m : ι → MeasurableSpace Ω) (L : Ω → ι) : Prop :=
  ∀ i, ∃ A, MeasurableSet[m i] A ∧ A =ᵐ[P] L ⁻¹' {i}

/-- The glued sigma field. -/
@[instance_reducible]
def glue (P : Measure Ω) (m : ι → MeasurableSpace Ω) (L : Ω → ι) (hL : Read P m L) : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet[mΩ] E ∧ ∀ i, ∃ A, MeasurableSet[m i] A ∧ A =ᵐ[P] (E ∩ L ⁻¹' {i} : Set Ω)
  measurableSet_empty := ⟨MeasurableSet.empty, fun i => ⟨∅, @MeasurableSet.empty _ (m i), by rw [empty_inter]⟩⟩
  measurableSet_compl E hE := ⟨hE.1.compl, fun i => by
    obtain ⟨A, hA, eA⟩ := hE.2 i
    obtain ⟨B, hB, eB⟩ := hL i
    refine ⟨B \ A, hB.diff hA, (eB.diff eA).trans (Eventually.of_forall fun ω => ?_)⟩
    refine propext ?_
    show ω ∈ L ⁻¹' {i} \ (E ∩ L ⁻¹' {i}) ↔ ω ∈ Eᶜ ∩ L ⁻¹' {i}
    simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    tauto⟩
  measurableSet_iUnion E hE := ⟨MeasurableSet.iUnion fun n => (hE n).1, fun i => by
    choose A hA eA using fun n => (hE n).2 i
    refine ⟨⋃ n, A n, MeasurableSet.iUnion hA, ?_⟩
    rw [iUnion_inter]
    exact EventuallyEqSet.countable_iUnion eA⟩

theorem glue_le (m : ι → MeasurableSpace Ω) (L : Ω → ι) (hL : Read P m L) : glue P m L hL ≤ mΩ := fun _ h => h.1

/-- The events in `m` up to null sets. -/
@[instance_reducible]
def full (P : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet[mΩ] E ∧ ∃ A, MeasurableSet[m] A ∧ A =ᵐ[P] E
  measurableSet_empty := ⟨@MeasurableSet.empty _ mΩ, ∅, @MeasurableSet.empty _ m, EventuallyEq.rfl⟩
  measurableSet_compl E hE := ⟨@MeasurableSet.compl _ _ mΩ hE.1, by
    obtain ⟨-, A, hA, eA⟩ := hE
    exact ⟨Aᶜ, @MeasurableSet.compl _ _ m hA, eA.compl⟩⟩
  measurableSet_iUnion _ hE := ⟨@MeasurableSet.iUnion _ _ mΩ _ _ fun n => (hE n).1, by
    choose A hA eA using fun n => (hE n).2
    exact ⟨⋃ n, A n, @MeasurableSet.iUnion _ _ m _ _ hA, EventuallyEqSet.countable_iUnion eA⟩⟩

theorem full_le (m : MeasurableSpace Ω) : full P m ≤ mΩ := fun _ h => h.1

theorem le_full {m : MeasurableSpace Ω} (hm : m ≤ mΩ) : m ≤ full P m := fun E h => ⟨hm E h, E, h, EventuallyEq.rfl⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [IsFiniteMeasure P]

theorem condExp_full {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → F} (hf : Integrable f P) :
    P[f | full P m] =ᵐ[P] P[f | m] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (full_le m) hf (fun _ _ _ => integrable_condExp.integrableOn)
    (fun E hE _ => ?_) (stronglyMeasurable_condExp.mono (le_full hm)).aestronglyMeasurable).symm
  obtain ⟨-, A, hA, eA⟩ := hE
  rw [← setIntegral_congr_set eA, ← setIntegral_congr_set eA]
  exact setIntegral_condExp hm hf hA

/-- **The conditional expectation given the glued sigma field.** -/
theorem condExp_glue [Countable ι] {m : ι → MeasurableSpace Ω} (hm : ∀ i, m i ≤ mΩ) {L : Ω → ι} (hL : Read P m L)
    {f : Ω → F} (hf : Integrable f P) : ∀ᵐ ω ∂P, (P[f | glue P m L hL]) ω = (P[f | m (L ω)]) ω := by
  have h : ∀ i, ∀ᵐ ω ∂P, L ω = i → (P[f | glue P m L hL]) ω = (P[f | m i]) ω := by
    intro i
    obtain ⟨A, hA, eA⟩ := hL i
    have hsub : ∀ t : Set Ω, (A ∩ t ∩ L ⁻¹' {i} : Set Ω) =ᵐ[P] (A ∩ t : Set Ω) := fun t => by
      filter_upwards [eA.mem_iff] with ω h
      refine propext ?_
      show ω ∈ A ∩ t ∩ L ⁻¹' {i} ↔ ω ∈ A ∩ t
      simp only [mem_inter_iff, ← h]
      tauto
    have hoff : ∀ j, j ≠ i → ∀ t : Set Ω, (∅ : Set Ω) =ᵐ[P] (A ∩ t ∩ L ⁻¹' {j} : Set Ω) := fun j hj t => by
      filter_upwards [eA.mem_iff] with ω h
      refine propext ⟨fun h' => h'.elim, fun h' => ?_⟩
      have h1 : L ω = i := h.1 h'.1.1
      have h2 : L ω = j := h'.2
      exact absurd (h2.symm.trans h1) hj
    have key : ∀ t : Set Ω, MeasurableSet[glue P m L hL] (A ∩ t) ↔ MeasurableSet[full P (m i)] (A ∩ t) := by
      intro t
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨B, hB, eB⟩ := h2 i
        exact ⟨h1, B, hB, eB.trans (hsub t)⟩
      · rintro ⟨h1, B, hB, eB⟩
        refine ⟨h1, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj
          exact ⟨B, hB, eB.trans (hsub t).symm⟩
        · exact ⟨∅, @MeasurableSet.empty _ (m j), hoff j hj t⟩
    have hAg : MeasurableSet[glue P m L hL] A := by
      have := (key univ).2 (by rw [inter_univ]; exact le_full (hm i) A hA)
      rwa [inter_univ] at this
    have h1 := condExp_ae_eq_restrict_of_measurableSpace_eq_on (μ := P) (f := f) (glue_le m L hL) (full_le (m i)) hAg key
    have h2 := (ae_restrict_iff' (hm i A hA)).1 h1
    filter_upwards [h2, condExp_full (hm i) hf, eA.mem_iff] with ω a b c hi
    rw [a (c.2 hi), b]
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact hω _ rfl

omit [IsFiniteMeasure P] in
/-- Gluing over a finer index with smaller sigma fields gives a smaller sigma field. -/
theorem glue_mono [Countable ι] {m : ι → MeasurableSpace Ω} {L L' : Ω → ι} (hL : Read P m L) (hL' : Read P m L')
    (hd : ∀ ω ω', L' ω = L' ω' → L ω = L ω') (hle : ∀ ω, m (L' ω) ≤ m (L ω)) :
    glue P m L' hL' ≤ glue P m L hL := by
  rintro E ⟨hE, h⟩
  refine ⟨hE, fun i => ?_⟩
  choose A hA eA using h
  classical
  refine ⟨⋃ j : {j // ∃ ω, L' ω = j ∧ L ω = i}, A j, MeasurableSet.iUnion fun j => ?_, ?_⟩
  · obtain ⟨j, ω, rfl, rfl⟩ := j
    exact hle ω _ (hA _)
  · refine (EventuallyEqSet.countable_iUnion fun j : {j // ∃ ω, L' ω = j ∧ L ω = i} => eA j).trans ?_
    refine Eventually.of_forall fun ω => propext ?_
    show ω ∈ ⋃ j : {j // ∃ ω, L' ω = j ∧ L ω = i}, E ∩ L' ⁻¹' {j.1} ↔ ω ∈ E ∩ L ⁻¹' {i}
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨⟨j, ω', h1, h2⟩, h3, h4⟩
      exact ⟨h3, (hd ω ω' (h4.trans h1.symm)).trans h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨L' ω, ω, rfl, h2⟩, h1, rfl⟩

end IGBlueprint.Lib.N79_1CmnHar
