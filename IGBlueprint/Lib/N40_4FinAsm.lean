import IGBlueprint.Lib.N40_4FinDefs
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N29_8PlaneFib
import IGBlueprint.Lib.AeFactor

/-!
# Node 40.4: the assembly

`cond_and`, `cond_all`: finitely or countably many properties of one conditional law. `n40_4_of_steps`: node 40.4 from its steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib.N29_8Plane

section Cond

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}

/-- Two versions of the conditional law agree. -/
theorem ker_eq {K K' : X → Measure Y} (h : Given P F G K) (h' : Given P F G K') : ∀ᵐ x ∂P.map F, K x = K' x := by
  have h1 := N27_1Fin.given_unique h h' ⟨Y, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have h2 : ∀ s, ∀ᵐ x ∂P.map F, K x (AeFactor.piGen Y s) = K' x (AeFactor.piGen Y s) := fun s => by
    have hs := AeFactor.measurableSet_piGen (Y := Y) s
    have h3 := nullMeasurableSet_eq_fun ((Measure.measurable_coe hs).comp_aemeasurable h.2.2.1)
      ((Measure.measurable_coe hs).comp_aemeasurable h'.2.2.1)
    refine ae_iff.2 ((Measure.map_apply₀ h.1 h3.compl).trans ?_)
    exact h1.mono fun ω e => by show K (F ω) _ = K' (F ω) _; rw [e]
  filter_upwards [ae_all_iff.2 h2, h.2.2.2.1] with x h4 h5
  exact AeFactor.ext_piGen h4

/-- A property of one version of the conditional law holds for each version. -/
theorem cond_ver {R : X → Measure Y → Prop} (h : Conditional P F G R) {K : X → Measure Y} (hK : Given P F G K) :
    ∀ᵐ x ∂P.map F, R x (K x) := by
  obtain ⟨K', h1, h2⟩ := h
  filter_upwards [h2, ker_eq h1 hK] with x h3 h4
  rwa [← h4]

/-- Two properties of the conditional law. -/
theorem cond_and {R S : X → Measure Y → Prop} (h : Conditional P F G R) (h' : Conditional P F G S) :
    Conditional P F G fun x μ => R x μ ∧ S x μ := by
  obtain ⟨K, h1, h2⟩ := h
  exact ⟨K, h1, h2.and (cond_ver h' h1)⟩

/-- Countably many properties of the conditional law. -/
theorem cond_all {ι : Type} {C : Set ι} (hC : C.Countable) {S : ι → X → Measure Y → Prop} {K : X → Measure Y}
    (hK : Given P F G K) (h : ∀ i ∈ C, Conditional P F G (S i)) : ∀ᵐ x ∂P.map F, ∀ i ∈ C, S i x (K x) :=
  (ae_ball_iff hC).2 fun i hi => cond_ver (h i hi) hK

end Cond

/-- The two properties of the conditional law in a gap. -/
theorem through_of {u : StrictPlan} {p : Seed} {l : Lens} {J : Measure PlaneField} [IsFiniteMeasure J]
    (h : Conditional J (beforeGap u p l) id fun _ μ => HasLawOn μ (l.field p 0) (gapHeights p.q).law)
    (h' : Conditional J (beforeGap u p l) id fun _ μ =>
      ∃ T : ℕ → OwnTest, (∀ n, (T n).valid) ∧ ∀ᵐ h ∂μ, follows u p l h T) : throughGap u p l J :=
  cond_and h h'

/-- **Node 40.4 from its steps.** -/
theorem n40_4_of_steps (h1 : WordStep) (h2 : ShapeStep) (h3 : VisitStep) (h4 : FieldStep) (h5 : EntryStep)
    (h6 : FollowStep) : Stm40_4 := by
  intro K p C hp hC hv
  have : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField (N21_3Fin.r_pos hp.2.2.1)).1
  refine ⟨h1 K p hp, (h2 K p hp).and ((ae_ball_iff hC).2 fun u hu => h3 K p u hp (hv u hu)), ?_⟩
  obtain ⟨J, hJ, hf⟩ := h4 K p hp
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hf, hJ.2.2.2.1, cond_all hC hJ fun u hu => cond_and (h5 K p u hp (hv u hu)) (h6 K p u hp (hv u hu))]
    with d ⟨a1, a2⟩ a3 a4
  exact ⟨a1, fun l hl => ⟨a2 l hl, fun u hu => through_of ((a4 u hu).1 l hl) ((a4 u hu).2 l hl)⟩⟩

end IGBlueprint.Lib.N40_4Fin
