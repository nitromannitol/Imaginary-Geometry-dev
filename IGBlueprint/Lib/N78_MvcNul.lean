import IGBlueprint.Lib.N36_3NullAnalytic

/-!
# Node 78.1, `ContSidesStep`: universally measurable sets

`UMeas A`: `A` is null measurable for every finite measure. Complements of projections of Borel sets are of this kind (`UMeas.forall`), and preimages
by almost everywhere measurable maps are null measurable (`UMeas.aem`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N78_Mvc

/-- Null measurable for every finite measure. -/
def UMeas {Y : Type} [MeasurableSpace Y] (A : Set Y) : Prop := ∀ μ : Measure Y, IsFiniteMeasure μ → NullMeasurableSet A μ

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {A B : Set Y}

theorem UMeas.of (h : MeasurableSet A) : UMeas A := fun _ _ => h.nullMeasurableSet

theorem UMeas.inter (hA : UMeas A) (hB : UMeas B) : UMeas (A ∩ B) := fun μ h => (hA μ h).inter (hB μ h)

theorem UMeas.compl (hA : UMeas A) : UMeas Aᶜ := fun μ h => (hA μ h).compl

theorem UMeas.iInter {ι : Type} [Countable ι] {S : ι → Set Y} (h : ∀ i, UMeas (S i)) : UMeas (⋂ i, S i) :=
  fun μ hμ => NullMeasurableSet.iInter fun i => h i μ hμ

theorem UMeas.pre (hA : UMeas A) {f : X → Y} (hf : Measurable f) : UMeas (f ⁻¹' A) := fun μ hμ =>
  (hA (μ.map f) (Measure.isFiniteMeasure_map μ f)).preimage ⟨hf, Measure.AbsolutelyContinuous.rfl⟩

theorem UMeas.aem (hA : UMeas A) {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) : NullMeasurableSet (f ⁻¹' A) μ := by
  refine (hA.pre hf.measurable_mk μ inferInstance).congr ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  exact propext (by show hf.mk f x ∈ A ↔ f x ∈ A; rw [hx])

/-- A Borel condition for all points of a standard Borel space. -/
theorem UMeas.forall [StandardBorelSpace Y] {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {S : Set (Y × Z)} (hS : MeasurableSet S) :
    UMeas {y | ∀ z, (y, z) ∈ S} := fun μ _ => by
  let := upgradeStandardBorel Y
  let := upgradeStandardBorel Z
  have h := (N36_3.nullMeasurableSet_of_analytic μ (hS.compl.analyticSet_image measurable_fst)).compl
  refine (congrArg (NullMeasurableSet · μ) (Set.ext fun y => ?_)).mpr h
  constructor
  · rintro hy ⟨p, hp, rfl⟩; exact hp (hy p.2)
  · intro hy z; by_contra hz; exact hy ⟨(y, z), hz, rfl⟩

end IGBlueprint.Lib.N78_Mvc
