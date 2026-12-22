import IGBlueprint.Lib.N22_1FinCore
import IGBlueprint.Lib.N22_1FinGlue
import IGBlueprint.Lib.N25_2Plane

/-!
# Node 22.1, uniqueness: the flat whole-plane field next to a stopped ray

`flat` is the law of a whole-plane field with zero mode distributed as Lebesgue measure on the line
(an infinite measure). For an exit law `J` on `U` and a window `O` in `U`, `flatLift J O` is the
measure on pairs (ray, plane field) with field marginal `flat`, under which the ray is sampled from
the restriction of the plane field to `O` with the conditional law of the ray under `J`.

The space of rays `PlaneRay` is not standard, so the sampled ray is recorded by its three
continuous coordinates (`RayPath`); `rayDecode s : PlaneRay` is the ray itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric

/-- The law of a whole-plane field with a fixed normalisation. -/
def wpLaw : Measure (Fld ⊤) :=
  Classical.epsilon fun μ : Measure (Fld ⊤) => IsProbabilityMeasure μ ∧ IsWholePlaneGFF id μ

theorem isWholePlaneGFF_map {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld ⊤}
    (hh : IsWholePlaneGFF h P) : IsWholePlaneGFF id (P.map h) := by
  have hm := hh.measurable
  have hp : ∀ φ : TestC0, Measurable fun f : Fld ⊤ => f φ.1 := fun φ => measurable_distOn_apply _
  refine ⟨measurable_id, ⟨fun I => ?_⟩, fun φ => ?_, fun φ ψ => ?_⟩
  · have h1 := (hh.gaussian.hasGaussianLaw I).isGaussian_map
    have hI : Measurable fun f : Fld ⊤ => I.restrict fun φ : TestC0 => (id f) φ.1 :=
      Finset.measurable_restrict I |>.comp (Measurable.of_eval fun φ => hp φ)
    refine ⟨hI.aemeasurable, ?_⟩
    have e := Measure.map_map (μ := P) hI hm
    rw [e]
    exact h1
  · exact (integral_map hm.aemeasurable (hp φ).aestronglyMeasurable).trans (hh.centered φ)
  · refine Eq.trans ?_ (hh.covariance_eq φ ψ)
    exact covariance_map (hp φ).aestronglyMeasurable (hp ψ).aestronglyMeasurable hm.aemeasurable

theorem wpLaw_spec : IsProbabilityMeasure wpLaw ∧ IsWholePlaneGFF id wpLaw := by
  refine Classical.epsilon_spec (p := fun μ : Measure (Fld ⊤) =>
    IsProbabilityMeasure μ ∧ IsWholePlaneGFF id μ) ?_
  obtain ⟨Ω, mΩ, P, h, hP, hh⟩ := GFFExist.exists_wholePlaneGFF
  exact ⟨P.map h, prob_map hh.measurable, isWholePlaneGFF_map hh⟩

instance : IsProbabilityMeasure wpLaw := wpLaw_spec.1

/-- The whole-plane field with Lebesgue zero mode. -/
def flat : Measure (Fld ⊤) := (wpLaw.prod volume).map fun x => shift x.1 x.2

instance : SFinite flat := by unfold flat; infer_instance

variable {U : Window}

/-- The conditional law of the (coded) ray given the field on `O`. -/
def rayCond (J : Measure (ExitPair U)) [IsFiniteMeasure J] (O : Window) : Kernel (Fld O) RayPath :=
  condDistrib (fun x : ExitPair U => rayCode x.1) (fun x : ExitPair U => restrictField O x.2) J

instance (J : Measure (ExitPair U)) [IsFiniteMeasure J] (O : Window) :
    IsMarkovKernel (rayCond J O) := by unfold rayCond; infer_instance

/-- The flat plane field with the ray sampled from its restriction to `O`. -/
def flatLift (J : Measure (ExitPair U)) [IsFiniteMeasure J] (O : Window) :
    Measure (RayPath × Fld ⊤) :=
  (flat ⊗ₘ (rayCond J O).comap (restrictField O) (N2_3R.measurable_restrictField le_top)).map
    Prod.swap

/-- **Integration against `flatLift`.** -/
theorem lintegral_flatLift (J : Measure (ExitPair U)) [IsFiniteMeasure J] (O : Window)
    {F : RayPath × Fld ⊤ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂flatLift J O = ∫⁻ h, ∫⁻ e, F (e, h) ∂rayCond J O (restrictField O h) ∂flat := by
  unfold flatLift
  rw [lintegral_map hF measurable_swap]
  exact Measure.lintegral_compProd (f := fun x : Fld ⊤ × RayPath => F x.swap)
    (hF.comp measurable_swap)

end IGBlueprint.Lib.N22_1Fin
