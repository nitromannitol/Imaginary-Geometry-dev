import IGBlueprint.Lib.N24_4Factor
import IGBlueprint.Lib.N24_4Sample
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N20_0StationaryLaw

/-! Mixing of the canonical whole-plane ray for every positive shift. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0 QuantumZipper.RS RadTransfer

theorem mix_ray {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {Q : Measure PlaneRay} (hQ : PlaneLaw q ρ μ Q) {d : ℝ} (hd : 0 < d) :
    let S := fun a : PlaneRay => a.viewedAt d
    HasLawOn Q S Q ∧ ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (corr Q S A B) atTop (𝓝 (Q.real A * Q.real B)) := by
  intro S
  obtain ⟨W,hWp,hB,hW⟩ := exists_wiener
  letI : IsProbabilityMeasure W := hWp
  have := circleAngleLaw_probability
  let P := (W.prod W).prod circleAngleLaw
  let T := shiftEntranceSample q ρ μ d
  obtain ⟨R,hr,hc,he,-,hg⟩ := exists_entranceRay_version (μ := μ) hq hρ hB hW
  have heq : Q = P.map R := planeLaw_unique hq hρ hQ
    (entranceRay_planeLaw hq hρ hB hW hr hc he hg)
  rw [heq]
  have hR : ∀ᵐ a ∂(P.map R), a.generated ∧ Continuous a.X :=
    hg.mono fun _ h => ⟨h.1,h.2.1⟩
  have hS : HasLawOn (P.map R) S (P.map R) :=
    ⟨aemeasurable_viewedAt hR d,entranceRay_viewedAt_law hq hρ hB hW hr he hR d⟩
  have ht : Measurable T := measurable_shiftEntranceSample q ρ μ d
  have hp : P.map T = P := map_shiftEntranceSample_eq hB hW q ρ μ d
  have hh : S ∘ R =ᵐ[P] R ∘ T := by
    change R =ᵐ[P] rawEntranceRay q ρ μ at he
    have he' := ae_of_ae_map ht.aemeasurable (hp.symm ▸ he)
    filter_upwards [he,ae_rawEntranceRay_shift (μ := μ) hq hρ hB hW d,he'] with p h₁ h₂ h₃
    exact ((congrArg S h₁).trans h₂).trans h₃.symm
  refine ⟨hS,fun _ _ hA hD => mix_factor ht hp hr hS hh ?_ hA hD⟩
  exact fun _ _ ha hb => mix_sample hB hW hq hρ μ hd ha hb

end IGBlueprint.Lib.N24_4
