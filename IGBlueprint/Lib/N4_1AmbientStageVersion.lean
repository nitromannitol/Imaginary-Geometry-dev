import IGBlueprint.Lib.N4_1AmbientSamplingUsual
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.OnGood
import InteractingSLE.Spec.Sec2.T24BrEvolution

/-! Repair a reference stage on an exceptional null event using its
measurable closed-prefix representative. This preserves its actual law
and integrated evolution on the usual filtration. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE InteractingSLE.Ito Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N2_2Adapt
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {q : ℝ} {v : Word} {B : ℝ≥0 → Ω → ℝ} {Y Y₀ : Ω → Stage}

theorem ambient_stage_version (hY : Measurable Y) (hY₀ : Measurable Y₀)
    (hE : IsIntegratedSLEEvolution q v.xL v.xR v.ρL v.ρR Q F (drvW Y) (drvL v Y) (drvR v Y) B (drvζ Y))
    (hF : usualAugmentation F Q=F) {p : Ω → Stage → Prop} (hp : ∀ᵐ ω ∂Q,p ω (Y ω))
    (hp₀ : ∀ ω,p ω (Y₀ ω)) :
    ∃ Z : Ω → Stage, Measurable Z ∧ Z=ᵐ[Q]Y ∧ (∀ ω,p ω (Z ω)) ∧
      IsIntegratedSLEEvolution q v.xL v.xR v.ρL v.ρR Q F (drvW Z) (drvL v Z) (drvR v Z) B (drvζ Z) := by
  obtain ⟨G,hG,hGa,hGp⟩ := OnGood.exists_good hp
  let Z := G.piecewise Y Y₀
  have hZ : Measurable Z := hY.piecewise hG hY₀
  have hZY : Z=ᵐ[Q]Y := hGa.mono fun ω hω => piecewise_eq_of_mem _ _ _ hω
  have hZE := InteractingSLE.Sec2.T24Bridge.isIntegratedSLEEvolution_congr_ae_usualAugmentation
    (W':=drvW Z) (VL':=drvL v Z) (VR':=drvR v Z) (ζ':=drvζ Z) hE
    (fun t => (N4_1Stage.measurable_W_at t).comp hZ)
    (fun i t => (N4_1Stage.measurable_V_at .left i.val t).comp hZ)
    (fun i t => (N4_1Stage.measurable_V_at .right i.val t).comp hZ)
    (PathMeasurable.measurable_life.comp hZ)
    (hZY.mono fun ω hω => by simp [drvζ,drvW,drvL,drvR,hω])
  rw [hF] at hZE
  refine ⟨Z,hZ,hZY,fun ω => ?_,hZE⟩
  by_cases hω : ω∈G
  · rw [show Z ω=Y ω from piecewise_eq_of_mem _ _ _ hω]
    exact hGp ω hω
  · rw [show Z ω=Y₀ ω from piecewise_eq_of_notMem _ _ _ hω]
    exact hp₀ ω

end IGBlueprint.Lib.N4_1
