import IGBlueprint.Lib.N22_1PlaneReaderData
import IGBlueprint.Lib.N22_1PlaneCollarApprox

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovGermVer
namespace IGBlueprint.Lib.N22_1
open IGBlueprint InteractingSLE.GFF

/-- A pinned whole-plane Gaussian regression with mean-zero collar tests
has the actual independent residual and predictor on the pinned field. -/
theorem plane_reader_data_of_orth {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) {Y : Window}
    (α : PlaneTest) (hα : mass α=1)
    {H : Ω→Fld Y}
    (hH : ∀ ω φ,H ω φ=pairProc h (pinZeroTest α hα (testIncl Y ⊤ φ)) ω)
    (φ : PlaneTest) (χ : ℕ→Test Y) (w : Lp ℝ 2 P)
    (hw : w∈gaussSpace (pairProc h) (memLp_pair hh))
    (ho : ∀ ψ : Test Y,⟪w,(memLp_pair hh (pinZeroTest α hα (testIncl Y ⊤ ψ))).toLp
      (pairProc h (pinZeroTest α hα (testIncl Y ⊤ ψ)))⟫=0)
    (hLim : Tendsto (fun n=>(memLp_pair hh (pinZeroTest α hα (testIncl Y ⊤ (χ n)))).toLp
        (pairProc h (pinZeroTest α hα (testIncl Y ⊤ (χ n))))) atTop
      (𝓝 ((memLp_pair hh (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ))-w))) :
    ∃ X E : Ω→ℝ,Measurable E ∧ IndepFun H E P ∧ P.map E=gaussianReal 0 (‖w‖^2).toNNReal ∧
      TendstoInMeasure P (fun n ω=>H ω (χ n)) atTop X ∧
      pairProc h (pinZeroTest α hα φ)=ᵐ[P] fun ω=>X ω+E ω := by
  let j (ψ : Test Y) := pinZeroTest α hα (testIncl Y ⊤ ψ)
  obtain ⟨E,hE,hEU,hEI,hEL⟩ := gaussian_residual_indep_field hh.gaussian hh.centered
    (memLp_pair hh) j (fun _=>0) (fun ω ψ=>by rw [add_zero];exact hH ω ψ) hw ho
  let X := (memLp_pair hh (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ))-w
  letI : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
  have hm := tendstoInMeasure_of_tendsto_Lp hLim
  have hAE (n : ℕ) : (fun ω=>H ω (χ n))=ᵐ[P]
      fun ω=>(memLp_pair hh (j (χ n))).toLp (pairProc h (j (χ n))) ω := by
    filter_upwards [(memLp_pair hh (j (χ n))).coeFn_toLp] with ω hω
    rw [hω]
    exact hH ω (χ n)
  refine ⟨fun ω=>X ω,E,hE,hEI,hEL,hm.congr_left (fun n=>(hAE n).symm),?_⟩
  have hx : X+w=(memLp_pair hh (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ)) := sub_add_cancel _ _
  have hEval := (memLp_pair hh (pinZeroTest α hα φ)).coeFn_toLp
  rw [←hx] at hEval
  filter_upwards [hEval,hEU,Lp.coeFn_add X w] with ω hω he ha
  rw [he]
  exact hω.symm.trans ha

end IGBlueprint.Lib.N22_1
