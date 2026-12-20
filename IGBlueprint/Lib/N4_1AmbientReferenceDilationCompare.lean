import IGBlueprint.Lib.N4_1AmbientReferenceDilationTransport
import IGBlueprint.Lib.N4_1AmbientTestedDilationRead
import IGBlueprint.Lib.N4_1AmbientCoefficientClip

/-! The tested integral in either deterministic normalization converges
to the same random scalar when the reference test is pushed forward. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE InteractingSLE.Ito InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand InteractingSLE.Sec7.Dilation
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [Approximable F P]
    {W B : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}

set_option maxHeartbeats 1000000 in
theorem ambient_reference_dilation_compare {c : ℝ≥0} (hc : c≠0)
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hW : ∀ t, Measurable[F t] (W t)) (hWc : ∀ ω, Continuous (W · ω))
    (hσ : IsStoppingTime F (stopE σ)) {T : ℝ≥0} (hT : ∀ ω, σ ω≤T)
    {K : ℝ} (hK : 0≤K) (hBK : ∀ ω t, |B (min t (σ ω)) ω|≤K)
    (ξ ξ' : HTest)
    (hpush : ∀ f, against f ξ'=against (fun z => f (z/(√(c:ℝ):ℂ))) ξ)
    {Kp : ℝ} (hp : IsIntegrand (dilFiltration c F)
      (ambientTestedPoisson (dilProc c W) (fun ω => σ ω/c) ξ') Kp) :
    ∃ J : Ω → ℝ, MemLp J 2 P ∧
      TendstoInMeasure P (predSum (stoppedProcess B (stopE σ)) (ambientTestedPoisson W σ ξ)) atTop J ∧
      TendstoInMeasure P (predSum (stoppedProcess (dilProc c B) (stopE (fun ω => σ ω/c)))
        (ambientTestedPoisson (dilProc c W) (fun ω => σ ω/c) ξ')) atTop J := by
  let a (u : ℝ≥0) (_ : Ω) := c*u
  let s (t : ℝ≥0) (_ : Ω) := t/c
  let D (t : ℝ≥0) (_ : Ω) := (√(c:ℝ))⁻¹
  have hcpos : 0<c := pos_iff_ne_zero.2 hc
  have ha (u : ℝ≥0) : IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)) := isStoppingTime_const F (c*u)
  have ham (ω : Ω) : Monotone (a · ω) := fun u v h => mul_le_mul_of_nonneg_left h c.coe_nonneg
  have hs (ω : Ω) : StrictMono (s · ω) := fun u v h => (div_lt_div_iff_of_pos_right hcpos).2 h
  have hInv (u : ℝ≥0) (ω : Ω) : s (a u ω) ω=u := by simp [s,a,hc,mul_div_cancel_left₀]
  have hF : samplingFiltration ha ham=dilFiltration c F := by
    apply Filtration.ext
    funext t
    exact IsStoppingTime.measurableSpace_const F (c*t)
  have hV (t : ℝ≥0) : Measurable[samplingFiltration ha ham t] (dilProc c W t) := by
    rw [hF]
    exact measurable_const.mul (hW (c*t))
  have hVc (ω : Ω) : Continuous (dilProc c W · ω) :=
    continuous_const.mul ((hWc ω).comp (continuous_const.mul continuous_id))
  have hψ : Measurable (fun z : ℂ => z/(√(c:ℝ):ℂ)) := continuous_id.div_const _ |>.measurable
  obtain ⟨hJoint,hSlab⟩ := ambient_tested_pull_data (D:=D) ha ham hs hInv
    (fun _ => by simp [s]) (fun _ => measurable_const) (fun _ => continuous_id.div_const c)
    hV hVc (fun _ => measurable_const) (fun _ => continuous_const) hσ ξ ξ' hψ hpush
  obtain ⟨J,hJ,hOld,hNew⟩ := ambient_reference_dilation_transport hc hB hBc hσ hT hK hBK hp
    (fun ω u hu => ambient_tested_poisson_cut _ _ ω hu) hJoint hSlab
  refine ⟨J,hJ,hOld.congr_left (fun n => ae_of_all _ fun ω => ?_),hNew⟩
  apply ambient_predSum_congr_ae_time
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro u hu
  have hu0 : 0≤u := le_of_lt hu
  change ambientTestedPoisson (dilProc c W) (fun ω => σ ω/c) ξ' ω
    (ambientRealClock (fun t => t/c) u)*(√(c:ℝ))⁻¹=ambientTestedPoisson W σ ξ ω u
  rw [ambientRealClock_nonneg _ hu0,NNReal.coe_div,Real.coe_toNNReal _ hu0]
  exact ambient_tested_dilation_read hc ξ ξ' hpush ω hu0

end IGBlueprint.Lib.N4_1
