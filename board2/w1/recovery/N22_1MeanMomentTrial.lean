import IGBlueprint.Lib.N22_1CenterMoments
import IGBlueprint.Lib.N22_1AmbientResidual
import IGBlueprint.Lib.N22_1GroundPlateau
import SupercriticalConformalCovariance.Markov.GeneralExtLaw

noncomputable section
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1

/-- Polarization of the real square conditional moments computes an
actual mixed conditional moment. The covariance term may be random. -/
theorem conditional_mixed_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (G : MeasurableSpace Ω)
    {X Y : Ω→ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {a b v w c : Ω→ℝ}
    (hXX : P[fun x=>X x^2|G]=ᵐ[P] fun x=>a x^2+v x)
    (hYY : P[fun x=>Y x^2|G]=ᵐ[P] fun x=>b x^2+w x)
    (hXY : P[fun x=>(X x+Y x)^2|G]=ᵐ[P] fun x=>(a x+b x)^2+v x+w x+2*c x) :
    P[fun x=>X x*Y x|G]=ᵐ[P] fun x=>a x*b x+c x := by
  have hXXi := hX.integrable_sq
  have hYYi := hY.integrable_sq
  have hXYi : Integrable (fun x=>(X x+Y x)^2) P := (hX.add hY).integrable_sq
  have he : (fun x=>X x*Y x)=(1/2:ℝ) •
      ((fun x=>(X x+Y x)^2)-(fun x=>X x^2)-(fun x=>Y x^2)) := by
    funext x
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [he]
  refine (condExp_smul (μ:=P) (1/2:ℝ) _ G).trans ?_
  have h₁ := condExp_sub (m:=G) hXYi hXXi
  have h₂ := condExp_sub (m:=G) (hXYi.sub hXXi) hYYi
  filter_upwards [h₁,h₂,hXX,hYY,hXY] with x hx₁ hx₂ hx₃ hx₄ hx₅
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at *
  rw [hx₂,hx₁,hx₃,hx₄,hx₅]
  ring

/-- For actual real Gaussian conditional means, a finite early restriction
makes the mixed product plus its remaining covariance a martingale. -/
theorem mixed_moment_martingale {Ω I : Type} [mΩ : MeasurableSpace Ω] [Preorder I]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration I mΩ}
    {X Y : Ω→ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (a b v w c : I→Ω→ℝ)
    (hAdapt : StronglyAdapted F (fun t x=>a t x*b t x+c t x))
    (hXX : ∀ t,P[fun x=>X x^2|F t]=ᵐ[P] fun x=>a t x^2+v t x)
    (hYY : ∀ t,P[fun x=>Y x^2|F t]=ᵐ[P] fun x=>b t x^2+w t x)
    (hXY : ∀ t,P[fun x=>(X x+Y x)^2|F t]=ᵐ[P] fun x=>(a t x+b t x)^2+v t x+w t x+2*c t x) :
    Martingale (fun t x=>a t x*b t x+c t x) F P := by
  exact (martingale_condExp (fun x=>X x*Y x) F P).congr hAdapt
    (fun t=>conditional_mixed_moment (F t) hX hY (hXX t) (hYY t) (hXY t))

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2AmbientCov N30_2EnergyDistribution N30_2CompletedMultiplier

/-- The ambient Green source correction has the same limit along the
common collar tests as on the retained test. The residual energy is
supported inside the plateau, where the source vanishes. -/
theorem grounded_predictor_limit {U V : Opens ℂ} (hU : ZBAdmissible U)
    (hVU : V≤U) (hVne : (V:Set ℂ).Nonempty)
    {B : Set ℂ} (S φ : TestOn U) (hS : Disjoint (tsupport S) B)
    (χ : ℕ→TestOn U) {v : gradClosure V (zeroSpace V)}
    (hv : v∈supportedEnergy V B)
    (hχ : Tendsto (fun n=>ambientVector V (χ n)) atTop (𝓝 (ambientVector V φ-v))) :
    Tendsto (fun n=>greenCov (points V) S (χ n)) atTop
      (𝓝 (greenCov (points V) S φ)) := by
  have ho := ambientVector_inner_supported_zero hU hVU hVne S hS hv
  have h : Tendsto (fun n=>⟪ambientVector V S,ambientVector V (χ n)⟫) atTop (𝓝 ⟪ambientVector V S,ambientVector V φ-v⟫) :=
    tendsto_const_nhds.inner hχ
  rw [inner_sub_right,ho,sub_zero] at h
  have he (ψ : TestOn U) : greenCov (points V) S ψ=⟪ambientVector V S,ambientVector V ψ⟫ := by
    exact ambient_cov_eq_inner hU hVU S ψ
  simp_rw [he]
  exact h

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2AmbientCov N30_2EnergyDistribution N30_2MultiplierRiesz
open SupercriticalConformalCovariance.Markov

/-- The plane zero extension uses the same restricted-test Riesz vector
as a proper window. Its construction needs only the Greenian complement. -/
theorem ambientRiesz_eq_plane_rieszFun (V : Window) (φ : PlaneTest) :
    ambientRiesz V φ=rieszFun V ((V:Set ℂ).indicator φ) := by
  unfold ambientRiesz rieszFun
  rw [testMeasPos_indicator V.isOpen.measurableSet,testMeasNeg_indicator V.isOpen.measurableSet]

theorem plane_ambient_cov_eq_inner {V : Window} (hV : ZBAdmissible V) (φ ψ : PlaneTest) :
    greenCov (points V) φ ψ=⟪ambientVector V φ,ambientVector V ψ⟫ := by
  obtain ⟨Ω,_,P,h,hP,hh⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP
  change zeroGFFTestCov V φ ψ=⟪ambientRiesz V φ,ambientRiesz V ψ⟫
  rw [ambientRiesz_eq_plane_rieszFun,ambientRiesz_eq_plane_rieszFun,
    inner_rieszFun (admissible_indicator_test hh hV φ) (admissible_indicator_test hh hV ψ),
    zeroGFFTestCov_indicator V φ.continuous φ.hasCompactSupport ψ.continuous ψ.hasCompactSupport]

/-- Completed inclusion preserves the full plane ambient test pairing. -/
theorem plane_ambient_inner_incl {V A : Window} (hV : ZBAdmissible V)
    (hAV : A≤V) (hAne : (A:Set ℂ).Nonempty) (φ : PlaneTest)
    (v : gradClosure A (zeroSpace A)) :
    ⟪ambientVector V φ,inclEnergy hAV v⟫=⟪ambientVector A φ,v⟫ := by
  obtain ⟨Ω,_,P,h,hP,hh⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP
  have hA := zbAdmissible_mono hAV hV
  refine (denseRange_gradLin A).induction_on v ?_ (fun f=>?_)
  · exact isClosed_eq (continuous_const.inner (inclEnergy hAV).continuous) (continuous_const.inner continuous_id)
  · rw [inclEnergy_gradLin]
    change ⟪ambientRiesz V φ,gradFeat V (inclEnergyTest hAV f).1⟫=⟪ambientRiesz A φ,gradFeat A f.1⟫
    rw [ambientRiesz_eq_plane_rieszFun,ambientRiesz_eq_plane_rieszFun,
      inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen (hAne.mono hAV)) φ (inclEnergyTest hAV f).2,
      inner_rieszFun_indicator_gradFeat hh hA (exists_pos_energy_zeroSpace_m7d A.isOpen hAne) φ f.2]
    rfl

/-- The true canonical plane noise coordinates are exactly the actual
ambient Riesz vectors in the Cameron-Martin isometry. -/
theorem plane_ambient_zbExt_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    (V : Window) (φ : PlaneTest) :
    zbExt hh V φ=ᵐ[P] fun ω=>cmIso hh V (ambientVector V φ) ω := by
  refine (zbExt_ae hh V φ).trans ?_
  have he : extVec hh V ((V:Set ℂ).indicator φ)=cmIso hh V (ambientVector V φ) := by
    unfold extVec ambientVector
    congr 1
    exact Subtype.ext (ambientRiesz_eq_plane_rieszFun V φ).symm
  rw [he]

end IGBlueprint.Lib.N22_1
end
