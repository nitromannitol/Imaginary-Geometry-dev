import IGBlueprint.Lib.N25_5BankWeak
import IGBlueprint.Lib.N25_5BankRead
import IGBlueprint.Lib.N22_1GroundedHarmonic
import IGBlueprint.Lib.N30_2EnergyDistribution

/-! The proper-domain correction is the genuine complementary Green
potential. Its chart pairings have the same collar-width bound as a
zero-boundary field, by the energy Cauchy--Schwarz inequality. Applying
the deterministic instance of the existing weak reflection theorem
therefore gives the literal zero bank trace on every eligible chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal N25Bank
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open InteractingSLE.GFF

namespace IGBlueprint.Lib.N27_5GroundedPotential
open N25_5BankPairing N25_5BankCovariance N25_5BankMoments N25_5BankRead
open N30_2EnergyDistribution N30_2AmbientCov N25_5BankRectangle

/-- The square of the actual Green potential reading of the chart test
is bounded by its complementary variance times the squared energy of
the fixed Green source. -/
theorem potential_bank_sq {U A : Window} {r : ℝ} {f : ℂ→ℂ}
    (hUne : (points U).Nonempty) (hU : ZBAdmissible U) (hAU : A≤U)
    (hf : BankChartHyp[points A,r,f]) (S : Test U) (ψ : Test (hCap r))
    {a b e s : ℝ} (hab : a≤b) (he : 0≤e) (hs : s<r)
    (hRect : bankRect a b e⊆ball 0 s) (hψ : tsupport ψ⊆bankRect a b e) :
    (pullAdd (hCap r) f (fun _=>0) (ambientCovDist hUne hU hAU S) ψ)^2≤
      ((2*Real.pi)*‖ambientRiesz A S‖^2)*e^2*(∫ z,(ψ z)^2) := by
  let ρ := confPushTest (bankBijection hf) ψ
  let χ : Test U := (TestFunction.monoCLM ℝ (n₁:=⊤) (n₂:=⊤)
    (Ω₁:=bankImage hf) (Ω₂:=U)) ρ
  have hWU : bankImage hf≤U := (image_subset_iff.2 hf.2.2.2.1).trans hAU
  have hχ : (χ:ℂ→ℝ)=ρ := by simp [χ,TestFunction.monoCLM_apply,hWU]
  have hcov := (bankPush_cov_le hf (B:=A) le_rfl ψ hab he hs hRect hψ).2
  change greenCov (points A) ρ ρ≤_ at hcov
  have hcov' : ‖ambientRiesz A χ‖^2≤(2*Real.pi)*e^2*(∫ z,(ψ z)^2) := by
    rw [←real_inner_self_eq_norm_sq,←ambient_cov_eq_inner hU hAU]
    change greenCov (points A) χ χ≤_
    rw [hχ]
    exact hcov
  rw [pullAdd_zero_bank hf hAU,ambientCovDist_apply,ambient_cov_eq_inner hU hAU]
  change (⟪ambientRiesz A S,ambientRiesz A χ⟫)^2≤_
  calc
    _ ≤ (‖ambientRiesz A S‖*‖ambientRiesz A χ‖)^2 := by
      rw [←sq_abs (⟪ambientRiesz A S,ambientRiesz A χ⟫)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖ambientRiesz A S‖^2*‖ambientRiesz A χ‖^2 := mul_pow _ _ _
    _ ≤ ‖ambientRiesz A S‖^2*((2*Real.pi)*e^2*(∫ z,(ψ z)^2)) :=
      mul_le_mul_of_nonneg_left hcov' (sq_nonneg _)
    _ = _ := by ring

/-- On a chart where the actual Green potential is represented by a
harmonic function, the whole function extends oddly through the bank.
The constant probability experiment applies the already proved weak
reflection theorem with its actual deterministic collar estimate. -/
theorem potential_oddAcross {U A : Window} {r : ℝ} {f : ℂ→ℂ}
    (hUne : (points U).Nonempty) (hU : ZBAdmissible U) (hAU : A≤U)
    (hf : BankChartHyp[points A,r,f]) (S : Test U) {g : ℂ→ℝ}
    (hg : Harmonic (halfDisk r) g)
    (hrep : ∀ ψ : Test (hCap r),
      pullAdd (hCap r) f (fun _=>0) (ambientCovDist hUne hU hAU S) ψ=∫ z,g z*ψ z) :
    OddAcrossHyp[r,g] := by
  let D : Fld (hCap r) := pullAdd (hCap r) f (fun _=>0) (ambientCovDist hUne hU hAU S)
  let C := (2*Real.pi)*‖ambientRiesz A S‖^2
  let P : Measure ℝ := Measure.dirac 0
  letI : IsProbabilityMeasure P := inferInstance
  have hC : 0≤C := by dsimp [C];positivity
  have hMom : CollarMoment P (fun _=>D) C := by
    intro a b e s hab he hs hRect O hO hOV hOR ψ hψ
    rw [lintegral_const]
    simp only [measure_univ,mul_one]
    exact ENNReal.ofReal_le_ofReal (potential_bank_sq hUne hU hAU hf S ψ hab he hs hRect (hψ.trans hOR))
  have h := N25_5BankWeak.ae_oddAcross_of_collarMoment (P:=P) hf.1 hC
    (aemeasurable_const (b:=D)) hMom (fun _=>g)
  obtain ⟨x,hx⟩ := h.exists
  exact hx hg hrep

end IGBlueprint.Lib.N27_5GroundedPotential

#print axioms IGBlueprint.Lib.N27_5GroundedPotential.potential_bank_sq
#print axioms IGBlueprint.Lib.N27_5GroundedPotential.potential_oddAcross
