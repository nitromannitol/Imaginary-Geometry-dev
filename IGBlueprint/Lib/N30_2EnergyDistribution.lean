import IGBlueprint.Lib.N30_2EnergyTestFamily
import IGBlueprint.Lib.N30_2AmbientCov

/-! Every completed proper-domain energy vector defines an actual
ambient distribution by its compact-test pairings. Actual subdomain
Dirichlet energy embeds isometrically into the original completion. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal RealInnerProductSpace Distributions
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2EnergyDistribution

open N30_2MultiplierRiesz N30_2EnergyTesting N30_2EnergyTestFamily N30_2LocalEnergySpace N30_2AmbientCov

/-- Compact-test pairing with an energy vector is linear in its test. -/
def energyDist {U : Opens ℂ} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    (v : gradClosure U (zeroSpace U)) : DistOn U := by
  refine TestFunction.mkCLM ℝ (fun φ => ⟪testVector φ,v⟫) ?_ ?_ ?_
  · intro φ ψ
    refine (denseRange_gradLin U).induction_on v ?_ (fun f => ?_)
    · exact isClosed_eq (continuous_const.inner continuous_id) ((continuous_const.inner continuous_id).add (continuous_const.inner continuous_id))
    · change ⟪zbRiesz U (φ+ψ),gradFeat U f⟫ = ⟪zbRiesz U φ,gradFeat U f⟫+⟪zbRiesz U ψ,gradFeat U f⟫
      have hp := exists_pos_energy_zeroSpace_m7d U.isOpen hUne
      rw [inner_zbRiesz_gradFeat hU hp _ f.2,inner_zbRiesz_gradFeat hU hp _ f.2,inner_zbRiesz_gradFeat hU hp _ f.2]
      have hI (g : TestOn U) : Integrable (fun z => f.1 z*g z) :=
        (f.2.1.continuous.mul g.continuous).integrable_of_hasCompactSupport g.hasCompactSupport.mul_left
      rw [← integral_add (hI φ) (hI ψ)]
      congr 1
      funext z
      change f.1 z*(φ z+ψ z)=f.1 z*φ z+f.1 z*ψ z
      ring
  · intro t φ
    refine (denseRange_gradLin U).induction_on v ?_ (fun f => ?_)
    · have hc : Continuous (fun b : gradClosure U (zeroSpace U) => t • ⟪testVector φ,b⟫) :=
        (continuous_const.inner continuous_id).const_smul t
      exact isClosed_eq (continuous_const.inner continuous_id) hc
    · change ⟪zbRiesz U (t • φ),gradFeat U f⟫ = t*⟪zbRiesz U φ,gradFeat U f⟫
      have hp := exists_pos_energy_zeroSpace_m7d U.isOpen hUne
      rw [inner_zbRiesz_gradFeat hU hp _ f.2,inner_zbRiesz_gradFeat hU hp _ f.2,← integral_const_mul]
      congr 1
      funext z
      change f.1 z*(t*φ z)=t*(f.1 z*φ z)
      ring
  · exact fun C hCU => continuous_energyPair_compact hUne hU hCU v

theorem energyDist_apply {U : Opens ℂ} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    (v : gradClosure U (zeroSpace U)) (φ : TestOn U) : energyDist hUne hU v φ = ⟪testVector φ,v⟫ := rfl

/-- Inclusion of smooth subdomain zero-boundary tests into the
original zero-boundary test vector space. -/
def inclEnergyTest {U A : Opens ℂ} (hAU : A ≤ U) : zsSub A →ₗ[ℝ] zsSub U :=
  Submodule.inclusion fun _ hf => ⟨hf.1,hf.2.1,hf.2.2.trans hAU⟩

/-- Isometric inclusion of the genuine completed subdomain energy. -/
def inclEnergy {U A : Opens ℂ} (hAU : A ≤ U) :
    gradClosure A (zeroSpace A) →ₗᵢ[ℝ] gradClosure U (zeroSpace U) := by
  refine ((gradLin U).comp (inclEnergyTest hAU)).extendOfIsometry (denseRange_gradLin A) (fun f => ?_)
  rw [LinearMap.comp_apply]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_gradLin_sq,norm_gradLin_sq,energy_eq_of_tsupport_subset (inclEnergyTest hAU f).2.2.2,
    energy_eq_of_tsupport_subset f.2.2.2]
  rfl

/-- The completed inclusion agrees with the original smooth tests. -/
theorem inclEnergy_gradLin {U A : Opens ℂ} (hAU : A ≤ U) (f : zsSub A) :
    inclEnergy hAU (gradLin A f) = gradLin U (inclEnergyTest hAU f) :=
  LinearMap.extendOfIsometry_eq _ _ _ _

/-- An ambient test paired with the extended subdomain energy equals
its actual subdomain ambient Riesz pairing. -/
theorem inner_inclEnergy_ambient {U A : Opens ℂ} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    (hAU : A ≤ U) (φ : TestOn U) (v : gradClosure A (zeroSpace A)) :
    ⟪testVector φ,inclEnergy hAU v⟫ = ⟪ambientRiesz A φ,v.1⟫ := by
  by_cases hp : ∃ g ∈ zeroSpace A, 0 < dirichletEnergyOn A g
  · refine (denseRange_gradLin A).induction_on v ?_ (fun f => ?_)
    · exact isClosed_eq (continuous_const.inner (inclEnergy hAU).continuous) (continuous_const.inner continuous_subtype_val)
    · rw [inclEnergy_gradLin]
      change ⟪zbRiesz U φ,gradFeat U (inclEnergyTest hAU f).1⟫ = ⟪ambientRiesz A φ,gradFeat A f⟫
      rw [inner_zbRiesz_gradFeat hU (exists_pos_energy_zeroSpace_m7d U.isOpen hUne) φ (inclEnergyTest hAU f).2,
        inner_ambientRiesz_gradFeat hU hAU hp φ f.2]
      rfl
  · have hv := eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hp v.2
    have he : v = 0 := Subtype.ext hv
    rw [he,map_zero,inner_zero_right]
    change 0 = ⟪ambientRiesz A φ, (0 : GradSpace A)⟫
    rw [inner_zero_right]

/-- Actual ambient cross covariance against any fixed ambient test is a
proper-domain distribution, including tests crossing the hole set. -/
def ambientCovDist {U A : Opens ℂ} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    (hAU : A ≤ U) (ψ : TestOn U) : DistOn U :=
  energyDist hUne hU (inclEnergy hAU ⟨ambientRiesz A ψ,ambientRiesz_mem A ψ⟩)

theorem ambientCovDist_apply {U A : Opens ℂ} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    (hAU : A ≤ U) (ψ φ : TestOn U) :
    ambientCovDist hUne hU hAU ψ φ = zeroGFFTestCov A ψ φ := by
  rw [ambientCovDist,energyDist_apply,inner_inclEnergy_ambient hUne hU hAU,ambient_cov_eq_inner hU hAU]
  exact real_inner_comm _ _

end IGBlueprint.Lib.N30_2EnergyDistribution
