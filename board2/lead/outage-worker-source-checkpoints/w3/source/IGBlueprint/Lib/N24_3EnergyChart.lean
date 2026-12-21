import IGBlueprint.Fields
import IGBlueprint.Lib.N30_2EnergyTesting
import IGBlueprint.Lib.N30_2LocalEnergySpace
import QuantumZipper.Proofs.GFF.K3.Conformal
import SupercriticalConformalCovariance.ZBConformal.Pullback
import InteractingSLE.Foundations.Loewner.HullKernel

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N30_2EnergyTesting N30_2MultiplierRiesz N30_2LocalEnergySpace
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- Pulling a smooth compact Dirichlet test through a genuine
conformal bijection preserves its zero-boundary test space. -/
def energyPullTest {U V : Window} {F : ℂ→ℂ}
    (hF : IsConformalBijection F (points U) (points V)) : zsSub V→ₗ[ℝ] zsSub U := by
  classical
  let G := Function.invFunOn F (points U)
  have hG := InteractingSLE.isConformalBijection_invFunOn U.isOpen hF
  have hFo : IsConformalOnto F (points U) (points V) :=
    ⟨U.isOpen,hF.1,hF.2.injOn,hF.2.image_eq,
      fun z hz=>QuantumZipper.CA.deriv_ne_zero_of_injOn U.isOpen hF.1 hF.2.injOn hz⟩
  have hGo : IsConformalOnto G (points V) (points U) :=
    ⟨V.isOpen,hG.1,hG.2.injOn,hG.2.image_eq,
      fun z hz=>QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hG.1 hG.2.injOn hz⟩
  refine { toFun := ?_, map_add' := ?_, map_smul' := ?_ }
  · intro f
    refine ⟨fun z => if z ∈ points U then f.1 (F z) else 0, ?_⟩
    exact precomp_mem_zeroSpace hFo hGo (fun z hz => hF.2.injOn.leftInvOn_invFunOn hz) f.2
  · intro f g
    apply Subtype.ext
    funext z
    by_cases hz : z∈points U <;> simp [hz]
  · intro c f
    apply Subtype.ext
    funext z
    by_cases hz : z∈points U <;> simp [hz]

/-- The smooth conformal pullback has identical completed energy
norm, with the actual frozen Dirichlet integrals. -/
theorem norm_energyPullTest {U V : Window} {F : ℂ→ℂ}
    (hF : IsConformalBijection F (points U) (points V)) (f : zsSub V) :
    ‖gradLin U (energyPullTest hF f)‖=‖gradLin V f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_gradLin_sq,norm_gradLin_sq]
  have hFo : IsConformalOnto F (points U) (points V) :=
    ⟨U.isOpen,hF.1,hF.2.injOn,hF.2.image_eq,
      fun z hz=>QuantumZipper.CA.deriv_ne_zero_of_injOn U.isOpen hF.1 hF.2.injOn hz⟩
  refine dirichletEnergyOn_eq_of_eqOn_comp hFo (energyPullTest hF f).2.1 f.2.1 ?_
  intro z hz
  classical
  change (if z∈points U then f.1 (F z) else 0)=_
  rw [if_pos hz]

/-- Conformal transport extends to an isometry of completed
zero-boundary energy spaces. -/
def pullEnergy {U V : Window} {F : ℂ→ℂ}
    (hF : IsConformalBijection F (points U) (points V)) :
    gradClosure V (zeroSpace V)→ₗᵢ[ℝ] gradClosure U (zeroSpace U) :=
    ((gradLin U).comp (energyPullTest hF)).extendOfIsometry
      (denseRange_gradLin V) (norm_energyPullTest hF)

theorem pullEnergy_gradLin {U V : Window} {F : ℂ→ℂ}
    (hF : IsConformalBijection F (points U) (points V)) (f : zsSub V) :
    pullEnergy hF (gradLin V f)=gradLin U (energyPullTest hF f) :=
  LinearMap.extendOfIsometry_eq _ _ _ _

/-- Completed energy membership and the actual scalar representative
are transported by conformal change of variables. This applies to
cutoff approximands on a reciprocal circle collar and their pullback
to an irregular physical hull complement. -/
theorem energyRep_pullEnergy {U V : Window} {F : ℂ→ℂ}
    (hF : IsConformalBijection F (points U) (points V))
    (hU : ZBAdmissible U) (hV : ZBAdmissible V)
    (hUne : (points U).Nonempty) (hVne : (points V).Nonempty)
    {v : gradClosure V (zeroSpace V)} {q : ℂ→ℝ} (hq : EnergyRep v q) :
    EnergyRep (pullEnergy hF v) (q ∘ F) := by
  intro φ
  let ψ := confPushTest hF φ
  have hpair : ∀ w : gradClosure V (zeroSpace V),
      ⟪testVector φ,pullEnergy hF w⟫=⟪testVector ψ,w⟫ := by
    intro w
    refine (denseRange_gradLin V).induction_on w ?_ (fun f=>?_)
    · exact isClosed_eq (continuous_const.inner (pullEnergy hF).continuous)
        (continuous_const.inner continuous_id)
    · rw [pullEnergy_gradLin]
      change ⟪zbRiesz U φ,gradFeat U (energyPullTest hF f)⟫=⟪zbRiesz V ψ,gradFeat V f⟫
      rw [inner_zbRiesz_gradFeat hU (exists_pos_energy_zeroSpace_m7d U.isOpen hUne) φ
          (energyPullTest hF f).2,
        inner_zbRiesz_gradFeat hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) ψ f.2]
      rw [integral_mul_confPushTest hF φ f.1]
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by
        classical
        by_cases hz : z∈points U
        · change (if z∈points U then f.1 (F z) else 0)*φ z=f.1 (F z)*φ z
          rw [if_pos hz]
        · change _ * φ z = f.1 (F z) * φ z
          rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (φ.tsupport_subset h)),mul_zero,mul_zero]
  rw [hpair,hq ψ,integral_mul_confPushTest hF φ q]
  rfl

end IGBlueprint.Lib.N24_3
