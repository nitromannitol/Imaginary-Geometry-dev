import IGBlueprint.Lib.N22_1GaussianEnergy
import IGBlueprint.Lib.N22_1GaussianReader

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open LQGMetric LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- A common Borel reader of a Gaussian predictor, and orthogonal
Gaussian residual, give the actual scalar conditional law on the
entire observed family. This formulation applies to either completed
proper energy or the plane energy on a centered Gaussian space. -/
theorem given_regression_of_gaussSpace {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I J : Type} {X : I→Ω→ℝ}
    (hX : IsGaussianProcess X P) (hc : ∀ i,P[X i]=0)
    (hX2 : ∀ i,MemLp (X i) 2 P) (j : J→I)
    (hObs : ∀ l,Measurable (X (j l)))
    {u : Lp ℝ 2 P} (hu : u∈gaussSpace X hX2)
    (ho : ∀ l,⟪u,(hX2 (j l)).toLp (X (j l))⟫=0)
    {r : (J→ℝ)→ℝ} (hr : Measurable r) {Y : Ω→ℝ}
    (hY : Y=ᵐ[P] fun ω=>r (fun l=>X (j l) ω)+u ω) :
    Given P (fun ω l=>X (j l) ω) Y (fun z=>gaussianReal (r z) (‖u‖^2).toNNReal) := by
  let A (ω : Ω) := fun l=>X (j l) ω
  have hA : Measurable A := measurable_pi_iff.2 hObs
  have hInd := indepFun_of_inner_eq_zero hX hc hX2 (fun _ : Unit=>u) (fun _=>hu) j (fun _ l=>ho l)
  have hI : IndepFun (fun ω=>u ω) A P := hInd.comp (measurable_pi_apply ()) measurable_id
  have hU := isCGauss_of_mem_gaussSpace hX hc hX2 hu
  have hLaw : P.map (fun ω=>u ω)=gaussianReal 0 (‖u‖^2).toNNReal := by
    have hCov := covariance_eq_inner u (Lp.memLp u) hU.2
    rw [Lp.toLp_coeFn,real_inner_self_eq_norm_sq] at hCov
    rw [hU.1.map_eq_gaussianReal,hU.2,←covariance_self hU.1.aemeasurable,hCov]
  have hm : AEMeasurable (fun ω=>u ω) P := (Lp.aestronglyMeasurable _).aemeasurable
  let E := hm.mk (fun ω=>u ω)
  have hE : Measurable E := hm.measurable_mk
  have hIE : IndepFun A E P := (hI.congr hm.ae_eq_mk EventuallyEq.rfl).symm
  have hE' : P.map E=gaussianReal 0 (‖u‖^2).toNNReal :=
    (Measure.map_congr hm.ae_eq_mk.symm).trans hLaw
  have hY' : Y=ᵐ[P] fun ω=>r (A ω)+E ω := by
    filter_upwards [hY,hm.ae_eq_mk] with ω hy he
    change Y ω=r (A ω)+u ω at hy
    change u ω=E ω at he
    rw [hy,he]
  exact given_gaussian_of_reader hA hE hIE hE' hr hY'

end IGBlueprint.Lib.N22_1
