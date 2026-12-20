import IGBlueprint.Lib.N22_1CapacityUpper
import IGBlueprint.Lib.N22_1CutCore
import QuantumZipper.Proofs.GFF.K3.Conformal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real
open QuantumZipper QuantumZipper.K3
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

/-- A smooth function agreeing outside a disk with a compactly supported
smooth reciprocal function has finite Dirichlet energy. The inversion
change of variables handles the full exterior at infinity. -/
theorem integrable_gradient_sq_of_reciprocal {f g : ℂ→ℝ} (hf : smooth f) (hg : smooth g)
    (hgK : HasCompactSupport g) {R : ℝ} (hR : 0<R)
    (he : ∀ z, R<‖z‖ → f z=g z⁻¹) :
    Integrable (fun z=>‖fderiv ℝ f z‖^2) := by
  let D : Set ℂ := (closedBall 0 R)ᶜ
  let H : Set ℂ := (fun z : ℂ=>z⁻¹) '' D
  have hDo : IsOpen D := isClosed_closedBall.isOpen_compl
  have hD0 : ∀ z∈D,z≠0 := fun z hz h0=>hz (by simp [h0,hR.le])
  have hconf : IsConformalOnto (fun z : ℂ=>z⁻¹) D H := by
    refine ⟨hDo,fun z hz=>(differentiableAt_inv (hD0 z hz)).differentiableWithinAt,
      fun x _ y _ h=>inv_injective h,rfl,?_⟩
    intro z hz
    rw [deriv_inv]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (hD0 z hz)))
  have hfD (z : ℂ) (hz : z∈D) :
      fderiv ℝ f z=fderiv ℝ (g ∘ fun w : ℂ=>w⁻¹) z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hDo.mem_nhds hz] with w hw
    exact he w (by simpa [D] using hw)
  have hEq : ∫⁻ z in D,ENNReal.ofReal (‖fderiv ℝ f z‖^2) =
      ∫⁻ z in H,ENNReal.ofReal (‖fderiv ℝ g z‖^2) := by
    rw [←lintegral_norm_fderiv_sq_comp hconf hg]
    apply setLIntegral_congr_fun hDo.measurableSet
    intro z hz
    simp only [hfD z hz]
  have hiG : Integrable (fun z=>‖fderiv ℝ g z‖^2) := N21_3.integrable_norm_fderiv_sq hg hgK (fun x hx=>fderiv_of_notMem_tsupport ℝ hx)
  have hmF : Continuous (fun z=>‖fderiv ℝ f z‖^2) :=
    (hf.continuous_fderiv (by norm_num : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.pow 2
  have hiD : IntegrableOn (fun z=>‖fderiv ℝ f z‖^2) D := by
    apply (lintegral_ofReal_ne_top_iff_integrable hmF.aestronglyMeasurable (ae_of_all _ fun _=>sq_nonneg _)).1
    rw [hEq]
    exact (lintegral_ofReal_ne_top_iff_integrable
      (hiG.integrableOn (s:=H)).aestronglyMeasurable (ae_of_all (volume.restrict H) fun _=>sq_nonneg _)).2 (hiG.integrableOn (s:=H))
  have hiB : IntegrableOn (fun z=>‖fderiv ℝ f z‖^2) (closedBall (0:ℂ) R) volume := hmF.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) R)
  have hi := hiB.union hiD
  have heD : closedBall (0:ℂ) R ∪ D=univ := union_compl_self _
  rw [heD,integrableOn_univ] at hi
  exact hi

end IGBlueprint.Lib.N22_1
