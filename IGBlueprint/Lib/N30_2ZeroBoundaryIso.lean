import LQGMetric.Field.MarkovHarm
import LQGMetric.Field.ExistGFF

/-! The Cameron--Martin isometry of the actual zero-boundary field
on its own probability space, for an arbitrary admissible domain. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N30_2ZeroBoundaryIso

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : TopologicalSpace.Opens ℂ} {h : Ω → DistOn U}

/-- Every pairing of the actual zero-boundary field lies in L². -/
theorem memLp_eval (hh : IsZeroBoundaryGFF U h P) (φ : TestOn U) :
    MemLp (fun ω => h ω φ) 2 P := (hh.process.gaussian.hasGaussianLaw_eval φ).memLp_two

/-- The Dirichlet pairing at the smooth test level. -/
def zbLin (hh : IsZeroBoundaryGFF U h P) : zsSub U →ₗ[ℝ] Lp ℝ 2 P where
  toFun f := (memLp_eval hh (cmTestOn f)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
    change h ω (cmTestOn (f+g)) = h ω (cmTestOn f) + h ω (cmTestOn g)
    rw [← map_add]
    congr 1
    ext z
    exact congrArg (fun t : TestC => t z) (cmTest_add f.2 g.2 (f+g).2)
  map_smul' a f := by
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
    change h ω (cmTestOn (a • f)) = a • h ω (cmTestOn f)
    rw [← map_smul]
    congr 1
    ext z
    exact congrArg (fun t : TestC => t z) (cmTest_smul a f.2 (a • f).2)

/-- The actual smooth Dirichlet pairing has exactly the energy norm. -/
theorem norm_zbLin (hh : IsZeroBoundaryGFF U h P) (hU : ZBAdmissible U) (f : zsSub U) :
    ‖zbLin hh f‖ = ‖gradLin U f‖ := by
  obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  change ⟪(memLp_eval hh (cmTestOn f)).toLp _,(memLp_eval hh (cmTestOn f)).toLp _⟫ = _
  rw [inner_toLp_eq_cov _ _ (hh.process.centered _),hh.process.covariance_eq,
    zeroGFFTestCov_eq_inner hU,zbRiesz_cmTestOn hh₀ hU]
  rfl

/-- The actual centered GFF's linear isometry on the full completed
Dirichlet space, with no enlargement of its sample space. -/
def zbIso (hh : IsZeroBoundaryGFF U h P) (hU : ZBAdmissible U) :
    gradClosure U (zeroSpace U) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (zbLin hh).extendOfIsometry (denseRange_gradLin U) (norm_zbLin hh hU)

/-- Agreement with the original Dirichlet pairing. -/
theorem zbIso_gradLin (hh : IsZeroBoundaryGFF U h P) (hU : ZBAdmissible U) (f : zsSub U) :
    zbIso hh hU (gradLin U f) = zbLin hh f := LinearMap.extendOfIsometry_eq _ _ _ f

/-- The completed Dirichlet isometry gives the original test pairing
via its Riesz vector. -/
theorem zbIso_riesz (hh : IsZeroBoundaryGFF U h P) (hU : ZBAdmissible U) (φ : TestOn U) :
    zbIso hh hU ⟨zbRiesz U φ,zbRiesz_mem φ⟩ = (memLp_eval hh φ).toLp _ := by
  let X := zbIso hh hU
  let v : gradClosure U (zeroSpace U) := ⟨zbRiesz U φ,zbRiesz_mem φ⟩
  let w := (memLp_eval hh φ).toLp _
  have hnorm : ‖w‖^2 = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    change ⟪(memLp_eval hh φ).toLp _,(memLp_eval hh φ).toLp _⟫ = ⟪zbRiesz U φ,zbRiesz U φ⟫
    rw [inner_toLp_eq_cov _ _ (hh.process.centered _),hh.process.covariance_eq,zeroGFFTestCov_eq_inner hU]
  have hinner : ∀ u : gradClosure U (zeroSpace U), ⟪w,X u⟫ = ⟪v,u⟫ := by
    intro u
    refine (denseRange_gradLin U).induction_on u ?_ (fun f => ?_)
    · exact isClosed_eq (continuous_const.inner X.continuous) (continuous_const.inner continuous_id)
    · change ⟪w,zbIso hh hU (gradLin U f)⟫ = ⟪v,gradLin U f⟫
      rw [zbIso_gradLin]
      change ⟪(memLp_eval hh φ).toLp _,(memLp_eval hh (cmTestOn f)).toLp _⟫ = ⟪zbRiesz U φ,gradFeat U f⟫
      rw [inner_toLp_eq_cov _ _ (hh.process.centered _),hh.process.covariance_eq,zeroGFFTestCov_eq_inner hU]
      obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
      rw [zbRiesz_cmTestOn hh₀ hU]
  have he : ‖w-X v‖^2 = 0 := by
    rw [norm_sub_sq_real, hinner v, real_inner_self_eq_norm_sq, X.norm_map, hnorm]
    ring
  have hz : w-X v = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w-X v‖])
  exact (sub_eq_zero.mp hz).symm

end IGBlueprint.Lib.N30_2ZeroBoundaryIso
