import IGBlueprint.Lib.N30_2LocalEnergySpace

/-! Weighted local L² maps on the completed Dirichlet space. The
weight used in the cutoff identity is the absolute gradient size of
its smooth multiplier. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2WeightedLocal

open N30_2LocalEnergySpace N30_2MeanAnchor N30_2PlanarSquare

/-- The product of a continuous weight and a smooth test is square
integrable on a finite square. -/
theorem weighted_memLp {U : TopologicalSpace.Opens ℂ} (f : zsSub U) (a c l : ℝ)
    {w : ℂ → ℝ} (hw : Continuous w) : MemLp (fun z => w z*f.1 z) 2 (volume.restrict (meshSquare a c l)) := by
  have hc : Continuous (fun z => w z*f.1 z) := hw.mul f.2.1.continuous
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  exact integrableOn_meshSquare (hc.pow 2) a c l

/-- The weighted local test map. -/
def testWeightedLin (U : TopologicalSpace.Opens ℂ) (a c l : ℝ) (w : ℂ → ℝ)
    (hw : Continuous w) : zsSub U →ₗ[ℝ] Lp ℝ 2 (volume.restrict (meshSquare a c l)) where
  toFun f := (weighted_memLp f a c l hw).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall (fun z => ?_))
    change w z*(f.1 z+g.1 z) = w z*f.1 z+w z*g.1 z
    ring
  map_smul' t f := by
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall (fun z => ?_))
    change w z*(t*f.1 z) = t*(w z*f.1 z)
    ring

/-- The exact squared norm of the weighted smooth test restriction. -/
theorem norm_testWeightedLin_sq {U : TopologicalSpace.Opens ℂ} (a c l : ℝ) (w : ℂ → ℝ)
    (hw : Continuous w) (f : zsSub U) :
    ‖testWeightedLin U a c l w hw f‖^2 = ∫ z in meshSquare a c l, (w z*f.1 z)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(weighted_memLp f a c l hw).coeFn_toLp] with z hz
  change ⟪(weighted_memLp f a c l hw).toLp _ z,(weighted_memLp f a c l hw).toLp _ z⟫ = _
  rw [hz,RCLike.inner_apply,conj_trivial,pow_two]

/-- The actual completed weighted local restriction. -/
def weightedLocal (U : TopologicalSpace.Opens ℂ) (a c l : ℝ) (w : ℂ → ℝ) (hw : Continuous w) :
    gradClosure U (zeroSpace U) →L[ℝ] Lp ℝ 2 (volume.restrict (meshSquare a c l)) :=
  (testWeightedLin U a c l w hw).extendOfNorm (gradLin U)

/-- The weighted completion map agrees with its smooth restrictions
when the square is anchored and the weight is bounded. -/
theorem weightedLocal_gradLin {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l : ℝ} (hl : 0 < l) (φ : TestOn U) (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l)
    (hφone : ∫ z, φ z = 1) {w : ℂ → ℝ} (hw : Continuous w) {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ z, |w z| ≤ L) (f : zsSub U) :
    weightedLocal U a c l w hw (gradLin U f) = testWeightedLin U a c l w hw f := by
  obtain ⟨C,hC,hlocal⟩ := N30_2GreenLocalL2.exists_local_L2_energy_bound hU hl φ hφK hφone
  let M := L^2*C
  have hnorm (g : zsSub U) : ‖testWeightedLin U a c l w hw g‖ ≤ Real.sqrt M*‖gradLin U g‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [norm_testWeightedLin_sq,mul_pow,Real.sq_sqrt (by dsimp [M]; positivity),norm_gradLin_sq]
    have hi1 : IntegrableOn (fun z => (w z*g.1 z)^2) (meshSquare a c l) :=
      integrableOn_meshSquare ((hw.mul g.2.1.continuous).pow 2) a c l
    have hi2 : IntegrableOn (fun z => L^2*(g.1 z)^2) (meshSquare a c l) :=
      (integrableOn_meshSquare (g.2.1.continuous.pow 2) a c l).const_mul _
    calc
      ∫ z in meshSquare a c l, (w z*g.1 z)^2 ≤ ∫ z in meshSquare a c l, L^2*(g.1 z)^2 := by
        refine integral_mono hi1 hi2 (fun z => ?_)
        rw [mul_pow]
        have h := (sq_le_sq₀ (abs_nonneg _) hL).2 (hbound z)
        rw [sq_abs] at h
        exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = L^2*(∫ z in meshSquare a c l, (g.1 z)^2) := by rw [integral_const_mul]
      _ ≤ M*dirichletEnergyOn U g.1 :=
        (mul_le_mul_of_nonneg_left (hlocal g.1 g.2) (sq_nonneg _)).trans_eq (by dsimp [M]; ring)
  exact LinearMap.extendOfNorm_eq (denseRange_gradLin U) ⟨Real.sqrt M,hnorm⟩ f

end IGBlueprint.Lib.N30_2WeightedLocal
