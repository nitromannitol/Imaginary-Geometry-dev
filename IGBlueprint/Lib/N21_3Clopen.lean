import IGBlueprint.Lib.N21_3Cmp
import IGBlueprint.Seeds

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace Metric MeasureTheory
open scoped ENNReal

/-! # Node 21.3: the Green covariance of the outside sees only the unbounded component

The kernels of 21.2 are `greenCov (outside t)` with `outside t = (trace t)ᶜ`, while the exterior
chart covers only the unbounded component `domain t`. For a test supported in an open-and-closed
piece `C` of an open set `V`, the zero-boundary covariance on `V` equals the one on `C`
(`zeroGFFTestCov_eq_of_isClopen_general`). Leo's `zeroGFFTestCov_eq_of_isClopen` assumes
`V ⊆ ℍ`; here the argument runs directly on the supremum `dualNormSq`, so `V` may be unbounded.
For a closed hull `K`, the plane part of `unboundedComp K` is such a piece of `Kᶜ`
(`isOpen_compl_diff_planePart`), which gives `greenCov_outside_eq` for the plane ray. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint QuantumZipper QuantumZipper.K3 InteractingSLE.LocalSets

theorem dirichletEnergyOn_eq_energyC {D : Set ℂ} {f : ℂ → ℝ} (hf : tsupport f ⊆ D) :
    dirichletEnergyOn D f = energyC f :=
  energy_eq_of_tsupport_subset hf

/-- **The dual norm of a measure carried by an open-and-closed piece.** -/
theorem dualNormSq_eq_of_isClopen {V C : Set ℂ} (hC : IsOpen C) (hCV : C ⊆ V)
    (hVC : IsOpen (V \ C)) {μ : Measure ℂ} (hμ : μ Cᶜ = 0) :
    dualNormSq V (zeroSpace V) μ = dualNormSq C (zeroSpace C) μ := by
  have hae : ∀ᵐ z ∂μ, z ∈ C := by
    rw [ae_iff]; simpa [compl_def] using hμ
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_le fun f hf => ?_)
  · have hfV : f ∈ zeroSpace V := hf.1
    have hg := indicator_mem_zeroSpace hC hVC hfV
    have hint : ∫ x, f x ∂μ = ∫ x, C.indicator f x ∂μ :=
      integral_congr_ae (hae.mono fun z hz => (indicator_of_mem hz f).symm)
    have hEf : dirichletEnergyOn V f = energyC f := dirichletEnergyOn_eq_energyC hfV.2.2
    have hEg : dirichletEnergyOn C (C.indicator f) = energyC (C.indicator f) :=
      dirichletEnergyOn_eq_energyC hg.2.2
    by_cases hE : 0 < energyC (C.indicator f)
    · refine le_trans ?_ (le_iSup₂ (f := fun g (_ : g ∈ {g ∈ zeroSpace C |
        0 < dirichletEnergyOn C g}) => ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 /
          dirichletEnergyOn C g)) (C.indicator f) ⟨hg, hEg ▸ hE⟩)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hint, hEf, hEg]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hE (energyC_indicator_le hC hVC hfV)
    · have hE0 : dirichletEnergyOn C (C.indicator f) = 0 := by
        rw [hEg]; exact le_antisymm (not_lt.1 hE) (by unfold energyC; positivity)
      have hzero := zeroSpace_eq_zero_of_energy_zero hC hg.1 hg.2.1 hg.2.2 hE0
      have h0 : ∫ x, f x ∂μ = 0 := by
        rw [hint]
        exact integral_eq_zero_of_ae (hae.mono fun z hz => hzero z hz)
      rw [h0]; simp
  · have hfV : f ∈ zeroSpace V := ⟨hf.1.1, hf.1.2.1, hf.1.2.2.trans hCV⟩
    have he : dirichletEnergyOn V f = dirichletEnergyOn C f := by
      rw [dirichletEnergyOn_eq_energyC hf.1.2.2, dirichletEnergyOn_eq_energyC hfV.2.2]
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun g (_ : g ∈ {g ∈ zeroSpace V |
      0 < dirichletEnergyOn V g}) => ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 /
        dirichletEnergyOn V g)) f ⟨hfV, he ▸ hf.2⟩)
    rw [he]

theorem dualCov_eq_of_isClopen {V C : Set ℂ} (hC : IsOpen C) (hCV : C ⊆ V)
    (hVC : IsOpen (V \ C)) {μ ν : Measure ℂ} (hμ : μ Cᶜ = 0) (hν : ν Cᶜ = 0) :
    dualCov V (zeroSpace V) μ ν = dualCov C (zeroSpace C) μ ν := by
  have hμν : (μ + ν) Cᶜ = 0 := by rw [Measure.add_apply, hμ, hν, add_zero]
  unfold dualCov
  rw [dualNormSq_eq_of_isClopen hC hCV hVC hμ, dualNormSq_eq_of_isClopen hC hCV hVC hν,
    dualNormSq_eq_of_isClopen hC hCV hVC hμν]

theorem withDensity_ofReal_compl_eq_zero {C : Set ℂ} (hC : IsOpen C) {g : ℂ → ℝ}
    (hg : ∀ z ∉ C, g z = 0) : (volume.withDensity fun z => ENNReal.ofReal (g z)) Cᶜ = 0 := by
  rw [withDensity_apply _ hC.measurableSet.compl,
    setLIntegral_congr_fun hC.measurableSet.compl (g := fun _ => 0)
      (fun z hz => by simp [hg z hz]), lintegral_zero]

/-- **The zero-boundary covariance of a test carried by an open-and-closed piece.** -/
theorem zeroGFFTestCov_eq_of_isClopen_general {V C : Set ℂ} (hC : IsOpen C) (hCV : C ⊆ V)
    (hVC : IsOpen (V \ C)) {φ : ℂ → ℝ} (hφ : ∀ z ∉ C, φ z = 0) :
    zeroGFFTestCov V φ φ = zeroGFFTestCov C φ φ := by
  have hp : testMeasPos φ Cᶜ = 0 := withDensity_ofReal_compl_eq_zero hC hφ
  have hn : testMeasNeg φ Cᶜ = 0 :=
    withDensity_ofReal_compl_eq_zero hC (g := fun z => -φ z) fun z hz => by simp [hφ z hz]
  unfold zeroGFFTestCov
  rw [dualCov_eq_of_isClopen hC hCV hVC hp hp, dualCov_eq_of_isClopen hC hCV hVC hp hn,
    dualCov_eq_of_isClopen hC hCV hVC hn hp, dualCov_eq_of_isClopen hC hCV hVC hn hn]

theorem planePart_subset_compl {K : Set ℂ} (hV : IsOpen (unboundedComp K)) :
    (planePart (unboundedComp K) hV : Set ℂ) ⊆ Kᶜ := fun z hz hzK =>
  connectedComponentIn_subset _ _ (mem_planePart.1 hz) ⟨z, hzK, rfl⟩

/-- For a closed hull, the other components of the complement form an open set. -/
theorem isOpen_compl_diff_planePart {K : Set ℂ} (hK : IsClosed K)
    (hV : IsOpen (unboundedComp K)) : IsOpen (Kᶜ \ (planePart (unboundedComp K) hV : Set ℂ)) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨hzK, hzC⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl z hzK
  refine ⟨r, hr, fun y hy => ⟨hball hy, fun hyC => hzC ?_⟩⟩
  have hconn : IsPreconnected (pt '' ball z r) :=
    (convex_ball z r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hsub : pt '' ball z r ⊆ (pt '' K)ᶜ := by
    rintro _ ⟨b, hb, rfl⟩ ⟨k, hk, hkb⟩
    exact hball hb (pt_injective hkb ▸ hk)
  have hyU : pt y ∈ unboundedComp K := mem_planePart.1 hyC
  have h := hconn.subset_connectedComponentIn ⟨y, hy, rfl⟩ hsub
  rw [← connectedComponentIn_eq hyU] at h
  exact mem_planePart.2 (h ⟨z, mem_ball_self hr, rfl⟩)

/-- **The kernel on the outside of a plane ray.** For a closed trace, a test supported in the
plane part of `domain t` has the same Green covariance on `outside t`. -/
theorem greenCov_outside_eq (e : PlaneRay) (t : ℝ) (hK : IsClosed (e.trace t))
    (hV : IsOpen (e.domain t)) {φ : ℂ → ℝ}
    (hφ : ∀ z ∉ (planePart (e.domain t) hV : Set ℂ), φ z = 0) :
    greenCov (e.outside t) φ φ = zeroGFFTestCov (planePart (e.domain t) hV) φ φ :=
  zeroGFFTestCov_eq_of_isClopen_general (planePart (e.domain t) hV).isOpen
    (planePart_subset_compl hV) (isOpen_compl_diff_planePart hK hV) hφ

end IGBlueprint.Lib.N21_3
