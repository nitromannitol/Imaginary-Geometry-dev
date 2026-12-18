import IGBlueprint.Lib.N30_2LocalEnergySpace

/-! Restriction to any subsquare of an anchored square is bounded in
the completed energy norm. The anchor need only lie in the large
square, so small cells may meet or lie entirely in holes. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2SubsquareL2

open N30_2LocalEnergySpace N30_2MeanAnchor N30_2PlanarSquare

/-- Smooth tests have the correct restriction on any cell lying in a
larger anchored square, using the larger square's energy norm bound. -/
theorem localSquareL2_gradLin_of_subset {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l a' c' l' : ℝ} (hl : 0 < l) (φ : TestOn U)
    (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφone : ∫ z, φ z = 1)
    (hsub : meshSquare a' c' l' ⊆ meshSquare a c l) (f : zsSub U) :
    localSquareL2 U a' c' l' (gradLin U f) = testSquareLin U a' c' l' f := by
  obtain ⟨C,hC,hbound⟩ := N30_2GreenLocalL2.exists_local_L2_energy_bound hU hl φ hφK hφone
  have hnorm (g : zsSub U) : ‖testSquareLin U a' c' l' g‖ ≤ Real.sqrt C * ‖gradLin U g‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [norm_testSquareLin_sq,mul_pow,Real.sq_sqrt hC,norm_gradLin_sq]
    have hi : IntegrableOn (fun z => (g.1 z)^2) (meshSquare a c l) :=
      integrableOn_meshSquare (g.2.1.continuous.pow 2) a c l
    exact (setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)).trans
      (hbound g.1 g.2)
  exact LinearMap.extendOfNorm_eq (denseRange_gradLin U) ⟨Real.sqrt C,hnorm⟩ f

/-- The half-open square has finite area, even without any assumption
on the original domain. -/
theorem meshSquare_measure_ne_top (a c l : ℝ) : volume (meshSquare a c l) ≠ ∞ := by
  let K := Complex.equivRealProdCLM.symm '' (Icc a (a+l) ×ˢ Icc c (c+l))
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hsub : meshSquare a c l ⊆ K := by
    intro z hz
    refine ⟨(z.re,z.im),?_ ,?_⟩
    · exact (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) hz
    · rw [Complex.equivRealProdCLM_symm_apply,Complex.re_add_im]
  exact ne_of_lt ((measure_mono hsub).trans_lt hk.measure_lt_top)

end IGBlueprint.Lib.N30_2SubsquareL2
