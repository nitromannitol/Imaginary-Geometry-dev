import IGBlueprint.Lib.N30_2SmoothTruncation

/-! The scalar positive truncation is firmly energy contracting on
smooth functions: its squared energy is bounded by its energy pairing
with the original vector. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2TruncMonotone

open N30_2SmoothTruncation

/-- The actual normalized gradient of a smooth composition follows
the scalar chain rule in each of the two real coordinates. -/
theorem gradVal_comp {η : ℝ → ℝ} {f : ℂ → ℝ} (hη : Differentiable ℝ η) (hf : Differentiable ℝ f)
    (p : ℂ × Fin 2) : gradVal (η ∘ f) p = deriv η (f p.1)*gradVal f p := by
  unfold gradVal
  rw [fderiv_comp p.1 (hη (f p.1)) (hf p.1),ContinuousLinearMap.comp_apply,fderiv_eq_deriv_mul]
  ring

/-- A truncation whose derivative is in `[0,1]` satisfies the energy
inequality used for the positive-part harmonic test. -/
theorem trunc_energy_pair_le {U : TopologicalSpace.Opens ℂ} (f : zsSub U) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hη0 : η 0 = 0)
    (hd : ∀ t, 0 ≤ deriv η t ∧ deriv η t ≤ 1) :
    ‖gradLin U (truncTest f hη hη0)‖^2 ≤ ⟪gradLin U f,gradLin U (truncTest f hη hη0)⟫ := by
  let g := η ∘ f.1
  have hg : g ∈ zeroSpace U := zeroSpace_comp f.2 hη hη0
  have hfm := memLp_gradVal (f.2.1.of_le (by simp)) ((isDNSpace_zeroSpace U).energy _ f.2)
  have hgm := memLp_gradVal (hg.1.of_le (by simp)) ((isDNSpace_zeroSpace U).energy _ hg)
  rw [← real_inner_self_eq_norm_sq]
  change ⟪gradFeat U g,gradFeat U g⟫ ≤ ⟪gradFeat U f.1,gradFeat U g⟫
  rw [show gradFeat U f.1 = hfm.toLp _ by simp [gradFeat,hfm],show gradFeat U g = hgm.toLp _ by simp [gradFeat,hgm]]
  rw [L2.inner_def,L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
  filter_upwards [hfm.coeFn_toLp,hgm.coeFn_toLp] with p hfp hgp
  rw [hfp,hgp,gradVal_comp (hη.differentiable (by simp)) (f.2.1.differentiable (by simp))]
  simp only [RCLike.inner_apply,conj_trivial]
  have ht := hd (f.1 p.1)
  have h := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  nlinarith [mul_nonneg h (sq_nonneg (gradVal f.1 p))]

end IGBlueprint.Lib.N30_2TruncMonotone
