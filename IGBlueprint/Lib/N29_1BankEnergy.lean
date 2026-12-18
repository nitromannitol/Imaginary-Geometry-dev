import IGBlueprint.Lib.BankTest
import QuantumZipper.Proofs.GFF.K3.MixedPoincare

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint
open QuantumZipper (zeroSpace dirichletEnergyOn)

/-- The vertical Dirichlet energy controls the square of a zero-boundary test's
value at height y by y times the integrated energy on that vertical ray. -/
theorem vertical_energy_bound {f : ℂ → ℝ} (hf : f ∈ zeroSpace QuantumZipper.H) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) :
    ENNReal.ofReal (f z ^ 2) ≤ ENNReal.ofReal z.im *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖fderiv ℝ f ⟨z.re,t⟩‖^2) := by
  have hpos : 0 < z.im := hz
  have hdiff := hf.1.differentiable (by simp)
  have hcf := hf.1.continuous_fderiv (by simp)
  let γ := fun t : ℝ => (z.re : ℂ)+(t : ℂ)*Complex.I
  have hγc : Continuous γ := by fun_prop
  have hγd (t : ℝ) : HasDerivAt γ Complex.I t := by
    simpa [γ] using (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (z.re : ℂ))
  have hγeq (t : ℝ) : γ t = ⟨z.re,t⟩ := Complex.ext (by simp [γ]) (by simp [γ])
  have hzero : f (γ 0) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have := hf.2.2 h
    simpa [γ,QuantumZipper.H] using this
  have hγz : γ z.im = z := by rw [hγeq]
  let φ' := fun t => fderiv ℝ f (γ t) Complex.I
  have hφc : Continuous φ' := (hcf.comp hγc).clm_apply continuous_const
  have hderiv (t : ℝ) : HasDerivAt (fun t => f (γ t)) (φ' t) t :=
    (hdiff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t)
  have hftc : ∫ t in (0:ℝ)..z.im, φ' t = f z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hφc.intervalIntegrable _ _),hγz,hzero,sub_zero]
  have hφle (t : ℝ) : φ' t ^ 2 ≤ ‖fderiv ℝ f (γ t)‖^2 := by
    have h := (fderiv ℝ f (γ t)).le_opNorm Complex.I
    have hh : |φ' t| ≤ ‖fderiv ℝ f (γ t)‖ := by simpa [φ',Real.norm_eq_abs] using h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hgc : Continuous (fun t => ‖fderiv ℝ f (γ t)‖^2) := (hcf.comp hγc).norm.pow 2
  have hreal : f z^2 ≤ z.im * ∫ t in (0:ℝ)..z.im, ‖fderiv ℝ f (γ t)‖^2 := by
    rw [← hftc]
    refine (QuantumZipper.K3.mixedPoincare_cs hφc hpos).trans (mul_le_mul_of_nonneg_left ?_ hpos.le)
    exact intervalIntegral.integral_mono_on hpos.le ((hφc.pow 2).intervalIntegrable _ _) (hgc.intervalIntegrable _ _) fun t _ => hφle t
  have hlin : ENNReal.ofReal (∫ t in (0:ℝ)..z.im, ‖fderiv ℝ f (γ t)‖^2) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖fderiv ℝ f ⟨z.re,t⟩‖^2) := by
    rw [intervalIntegral.integral_of_le hpos.le,ofReal_integral_eq_lintegral_ofReal
      (hgc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (Eventually.of_forall fun t => sq_nonneg _)]
    simp_rw [hγeq]
    exact lintegral_mono_set (fun t ht => ht.1)
  calc
    ENNReal.ofReal (f z^2) ≤ ENNReal.ofReal (z.im * ∫ t in (0:ℝ)..z.im, ‖fderiv ℝ f (γ t)‖^2) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal z.im * ENNReal.ofReal (∫ t in (0:ℝ)..z.im, ‖fderiv ℝ f (γ t)‖^2) := ENNReal.ofReal_mul hpos.le
    _ ≤ _ := by gcongr

/-- Integrating the vertical energies gives the two-dimensional Dirichlet energy. -/
theorem vertical_energy_integral {f : ℂ → ℝ} (hf : f ∈ zeroSpace QuantumZipper.H) :
    (∫⁻ x : ℝ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖fderiv ℝ f ⟨x,t⟩‖^2)) =
      ENNReal.ofReal (∫ z in QuantumZipper.H, ‖fderiv ℝ f z‖^2) := by
  have hc : Continuous (fun z => ‖fderiv ℝ f z‖^2) := (hf.1.continuous_fderiv (by simp)).norm.pow 2
  have hcs : HasCompactSupport (fun z => ‖fderiv ℝ f z‖^2) := (hf.2.1.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x^2) (by norm_num)
  let E := fun z : ℂ => ENNReal.ofReal (‖fderiv ℝ f z‖^2)
  let F := QuantumZipper.H.indicator E
  have hFm : Measurable F := (ENNReal.measurable_ofReal.comp hc.measurable).indicator QuantumZipper.isOpen_H.measurableSet
  have hFm' : Measurable fun p : ℝ × ℝ => F ⟨p.1,p.2⟩ := hFm.comp Complex.measurableEquivRealProd.symm.measurable
  rw [ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hcs).integrableOn
    (Eventually.of_forall fun z => sq_nonneg _),← lintegral_indicator QuantumZipper.isOpen_H.measurableSet]
  change (∫⁻ x : ℝ, ∫⁻ t in Ioi (0 : ℝ), E ⟨x,t⟩) = ∫⁻ z, F z
  have he (x : ℝ) : (∫⁻ t in Ioi (0 : ℝ), E ⟨x,t⟩) = ∫⁻ t, F ⟨x,t⟩ := by
    rw [← lintegral_indicator measurableSet_Ioi]
    rfl
  simp_rw [he]
  rw [← lintegral_prod _ hFm'.aemeasurable, ← Measure.volume_eq_prod]
  exact Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding F

end IGBlueprint.Lib.N29_1
