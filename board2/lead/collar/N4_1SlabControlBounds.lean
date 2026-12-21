import IGBlueprint.Lib.N4_1SlabCompact
import IGBlueprint.Lib.N4_1SlabForce

/-! Uniform bounds on the regular chart observations and the remote
drift control all quantitative hypotheses of the stochastic slab
theorem. Singular shared forces are controlled by total variation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

theorem variation_of_control {q M : ℝ} (hq : 0 < q) (b : ι → ℝ)
    {R : ℝ → ℝ} (hR : ContinuousOn R (Icc 0 (T : ℝ)))
    (hside : ∀ i, p.sided i)
    (hRb : ∀ u ∈ Icc 0 (T : ℝ), |R u| ≤ M)
    (hCb : ∀ u ∈ Icc 0 (T : ℝ), |p.correction q b R u| ≤ M) :
    (∫ u in (0 : ℝ)..T, 2+|p.drift q b R u|) ≤
      (2+M / Real.sqrt q+M)*(T : ℝ) + (∑ i, |-b i/2| *(p.right-p.left))/Real.sqrt q := by
  let f := fun u => ∑ i, b i/(p.w u-p.v u i)
  have hf : IntervalIntegrable f volume 0 T := by
    simpa only [f,Pi.zero_apply,add_zero] using p.original_integrable b
      (R := fun _ => 0) (intervalIntegrable_const : IntervalIntegrable (fun _ => (0 : ℝ)) volume 0 T)
  have hRi := hR.intervalIntegrable_of_Icc (μ := volume) T.coe_nonneg
  have hCi := (p.correction_cont q b hR).intervalIntegrable_of_Icc (μ := volume) T.coe_nonneg
  have hD : IntervalIntegrable (p.drift q b R) volume 0 T := ((hf.add hRi).div_const _).sub hCi
  let g := fun u => (2+M/Real.sqrt q+M)+|f u|/Real.sqrt q
  have hg : IntervalIntegrable g volume 0 T := intervalIntegrable_const.add (hf.abs.div_const _)
  have hle (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) : 2+|p.drift q b R u| ≤ g u := by
    have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
    have h1 : |p.drift q b R u| ≤ |(f u+R u)/Real.sqrt q| + |p.correction q b R u| := abs_sub _ _
    have h2 : |(f u+R u)/Real.sqrt q| ≤ (|f u|+M)/Real.sqrt q := by
      rw [abs_div,abs_of_pos hs]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl (hRb u hu))) hs.le
    dsimp [g]
    linarith [h1,h2,hCb u hu,add_div (|f u|) M (Real.sqrt q)]
  have he := intervalIntegral.integral_mono_on T.coe_nonneg (intervalIntegrable_const.add hD.abs) hg hle
  have hI : (∫ u in (0 : ℝ)..T,g u) =
      (2+M/Real.sqrt q+M)*(T : ℝ)+(∫ u in (0 : ℝ)..T, |f u|)/Real.sqrt q := by
    rw [show g = fun u => (2+M/Real.sqrt q+M)+|f u|/Real.sqrt q from rfl,
      intervalIntegral.integral_add intervalIntegrable_const (hf.abs.div_const _),
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_div,sub_zero,mul_comm (T : ℝ)]
  rw [hI] at he
  exact he.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (p.weighted_size b hside)
    (Real.sqrt_nonneg q)))

theorem exists_uniform_control_bounds {q M L D : ℝ} (hq : 0 < q) (hM : 1 ≤ M)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (b : ι → ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ M+M*L ≤ K ∧
      ∀ (T : ℝ≥0) (p : SharedSlab ι T) (R : ℝ → ℝ),
        (T : ℝ) ≤ L → p.right-p.left ≤ D →
        ContinuousOn R (Icc 0 (T : ℝ)) → (∀ i, p.sided i) →
        (∀ u ∈ Icc 0 (T : ℝ), |p.w u/Real.sqrt q| ≤ M) →
        (∀ u ∈ Icc 0 (T : ℝ), ∀ v ∈ Icc 0 (T : ℝ), |p.sliceSpeed q u v| ≤ M) →
        (∀ u ∈ Icc 0 (T : ℝ), ∀ x ∈ Icc p.left p.right,
          |q * (deriv (deriv (deriv (p.f u))) (x : ℂ)).re / 2| ≤ M) →
        (∀ u ∈ Icc 0 (T : ℝ), 1/M ≤ p.a u^2 ∧ p.a u^2 ≤ M) →
        (∀ u ∈ Icc 0 (T : ℝ), |p.curvature q u| ≤ M) →
        (∀ t ≤ T, |p.innovation q b t| ≤ M) →
        p.s T ≤ M →
        (∀ u ∈ Icc 0 (T : ℝ), |R u| ≤ M) →
        (∀ u ∈ Icc 0 (T : ℝ), |p.correction q b R u| ≤ M) →
        p.Bounds q b R K M (1/M) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let A := (2+M/Real.sqrt q+M)*L
  let E := (∑ i, |-b i/2| *D)/Real.sqrt q
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let K := 1+L+M+M*L+A+E
  have hK : 1 ≤ K := by dsimp [K]; linarith [mul_nonneg hM0 hL]
  have hMK : M ≤ K := by dsimp [K]; linarith [mul_nonneg hM0 hL]
  refine ⟨K,hK,by dsimp [K]; linarith,?_⟩
  intro T p R hT hwidth hR hside hw hv hthird hs hc hi hcap hRb hCb
  have hvar := p.variation_of_control hq b hR hside hRb hCb
  have hsum : (∑ i, |-b i/2| *(p.right-p.left))/Real.sqrt q ≤ E := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg q)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left hwidth (abs_nonneg _)
  have hvar' := hvar.trans (add_le_add (mul_le_mul_of_nonneg_left hT (by positivity)) hsum)
  refine ⟨hT.trans (by dsimp [K]; linarith [mul_nonneg hM0 hL]),
    fun u hu => (hw u hu).trans hMK,fun u hu v hv' => (hv u hu v hv').trans hMK,hthird,
    hvar'.trans (by dsimp [K,A]; linarith [mul_nonneg hM0 hL]),
    fun u hu => ⟨(hs u hu).1,(hs u hu).2.trans hMK⟩,
    fun u hu => (hc u hu).trans hMK,fun t ht => (hi t ht).trans hMK,hcap.trans hMK⟩

end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.variation_of_control
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.exists_uniform_control_bounds
