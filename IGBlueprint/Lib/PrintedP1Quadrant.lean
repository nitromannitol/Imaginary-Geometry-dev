import IGBlueprint.Lib.N30_2BasisLocalization
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-! A compactly supported smooth function is the integral of its mixed second derivative over
the lower left quadrant. On a square this writes the pairing with the function as a pairing
with its mixed derivative, composed with a Hilbert--Schmidt operator. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace IGBlueprint.PrintedIV.Quadrant

/-- the mixed second derivative -/
def mixed (f : ℂ → ℝ) (z : ℂ) : ℝ := iteratedFDeriv ℝ 2 f z ![1, Complex.I]

theorem continuous_mixed {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (mixed f) :=
  (continuous_eval_const _).comp (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))

theorem support_mixed_subset (f : ℂ → ℝ) : Function.support (mixed f) ⊆ tsupport f := by
  intro z hz
  apply support_iteratedFDeriv_subset (𝕜 := ℝ) 2
  intro h
  apply hz
  simp [mixed, h]

theorem hasCompactSupport_mixed {f : ℂ → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (mixed f) :=
  HasCompactSupport.of_support_subset_isCompact hc (support_mixed_subset f)

theorem mixed_add {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    mixed (f + g) = mixed f + mixed g := by
  funext z
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  simp only [mixed, Pi.add_apply]
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le h2) (hg.contDiffAt.of_le h2)]
  rfl

theorem mixed_smul {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    mixed (r • f) = r • mixed f := by
  funext z
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  simp only [mixed, Pi.smul_apply]
  rw [iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le h2)]
  rfl

theorem line_integral {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    {γ : ℝ → ℂ} {v : ℂ} (hγ : ∀ s, HasDerivAt γ v s) (hiso : Isometry γ) (b : ℝ) :
    ∫ s in Iic b, fderiv ℝ g (γ s) v = g (γ b) := by
  have hd : ∀ s, HasDerivAt (g ∘ γ) (fderiv ℝ g (γ s) v) s := fun s =>
    ((hg.differentiable one_ne_zero (γ s)).hasFDerivAt).comp_hasDerivAt s (hγ s)
  have hγc : ContDiff ℝ 1 γ := by
    refine contDiff_one_iff_deriv.2 ⟨fun s => (hγ s).differentiableAt, ?_⟩
    rw [show deriv γ = fun _ => v from funext fun s => (hγ s).deriv]
    exact continuous_const
  have h := HasCompactSupport.integral_Iic_deriv_eq (f := g ∘ γ) (hg.comp hγc)
    (hc.comp_isClosedEmbedding hiso.isClosedEmbedding) b
  rw [show deriv (g ∘ γ) = fun s => fderiv ℝ g (γ s) v from funext fun s => (hd s).deriv] at h
  exact h

theorem integral_mixed_below {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (z : ℂ) : ∫ s in {s : ℂ | s.re ≤ z.re ∧ s.im ≤ z.im}, mixed f s = f z := by
  let g : ℂ → ℝ := fun w => fderiv ℝ f w Complex.I
  have hg : ContDiff ℝ 1 g :=
    (hf.fderiv_right (m := 1) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).clm_apply contDiff_const
  have hgc : HasCompactSupport g := hc.fderiv_apply (𝕜 := ℝ) Complex.I
  have hfd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero
  have hmix : ∀ w, mixed f w = fderiv ℝ g w 1 := by
    intro w
    have h1 : HasFDerivAt g ((fderiv ℝ (fderiv ℝ f) w).flip Complex.I) w := by
      have h := (hfd w).hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I w)
      simpa using h
    rw [h1.fderiv, ContinuousLinearMap.flip_apply]
    simp [mixed, iteratedFDeriv_two_apply]
  have hx : ∀ x y : ℝ, ∫ s in Iic x, mixed f ⟨s, y⟩ = g ⟨x, y⟩ := by
    intro x y
    simp_rw [hmix]
    refine line_integral hg hgc (γ := fun s => (⟨s, y⟩ : ℂ)) (v := 1) (fun s => ?_) ?_ x
    · have h : HasDerivAt (fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I) 1 s := by
        simpa using (hasDerivAt_id s).ofReal_comp.add_const ((y : ℂ) * Complex.I)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      apply Complex.ext <;> simp
    · exact Isometry.of_dist_eq fun s t => by
        exact Complex.dist_of_im_eq rfl
  have hy : ∀ x y : ℝ, ∫ t in Iic y, g ⟨x, t⟩ = f ⟨x, y⟩ := by
    intro x y
    refine line_integral (hf.of_le (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))) hc
      (γ := fun t => (⟨x, t⟩ : ℂ)) (v := Complex.I) (fun t => ?_) ?_ y
    · have h : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      apply Complex.ext <;> simp
    · exact Isometry.of_dist_eq fun s t => by
        exact Complex.dist_of_re_eq rfl
  have hint : Integrable (mixed f) :=
    (continuous_mixed hf).integrable_of_hasCompactSupport (hasCompactSupport_mixed hc)
  have he := Complex.volume_preserving_equiv_real_prod.symm
  have hset : {s : ℂ | s.re ≤ z.re ∧ s.im ≤ z.im} =
      Complex.measurableEquivRealProd ⁻¹' (Iic z.re ×ˢ Iic z.im) := by
    ext s; simp [Complex.measurableEquivRealProd_apply]
  have hint' : Integrable (fun p : ℝ × ℝ => mixed f (Complex.measurableEquivRealProd.symm p))
      ((volume.restrict (Iic z.re)).prod (volume.restrict (Iic z.im))) := by
    rw [Measure.prod_restrict]
    exact ((he.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).2
      hint).integrableOn
  have h1 : ∫ s in {s : ℂ | s.re ≤ z.re ∧ s.im ≤ z.im}, mixed f s
      = ∫ p in Iic z.re ×ˢ Iic z.im, mixed f (Complex.measurableEquivRealProd.symm p) := by
    rw [hset, ← Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p => mixed f (Complex.measurableEquivRealProd.symm p))]
    simp
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint']
  have h2 : ∀ t, ∫ s in Iic z.re, mixed f (Complex.measurableEquivRealProd.symm (s, t))
      = g ⟨z.re, t⟩ := fun t => hx z.re t
  simp only [h2]
  exact hy z.re z.im

section Square

variable (ν : Measure ℂ) [IsFiniteMeasure ν]

/-- the points above and to the right of `s` -/
def above (s : ℂ) : Set ℂ := {w | s.re ≤ w.re ∧ s.im ≤ w.im}

theorem measurableSet_above (s : ℂ) : MeasurableSet (above s) :=
  (measurableSet_le measurable_const Complex.measurable_re).inter
    (measurableSet_le measurable_const Complex.measurable_im)

/-- the indicator of `above s` in `L²` -/
def kern (s : ℂ) : Lp ℝ 2 ν :=
  indicatorConstLp 2 (measurableSet_above s) (measure_ne_top ν _) (1 : ℝ)

theorem inner_kern (s : ℂ) (g : Lp ℝ 2 ν) : ⟪kern ν s, g⟫ = ∫ w in above s, g w ∂ν :=
  L2.inner_indicatorConstLp_one (𝕜 := ℝ) _ _ g

theorem norm_kern_le (s : ℂ) : ‖kern ν s‖ ≤ Real.sqrt (ν.real univ) := by
  rw [kern, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
    Real.sqrt_eq_rpow]
  norm_num
  exact Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (subset_univ _)) (by norm_num)

theorem abs_inner_kern_le (s : ℂ) (g : Lp ℝ 2 ν) :
    |⟪kern ν s, g⟫| ≤ Real.sqrt (ν.real univ) * ‖g‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_kern_le ν s) (norm_nonneg _))

theorem measurable_inner_kern (g : Lp ℝ 2 ν) : StronglyMeasurable fun s => ⟪kern ν s, g⟫ := by
  have hS : MeasurableSet {p : ℂ × ℂ | p.2 ∈ above p.1} :=
    (measurableSet_le (Complex.measurable_re.comp measurable_fst)
      (Complex.measurable_re.comp measurable_snd)).inter
    (measurableSet_le (Complex.measurable_im.comp measurable_fst)
      (Complex.measurable_im.comp measurable_snd))
  have h : StronglyMeasurable
      ({p : ℂ × ℂ | p.2 ∈ above p.1}.indicator fun p => g p.2) :=
    ((Lp.stronglyMeasurable g).comp_measurable measurable_snd).indicator hS
  have h' := h.integral_prod_right' (ν := ν)
  have e : (fun s => ⟪kern ν s, g⟫) = fun s => ∫ w,
      {p : ℂ × ℂ | p.2 ∈ above p.1}.indicator (fun p => g p.2) (s, w) ∂ν := by
    funext s
    rw [inner_kern, ← integral_indicator (measurableSet_above s)]
    rfl
  rw [e]
  exact h'

theorem memLp_inner_kern (g : Lp ℝ 2 ν) : MemLp (fun s => ⟪kern ν s, g⟫) 2 ν :=
  MemLp.of_bound (measurable_inner_kern ν g).aestronglyMeasurable
    (Real.sqrt (ν.real univ) * ‖g‖) (Eventually.of_forall fun s => abs_inner_kern_le ν s g)

/-- the integral operator over the upper right quadrant -/
def tailLin : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν where
  toFun g := (memLp_inner_kern ν g).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun s => by
      simp only [Pi.add_apply, inner_add_right])
  map_smul' r g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun s => by
      simp only [Pi.smul_apply, inner_smul_right, smul_eq_mul])

theorem tailLin_coe (g : Lp ℝ 2 ν) : tailLin ν g =ᵐ[ν] fun s => ⟪kern ν s, g⟫ :=
  (memLp_inner_kern ν g).coeFn_toLp

theorem norm_sq_eq_integral (f : Lp ℝ 2 ν) : ‖f‖ ^ 2 = ∫ s, (f s) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun s => by simp [pow_two])

theorem norm_tailLin_sq (g : Lp ℝ 2 ν) : ‖tailLin ν g‖ ^ 2 = ∫ s, ⟪kern ν s, g⟫ ^ 2 ∂ν := by
  rw [norm_sq_eq_integral]
  exact integral_congr_ae ((tailLin_coe ν g).mono fun s hs => by simp only [hs])

theorem integrable_inner_kern_sq (g : Lp ℝ 2 ν) : Integrable (fun s => ⟪kern ν s, g⟫ ^ 2) ν :=
  (memLp_inner_kern ν g).integrable_sq

theorem norm_tailLin_le (g : Lp ℝ 2 ν) : ‖tailLin ν g‖ ≤ ν.real univ * ‖g‖ := by
  have h : ‖tailLin ν g‖ ^ 2 ≤ (ν.real univ * ‖g‖) ^ 2 := by
    rw [norm_tailLin_sq]
    have hb : ∀ s, ⟪kern ν s, g⟫ ^ 2 ≤ (Real.sqrt (ν.real univ) * ‖g‖) ^ 2 := fun s => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_kern_le ν s g) 2
    refine (integral_mono (integrable_inner_kern_sq ν g) (integrable_const _) hb).trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg measureReal_nonneg (norm_nonneg _))).1 h

/-- the integral operator as a bounded map -/
def tail : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  (tailLin ν).mkContinuous (ν.real univ) (norm_tailLin_le ν)

theorem tail_apply (g : Lp ℝ 2 ν) : tail ν g = tailLin ν g := rfl

/-- the integral operator is Hilbert--Schmidt after any bounded map -/
theorem tail_hilbertSchmidt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P : E →L[ℝ] Lp ℝ 2 ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (w : Fin m → E), Orthonormal ℝ w →
      ∑ i, ‖(tail ν).comp P (w i)‖ ^ 2 ≤ C := by
  refine ⟨ν.real univ * (‖P‖ * Real.sqrt (ν.real univ)) ^ 2,
    mul_nonneg measureReal_nonneg (sq_nonneg _), fun m w hw => ?_⟩
  have h1 : ∀ i, ‖(tail ν).comp P (w i)‖ ^ 2 = ∫ s, ⟪kern ν s, P (w i)⟫ ^ 2 ∂ν := fun i =>
    norm_tailLin_sq ν (P (w i))
  simp_rw [h1]
  rw [← integral_finsetSum _ fun i _ => integrable_inner_kern_sq ν (P (w i))]
  have hb : ∀ s, ∑ i, ⟪kern ν s, P (w i)⟫ ^ 2 ≤ (‖P‖ * Real.sqrt (ν.real univ)) ^ 2 := by
    intro s
    have h2 : ∀ i, ⟪kern ν s, P (w i)⟫ ^ 2 = ‖⟪w i, P.adjoint (kern ν s)⟫‖ ^ 2 := fun i => by
      rw [Real.norm_eq_abs, sq_abs, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    simp_rw [h2]
    refine (hw.sum_inner_products_le _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    refine (P.adjoint.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left (norm_kern_le ν s) (norm_nonneg _)
  refine (integral_mono (integrable_finsetSum _ fun i _ => integrable_inner_kern_sq ν (P (w i)))
    (integrable_const _) hb).trans_eq ?_
  rw [integral_const, smul_eq_mul]

end Square

/-- pairing the mixed derivative against the tail integral is pairing the function -/
theorem inner_mixed_tail {S : Set ℂ} [IsFiniteMeasure (volume.restrict S)] {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hS : tsupport f ⊆ S)
    (hm : MemLp (mixed f) 2 (volume.restrict S)) (hfm : MemLp f 2 (volume.restrict S))
    (g : Lp ℝ 2 (volume.restrict S)) :
    ⟪hm.toLp _, tail (volume.restrict S) g⟫ = ⟪hfm.toLp _, g⟫ := by
  let ν : Measure ℂ := volume.restrict S
  have hν : ν = volume.restrict S := rfl
  haveI : IsFiniteMeasure ν := ‹IsFiniteMeasure (volume.restrict S)›
  have hgi : Integrable g ν := (Lp.memLp g).integrable one_le_two
  have hmix : Integrable (mixed f) ν := hm.integrable one_le_two
  have hE : MeasurableSet {p : ℂ × ℂ | p.2 ∈ above p.1} :=
    (measurableSet_le (Complex.measurable_re.comp measurable_fst)
      (Complex.measurable_re.comp measurable_snd)).inter
    (measurableSet_le (Complex.measurable_im.comp measurable_fst)
      (Complex.measurable_im.comp measurable_snd))
  have hF : Integrable ({p : ℂ × ℂ | p.2 ∈ above p.1}.indicator
      fun p => mixed f p.1 * g p.2) (ν.prod ν) := (hmix.mul_prod hgi).indicator hE
  have h1 : ⟪hm.toLp _, tail ν g⟫ = ∫ s, (∫ w, {p : ℂ × ℂ | p.2 ∈ above p.1}.indicator
      (fun p => mixed f p.1 * g p.2) (s, w) ∂ν) ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp, tailLin_coe ν g] with s hs ht
    rw [tail_apply, hs, ht, inner_kern, ← integral_indicator (measurableSet_above s),
      RCLike.inner_apply, conj_trivial, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    by_cases hw : w ∈ above s
    · rw [indicator_of_mem hw, indicator_of_mem (show (s, w) ∈ {p : ℂ × ℂ | p.2 ∈ above p.1}
        from hw), mul_comm]
    · rw [indicator_of_notMem hw, indicator_of_notMem (show (s, w) ∉
        {p : ℂ × ℂ | p.2 ∈ above p.1} from hw), zero_mul]
  have h2 : ∀ w, ∫ s, {p : ℂ × ℂ | p.2 ∈ above p.1}.indicator
      (fun p => mixed f p.1 * g p.2) (s, w) ∂ν = f w * g w := by
    intro w
    have e : (fun s => {p : ℂ × ℂ | p.2 ∈ above p.1}.indicator
        (fun p => mixed f p.1 * g p.2) (s, w))
        = {s : ℂ | s.re ≤ w.re ∧ s.im ≤ w.im}.indicator (fun s => mixed f s * g w) := by
      funext s
      by_cases hs : s.re ≤ w.re ∧ s.im ≤ w.im
      · rw [indicator_of_mem (show (s, w) ∈ {p : ℂ × ℂ | p.2 ∈ above p.1} from hs),
          indicator_of_mem (show s ∈ {s : ℂ | s.re ≤ w.re ∧ s.im ≤ w.im} from hs)]
      · rw [indicator_of_notMem (show (s, w) ∉ {p : ℂ × ℂ | p.2 ∈ above p.1} from hs),
          indicator_of_notMem (show s ∉ {s : ℂ | s.re ≤ w.re ∧ s.im ≤ w.im} from hs)]
    have hB : MeasurableSet {s : ℂ | s.re ≤ w.re ∧ s.im ≤ w.im} :=
      (measurableSet_le Complex.measurable_re measurable_const).inter
        (measurableSet_le Complex.measurable_im measurable_const)
    rw [e, integral_indicator hB, integral_mul_const]
    congr 1
    rw [hν, Measure.restrict_restrict hB,
      ← setIntegral_eq_of_subset_of_forall_diff_eq_zero hB inter_subset_left
        (fun s hs => ?_), integral_mixed_below hf hc]
    by_contra h0
    exact hs.2 ⟨hs.1, hS (support_mixed_subset f h0)⟩
  refine h1.trans ?_
  rw [integral_integral_swap (f := fun s w => {p : ℂ × ℂ | p.2 ∈ above p.1}.indicator
    (fun p => mixed f p.1 * g p.2) (s, w)) hF]
  simp_rw [h2]
  rw [L2.inner_def]
  refine integral_congr_ae (hfm.coeFn_toLp.mono fun w hw => ?_)
  dsimp only
  rw [hw, RCLike.inner_apply, conj_trivial, mul_comm]

end IGBlueprint.PrintedIV.Quadrant
