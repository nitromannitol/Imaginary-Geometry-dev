import IGBlueprint.Lib.N4_1ActualTargetRate

/-! The capacity clock for the normalized target change followed by
mapping out the outer-cap complement has the square of the full
reflected transition derivative at the original driver as its rate. -/
set_option autoImplicit false
noncomputable section
open Set Complex
open scoped NNReal
open InteractingSLE.Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem mobC_hasDerivAt_driver {a : ℝ} {w vk : ℝ≥0 → ℝ} {t : ℝ}
    (hgap : 0 < gap w vk t) :
    HasDerivAt (mobC a w vk t) ((alpha a w vk t / gap w vk t ^ 2 : ℝ) : ℂ) (w t.toNNReal : ℂ) := by
  have hn : (vk t.toNNReal : ℂ) - w t.toNNReal ≠ 0 := by
    rw [← ofReal_sub]
    exact ofReal_ne_zero.2 hgap.ne'
  have hd := (hasDerivAt_const (w t.toNNReal : ℂ) (vk t.toNNReal : ℂ)).sub (hasDerivAt_id' (w t.toNNReal : ℂ))
  have h := (hasDerivAt_const (w t.toNNReal : ℂ) (beta a w vk t : ℂ)).add
    ((hasDerivAt_const (w t.toNNReal : ℂ) (alpha a w vk t : ℂ)).div hd hn)
  change HasDerivAt (mobC a w vk t) _ _ at h
  simpa [gap,ofReal_div,ofReal_pow,ofReal_sub] using h

theorem composite_target_clock_rate {a S t : ℝ} {w vk : ℝ≥0 → ℝ}
    (ha : 0 < a) (hs : IsSep w vk S) (ht : t ∈ Ioo 0 S)
    {R : ℂ → ℂ} {b : ℝ} (hb : 0 < b)
    (hR : HasDerivAt R (b : ℂ) (mobC a w vk t (w t.toNNReal : ℂ)))
    {s : ℝ → ℝ} (hclk : HasDerivAt s (b^2) (clk (rate a w vk) t)) :
    0 < (deriv (R ∘ mobC a w vk t) (w t.toNNReal : ℂ)).re ∧
      (deriv (R ∘ mobC a w vk t) (w t.toNNReal : ℂ)).im = 0 ∧
      HasDerivAt (s ∘ clk (rate a w vk)) ((deriv (R ∘ mobC a w vk t) (w t.toNNReal : ℂ)).re^2) t := by
  have hgap := hs.pos t (Ioo_subset_Icc_self ht)
  have hMb := mobC_hasDerivAt_driver (a := a) hgap
  have he := (hR.comp _ hMb).deriv
  rw [he,← ofReal_mul,ofReal_re,ofReal_im]
  refine ⟨mul_pos hb (div_pos (alpha_pos ha _ _ _) (pow_pos hgap 2)),rfl,?_⟩
  have hc := hclk.comp t ((hs.isRate ha).hasDerivAt_clk ht)
  have hval : (b * (alpha a w vk t / gap w vk t ^ 2)) ^ 2 = b^2 * rate a w vk t := by
    unfold rate
    ring
  rw [hval]
  exact hc

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.mobC_hasDerivAt_driver
#print axioms IGBlueprint.Lib.N4_1.composite_target_clock_rate
