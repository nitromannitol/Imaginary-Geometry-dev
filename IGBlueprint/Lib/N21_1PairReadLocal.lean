import IGBlueprint.Lib.N21_1PairExtendedPath

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW

/-- On the region in which the extended cotangent equals the angular
cotangent, the extended equation is the exact radial equation, including
the full driver drift. The equality of integrals is through the null
collision times, rather than by assuming both gaps are strictly positive
at every time. -/
theorem ExtendedPairPath.radial_read {q μ l r : ℝ} {R : ℝ → ℝ}
    (hRc : Continuous R) (hR : ∀ x ∈ Ioc 0 (1/10:ℝ), 2/x+R x = Real.cot (x/2))
    {B X Y W : ℝ≥0 → ℝ} {T : ℝ≥0}
    (h : ExtendedPairPath q μ l r R B X Y W T)
    (hXc : Continuous X) (hYc : Continuous Y)
    (hsmall : ∀ t ≤ T, X t ≤ 1/10 ∧ Y t ≤ 1/10) :
    (∀ᵐ u : ℝ ∂volume, 0 < u → u.toNNReal < T → X u.toNNReal ≠ 0 ∧ Y u.toNNReal ≠ 0) ∧
    (IntervalIntegrable (fun u : ℝ => twoDx q μ l r (X u.toNNReal) (Y u.toNNReal)) volume 0 T ∧
     IntervalIntegrable (fun u : ℝ => twoDy q μ l r (X u.toNNReal) (Y u.toNNReal)) volume 0 T ∧
     IntervalIntegrable (fun u : ℝ => twoDW q μ l r (X u.toNNReal) (Y u.toNNReal)) volume 0 T) ∧
    ∀ t ≤ T,
      X t = X 0+Real.sqrt q*B t+∫ u in (0:ℝ)..t, twoDx q μ l r (X u.toNNReal) (Y u.toNNReal) ∧
      Y t = Y 0-Real.sqrt q*B t+∫ u in (0:ℝ)..t, twoDy q μ l r (X u.toNNReal) (Y u.toNNReal) ∧
      W t = W 0+Real.sqrt q*B t+∫ u in (0:ℝ)..t, twoDW q μ l r (X u.toNNReal) (Y u.toNNReal) := by
  have hpos := (ae_restrict_iff' measurableSet_Icc).1 h.pos
  have hIe (t : ℝ≥0) (ht : t ≤ T) :
      IntervalIntegrable (fun u : ℝ => 2/X u.toNNReal+R (X u.toNNReal)) volume 0 t ∧
      IntervalIntegrable (fun u : ℝ => 2/Y u.toNNReal+R (Y u.toNNReal)) volume 0 t := by
    have h' := h.restrict ht
    simp only [div_eq_mul_inv]
    exact ⟨(h'.intX.const_mul _).add ((hRc.comp (hXc.comp continuous_real_toNNReal)).intervalIntegrable _ _),
      (h'.intY.const_mul _).add ((hRc.comp (hYc.comp continuous_real_toNNReal)).intervalIntegrable _ _)⟩
  have hCot (t : ℝ≥0) (ht : t ≤ T) :
      (∀ᵐ u ∂volume, u ∈ Icc 0 (t:ℝ) →
        2/X u.toNNReal+R (X u.toNNReal) = Real.cot (X u.toNNReal/2) ∧
        2/Y u.toNNReal+R (Y u.toNNReal) = Real.cot (Y u.toNNReal/2)) := by
    filter_upwards [hpos] with u hu hmem
    have hut : u.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hmem.2).trans ht
    have hp := hu ⟨hmem.1,hmem.2.trans (NNReal.coe_le_coe.2 ht)⟩
    exact ⟨hR _ ⟨hp.1,(hsmall _ hut).1⟩,hR _ ⟨hp.2,(hsmall _ hut).2⟩⟩
  have hIc (t : ℝ≥0) (ht : t ≤ T) :
      IntervalIntegrable (fun u : ℝ => Real.cot (X u.toNNReal/2)) volume 0 t ∧
      IntervalIntegrable (fun u : ℝ => Real.cot (Y u.toNNReal/2)) volume 0 t := by
    obtain ⟨hiX,hiY⟩ := hIe t ht
    have hCot' := hCot t ht
    refine ⟨hiX.congr_ae ?_,hiY.congr_ae ?_⟩
    · filter_upwards [ae_restrict_of_ae hCot',ae_restrict_mem measurableSet_uIoc] with u hu hm
      rw [uIoc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hm
      exact (hu ⟨hm.1.le,hm.2⟩).1
    · filter_upwards [ae_restrict_of_ae hCot',ae_restrict_mem measurableSet_uIoc] with u hu hm
      rw [uIoc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hm
      exact (hu ⟨hm.1.le,hm.2⟩).2
  refine ⟨hpos.mono (fun u hu hu0 huT => ?_),?_,?_⟩
  · have huT' : u ≤ (T:ℝ) := (Real.toNNReal_lt_iff_lt_coe hu0.le).1 huT |>.le
    exact ⟨(hu ⟨hu0.le,huT'⟩).1.ne',(hu ⟨hu0.le,huT'⟩).2.ne'⟩
  · obtain ⟨hix,hiy⟩ := hIc T le_rfl
    exact ⟨(intervalIntegrable_const.add (hix.const_mul _)).sub (hiy.const_mul _),
      (intervalIntegrable_const.add (hiy.const_mul _)).sub (hix.const_mul _),
      (intervalIntegrable_const.sub (hiy.const_mul _)).add (hix.const_mul _)⟩
  · intro t ht
    obtain ⟨hix,hiy⟩ := hIc t ht
    have hIX : (∫ u in (0:ℝ)..t, 2/X u.toNNReal+R (X u.toNNReal)) =
        ∫ u in (0:ℝ)..t, Real.cot (X u.toNNReal/2) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hCot t ht] with u hu hm
      rw [uIoc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hm
      exact (hu ⟨hm.1.le,hm.2⟩).1
    have hIY : (∫ u in (0:ℝ)..t, 2/Y u.toNNReal+R (Y u.toNNReal)) =
        ∫ u in (0:ℝ)..t, Real.cot (Y u.toNNReal/2) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hCot t ht] with u hu hm
      rw [uIoc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hm
      exact (hu ⟨hm.1.le,hm.2⟩).2
    obtain ⟨hx,hy,hw⟩ := h.eq t ht
    rw [hIX,hIY] at hx hy hw
    unfold twoDx twoDy twoDW
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.add (hix.const_mul _)) (hiy.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hix.const_mul _),
      intervalIntegral.integral_sub (intervalIntegrable_const.add (hiy.const_mul _)) (hix.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hiy.const_mul _),
      intervalIntegral.integral_add (intervalIntegrable_const.sub (hiy.const_mul _)) (hix.const_mul _),
      intervalIntegral.integral_sub intervalIntegrable_const (hiy.const_mul _)]
    simp only [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul,sub_zero]
    exact ⟨by rw [hx]; ring,by rw [hy]; ring,by rw [hw]; ring⟩

end IGBlueprint.Lib.N21_1Pair
