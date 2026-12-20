import IGBlueprint.Lib.N21_1PairExtendedPath
import IGBlueprint.Lib.N21_1PairEq

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- A small-gap radial path obeying the frozen SDE is a solution of the
extended pair equations on that original-clock interval. -/
theorem extendedPairPath_of_twoWord {q μ w l r : ℝ} {R : Radial} {B : Angle}
    (hs : R.solves q μ (twoWord w l r) B) (hB₀ : B 0 = 0)
    {T : ℝ≥0} (hT : (T:ℝ≥0∞) ≤ R.life)
    {rem : ℝ → ℝ} (hc : ∀ x ∈ Ioc 0 (1/10:ℝ), 2/x+rem x = Real.cot (x/2))
    (hsmall : ∀ t ≤ T, gx R t ≤ 1/10 ∧ gy R t ≤ 1/10) :
    ExtendedPairPath q μ l r rem B (gx R) (gy R) R.W T := by
  have hbefore (t : ℝ≥0) (ht : t ≤ T) : (t:ℝ≥0∞) ≤ R.life :=
    (ENNReal.coe_le_coe.2 ht).trans hT
  have hx (t : ℝ≥0) (ht : t ≤ T) : gx R t ∈ Icc 0 (2*π) := by
    have h := (hs.2 t (hbefore t ht)).1.2 ⟨1,by simp [Radial.atCut,twoWord]⟩
    have he : (R.atCut (twoWord w l r) t).gap ⟨1,by simp [Radial.atCut,twoWord]⟩ = 2*π-gx R t := by
      simp [CircleWord.gap,Radial.atCut,CircleWord.v,CircleWord.offset,CircleWord.turns,twoWord,gx]
      ring
    rw [he] at h
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  have hy (t : ℝ≥0) (ht : t ≤ T) : gy R t ∈ Icc 0 (2*π) := by
    have h := (hs.2 t (hbefore t ht)).1.2 ⟨0,by simp [Radial.atCut,twoWord]⟩
    have he : (R.atCut (twoWord w l r) t).gap ⟨0,by simp [Radial.atCut,twoWord]⟩ = gy R t := by
      simp [CircleWord.gap,Radial.atCut,CircleWord.v,CircleWord.offset,CircleWord.turns,twoWord,gy]
    rwa [he] at h
  have hnx := ((hs.2 T hT).2.2.1 (i₁ w l r)).1
  have hny := ((hs.2 T hT).2.2.1 (i₀ w l r)).1
  rw [gap_i₁] at hnx
  rw [gap_i₀] at hny
  have hxp : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < gx R u.toNNReal := by
    filter_upwards [hnx.1] with u hu
    linarith [hu.2]
  have hyp : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < gy R u.toNNReal := hny.1.mono fun _ h => h.1
  have hxi : IntervalIntegrable (fun u : ℝ => (gx R u.toNNReal)⁻¹) volume 0 T := by
    simpa only [sub_sub_cancel] using hnx.2.2
  have hx₀ : gx R 0 = 0 := by
    have h := gapX_eq hs (hbefore 0 zero_le)
    simpa [hB₀] using h
  have hy₀ : gy R 0 = 0 := by
    have h := gapY_eq hs (hbefore 0 zero_le)
    simpa [hB₀] using h
  have hw₀ : R.W 0 = w := by
    have h := drive_value_eq hs (hbefore 0 zero_le)
    simpa [hB₀,Cx,Cy] using h
  refine ⟨fun t ht => ⟨(hx t ht).1,(hy t ht).1⟩,hxp.and hyp,hxi,hny.2.1,?_⟩
  have he : ∀ᵐ u : ℝ ∂volume, u ∈ Icc 0 (T:ℝ) →
    (2/gx R u.toNNReal+rem (gx R u.toNNReal) = Real.cot (gx R u.toNNReal/2)) ∧
    (2/gy R u.toNNReal+rem (gy R u.toNNReal) = Real.cot (gy R u.toNNReal/2)) := by
    apply (ae_restrict_iff' measurableSet_Icc).1
    filter_upwards [hxp,hyp,ae_restrict_mem measurableSet_Icc] with u hp hp' hu
    have ht := Real.toNNReal_le_iff_le_coe.2 hu.2
    exact ⟨hc _ ⟨hp,(hsmall _ ht).1⟩,hc _ ⟨hp',(hsmall _ ht).2⟩⟩
  intro t ht
  have hI : (∫ u in (0:ℝ)..t, 2/gx R u.toNNReal+rem (gx R u.toNNReal)) = Cx R t := by
    unfold Cx
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with u hu hmem
    rw [uIoc_of_le (show (0:ℝ) ≤ (t:ℝ) from t.2)] at hmem
    exact (hu ⟨hmem.1.le,hmem.2.trans (NNReal.coe_le_coe.2 ht)⟩).1
  have hJ : (∫ u in (0:ℝ)..t, 2/gy R u.toNNReal+rem (gy R u.toNNReal)) = Cy R t := by
    unfold Cy
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with u hu hmem
    rw [uIoc_of_le (show (0:ℝ) ≤ (t:ℝ) from t.2)] at hmem
    exact (hu ⟨hmem.1.le,hmem.2.trans (NNReal.coe_le_coe.2 ht)⟩).2
  dsimp only
  rw [hI,hJ,hx₀,hy₀,hw₀]
  have hxt := gapX_eq hs (hbefore t ht)
  have hyt := gapY_eq hs (hbefore t ht)
  rw [integral_dx hs (hbefore t ht)] at hxt
  rw [integral_dy hs (hbefore t ht)] at hyt
  exact ⟨by rw [hxt]; ring,by rw [hyt]; ring,by rw [drive_value_eq hs (hbefore t ht)]; ring⟩

end IGBlueprint.Lib.N21_1Pair
