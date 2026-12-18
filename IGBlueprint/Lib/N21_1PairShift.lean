import IGBlueprint.Lib.N21_1PairExtendedPath
import IGBlueprint.Lib.ChartRad

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Subtract the initial integral at a deterministic cut. This gives the
integrated density in the restarted clock. -/
theorem integral_split_shift {f : ℝ≥0 → ℝ} {a s : ℝ≥0}
    (hf : IntervalIntegrable (fun u : ℝ => f u.toNNReal) volume 0 (a+s:ℝ≥0)) :
    (∫ u in (0:ℝ)..(a+s:ℝ≥0), f u.toNNReal) =
      (∫ u in (0:ℝ)..a, f u.toNNReal) + ∫ u in (0:ℝ)..s, f (a+u.toNNReal) := by
  have ha : (a:ℝ) ≤ ((a+s:ℝ≥0):ℝ) := NNReal.coe_le_coe.2 le_self_add
  have h₁ := hf.mono_set (show uIcc (0:ℝ) (a:ℝ) ⊆ uIcc 0 (a+s:ℝ≥0) from by
    rw [uIcc_of_le (show 0 ≤ (a:ℝ) from a.2),uIcc_of_le (show 0 ≤ ((a+s:ℝ≥0):ℝ) from (a+s).2)]
    exact Icc_subset_Icc_right ha)
  have h₂ := hf.mono_set (show uIcc (a:ℝ) (a+s:ℝ≥0) ⊆ uIcc 0 (a+s:ℝ≥0) from by
    rw [uIcc_of_le ha,uIcc_of_le (show 0 ≤ ((a+s:ℝ≥0):ℝ) from (a+s).2)]
    exact Icc_subset_Icc_left a.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  apply congrArg (fun x : ℝ => (∫ u in (0:ℝ)..a, f u.toNNReal)+x)
  simpa only [NNReal.coe_add] using ChartRad.integral_shift f a (show 0 ≤ (s:ℝ) from s.2)

/-- Restart an extended pair solution at any deterministic cut. The
reciprocal integrability and zero occupation are preserved by translation,
and the original Brownian increments remain the driving term. -/
theorem ExtendedPairPath.shift {q μ l r : ℝ} {R : ℝ → ℝ} {B X Y W : ℝ≥0 → ℝ}
    {T a s : ℝ≥0} (h : ExtendedPairPath q μ l r R B X Y W T) (hs : a+s ≤ T)
    (hX : Continuous X) (hY : Continuous Y) (hR : Continuous R) :
    ExtendedPairPath q μ l r R (fun t => B (a+t)-B a) (fun t => X (a+t))
      (fun t => Y (a+t)) (fun t => W (a+t)) s := by
  have h' := h.restrict hs
  have hax : IntervalIntegrable (fun u : ℝ => (X u.toNNReal)⁻¹) volume 0 ((a:ℝ)+s) := by
    simpa only [NNReal.coe_add] using h'.intX
  have hay : IntervalIntegrable (fun u : ℝ => (Y u.toNNReal)⁻¹) volume 0 ((a:ℝ)+s) := by
    simpa only [NNReal.coe_add] using h'.intY
  refine ⟨fun t ht => h'.nonneg (a+t) (add_le_add_right ht _),?_,
    ChartRad.intervalIntegrable_shift (f := fun t => (X t)⁻¹) a s.2 hax,
    ChartRad.intervalIntegrable_shift (f := fun t => (Y t)⁻¹) a s.2 hay,?_⟩
  · have hp : ∀ᵐ u ∂volume.restrict (Icc 0 ((a:ℝ)+s)), 0 < X u.toNNReal ∧ 0 < Y u.toNNReal := by
      simpa only [NNReal.coe_add] using h'.pos
    filter_upwards [ae_restrict_of_ae (ChartRad.ae_shift a s.2 hp),ae_restrict_mem measurableSet_Icc] with u hu hm
    have hh := hu hm
    have he : (u+(a:ℝ)).toNNReal = a+u.toNNReal := by
      calc
        _ = u.toNNReal+(a:ℝ).toNNReal := Real.toNNReal_add hm.1 a.2
        _ = a+u.toNNReal := by simp [add_comm]
    exact he ▸ hh
  · intro t ht
    have ht' : a+t ≤ T := (add_le_add_right ht a).trans hs
    have haT : a ≤ T := (le_self_add : a ≤ a+s).trans hs
    let f (v : ℝ≥0) := 2/X v+R (X v)
    let g (v : ℝ≥0) := 2/Y v+R (Y v)
    have hfI : IntervalIntegrable (fun u : ℝ => f u.toNNReal) volume 0 (a+t:ℝ≥0) := by
      simp only [f,div_eq_mul_inv]
      exact ((h.restrict ht').intX.const_mul _).add ((hR.comp (hX.comp continuous_real_toNNReal)).intervalIntegrable _ _)
    have hgI : IntervalIntegrable (fun u : ℝ => g u.toNNReal) volume 0 (a+t:ℝ≥0) := by
      simp only [g,div_eq_mul_inv]
      exact ((h.restrict ht').intY.const_mul _).add ((hR.comp (hY.comp continuous_real_toNNReal)).intervalIntegrable _ _)
    have he := h.eq (a+t) ht'
    have hea := h.eq a haT
    change X (a+t) = X 0+Real.sqrt q*B (a+t)+q*μ*(a+t:ℝ≥0)+(1+r/2)*(∫ u in (0:ℝ)..(a+t:ℝ≥0), f u.toNNReal)-l/2*(∫ u in (0:ℝ)..(a+t:ℝ≥0), g u.toNNReal) ∧
      Y (a+t) = Y 0-Real.sqrt q*B (a+t)-q*μ*(a+t:ℝ≥0)+(1+l/2)*(∫ u in (0:ℝ)..(a+t:ℝ≥0), g u.toNNReal)-r/2*(∫ u in (0:ℝ)..(a+t:ℝ≥0), f u.toNNReal) ∧
      W (a+t) = W 0+Real.sqrt q*B (a+t)+q*μ*(a+t:ℝ≥0)+r/2*(∫ u in (0:ℝ)..(a+t:ℝ≥0), f u.toNNReal)-l/2*(∫ u in (0:ℝ)..(a+t:ℝ≥0), g u.toNNReal) at he
    rw [integral_split_shift hfI,integral_split_shift hgI,NNReal.coe_add] at he
    change X a = X 0+Real.sqrt q*B a+q*μ*a+(1+r/2)*(∫ u in (0:ℝ)..a, f u.toNNReal)-l/2*(∫ u in (0:ℝ)..a, g u.toNNReal) ∧
      Y a = Y 0-Real.sqrt q*B a-q*μ*a+(1+l/2)*(∫ u in (0:ℝ)..a, g u.toNNReal)-r/2*(∫ u in (0:ℝ)..a, f u.toNNReal) ∧
      W a = W 0+Real.sqrt q*B a+q*μ*a+r/2*(∫ u in (0:ℝ)..a, f u.toNNReal)-l/2*(∫ u in (0:ℝ)..a, g u.toNNReal) at hea
    obtain ⟨hx,hy,hw⟩ := he
    obtain ⟨hxa,hya,hwa⟩ := hea
    change X (a+t) = X (a+0)+Real.sqrt q*(B (a+t)-B a)+q*μ*t+(1+r/2)*(∫ u in (0:ℝ)..t, f (a+u.toNNReal))-l/2*(∫ u in (0:ℝ)..t, g (a+u.toNNReal)) ∧
      Y (a+t) = Y (a+0)-Real.sqrt q*(B (a+t)-B a)-q*μ*t+(1+l/2)*(∫ u in (0:ℝ)..t, g (a+u.toNNReal))-r/2*(∫ u in (0:ℝ)..t, f (a+u.toNNReal)) ∧
      W (a+t) = W (a+0)+Real.sqrt q*(B (a+t)-B a)+q*μ*t+r/2*(∫ u in (0:ℝ)..t, f (a+u.toNNReal))-l/2*(∫ u in (0:ℝ)..t, g (a+u.toNNReal))
    rw [add_zero]
    exact ⟨by rw [hx,hxa]; ring,by rw [hy,hya]; ring,by rw [hw,hwa]; ring⟩

end IGBlueprint.Lib.N21_1Pair
