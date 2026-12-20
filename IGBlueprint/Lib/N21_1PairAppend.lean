import IGBlueprint.Lib.N21_1PairExtendedPath
import IGBlueprint.Lib.ChartRad

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Translate the integrability of a shifted density to an original-clock
interval. -/
theorem intervalIntegrable_of_shift {f : ℝ≥0 → ℝ} {a h : ℝ≥0}
    (hf : IntervalIntegrable (fun u : ℝ => f (a+u.toNNReal)) volume 0 h) :
    IntervalIntegrable (fun u : ℝ => f u.toNNReal) volume a (a+h : ℝ≥0) := by
  have h₁ : IntervalIntegrable (fun u : ℝ => f (u+(a:ℝ)).toNNReal) volume 0 h := by
    apply hf.congr
    intro u hu
    rw [uIoc_of_le (show 0 ≤ (h:ℝ) from h.2)] at hu
    have he : a+u.toNNReal = (u+(a:ℝ)).toNNReal := by
      symm
      calc
        _ = u.toNNReal+(a:ℝ).toNNReal := Real.toNNReal_add hu.1.le a.2
        _ = a+u.toNNReal := by simp [add_comm]
    exact congrArg f he
  have h₂ := (IntervalIntegrable.comp_add_right_iff (f := fun u : ℝ => f u.toNNReal)
    (c := (a:ℝ)) (a := 0) (b := (h:ℝ))).1 h₁
  simpa only [zero_add,NNReal.coe_add,add_comm (h:ℝ)] using h₂

/-- Translate an almost-everywhere positive-gap condition back to the
original interval. -/
theorem ae_pos_of_shift {X Y : ℝ≥0 → ℝ} {a h : ℝ≥0}
    (hp : ∀ᵐ u ∂volume.restrict (Icc 0 (h:ℝ)), 0 < X (a+u.toNNReal) ∧ 0 < Y (a+u.toNNReal)) :
    ∀ᵐ u ∂volume.restrict (Icc (a:ℝ) ((a+h:ℝ≥0):ℝ)), 0 < X u.toNNReal ∧ 0 < Y u.toNNReal := by
  let p (u : ℝ) := u ∈ Icc 0 (h:ℝ) → 0 < X (a+u.toNNReal) ∧ 0 < Y (a+u.toNNReal)
  have hp' : ∀ᵐ u ∂volume, p u := (ae_restrict_iff' measurableSet_Icc).1 hp
  have ht : ∀ᵐ u : ℝ ∂volume, p (u-(a:ℝ)) := by
    rw [ae_iff]
    change volume ((fun u : ℝ => u+(-(a:ℝ))) ⁻¹' {u | ¬p u}) = 0
    rw [measure_preimage_add_right]
    exact ae_iff.1 hp'
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem measurableSet_Icc] with u hu hmem
  have hmem' : u-(a:ℝ) ∈ Icc 0 (h:ℝ) := by
    constructor
    · exact sub_nonneg.2 hmem.1
    · have hh := hmem.2
      rw [NNReal.coe_add] at hh
      linarith
  have he : a+(u-(a:ℝ)).toNNReal = u.toNNReal := by
    have hnon := hmem'.1
    apply NNReal.eq
    rw [NNReal.coe_add,Real.coe_toNNReal _ hnon,Real.coe_toNNReal _ (a.2.trans hmem.1)]
    ring
  simpa only [he] using hu hmem'

/-- Concatenating consecutive solutions of the extended equations gives
the same equations on their combined original-clock interval. -/
theorem ExtendedPairPath.append {q μ l r : ℝ} {R : ℝ → ℝ} {B X Y W : ℝ≥0 → ℝ}
    {a h : ℝ≥0} (h₁ : ExtendedPairPath q μ l r R B X Y W a)
    (h₂ : ExtendedPairPath q μ l r R (fun t => B (a+t)-B a)
      (fun t => X (a+t)) (fun t => Y (a+t)) (fun t => W (a+t)) h)
    (hX : Continuous X) (hY : Continuous Y) (hR : Continuous R) :
    ExtendedPairPath q μ l r R B X Y W (a+h) := by
  have hxI := h₁.intX.trans (intervalIntegrable_of_shift (f := fun t => (X t)⁻¹) h₂.intX)
  have hyI := h₁.intY.trans (intervalIntegrable_of_shift (f := fun t => (Y t)⁻¹) h₂.intY)
  refine ⟨?_,?_,hxI,hyI,?_⟩
  · intro t ht
    by_cases ha : t ≤ a
    · exact h₁.nonneg t ha
    · have hta := le_of_not_ge ha
      have hh : t-a ≤ h := tsub_le_iff_right.2 (by simpa [add_comm] using ht)
      simpa only [add_tsub_cancel_of_le hta] using h₂.nonneg (t-a) hh
  · have hu : Icc (0:ℝ) ((a+h:ℝ≥0):ℝ) = Icc 0 (a:ℝ) ∪ Icc (a:ℝ) ((a+h:ℝ≥0):ℝ) := by
      symm
      exact Icc_union_Icc_eq_Icc a.2 (NNReal.coe_le_coe.2 le_self_add)
    rw [hu,ae_restrict_union_iff]
    exact ⟨h₁.pos,ae_pos_of_shift h₂.pos⟩
  · intro t ht
    by_cases ha : t ≤ a
    · exact h₁.eq t ha
    have hta := le_of_not_ge ha
    let f (u : ℝ≥0) := 2/X u+R (X u)
    let g (u : ℝ≥0) := 2/Y u+R (Y u)
    have hti (k : ℝ → ℝ) (hk : IntervalIntegrable k volume 0 (a+h:ℝ≥0)) {s t : ℝ≥0} (hs : s ≤ t)
        (ht : t ≤ a+h) : IntervalIntegrable k volume s t :=
      hk.mono_set (by
        rw [uIcc_of_le (NNReal.coe_le_coe.2 hs),uIcc_of_le (show 0 ≤ ((a+h:ℝ≥0):ℝ) from (a+h).2)]
        exact Icc_subset_Icc s.2 (NNReal.coe_le_coe.2 ht))
    have hfI : IntervalIntegrable (fun u : ℝ => f u.toNNReal) volume 0 (a+h:ℝ≥0) := by
      simp only [f,div_eq_mul_inv]
      exact (hxI.const_mul _).add ((hR.comp (hX.comp continuous_real_toNNReal)).intervalIntegrable _ _)
    have hgI : IntervalIntegrable (fun u : ℝ => g u.toNNReal) volume 0 (a+h:ℝ≥0) := by
      simp only [g,div_eq_mul_inv]
      exact (hyI.const_mul _).add ((hR.comp (hY.comp continuous_real_toNNReal)).intervalIntegrable _ _)
    have hs : t-a ≤ h := tsub_le_iff_right.2 (by simpa [add_comm] using ht)
    have hx := h₂.eq (t-a) hs
    have hy := h₁.eq a le_rfl
    have hfS : (∫ u in (0:ℝ)..(t-a:ℝ≥0), f (a+u.toNNReal)) =
        ∫ u in (a:ℝ)..t, f u.toNNReal := by
      rw [← ChartRad.integral_shift f a (show 0 ≤ ((t-a:ℝ≥0):ℝ) from (t-a).2),← NNReal.coe_add,add_tsub_cancel_of_le hta]
    have hgS : (∫ u in (0:ℝ)..(t-a:ℝ≥0), g (a+u.toNNReal)) =
        ∫ u in (a:ℝ)..t, g u.toNNReal := by
      rw [← ChartRad.integral_shift g a (show 0 ≤ ((t-a:ℝ≥0):ℝ) from (t-a).2),← NNReal.coe_add,add_tsub_cancel_of_le hta]
    change X t = X 0+Real.sqrt q*B t+q*μ*t+(1+r/2)*(∫ u in (0:ℝ)..t, f u.toNNReal)-l/2*(∫ u in (0:ℝ)..t, g u.toNNReal) ∧
      Y t = Y 0-Real.sqrt q*B t-q*μ*t+(1+l/2)*(∫ u in (0:ℝ)..t, g u.toNNReal)-r/2*(∫ u in (0:ℝ)..t, f u.toNNReal) ∧
      W t = W 0+Real.sqrt q*B t+q*μ*t+r/2*(∫ u in (0:ℝ)..t, f u.toNNReal)-l/2*(∫ u in (0:ℝ)..t, g u.toNNReal)
    change X (a+(t-a)) = X (a+0)+Real.sqrt q*(B (a+(t-a))-B a)+q*μ*(t-a:ℝ≥0)+
      (1+r/2)*(∫ u in (0:ℝ)..(t-a:ℝ≥0), f (a+u.toNNReal))-l/2*(∫ u in (0:ℝ)..(t-a:ℝ≥0), g (a+u.toNNReal)) ∧
      Y (a+(t-a)) = Y (a+0)-Real.sqrt q*(B (a+(t-a))-B a)-q*μ*(t-a:ℝ≥0)+
      (1+l/2)*(∫ u in (0:ℝ)..(t-a:ℝ≥0), g (a+u.toNNReal))-r/2*(∫ u in (0:ℝ)..(t-a:ℝ≥0), f (a+u.toNNReal)) ∧
      W (a+(t-a)) = W (a+0)+Real.sqrt q*(B (a+(t-a))-B a)+q*μ*(t-a:ℝ≥0)+
      r/2*(∫ u in (0:ℝ)..(t-a:ℝ≥0), f (a+u.toNNReal))-l/2*(∫ u in (0:ℝ)..(t-a:ℝ≥0), g (a+u.toNNReal)) at hx
    rw [hfS,hgS,add_tsub_cancel_of_le hta,add_zero] at hx
    change X a = X 0+Real.sqrt q*B a+q*μ*a+(1+r/2)*(∫ u in (0:ℝ)..a, f u.toNNReal)-l/2*(∫ u in (0:ℝ)..a, g u.toNNReal) ∧
      Y a = Y 0-Real.sqrt q*B a-q*μ*a+(1+l/2)*(∫ u in (0:ℝ)..a, g u.toNNReal)-r/2*(∫ u in (0:ℝ)..a, f u.toNNReal) ∧
      W a = W 0+Real.sqrt q*B a+q*μ*a+r/2*(∫ u in (0:ℝ)..a, f u.toNNReal)-l/2*(∫ u in (0:ℝ)..a, g u.toNNReal) at hy
    obtain ⟨hx₁,hy₁,hw₁⟩ := hy
    obtain ⟨hx₂,hy₂,hw₂⟩ := hx
    have hfa := hti _ hfI (zero_le : (0:ℝ≥0) ≤ a) le_self_add
    have hga := hti _ hgI zero_le le_self_add
    have hft := hti _ hfI hta ht
    have hgt := hti _ hgI hta ht
    have heF : (∫ u in (0:ℝ)..a, f u.toNNReal)+(∫ u in (a:ℝ)..t, f u.toNNReal) = ∫ u in (0:ℝ)..t, f u.toNNReal :=
      intervalIntegral.integral_add_adjacent_intervals hfa hft
    have heG : (∫ u in (0:ℝ)..a, g u.toNNReal)+(∫ u in (a:ℝ)..t, g u.toNNReal) = ∫ u in (0:ℝ)..t, g u.toNNReal :=
      intervalIntegral.integral_add_adjacent_intervals hga hgt
    rw [← heF,← heG]
    have hco : ((t-a:ℝ≥0):ℝ) = (t:ℝ)-(a:ℝ) := NNReal.coe_sub hta
    rw [hco] at hx₂ hy₂ hw₂
    exact ⟨by rw [hx₂,hx₁]; ring,by rw [hy₂,hy₁]; ring,by rw [hw₂,hw₁]; ring⟩

end IGBlueprint.Lib.N21_1Pair
