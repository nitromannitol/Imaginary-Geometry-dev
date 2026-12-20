import IGBlueprint.Lib.N4_1TransportAC
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A continuous function on a closed rectangle with bounded partial
derivatives on the open slices is Lipschitz there. The time derivative
is only needed in the interior of the chosen time interval. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem real_slice_bound {f D : ℝ → ℝ} {a b M : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (D t) t)
    (hm : ∀ t ∈ Icc a b, ‖D t‖ ≤ M) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist (f x) (f y) ≤ M * dist x y := by
  have h : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u < v →
      dist (f v) (f u) ≤ M * dist v u := by
    intro u hu v hv huv
    obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope f D huv
      (hc.mono (Icc_subset_Icc hu.1 hv.2))
      (fun t ht => hd t ⟨hu.1.trans_lt ht.1,ht.2.trans_le hv.2⟩)
    have h' := (eq_div_iff (sub_ne_zero.mpr huv.ne')).mp he
    rw [dist_eq_norm,dist_eq_norm,← h',norm_mul]
    exact mul_le_mul_of_nonneg_right (hm _ ⟨hu.1.trans hc'.1.le,hc'.2.le.trans hv.2⟩)
      (norm_nonneg _)
  rcases lt_trichotomy x y with e|e|e
  · rw [dist_comm,dist_comm x y]
    exact h _ hx _ hy e
  · simp [e]
  · exact h _ hy _ hx e

theorem lipschitz_rectangle {T a b : ℝ}
    {F R S : ℝ → ℝ → ℝ}
    (hc : ∀ x ∈ Icc a b, ContinuousOn (fun t => F t x) (Icc 0 T))
    (hR : ∀ x ∈ Icc a b, ∀ t ∈ Ioo 0 T, HasDerivAt (fun u => F u x) (R t x) t)
    (hS : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, HasDerivAt (F t) (S t x) x)
    (hr : ContinuousOn (fun p : ℝ × ℝ => R p.1 p.2) (Icc 0 T ×ˢ Icc a b))
    (hs : ContinuousOn (fun p : ℝ × ℝ => S p.1 p.2) (Icc 0 T ×ˢ Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 T ×ˢ Icc a b) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hr
  obtain ⟨N,hN⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hs
  let K : ℝ≥0 := ⟨|M|+|N|,by positivity⟩
  have hl : LipschitzOnWith K (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 T ×ˢ Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro ⟨t,x⟩ ⟨ht,hx⟩ ⟨s,y⟩ ⟨hu,hy⟩
    have hr' := real_slice_bound (D := fun r => R r x) (M := |M|) (hc x hx) (hR x hx)
      (fun r h => (hM (r,x) ⟨h,hx⟩).trans (le_abs_self _)) ht hu
    have hs' := real_slice_bound (D := S s) (M := |N|) (f := F s)
      (fun r h => (hS s hu r h).continuousAt.continuousWithinAt)
      (fun r h => hS s hu r (Ioo_subset_Icc_self h))
      (fun r h => (hN (s,r) ⟨hu,h⟩).trans (le_abs_self _)) hx hy
    rw [Prod.dist_eq]
    change dist (F t x) (F s y) ≤ (|M|+|N|) * max (dist t s) (dist x y)
    rw [add_mul]
    exact (dist_triangle _ (F s x) _).trans (add_le_add
      (hr'.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)))
      (hs'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))))
  exact ⟨K,hl⟩

theorem ac_rectangle {T a b : ℝ} (hT : 0 ≤ T)
    {F R S : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hv : AbsolutelyContinuousOnInterval v 0 T) (hin : MapsTo v (Icc 0 T) (Icc a b))
    (hc : ∀ x ∈ Icc a b, ContinuousOn (fun t => F t x) (Icc 0 T))
    (hR : ∀ x ∈ Icc a b, ∀ t ∈ Ioo 0 T, HasDerivAt (fun u => F u x) (R t x) t)
    (hS : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, HasDerivAt (F t) (S t x) x)
    (hr : ContinuousOn (fun p : ℝ × ℝ => R p.1 p.2) (Icc 0 T ×ˢ Icc a b))
    (hs : ContinuousOn (fun p : ℝ × ℝ => S p.1 p.2) (Icc 0 T ×ˢ Icc a b)) :
    AbsolutelyContinuousOnInterval (fun t => F t (v t)) 0 T := by
  obtain ⟨K,hK⟩ := lipschitz_rectangle hc hR hS hr hs
  have hmap : MapsTo (fun t => (t,v t)) (uIcc 0 T) (Icc 0 T ×ˢ Icc a b) := by
    rw [uIcc_of_le hT]
    exact fun _ h => ⟨h,hin h⟩
  have h := hK.comp_absolutelyContinuousOnInterval hmap (ac_time_path hv)
  simp only [Function.comp_def] at h
  exact h

end IGBlueprint.Lib.N4_1
