import IGBlueprint.Lib.N29_4CapacityDriver

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- The ordinary Green-bracket observations recover a driver continuous in
the actual capacity clock, on one simultaneous conull set. -/
theorem ae_ordinary_capacity_driver {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ) {M : ChordMeans Ω} (hc : GreenBrackets P F X M)
    {S : Ω → Set ℝ≥0} {W : Ω → ℝ≥0 → ℝ}
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) 0 (M x t)) :
    ∃ V : Ω → ℝ≥0 → ℝ, ∀ᵐ x ∂P, (X x).capContinuous (V x) ∧ EqOn (V x) (W x) (S x) := by
  obtain ⟨V,hV,hstop⟩ := ordinary_green_stopped_first_moment hX hA hq hw b hc hs
  have hex (j : ℕ) := hstop ((j : ℝ)+1) (by positivity) ((j : ℝ≥0)+1)
  choose τ hτ hτT hτe U Z hU hZ hUZ using hex
  have hflat (j : ℕ) : ∀ᵐ x ∂P, ∀ s t, s ≤ t →
      (X x).cap (cutAt (τ j) s x) = (X x).cap (cutAt (τ j) t x) →
        V x (cutAt (τ j) s x) = V x (cutAt (τ j) t x) := by
    apply stopped_driver_flat hq hw b (e := fun _ => 0) (E := 0) (R := (j : ℝ)+1)
      (by positivity) ?_ (hU j) (hZ j) (hUZ j)
    filter_upwards [hX,hV,hs,hτe j] with x hx hv hS hτx
    have hR : (0 : ℝ) < (j : ℝ)+1 := by positivity
    have hW := continuous_driver_between_edges hx hS.1 hv.1 (fun t ht => by rw [hv.2 ht]; exact (hS.2.2 t ht).1)
    refine ⟨hx,hv.1,ne_top_of_le_ne_top WithTop.coe_ne_top (hτT j x),fun t => ?_⟩
    have ht : (cutAt (τ j) t x : WithTop ℝ≥0) ≤ τ j x := by rw [coe_cutAt]; exact min_le_right _ _
    have ht' : (cutAt (τ j) t x : ℝ≥0∞) ≤ exitTime (ball 0 ((j : ℝ)+1)) (X x).η := by
      rw [hτx] at ht; exact_mod_cast ht.trans (min_le_left _ _)
    exact ⟨track_bounded_of_before_exit hx hR ht',hull_bounded_of_before_exit hx hR ht',hW _,by simp⟩
  have hAll := ae_all_iff.2 hflat
  have hAll' := ae_all_iff.2 hτe
  refine ⟨V,?_⟩
  filter_upwards [hX,hV,hAll,hAll'] with x hx hv hf he
  refine ⟨capContinuous_of_flat hx hv.1 ?_,hv.2⟩
  intro s t hst hcap
  obtain ⟨R,hR⟩ := (N29_3.isCompact_image hx.1 t).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨j,hj⟩ := exists_nat_gt (max R (t : ℝ))
  have htj : t ≤ (j : ℝ≥0)+1 := by exact_mod_cast ((le_max_right R (t : ℝ)).trans (hj.le)).trans (by linarith : (j : ℝ) ≤ j+1)
  have htrack : (X x).track t ⊆ ball 0 ((j : ℝ)+1) := hR.trans (closedBall_subset_ball (by linarith [le_max_left R (t : ℝ)]))
  have htExit : (t : ℝ≥0∞) ≤ exitTime (ball 0 ((j : ℝ)+1)) (X x).η := by
    apply le_iInf₂
    intro v hv
    by_contra! hlt
    have hv' : v ≤ t := by exact_mod_cast hlt.le
    exact hv (htrack ⟨v,⟨zero_le,hv'⟩,rfl⟩)
  have hτle : (t : WithTop ℝ≥0) ≤ τ j x := by
    rw [he j]
    exact le_min (by exact_mod_cast htExit) (WithTop.coe_le_coe.2 htj)
  have hs : cutAt (τ j) s x = s := by
    apply WithTop.coe_injective
    rw [coe_cutAt,min_eq_left ((WithTop.coe_le_coe.2 hst).trans hτle)]
  have ht : cutAt (τ j) t x = t := by
    apply WithTop.coe_injective
    rw [coe_cutAt,min_eq_left hτle]
  have h := hf j s t hst
  rw [hs,ht] at h
  exact h hcap

end IGBlueprint.Lib.N29_4
