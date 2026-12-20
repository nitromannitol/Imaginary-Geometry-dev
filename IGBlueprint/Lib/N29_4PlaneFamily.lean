import IGBlueprint.Lib.N29_4GreenPair
import IGBlueprint.Lib.N29_4PlaneDense
import IGBlueprint.Lib.N29_4PlaneGreenStop
import IGBlueprint.Lib.N29_4PlanePair
import IGBlueprint.Lib.N29_4PlaneMixedLimit
import IGBlueprint.Lib.N29_4HighBracketFamily

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Green-bracket realization with a continuous driver and a bounded
constant shift. The dense tested means suffice to extract both the first
sine martingale and its actual capacity compensator. -/
theorem green_stopped_plane_family {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} {w : Word} (hw : w.legal) (b : ℝ) {M : ChordMeans Ω} (hc : GreenBrackets P F X M)
    {S : Ω → Set ℝ≥0} {V : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ Continuous (V x) ∧ |e x| ≤ E ∧
      ∀ t ∈ S x, (X x).formula q w b t (V x t) (e x) (M x t))
    {R : ℝ} (hR : 0 < R) (T : ℝ≥0) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime (usualAugmentation F P) τ ∧
      (∀ x, τ x ≤ T) ∧
      (∀ᵐ x ∂P, τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T) ∧
      ∃ U Z : ℝ≥0 → Ω → ℝ, Martingale U (usualAugmentation F P) P ∧
        Martingale Z (usualAugmentation F P) P ∧
        (∀ᵐ x ∂P, ∀ t,
          U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt τ t x) (V x (cutAt τ t x)) (e x)) ∧
          Z t x = (U t x)^2-4*((X x).cap (cutAt τ t x) : ℝ)) ∧
        ∀ z : ℂ, 8*(R+1)+2 < z.im →
          ∃ Y D C : ℝ≥0 → Ω → ℝ, Martingale Y (usualAugmentation F P) P ∧
            Martingale D (usualAugmentation F P) P ∧ Martingale C (usualAugmentation F P) P ∧
            (∀ x, Continuous (Y · x)) ∧ ∀ᵐ x ∂P, ∀ t,
              Y t x = (X x).forceMean q w b (cutAt τ t x) (V x (cutAt τ t x)) (e x) z ∧
              D t x = (Y t x)^2-actualGreenDiff (X x) (cutAt τ t x) z z ∧
              C t x = U t x*Y t x-2*(z.im-((X x).g (cutAt τ t x) z).im) := by
  obtain ⟨τ,hτ,hτT,hτe⟩ := exists_hull_stop hX hA hR T
  have hτ' : IsStoppingTime (usualAugmentation F P) τ := fun t =>
    nullAugmented_le_usualAugmentation F P t _ (hτ t)
  refine ⟨τ,hτ',hτT,hτe.mono fun _ hx => hx.1,?_⟩
  have hR' : 0 < R+1 := by linarith
  have hg : ∀ᵐ x ∂P, (X x).valid ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      (X x).track t ⊆ closedBall 0 (R+1) ∧ fillH ((X x).track t) ⊆ closedBall 0 (R+1) ∧
      V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) ∧ |e x| ≤ E := by
    filter_upwards [hX,hs,hτe] with x hx hS hτx
    have hV := continuous_driver_between_edges hx hS.1 hS.2.1 (fun t ht => (hS.2.2.2 t ht).1)
    refine ⟨hx,fun t ht => ?_⟩
    have ht' : (t : ℝ≥0∞) ≤ exitTime (ball 0 R) (X x).η := by
      rw [hτx.1] at ht; exact_mod_cast ht.trans (min_le_left _ _)
    exact ⟨(track_bounded_of_before_exit hx hR ht').trans (closedBall_subset_closedBall (by linarith)),
      (hτx.2 t ht).trans (closedBall_subset_closedBall (by linarith)),hV t,hS.2.2.1⟩
  have hg' : ∀ᵐ x ∂P, (X x).valid ∧ ∀ t : ℝ≥0,
      (X x).track (cutAt τ t x) ⊆ closedBall 0 (R+1) ∧
      fillH ((X x).track (cutAt τ t x)) ⊆ closedBall 0 (R+1) ∧
      V x (cutAt τ t x) ∈ Icc ((X x).edge .left (cutAt τ t x)) ((X x).edge .right (cutAt τ t x)) ∧ |e x| ≤ E :=
    hg.mono fun x hx => ⟨hx.1,fun t => hx.2 (cutAt τ t x)
    (by rw [coe_cutAt]; exact min_le_right _ _)⟩
  have hB := wordRadius_ge w (R+1)
  have hread (r : ℝ) (hr : 8*(R+1)+2 < r) :
      ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      M x t (highBump r (by linarith)) = (X x).forceMean q w b t (V x t) (e x) (r*I)*GFF.bumpMass := by
    let φ := highBump r (by linarith)
    filter_upwards [hX,hs,hτe,(hc.1 φ).1] with x hx hS hτx hmc t ht
    have ht' : (t : ℝ≥0∞) ≤ exitTime (ball 0 R) (X x).η := by
      rw [hτx.1] at ht; exact_mod_cast ht.trans (min_le_left _ _)
    have htrack := (track_bounded_of_before_exit hx hR ht').trans (closedBall_subset_ball (by linarith : R < R+1))
    exact dense_high_mean hx hw b (e x) hS.1 hS.2.1 hS.2.2.2 hR' hr htrack hmc
  have hreadAt (z : ℂ) (hz : 8*(R+1)+2 < z.im) :
      ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      M x t (highBumpAt z (by linarith)) = (X x).forceMean q w b t (V x t) (e x) z*GFF.bumpMass := by
    let φ := highBumpAt z (by linarith)
    filter_upwards [hX,hs,hτe,(hc.1 φ).1] with x hx hS hτx hmc t ht
    have ht' : (t : ℝ≥0∞) ≤ exitTime (ball 0 R) (X x).η := by
      rw [hτx.1] at ht; exact_mod_cast ht.trans (min_le_left _ _)
    have htrack := (track_bounded_of_before_exit hx hR ht').trans (closedBall_subset_ball (by linarith : R < R+1))
    exact dense_high_mean_at hx hw b (e x) hS.1 hS.2.1 hS.2.2.2 hR' hz htrack hmc
  have hfirst (r : ℝ) (hr : 8*(R+1)+4*wordRadius w (R+1)+2 < r) := 
    green_stopped_normalized hc hw b hτ hτT hR' hE hr hg (hread r (by linarith))
  obtain ⟨U,Z,hU,hZ,hUZ⟩ := high_martingale_limit hw b hR' hE hg' hfirst
  refine ⟨U,Z,hU,hZ,hUZ,fun z hz => ?_⟩
  obtain ⟨Y,D,hY,hD,hYc,hDc,hYD⟩ := green_stopped_normalized_at hc hw b hτ hτT hR' hE hz hg (hreadAt z hz)
  have hp (r : ℝ) (hr : 8*(R+1)+4*wordRadius w (R+1)+4*‖z‖+2 < r) :
      ∃ C : ℝ≥0 → Ω → ℝ, Martingale C (usualAugmentation F P) P ∧
      ∀ᵐ x ∂P, ∀ t, C t x =
        (X x).forceMean q w b (cutAt τ t x) (V x (cutAt τ t x)) (e x) (r*I)*Y t x-
          actualGreenDiff (X x) (cutAt τ t x) (r*I) z := by
    obtain ⟨C,hC,_,hCe⟩ := green_stopped_pair_normalized_at hc hw b hτ hτT hR' hE hz hr hg
      (hread r (by linarith [norm_nonneg z])) (hreadAt z hz)
    refine ⟨C,hC,?_⟩
    filter_upwards [hCe,hYD] with x hx hy t
    rw [hx t,(hy t).1]
  obtain ⟨C,hC,hCe⟩ := mixed_martingale_limit_at hw b hR' hE hz hg' hY
    (hYD.mono fun x hx t => (hx t).1) hp
  refine ⟨Y,D,C,hY,hD,hC,hYc,?_⟩
  filter_upwards [hYD,hUZ,hCe] with x hx hy hc' t
  exact ⟨(hx t).1,(hx t).2,by rw [(hy t).1]; exact hc' t⟩

end IGBlueprint.Lib.N29_4
