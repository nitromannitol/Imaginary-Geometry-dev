import IGBlueprint.Lib.N29_4GreenStopRead
import IGBlueprint.Lib.N29_4DenseMean

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Green-bracket realization with a continuous driver and a bounded
constant shift. The dense tested means suffice to extract both the first
sine martingale and its actual capacity compensator. -/
theorem green_stopped_first_moment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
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
        ∀ᵐ x ∂P, ∀ t,
          U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt τ t x) (V x (cutAt τ t x)) (e x)) ∧
          Z t x = (U t x)^2-4*((X x).cap (cutAt τ t x) : ℝ) := by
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
  apply high_martingale_limit hw b hR' hE hg'
  intro r hr
  have hB := wordRadius_ge w (R+1)
  have hr' : 8*(R+1)+2 < r := by linarith
  let φ := highBump r (by linarith)
  have hread : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      M x t φ = (X x).forceMean q w b t (V x t) (e x) (r*I)*GFF.bumpMass := by
    filter_upwards [hX,hs,hτe,(hc.1 φ).1] with x hx hS hτx hmc t ht
    have ht' : (t : ℝ≥0∞) ≤ exitTime (ball 0 R) (X x).η := by
      rw [hτx.1] at ht; exact_mod_cast ht.trans (min_le_left _ _)
    have htrack := (track_bounded_of_before_exit hx hR ht').trans (closedBall_subset_ball (by linarith : R < R+1))
    exact dense_high_mean hx hw b (e x) hS.1 hS.2.1 hS.2.2.2 hR' hr' htrack hmc
  exact green_stopped_normalized hc hw b hτ hτT hR' hE hr hg hread

/-- In the ordinary Green-bracket branch, first recover the continuous
driver from the dense observations and then use the actual high-test limit. -/
theorem ordinary_green_stopped_first_moment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ) {M : ChordMeans Ω} (hc : GreenBrackets P F X M)
    {S : Ω → Set ℝ≥0} {W : Ω → ℝ≥0 → ℝ}
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) 0 (M x t)) :
    ∃ V : Ω → ℝ≥0 → ℝ,
      (∀ᵐ x ∂P, Continuous (V x) ∧ EqOn (V x) (W x) (S x)) ∧
      ∀ R : ℝ, 0 < R → ∀ T : ℝ≥0,
      ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime (usualAugmentation F P) τ ∧
        (∀ x, τ x ≤ T) ∧
        (∀ᵐ x ∂P, τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T) ∧
        ∃ U Z : ℝ≥0 → Ω → ℝ, Martingale U (usualAugmentation F P) P ∧
          Martingale Z (usualAugmentation F P) P ∧
          ∀ᵐ x ∂P, ∀ t,
            U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt τ t x) (V x (cutAt τ t x)) 0) ∧
            Z t x = (U t x)^2-4*((X x).cap (cutAt τ t x) : ℝ) := by
  have hV := ae_ordinary_driver_extension hX hq hw b hs hc
  let V := fun x => if hx : ∃ v : ℝ≥0 → ℝ, Continuous v ∧ EqOn v (W x) (S x) then Classical.choose hx else 0
  have hx : ∀ᵐ x ∂P, Continuous (V x) ∧ EqOn (V x) (W x) (S x) := by
    filter_upwards [hV] with x hx
    simpa [V,hx] using Classical.choose_spec hx
  refine ⟨V,hx,fun R hR T => ?_⟩
  apply green_stopped_first_moment hX hA hw b hc (le_refl (0:ℝ)) (S := S) (V := V) (e := fun _ => 0) ?_ hR T
  filter_upwards [hs,hx] with x hs' hx'
  refine ⟨hs'.1,hx'.1,by simp,fun t ht => ?_⟩
  rw [hx'.2 ht]
  exact hs'.2.2 t ht

end IGBlueprint.Lib.N29_4
