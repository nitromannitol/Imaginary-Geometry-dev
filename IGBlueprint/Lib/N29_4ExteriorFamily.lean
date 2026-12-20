import IGBlueprint.Lib.N29_4ExteriorPair
import IGBlueprint.Lib.N29_4HighBracketFamily

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- At a common physical/time stop, the actual exterior-covariance
assumption yields the first sine coefficient martingale and its quadratic
capacity compensator. -/
theorem exterior_stopped_bracket_family {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t) {q : ℝ} {w : Word} (hw : w.legal) (b : ℝ)
    {h : Ω → HField} {m₀ : ℂ → ℝ} (hh : GFF P h m₀) {M : ChordMeans Ω}
    (hm : IsMeanProcess P F X h M) (hc : ExteriorCovariance P F X h M)
    {W : Ω → ℝ≥0 → ℝ} (hW : ∀ᵐ x ∂P, (X x).capContinuous (W x))
    (hf : ∀ᵐ x ∂P, ∀ t, (X x).formula q w b t (W x t) 0 (M x t))
    {R : ℝ} (hR : 0 < R) (T : ℝ≥0) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime (usualAugmentation F P) τ ∧
      (∀ x, τ x ≤ T) ∧
      (∀ᵐ x ∂P, τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T) ∧
      ∃ U V : ℝ≥0 → Ω → ℝ, Martingale U (usualAugmentation F P) P ∧
        Martingale V (usualAugmentation F P) P ∧
        (∀ᵐ x ∂P, ∀ t,
          U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt τ t x) (W x (cutAt τ t x)) 0) ∧
          V t x = (U t x)^2-4*((X x).cap (cutAt τ t x) : ℝ)) ∧
        ∀ s : ℝ, 8*(R+1)+4*wordRadius w (R+1)+2 < s →
          ∃ Y D C : ℝ≥0 → Ω → ℝ, Martingale Y (usualAugmentation F P) P ∧
            Martingale D (usualAugmentation F P) P ∧ Martingale C (usualAugmentation F P) P ∧
            (∀ x, Continuous (Y · x)) ∧ ∀ᵐ x ∂P, ∀ t,
              Y t x = (X x).forceMean q w b (cutAt τ t x) (W x (cutAt τ t x)) 0 (s*I) ∧
              D t x = (Y t x)^2-actualGreenDiff (X x) (cutAt τ t x) (s*I) (s*I) ∧
              C t x = U t x*Y t x-2*(((s : ℂ)*I).im-((X x).g (cutAt τ t x) (s*I)).im) := by
  letI : IsProbabilityMeasure P := hh.1
  obtain ⟨τ,hτ,hτT,hτe,hfirst,hsecond⟩ := exterior_normalized_pair hX hA hw b hh hm hc hW hf hR T
  refine ⟨τ,hτ,hτT,hτe,?_⟩
  let u := cutAt τ
  have hgeom : ∀ᵐ x ∂P, (X x).valid ∧ ∀ t,
      (X x).track (u t x) ⊆ closedBall 0 (R+1) ∧
      fillH ((X x).track (u t x)) ⊆ closedBall 0 (R+1) ∧
      W x (u t x) ∈ Icc ((X x).edge .left (u t x)) ((X x).edge .right (u t x)) ∧ |(0 : ℝ)| ≤ 0 := by
    filter_upwards [hX,hτe,hf] with x hx he hfx
    refine ⟨hx,fun t => ?_⟩
    have ht : (u t x : WithTop ℝ≥0) ≤ τ x := by rw [coe_cutAt]; exact min_le_right _ _
    have ht' : (u t x : ℝ≥0∞) ≤ exitTime (ball 0 R) (X x).η := by
      rw [he] at ht; exact_mod_cast ht.trans (min_le_left _ _)
    exact ⟨(track_bounded_of_before_exit hx hR ht').trans (closedBall_subset_closedBall (by linarith)),
      (hull_bounded_of_before_exit hx hR ht').trans (closedBall_subset_closedBall (by linarith)),(hfx _).1,by simp⟩
  have hR' : 0 < R+1 := by linarith
  have hB := wordRadius_ge w (R+1)
  apply high_bracket_family hw b hR' (le_refl (0:ℝ)) hgeom
  · intro r hr
    have hr' : 8*(R+1)+2 < r := by linarith
    obtain ⟨Y,hY,hYc,hYe⟩ := hfirst r hr'
    obtain ⟨Z,hZ,hZc,hZe⟩ := hsecond r r hr' hr'
    refine ⟨Y,Z,hY,hZ,hYc,hZc,?_⟩
    filter_upwards [hYe,hZe] with x hy hz t
    exact ⟨hy t,by rw [hz t,hy t]; ring⟩
  · intro r s hs hr
    obtain ⟨Z,hZ,_,hZe⟩ := hsecond r s (by linarith) (by linarith)
    exact ⟨Z,hZ,hZe⟩

end IGBlueprint.Lib.N29_4
