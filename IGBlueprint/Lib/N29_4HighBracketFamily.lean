import IGBlueprint.Lib.N29_4MixedLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- The high test family gives a common first sine martingale together
with each fixed nearer test and its diagonal and mixed compensators. -/
theorem high_bracket_family {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {q : ℝ} {w : Word}
    (hw : w.legal) (b : ℝ) {W e : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ≥0}
    {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (hgeom : ∀ᵐ x ∂P, (X x).valid ∧ ∀ t,
      (X x).track (u t x) ⊆ closedBall 0 R ∧
      fillH ((X x).track (u t x)) ⊆ closedBall 0 R ∧
      W t x ∈ Icc ((X x).edge .left (u t x)) ((X x).edge .right (u t x)) ∧ |e t x| ≤ E)
    (hfirst : ∀ r : ℝ, 8*R+4*wordRadius w R+2 < r →
      ∃ Y Z : ℝ≥0 → Ω → ℝ,
        Martingale Y (usualAugmentation F P) P ∧ Martingale Z (usualAugmentation F P) P ∧
        (∀ x, Continuous (Y · x)) ∧ (∀ x, Continuous (Z · x)) ∧
        ∀ᵐ x ∂P, ∀ t,
          Y t x = (X x).forceMean q w b (u t x) (W t x) (e t x) (r*I) ∧
          Z t x = (Y t x)^2-actualGreenDiff (X x) (u t x) (r*I) (r*I))
    (hpair : ∀ r s : ℝ, 8*R+4*wordRadius w R+2 < s →
      8*R+4*wordRadius w R+4*s+2 < r →
      ∃ Z : ℝ≥0 → Ω → ℝ, Martingale Z (usualAugmentation F P) P ∧
        ∀ᵐ x ∂P, ∀ t, Z t x =
          (X x).forceMean q w b (u t x) (W t x) (e t x) (r*I)*
          (X x).forceMean q w b (u t x) (W t x) (e t x) (s*I)-
            actualGreenDiff (X x) (u t x) (r*I) (s*I)) :
    ∃ U V : ℝ≥0 → Ω → ℝ,
      Martingale U (usualAugmentation F P) P ∧ Martingale V (usualAugmentation F P) P ∧
      (∀ᵐ x ∂P, ∀ t, U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (u t x) (W t x) (e t x)) ∧
        V t x = (U t x)^2-4*((X x).cap (u t x) : ℝ)) ∧
      ∀ s : ℝ, 8*R+4*wordRadius w R+2 < s →
        ∃ Y Z C : ℝ≥0 → Ω → ℝ, Martingale Y (usualAugmentation F P) P ∧
          Martingale Z (usualAugmentation F P) P ∧ Martingale C (usualAugmentation F P) P ∧
          (∀ x, Continuous (Y · x)) ∧
          ∀ᵐ x ∂P, ∀ t, Y t x = (X x).forceMean q w b (u t x) (W t x) (e t x) (s*I) ∧
            Z t x = (Y t x)^2-actualGreenDiff (X x) (u t x) (s*I) (s*I) ∧
            C t x = U t x*Y t x-2*(((s : ℂ)*I).im-((X x).g (u t x) (s*I)).im) := by
  obtain ⟨U,V,hU,hV,hUV⟩ := high_martingale_limit hw b hR hE hgeom hfirst
  refine ⟨U,V,hU,hV,hUV,fun s hs => ?_⟩
  obtain ⟨Y,Z,hY,hZ,hYc,_,hYZ⟩ := hfirst s hs
  have hy := hYZ.mono fun x hx t => (hx t).1
  have hp (r : ℝ) (hr : 8*R+4*wordRadius w R+4*s+2 < r) :
      ∃ Z' : ℝ≥0 → Ω → ℝ, Martingale Z' (usualAugmentation F P) P ∧
        ∀ᵐ x ∂P, ∀ t, Z' t x =
          (X x).forceMean q w b (u t x) (W t x) (e t x) (r*I)*Y t x-
            actualGreenDiff (X x) (u t x) (r*I) (s*I) := by
    obtain ⟨Z',hZ',he⟩ := hpair r s hs hr
    refine ⟨Z',hZ',?_⟩
    filter_upwards [he,hy] with x hx hx' t
    rw [hx t,hx' t]
  obtain ⟨C,hC,hCe⟩ := mixed_martingale_limit hw b hR hE hs hgeom hY hy hp
  refine ⟨Y,Z,C,hY,hZ,hC,hYc,?_⟩
  filter_upwards [hYZ,hUV,hCe] with x hx hy hz t
  exact ⟨(hx t).1,(hx t).2,by rw [(hy t).1]; exact hz t⟩

end IGBlueprint.Lib.N29_4
