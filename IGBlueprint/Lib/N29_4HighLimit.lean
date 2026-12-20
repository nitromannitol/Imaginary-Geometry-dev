import IGBlueprint.Lib.N29_4WordBound
import IGBlueprint.Lib.N29_4CenteredMart
import IGBlueprint.Lib.N29_4UniformDiagonal
import InteractingSLE.WangWu.CouplingFrozenTwo

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Given continuous high-test martingales with the actual diagonal Green
compensator at bounded cuts, their first moment at infinity and its square
minus four times capacity have martingale versions. -/
theorem high_martingale_limit {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {q : ℝ} {w : Word}
    (hw : w.legal) (b : ℝ) {W e : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ≥0}
    {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (hgeom : ∀ᵐ x ∂P, (X x).valid ∧ ∀ t,
      (X x).track (u t x) ⊆ closedBall 0 R ∧
      fillH ((X x).track (u t x)) ⊆ closedBall 0 R ∧
      W t x ∈ Icc ((X x).edge .left (u t x)) ((X x).edge .right (u t x)) ∧ |e t x| ≤ E)
    (hm : ∀ r : ℝ, 8*R+4*wordRadius w R+2 < r →
      ∃ Y Z : ℝ≥0 → Ω → ℝ,
        Martingale Y (usualAugmentation F P) P ∧ Martingale Z (usualAugmentation F P) P ∧
        (∀ x, Continuous (Y · x)) ∧ (∀ x, Continuous (Z · x)) ∧
        ∀ᵐ x ∂P, ∀ t,
          Y t x = (X x).forceMean q w b (u t x) (W t x) (e t x) (r*I) ∧
          Z t x = (Y t x)^2-actualGreenDiff (X x) (u t x) (r*I) (r*I)) :
    ∃ U V : ℝ≥0 → Ω → ℝ,
      Martingale U (usualAugmentation F P) P ∧ Martingale V (usualAugmentation F P) P ∧
      ∀ᵐ x ∂P, ∀ t, U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (u t x) (W t x) (e t x)) ∧
        V t x = (U t x)^2-4*((X x).cap (u t x) : ℝ) := by
  let B := wordRadius w R
  have hB : 0 ≤ B := (by positivity : 0 ≤ 6*R).trans (wordRadius_ge w R)
  let r := fun n : ℕ => 8*R+4*B+3+(n : ℝ)
  have hr (n : ℕ) : 8*R+4*B+2 < r n := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrlim : Tendsto r atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  let base := b-(Real.sqrt q)⁻¹*(2+tot w .left+tot w .right)*(π/2)
  let M := fun n t x => (X x).forceMean q w b (u t x) (W t x) (e t x) (r n*I)
  let Q := fun n t x => actualGreenDiff (X x) (u t x) (r n*I) (r n*I)
  have hex (n : ℕ) : ∃ Y Z : ℝ≥0 → Ω → ℝ,
      Martingale Y (usualAugmentation F P) P ∧ Martingale Z (usualAugmentation F P) P ∧
      ∀ᵐ x ∂P, ∀ t, Y t x = r n*(M n t x-base) ∧ Z t x = (Y t x)^2-(r n)^2*Q n t x := by
    obtain ⟨Y,Z,hY,hZ,hYc,hZc,hEq⟩ := hm (r n) (hr n)
    have hEq' : ∀ᵐ x ∂P, ∀ t, Y t x = M n t x ∧ Z t x = (M n t x)^2-Q n t x := by
      filter_upwards [hEq] with x hx t
      obtain ⟨h1,h2⟩ := hx t
      exact ⟨h1,by rw [h2,h1]⟩
    obtain ⟨U,V,hU,hV,_,_,hUV⟩ := centered_martingales hY hZ hYc hZc hEq' (r n) base
    exact ⟨U,V,hU,hV,hUV⟩
  choose Y Z hY hZ hEq using hex
  have hAll := ae_all_iff.2 hEq
  let K := |(Real.sqrt q)⁻¹| *(2+absTotal w .left+absTotal w .right+2*E)*(8*R^2+2*B)+
    |chi q| *(32*R^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity [absTotal_nonneg w .left,absTotal_nonneg w .right]
  let A := fun t x => -(Real.sqrt q)⁻¹*(2*readA (X x) w (u t x) (W t x) (e t x))
  have hdata : ∀ᵐ x ∂P, (∀ n t, |Y n t x| ≤ K ∧ |Z n t x| ≤ K^2+40*R^2) ∧
      ∀ t, Tendsto (fun n => Y n t x) atTop (𝓝 (A t x)) ∧
        Tendsto (fun n => Z n t x) atTop (𝓝 ((A t x)^2-4*((X x).cap (u t x) : ℝ))) := by
    filter_upwards [hAll,hgeom] with x hx hg
    refine ⟨?_,?_⟩
    · intro n t
      obtain ⟨ht,hHull,hW,he⟩ := hg.2 t
      have hB' := wordRadius_driver hg.1 (u t x) w hR hHull ht hW
      have hL := (edge_bound hg.1 (u t x) hR hHull ht .left).trans (wordRadius_ge w R)
      have hR' := (edge_bound hg.1 (u t x) hR hHull ht .right).trans (wordRadius_ge w R)
      have hM := uniform_force_mean hg.1 (u t x) q w b (W t x) (e t x) hR hHull hB' hL hR'
        (fun s i => wordRadius_mark hg.1 (u t x) hw hR hHull ht s i) he (hr n)
      have hQ := uniform_green_diagonal hg.1 (u t x) hR hHull (show 8*R+2 < r n by have := hr n; linarith)
      have hb : |Y n t x| ≤ K := by rw [(hx n t).1]; exact hM
      refine ⟨hb,?_⟩
      rw [(hx n t).2,sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg,abs_of_nonneg (sq_nonneg _)]
      exact add_le_add (by nlinarith [abs_le.1 hb]) hQ
    · intro t
      have h1 := ((actual_force_readout hg.1 q w b (u t x) (W t x) (e t x)).comp hrlim).congr
        (fun n => (hx n t).1.symm)
      refine ⟨h1,?_⟩
      have h2 := (actual_green_diagonal_limit hg.1 (u t x)).comp hrlim
      exact ((h1.pow 2).sub h2).congr fun n => (hx n t).2.symm
  obtain ⟨U,hU,hUe⟩ := WangWu.exists_martingale_of_tendsto hY
    (hdata.mono fun x hx => ⟨fun n t => (hx.1 n t).1,fun t => (hx.2 t).1⟩)
  obtain ⟨V,hV,hVe⟩ := WangWu.exists_martingale_of_tendsto hZ
    (hdata.mono fun x hx => ⟨fun n t => (hx.1 n t).2,fun t => (hx.2 t).2⟩)
  refine ⟨U,V,hU,hV,?_⟩
  filter_upwards [hUe,hVe] with x hx hy t
  exact ⟨hx t,by rw [hx t]; exact hy t⟩

end IGBlueprint.Lib.N29_4
