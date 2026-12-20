import IGBlueprint.Lib.N29_4MixedLimit
import IGBlueprint.Lib.N29_4PlaneBounds

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

theorem mixed_martingale_limit_at {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {q : ℝ} {w : Word}
    (hw : w.legal) (b : ℝ) {W e : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ≥0}
    {R E : ℝ} {z : ℂ} (hR : 0 < R) (hE : 0 ≤ E) (hs : 8*R+2 < z.im)
    (hgeom : ∀ᵐ x ∂P, (X x).valid ∧ ∀ t,
      (X x).track (u t x) ⊆ closedBall 0 R ∧
      fillH ((X x).track (u t x)) ⊆ closedBall 0 R ∧
      W t x ∈ Icc ((X x).edge .left (u t x)) ((X x).edge .right (u t x)) ∧ |e t x| ≤ E)
    {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y (usualAugmentation F P) P)
    (hYe : ∀ᵐ x ∂P, ∀ t, Y t x = (X x).forceMean q w b (u t x) (W t x) (e t x) z)
    (hm : ∀ r : ℝ, 8*R+4*wordRadius w R+4*‖z‖+2 < r →
      ∃ Z : ℝ≥0 → Ω → ℝ, Martingale Z (usualAugmentation F P) P ∧
        ∀ᵐ x ∂P, ∀ t, Z t x =
          (X x).forceMean q w b (u t x) (W t x) (e t x) (r*I)*Y t x-
            actualGreenDiff (X x) (u t x) (r*I) z) :
    ∃ Z : ℝ≥0 → Ω → ℝ, Martingale Z (usualAugmentation F P) P ∧
      ∀ᵐ x ∂P, ∀ t, Z t x =
        (-(Real.sqrt q)⁻¹*(2*readA (X x) w (u t x) (W t x) (e t x)))*Y t x-
          2*(z.im-((X x).g (u t x) z).im) := by
  let B := wordRadius w R
  have hn := norm_nonneg z
  have hB : 0 ≤ B := (by positivity : 0 ≤ 6*R).trans (wordRadius_ge w R)
  have hs' : 8*R+2 < z.im := by linarith
  have hs0 : 0 < z.im := by linarith
  let r := fun n : ℕ => 8*R+4*B+4*‖z‖+3+(n : ℝ)
  have hr (n : ℕ) : 8*R+4*B+4*‖z‖+2 < r n := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr' (n : ℕ) : 8*R+4*B+2 < r n := by linarith [hr n]
  have hrlim : Tendsto r atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  let base := b-(Real.sqrt q)⁻¹*(2+tot w .left+tot w .right)*(π/2)
  let M := fun r t x => (X x).forceMean q w b (u t x) (W t x) (e t x) (r*I)
  let Q := fun n t x => actualGreenDiff (X x) (u t x) (r n*I) z
  choose Z hZ hZe using fun n => hm (r n) (hr n)
  let N := fun n t x => r n*(Z n t x-base*Y t x)
  have hN (n : ℕ) : Martingale (N n) (usualAugmentation F P) P :=
    ((hZ n).sub (hY.smul base)).smul (r n)
  have hAll := ae_all_iff.2 hZe
  let K := |(Real.sqrt q)⁻¹| *(2+absTotal w .left+absTotal w .right+2*E)*(8*R^2+2*B)+
    |chi q| *(32*R^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity [absTotal_nonneg w .left,absTotal_nonneg w .right]
  let A := fun t x => -(Real.sqrt q)⁻¹*(2*readA (X x) w (u t x) (W t x) (e t x))
  have hdata : ∀ᵐ x ∂P,
      (∀ n t, |N n t x| ≤ K*forceMeanBound q w b E+16*(‖z‖+R)) ∧
      ∀ t, Tendsto (fun n => N n t x) atTop
        (𝓝 (A t x*Y t x-2*(z.im-((X x).g (u t x) z).im))) := by
    filter_upwards [hAll,hgeom,hYe] with x hx hg hy
    have he (n : ℕ) (t : ℝ≥0) : N n t x = (r n*(M (r n) t x-base))*Y t x-r n*Q n t x := by
      dsimp [N,Q,M]
      rw [hx n t]
      ring
    refine ⟨?_,?_⟩
    · intro n t
      obtain ⟨ht,hHull,hW,he'⟩ := hg.2 t
      have hB' := wordRadius_driver hg.1 (u t x) w hR hHull ht hW
      have hL := (edge_bound hg.1 (u t x) hR hHull ht .left).trans (wordRadius_ge w R)
      have hR' := (edge_bound hg.1 (u t x) hR hHull ht .right).trans (wordRadius_ge w R)
      have hM {p : ℝ} (hp : 8*R+4*B+2 < p) : |p*(M p t x-base)| ≤ K :=
        uniform_force_mean hg.1 (u t x) q w b (W t x) (e t x) hR hHull hB' hL hR'
          (fun j i => wordRadius_mark hg.1 (u t x) hw hR hHull ht j i) he' hp
      have hQ := uniform_green_mixed_at hg.1 (u t x) hR hHull hs' (show 8*R+4*‖z‖+2 < r n by linarith [hr n])
      have hYb : |Y t x| ≤ forceMeanBound q w b E := by
        rw [hy t]
        exact high_mean_bound_at hg.1 q w b (u t x) (W t x) (e t x) hR hHull (by linarith) he'
      rw [he n t,sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg,abs_mul]
      exact add_le_add (mul_le_mul (hM (hr' n)) hYb (abs_nonneg _) hK) hQ
    · intro t
      have h1 := ((actual_force_readout hg.1 q w b (u t x) (W t x) (e t x)).comp hrlim).mul_const (Y t x)
      have hsurv := high_survives_at hg.1 hR (hg.2 t).2.1 hs' le_rfl (mem_closedBall_self zero_le_one)
      have h2 := (actual_green_mixed_limit_at hg.1 (u t x) hsurv).comp hrlim
      exact (h1.sub h2).congr fun n => (he n t).symm
  exact WangWu.exists_martingale_of_tendsto hN hdata


end IGBlueprint.Lib.N29_4
