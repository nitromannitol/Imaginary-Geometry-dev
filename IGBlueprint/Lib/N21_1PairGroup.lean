import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_1PairEq

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Equal initial cut gaps have exactly the same integrated cotangent
velocity throughout the lifetime. -/
theorem radial_cotInt_eq_of_same_gap {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) {i j : a.Idx} (hij : a.gap i = a.gap j)
    {t : ℝ≥0} (ht : (t:ℝ≥0∞) ≤ R.life) : cotInt (R.gap a i) t = cotInt (R.gap a j) t := by
  unfold cotInt
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
  have hu' := Real.toNNReal_le_iff_le_coe.2 hu.2
  change Real.cot (R.gap a i u.toNNReal/2) = Real.cot (R.gap a j u.toNNReal/2)
  rw [radial_same_gap_persist hs hij u.toNNReal ((ENNReal.coe_le_coe.2 hu').trans ht)]

/-- Summing the two contact groups reduces exactly to their total
weights. Every label whose starting gap is interior contributes its
own cotangent term. The cut endpoints are treated as distinct groups. -/
theorem radial_grouped_cotInt {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) {i₀ i₁ : a.Idx} (hi₀ : a.gap i₀ = 0) (hi₁ : a.gap i₁ = 2*π)
    {t : ℝ≥0} (ht : (t:ℝ≥0∞) ≤ R.life) :
    (∑ i : a.Idx, a.ρ i*cotInt (R.gap a i) t) =
      a.atGap 0*cotInt (R.gap a i₀) t+a.atGap (2*π)*cotInt (R.gap a i₁) t+
      ∑ i : a.Idx, if a.gap i = 0 ∨ a.gap i = 2*π then 0 else a.ρ i*cotInt (R.gap a i) t := by
  classical
  have hπ : (2*π:ℝ) ≠ 0 := by positivity
  unfold CircleWord.atGap
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a.gap i = 0
  · have he := radial_cotInt_eq_of_same_gap hs (hi.trans hi₀.symm) ht
    have hn : a.gap i ≠ 2*π := by rw [hi]; exact hπ.symm
    simp [hi,hn,he]
  · by_cases hi' : a.gap i = 2*π
    · have he := radial_cotInt_eq_of_same_gap hs (hi'.trans hi₁.symm) ht
      simp [hi,hi',he]
    · simp [hi,hi']

/-- The exact original-clock gap equations for the two initial contact
groups, with the remaining bounded-away-from-contact force terms
retained explicitly. The left group is represented below the driver
by subtracting a full turn. -/
theorem radial_grouped_equations {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) {i₀ i₁ : a.Idx} (hi₀ : a.gap i₀ = 0) (hi₁ : a.gap i₁ = 2*π)
    {t : ℝ≥0} (ht : (t:ℝ≥0∞) ≤ R.life) :
    let x (s : ℝ≥0) := 2*π-R.gap a i₁ s
    let y := R.gap a i₀
    let l := a.atGap 0
    let r := a.atGap (2*π)
    let I := cotInt x t
    let J := cotInt y t
    let H := -(∑ i : a.Idx, if a.gap i = 0 ∨ a.gap i = 2*π then 0 else a.ρ i*cotInt (R.gap a i) t)/2
    x t = Real.sqrt q*B t+q*μ*t+(1+r/2)*I-l/2*J+H ∧
    y t = -Real.sqrt q*B t-q*μ*t+(1+l/2)*J-r/2*I-H ∧
    R.W t = a.w+Real.sqrt q*B t+q*μ*t+r/2*I-l/2*J+H := by
  classical
  let x (s : ℝ≥0) := 2*π-R.gap a i₁ s
  let y := R.gap a i₀
  let l := a.atGap 0
  let r := a.atGap (2*π)
  let I := cotInt x t
  let J := cotInt y t
  let H := -(∑ i : a.Idx, if a.gap i = 0 ∨ a.gap i = 2*π then 0 else a.ρ i*cotInt (R.gap a i) t)/2
  have hI : cotInt (R.gap a i₁) t = -I := by
    unfold I cotInt x
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u _
    change Real.cot (R.gap a i₁ u.toNNReal/2) = -Real.cot ((2*π-R.gap a i₁ u.toNNReal)/2)
    rw [cot_half_turn_sub,neg_neg]
  have hV₀ := ((hs.2 t ht).2.2.1 i₀).2
  have hV₁ := ((hs.2 t ht).2.2.1 i₁).2
  have hw := (hs.2 t ht).2.2.2
  rw [radial_grouped_cotInt hs hi₀ hi₁ ht,hI] at hw
  have hw' : R.W t = a.w+Real.sqrt q*B t+q*μ*t+r/2*I-l/2*J+H := by
    rw [hw]
    dsimp [l,r,J,y,H]
    ring
  change R.V i₀.val t = a.v i₀+J at hV₀
  rw [hI] at hV₁
  change x t = Real.sqrt q*B t+q*μ*t+(1+r/2)*I-l/2*J+H ∧
    y t = -Real.sqrt q*B t-q*μ*t+(1+l/2)*J-r/2*I-H ∧
    R.W t = a.w+Real.sqrt q*B t+q*μ*t+r/2*I-l/2*J+H
  refine ⟨?_,?_,hw'⟩
  · unfold x Radial.gap
    rw [hV₁,hw']
    unfold CircleWord.gap at hi₁
    linarith
  · unfold y Radial.gap
    rw [hV₀,hw']
    unfold CircleWord.gap at hi₀
    linarith

end IGBlueprint.Lib.N21_1Pair
