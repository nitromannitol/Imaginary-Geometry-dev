import IGBlueprint.Lib.N21_1PairRadialWindow
import IGBlueprint.Lib.N21_1PairMarkedPositiveWidth

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Local strong continuation from a random initial marked state near
a fixed reference word, with a positive lower bound on the two-gap
width. The initial state is measurable in the shifted observing
filtration, and the equations start at its actual angles. -/
theorem exists_radial_warm_window {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0<q) {a : CircleWord} (hρ₀ : -2<a.atGap 0) (hρ₁ : -2<a.atGap (2*π))
    {i₀ i₁ : a.Idx} (hi₀ : a.gap i₀=0) (hi₁ : a.gap i₁=2*π)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω=0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    {z : Ω → MarkedPairState a.Idx} (hzm : Measurable[F 0] z)
    {ε : ℝ} (hε : 0<ε) (hεπ : ε<π)
    (hzSmall : ∀ ω,(z ω).1≤1/20 ∧ (z ω).2.1≤1/20)
    (hzMargin : ∀ ω i, ¬(a.gap i=0 ∨ a.gap i=2*π) →
      (z ω).2.2.2 i-(z ω).2.2.1 ∈ Icc (2*ε) (2*π-2*ε))
    (hzReg : ∀ ω i, a.gap i=0 ∨ a.gap i=2*π → (z ω).2.2.2 i=0)
    (hzOrd : ∀ ω, Monotone (fun i : a.Idx => (radialMarkedLift a (fun _ => z ω)).gap a i 0))
    (hzNonneg : ∀ ω, 0≤(z ω).1 ∧ 0≤(z ω).2.1)
    {m : ℝ} (hm : 0 < m) (hzWidth : ∀ ω, m ≤ (z ω).1+(z ω).2.1) :
        ∃ X : Ω → Radial, Measurable X ∧ Adapted F (fun t ω => (X ω).past t) ∧
          (∀ ω, (X ω).frozen a ∧ (X ω).W 0=(z ω).2.2.1 ∧
            ∀ n, (X ω).V n 0=markedLiftAngle a n (z ω)) ∧
          ∃ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) ∧
            ∀ᵐ ω ∂P, 0<τ ω ∧ τ ω≤1 ∧
              ∀ t≤τ ω, ((X ω).atCut a t).ordered ∧ ¬((X ω).atCut a t).killed ∧
                (∀ i : a.Idx, noCollisionTime ((X ω).gap a i) t ∧
                  (X ω).V i.val t=(X ω).V i.val 0+cotInt ((X ω).gap a i) t) ∧
                (X ω).W t=(X ω).W 0+Real.sqrt q*B t ω+q*μ*t-
                  (∑ i : a.Idx,a.ρ i*cotInt ((X ω).gap a i) t)/2 := by
  let δ := min (1/20:ℝ) (ε/2)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  obtain ⟨dr,hF,hG0,hG⟩ := exists_markedRadialDrifts a hε hεπ
  obtain ⟨R,hR,hRb,hReq,hRp⟩ := exists_extended_cot_remainder
  obtain ⟨V,hV⟩ := exists_marked_positive_width (μ := μ) hq hρ₀ hρ₁ hm hzm hzNonneg hzWidth
    hnull hB hBc hB₀ dr hR hRb hRp 1
  have hwindow (ω : Ω) (r : Radial) (t : ℝ≥0)
      (hb : ‖markedRadialState a i₀ i₁ r t-z ω‖≤δ) :
      (2*π-r.gap a i₁ t≤1/10 ∧ r.gap a i₀ t≤1/10) ∧
      ∀ i : a.Idx, ¬(a.gap i=0 ∨ a.gap i=2*π) → r.gap a i t∈Icc ε (2*π-ε) := by
    let v := markedRadialState a i₀ i₁ r t
    have hx : |v.1-(z ω).1|≤δ := (norm_prod_le_iff.1 hb).1
    have hy : |v.2.1-(z ω).2.1|≤δ := (norm_prod_le_iff.1 (norm_prod_le_iff.1 hb).2).1
    have hw : |v.2.2.1-(z ω).2.2.1|≤δ :=
      (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 hb).2).2).1
    have hδ' : δ≤1/20 := min_le_left _ _
    refine ⟨⟨?_,?_⟩,fun i hi => ?_⟩
    · change v.1≤1/10
      linarith [(abs_le.1 hx).2,(hzSmall ω).1]
    · change v.2.1≤1/10
      linarith [(abs_le.1 hy).2,(hzSmall ω).2]
    · have hvi : |v.2.2.2 i-(z ω).2.2.2 i|≤δ := by
        have hh : |v.2.2.2 i-(z ω).2.2.2 i|≤‖v.2.2.2-(z ω).2.2.2‖ := by
          simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (v.2.2.2-(z ω).2.2.2) i
        exact hh.trans (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 hb).2).2).2
      have he : r.gap a i t=v.2.2.2 i-v.2.2.1 := by simp [v,markedRadialState,hi,Radial.gap]
      rw [he]
      have hδ'' : δ≤ε/2 := min_le_right _ _
      exact ⟨by linarith [(abs_le.1 hvi).1,(abs_le.1 hw).2,(hzMargin ω i hi).1],
        by linarith [(abs_le.1 hvi).2,(abs_le.1 hw).1,(hzMargin ω i hi).2]⟩
  exact radial_window_of_marked hρ₀ hρ₁ hi₀ hi₁ hε hδ hReq hF hG0 hG
    hzm hwindow hzReg hzOrd V hV

end IGBlueprint.Lib.N21_1Pair
