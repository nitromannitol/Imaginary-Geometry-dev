import IGBlueprint.Lib.N21_1PairMarkedLiftDrift

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- The redundant regular coordinates of endpoint labels stay zero
throughout the extended marked equation. -/
theorem markedLift_zero_regular {a : CircleWord} {q μ : ℝ}
    {V : ℝ≥0 → MarkedPairState a.Idx} (hV : Continuous V) {B : Angle} {T : ℝ≥0}
    {R : ℝ → ℝ} {dr : MarkedPairDrifts a.Idx}
    (h : MarkedPairPath q μ (a.atGap 0) (a.atGap (2*π)) R dr B V T)
    (hV0 : V 0=markedRadialStart a)
    (hG0 : ∀ v i, (a.gap i=0 ∨ a.gap i=2*π) → dr.marks v i=0)
    {t : ℝ≥0} (ht : t≤T) (i : a.Idx) (hi : a.gap i=0 ∨ a.gap i=2*π) :
    (V t).2.2.2 i=0 := by
  have hh := markedLift_mark_read hV h i ht
  have hI : (∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal) i)=0 := by
    calc
      _ = ∫ u in (0:ℝ)..t, (0:ℝ) := intervalIntegral.integral_congr (fun u _ => hG0 _ _ hi)
      _ = _ := by simp
  rw [hh,hV0,hI]
  simp [markedRadialStart,hi]

/-- Reconstruction from the marked double-contact equation gives all
the exact lifted radial force equations and the driver equation on the
local window. Every original turn offset and weight is retained. -/
theorem markedLift_equations {a : CircleWord} {q μ : ℝ}
    {V : ℝ≥0 → MarkedPairState a.Idx} (hV : Continuous V) {B : Angle} {T : ℝ≥0}
    {R : ℝ → ℝ} {dr : MarkedPairDrifts a.Idx}
    (h : MarkedPairPath q μ (a.atGap 0) (a.atGap (2*π)) R dr B V T)
    (hV0 : V 0=markedRadialStart a)
    (hR : ∀ x ∈ Ioc 0 (1/10:ℝ), 2/x+R x=Real.cot (x/2))
    {ε : ℝ}
    (hF : ∀ v, dr.driver v=-(∑ i : a.Idx, (a.ρ i/2)*dr.marks v i))
    (hG0 : ∀ v i, (a.gap i=0 ∨ a.gap i=2*π) → dr.marks v i=0)
    (hG : ∀ v i, ¬(a.gap i=0 ∨ a.gap i=2*π) →
      v.2.2.2 i-v.2.2.1 ∈ Icc ε (2*π-ε) → dr.marks v i=Real.cot ((v.2.2.2 i-v.2.2.1)/2))
    (hsmall : ∀ t ≤ T,(V t).1 ≤ 1/10 ∧ (V t).2.1 ≤ 1/10)
    (hint : ∀ i : a.Idx, ¬(a.gap i=0 ∨ a.gap i=2*π) → ∀ t ≤ T,
      (V t).2.2.2 i-(V t).2.2.1 ∈ Icc ε (2*π-ε))
    (t : ℝ≥0) (ht : t≤T) :
    (∀ i : a.Idx, (radialMarkedLift a V).V i.val t=a.v i+cotInt ((radialMarkedLift a V).gap a i) t) ∧
    (radialMarkedLift a V).W t=a.w+Real.sqrt q*B t+q*μ*t-
      (∑ i : a.Idx, a.ρ i*cotInt ((radialMarkedLift a V).gap a i) t)/2 := by
  let r := radialMarkedLift a V
  let l := a.atGap 0
  let p := a.atGap (2*π)
  let I := ∫ u in (0:ℝ)..t, 2/(V u.toNNReal).1+R (V u.toNNReal).1
  let J := ∫ u in (0:ℝ)..t, 2/(V u.toNNReal).2.1+R (V u.toNNReal).2.1
  let K := ∫ u in (0:ℝ)..t, dr.driver (V u.toNNReal)
  have hc₀ : ∀ i : a.Idx, a.gap i=0 → cotInt (r.gap a i) t=J :=
    (markedLift_cot_end h hR hsmall ht).1
  have hc₁ : ∀ i : a.Idx, a.gap i=2*π → cotInt (r.gap a i) t= -I :=
    (markedLift_cot_end h hR hsmall ht).2
  have hIntG (i : a.Idx) : (∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal) i)=
      if a.gap i=0 ∨ a.gap i=2*π then 0 else cotInt (r.gap a i) t :=
    markedLift_regular_integral hG0 hG hint i ht
  have hgi (i : a.Idx) : IntervalIntegrable (fun u : ℝ => dr.marks (V u.toNNReal) i) volume 0 t :=
    ((continuous_apply i).comp (dr.marks_lip.continuous.comp (hV.comp continuous_real_toNNReal))).intervalIntegrable _ _
  have hK : K=-(∑ i : a.Idx, if a.gap i=0 ∨ a.gap i=2*π then 0 else a.ρ i*cotInt (r.gap a i) t)/2 := by
    unfold K
    simp_rw [hF]
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_finset_sum (fun i _ => (hgi i).const_mul (a.ρ i/2))]
    simp_rw [intervalIntegral.integral_const_mul,hIntG]
    rw [neg_div,Finset.sum_div]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : a.gap i=0 ∨ a.gap i=2*π <;> simp [hi] <;> ring
  obtain ⟨hx,hy,hw,-⟩ := h.eq t ht
  change (V t).1=(V 0).1+Real.sqrt q*B t+q*μ*t+(1+p/2)*I-l/2*J+K at hx
  change (V t).2.1=(V 0).2.1-Real.sqrt q*B t-q*μ*t+(1+l/2)*J-p/2*I-K at hy
  change (V t).2.2.1=(V 0).2.2.1+Real.sqrt q*B t+q*μ*t+p/2*I-l/2*J+K at hw
  rw [hV0] at hx hy hw
  simp only [markedRadialStart,zero_add,zero_sub,neg_mul] at hx hy hw
  constructor
  · intro i
    by_cases hi : a.gap i=0
    · rw [hc₀ i hi]
      have hv : a.v i=a.w-a.offset i := by unfold CircleWord.gap at hi; linarith
      rw [hv]
      simp only [radialMarkedLift,markedLiftAngle,dif_pos i.isLt,hi,if_true]
      rw [hw,hy]
      ring
    · by_cases hj : a.gap i=2*π
      · have hπ : (2*π:ℝ) ≠ 0 := by positivity
        rw [hc₁ i hj]
        have hv : a.v i=a.w+2*π-a.offset i := by unfold CircleWord.gap at hj; linarith
        rw [hv]
        simp only [radialMarkedLift,markedLiftAngle,dif_pos i.isLt,hi,hj,hπ,if_false,if_true]
        rw [hw,hx]
        ring
      · have hh := markedLift_mark_read hV h i ht
        rw [hIntG i,hV0] at hh
        simp only [markedRadialStart,hi,hj,false_or,if_false] at hh
        have hRaw : r.V i.val t=(V t).2.2.2 i-a.offset i := by
          simp only [r,radialMarkedLift,markedLiftAngle,dif_pos i.isLt,hi,hj,if_false]
        change r.V i.val t=a.v i+cotInt (r.gap a i) t
        rw [hRaw,hh]
        ring
  · have hsum := markedLift_grouped_sum hc₀ hc₁
    change (V t).2.2.1=a.w+Real.sqrt q*B t+q*μ*t-_
    rw [hw,hsum,hK]
    dsimp [l,p]
    ring

end IGBlueprint.Lib.N21_1Pair
