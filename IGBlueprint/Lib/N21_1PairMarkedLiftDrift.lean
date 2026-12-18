import IGBlueprint.Lib.N21_1PairMarkedLiftBounds
import IGBlueprint.Lib.N21_1PairRadialMarkedRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The two singular primitives read from a marked path are exactly the
cotangent primitives of its endpoint groups in a local radial window. -/
theorem markedLift_cot_end {a : CircleWord} {q μ : ℝ}
    {V : ℝ≥0 → MarkedPairState a.Idx} {B : Angle} {T : ℝ≥0}
    {R : ℝ → ℝ} {dr : MarkedPairDrifts a.Idx}
    (h : MarkedPairPath q μ (a.atGap 0) (a.atGap (2*π)) R dr B V T)
    (hR : ∀ x ∈ Ioc 0 (1/10:ℝ), 2/x+R x=Real.cot (x/2))
    (hsmall : ∀ t ≤ T,(V t).1 ≤ 1/10 ∧ (V t).2.1 ≤ 1/10)
    {t : ℝ≥0} (ht : t ≤ T) :
    let I := ∫ u in (0:ℝ)..t, 2/(V u.toNNReal).1+R (V u.toNNReal).1
    let J := ∫ u in (0:ℝ)..t, 2/(V u.toNNReal).2.1+R (V u.toNNReal).2.1
    (∀ i : a.Idx, a.gap i=0 → cotInt ((radialMarkedLift a V).gap a i) t=J) ∧
    ∀ i : a.Idx, a.gap i=2*π → cotInt ((radialMarkedLift a V).gap a i) t= -I := by
  let I := ∫ u in (0:ℝ)..t, 2/(V u.toNNReal).1+R (V u.toNNReal).1
  let J := ∫ u in (0:ℝ)..t, 2/(V u.toNNReal).2.1+R (V u.toNNReal).2.1
  have hπ : (2*π:ℝ) ≠ 0 := by positivity
  have hpos := (ae_restrict_iff' measurableSet_Icc).1 ((h.restrict ht).pos)
  have hI : I=cotInt (fun s => (V s).1) t := by
    unfold I cotInt
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hpos] with u hu hm
    rw [uIoc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hm
    have hh := hu ⟨hm.1.le,hm.2⟩
    exact hR _ ⟨hh.1,(hsmall u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hm.2).trans ht)).1⟩
  have hJ : J=cotInt (fun s => (V s).2.1) t := by
    unfold J cotInt
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hpos] with u hu hm
    rw [uIoc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hm
    have hh := hu ⟨hm.1.le,hm.2⟩
    exact hR _ ⟨hh.2,(hsmall u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hm.2).trans ht)).2⟩
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · have he : (radialMarkedLift a V).gap a i=fun s => (V s).2.1 := by
      funext s; simp only [radialMarkedLift_gap,hi,if_true]
    rw [he,← hJ]
  · have he : (radialMarkedLift a V).gap a i=fun s => 2*π-(V s).1 := by
      funext s; simp only [radialMarkedLift_gap,hi,hπ,if_false,if_true]
    rw [he]
    change cotInt (fun s => 2*π-(V s).1) t= -I
    rw [hI]
    unfold cotInt
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u _
    exact cot_half_turn_sub _

/-- The regular mark primitives read exactly their cotangents, while
the two redundant coordinate families have zero regular drift. -/
theorem markedLift_regular_integral {a : CircleWord} {V : ℝ≥0 → MarkedPairState a.Idx}
    {dr : MarkedPairDrifts a.Idx} {ε : ℝ} {T : ℝ≥0}
    (hG0 : ∀ v i, (a.gap i=0 ∨ a.gap i=2*π) → dr.marks v i=0)
    (hG : ∀ v i, ¬(a.gap i=0 ∨ a.gap i=2*π) →
      v.2.2.2 i-v.2.2.1 ∈ Icc ε (2*π-ε) → dr.marks v i=Real.cot ((v.2.2.2 i-v.2.2.1)/2))
    (hint : ∀ i : a.Idx, ¬(a.gap i=0 ∨ a.gap i=2*π) → ∀ t ≤ T,
      (V t).2.2.2 i-(V t).2.2.1 ∈ Icc ε (2*π-ε))
    (i : a.Idx) {t : ℝ≥0} (ht : t≤T) :
    (∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal) i)=
      if a.gap i=0 ∨ a.gap i=2*π then 0 else cotInt ((radialMarkedLift a V).gap a i) t := by
  by_cases hi : a.gap i=0 ∨ a.gap i=2*π
  · simp only [hi,if_true]
    calc
      _ = ∫ u in (0:ℝ)..t, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u _; exact hG0 _ _ hi
      _ = _ := by simp
  · simp only [hi,if_false,cotInt]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
    simp only [radialMarkedLift_gap,(not_or.1 hi).1,(not_or.1 hi).2,if_false]
    exact hG _ _ hi (hint _ hi _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht))

/-- Each regular vector coordinate is its initial value plus the
integrated scalar velocity, including the redundant zero coordinates. -/
theorem markedLift_mark_read {a : CircleWord} {q μ : ℝ}
    {V : ℝ≥0 → MarkedPairState a.Idx} (hV : Continuous V) {B : Angle} {T : ℝ≥0}
    {R : ℝ → ℝ} {dr : MarkedPairDrifts a.Idx}
    (h : MarkedPairPath q μ (a.atGap 0) (a.atGap (2*π)) R dr B V T)
    (i : a.Idx) {t : ℝ≥0} (ht : t≤T) :
    (V t).2.2.2 i=(V 0).2.2.2 i+∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal) i := by
  have he := congrArg (fun v : a.Idx → ℝ => v i) (h.eq t ht).2.2.2
  have hi : IntervalIntegrable (fun u : ℝ => dr.marks (V u.toNNReal)) volume 0 t :=
    (dr.marks_lip.continuous.comp (hV.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : a.Idx => ℝ) i).intervalIntegral_comp_comm hi
  change (∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal) i)=(∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal)) i at hp
  change (V t).2.2.2 i=(V 0).2.2.2 i+(∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal)) i at he
  rwa [hp]

/-- The total lifted cotangent force is the sum of the two grouped
endpoint contributions and the individually retained interior marks. -/
theorem markedLift_grouped_sum {a : CircleWord} {V : ℝ≥0 → MarkedPairState a.Idx} {t : ℝ≥0}
    {I J : ℝ}
    (h₀ : ∀ i : a.Idx, a.gap i=0 → cotInt ((radialMarkedLift a V).gap a i) t=J)
    (h₁ : ∀ i : a.Idx, a.gap i=2*π → cotInt ((radialMarkedLift a V).gap a i) t= -I) :
    (∑ i : a.Idx, a.ρ i*cotInt ((radialMarkedLift a V).gap a i) t) =
      a.atGap 0*J-a.atGap (2*π)*I+
      ∑ i : a.Idx, if a.gap i=0 ∨ a.gap i=2*π then 0 else a.ρ i*cotInt ((radialMarkedLift a V).gap a i) t := by
  classical
  have hπ : (2*π:ℝ) ≠ 0 := by positivity
  unfold CircleWord.atGap
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a.gap i=0
  · simp [hi,hπ,h₀ i hi]
  · by_cases hi' : a.gap i=2*π
    · simp [hi,hi',h₁ i hi']
    · simp [hi,hi']

end IGBlueprint.Lib.N21_1Pair
