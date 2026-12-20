import IGBlueprint.Lib.N21_1PairRadialRead
import IGBlueprint.Lib.N21_1PairCoincidence

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The prescribed double-corner word is recovered at time zero. -/
theorem twoWord_atCut_zero {q μ w l r : ℝ} {R : Radial} {B : Angle}
    (hs : R.solves q μ (twoWord w l r) B) (hB₀ : B 0 = 0) :
    R.atCut (twoWord w l r) 0 = twoWord w l r := by
  have h0 := V₀_eq hs (show (0:ℝ≥0∞) ≤ R.life from zero_le)
  have h1 := V₁_eq hs (show (0:ℝ≥0∞) ≤ R.life from zero_le)
  have hw := drive_value_eq hs (show (0:ℝ≥0∞) ≤ R.life from zero_le)
  simp [Cx,Cy,hB₀] at h0 h1 hw
  simp [Radial.atCut,twoWord,List.ofFn_succ,CircleWord.ρ,CircleWord.turns,h0,h1,hw]

/-- Both initial group weights exceed the continuation threshold, so the
double-corner word is not killed. -/
theorem twoWord_not_killed {w l r : ℝ} (hl : -2 < l) (hr : -2 < r) :
    ¬ (twoWord w l r).killed := by
  have hπ : (2*Real.pi:ℝ) ≠ 0 := by positivity
  unfold CircleWord.killed CircleWord.atGap
  rw [sum_twoWord,sum_twoWord]
  simp [twoWord,i₀,i₁,CircleWord.gap,CircleWord.v,CircleWord.offset,CircleWord.turns,CircleWord.ρ,
    hπ,Real.pi_ne_zero,hl.not_ge,hr.not_ge]

/-- A double-corner solution with admissible weights has a positive
lifetime on every sample satisfying the frozen equation and B(0)=0. -/
theorem twoWord_life_pos {q μ w l r : ℝ} {R : Radial} {B : Angle}
    (hs : R.solves q μ (twoWord w l r) B) (hB₀ : B 0 = 0) (hl : -2 < l) (hr : -2 < r) :
    0 < R.life := by
  by_contra h
  have he : R.life = 0 := le_antisymm (not_lt.1 h) zero_le
  have hk := (hs.2 0 (by simp)).2.1.2 (by simpa using he.symm)
  rw [twoWord_atCut_zero hs hB₀] at hk
  exact twoWord_not_killed hl hr hk

/-- The two gap and driver coordinates at a fixed time are read by
measurable projections of the frozen past. -/
theorem adapted_twoWord_state {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial}
    (hX : Adapted F (fun t ω => (X ω).past t)) :
    ∀ t, Measurable[F t] (fun ω => (gx (X ω) t,(gy (X ω) t,(X ω).W t))) := by
  intro t
  have hw : Measurable[F t] (fun ω => (X ω).W t) := by
    have h : Measurable[F t] (fun ω => (X ω).W (min t t)) := (measurable_pi_apply t).comp ((hX t).fst)
    simpa only [min_self] using h
  have hV (i : ℕ) : Measurable[F t] (fun ω => (X ω).V i t) := by
    have h : Measurable[F t] (fun ω => (X ω).V i (min t t)) := (measurable_pi_apply t).comp ((measurable_pi_apply i).comp ((hX t).snd.fst))
    simpa only [min_self] using h
  exact (hw.sub (hV 1)).prodMk (((hV 0).sub hw).prodMk hw)

/-- The finite cap of the original lifetime is a stopping time of the
filtration observing the frozen radial past. -/
theorem isStoppingTime_capped_radialLife {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} (hX : Adapted F (fun t ω => (X ω).past t))
    (T : ℝ≥0) : IsStoppingTime F (fun ω => ((min (T:ℝ≥0∞) (X ω).life).toNNReal : WithTop ℝ≥0)) := by
  intro t
  by_cases ht : T ≤ t
  · have he : {ω | (((min (T:ℝ≥0∞) (X ω).life).toNNReal):WithTop ℝ≥0) ≤ t} = Set.univ := by
      ext ω
      simp only [mem_setOf_eq,mem_univ,iff_true,WithTop.coe_le_coe]
      have hne : min (T:ℝ≥0∞) (X ω).life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
      rw [← ENNReal.coe_le_coe,ENNReal.coe_toNNReal hne]
      exact (min_le_left _ _).trans (ENNReal.coe_le_coe.2 ht)
    rw [he]; exact MeasurableSet.univ
  · have hT : t < T := lt_of_not_ge ht
    have he : {ω | (((min (T:ℝ≥0∞) (X ω).life).toNNReal):WithTop ℝ≥0) ≤ t} =
        {ω | (X ω).past t |>.2.2 ≤ (t:ℝ≥0∞)} := by
      ext ω
      simp only [mem_setOf_eq,WithTop.coe_le_coe]
      have hne : min (T:ℝ≥0∞) (X ω).life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
      rw [← ENNReal.coe_le_coe,ENNReal.coe_toNNReal hne,min_le_iff]
      have hnt : ¬ (T:ℝ≥0∞) ≤ t := by exact_mod_cast (not_le.2 hT)
      simp only [hnt,false_or,Radial.past]
      by_cases h : (X ω).life ≤ (t:ℝ≥0∞) <;> simp [h,ENNReal.coe_ne_top]
    rw [he]
    exact (hX t).snd.snd measurableSet_Iic

end IGBlueprint.Lib.N21_1Pair
