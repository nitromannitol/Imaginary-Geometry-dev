import IGBlueprint.Lib.N22_1StoppedModeClock
import IGBlueprint.Lib.N22_1ExitRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3

/-- The entire bracket density of the three exterior modes is bounded
by the deterministic upper capacity of the exit window. -/
theorem absolute_density_bounds {Ω : Type} [MeasurableSpace Ω]
    {R : Ω→PlaneRay} {V : Window} (hV : 0∈points V)
    {B : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B) (s C : ℝ)
    {E : Set Ω} (hE : ∀ x∈E,R x∈planeCont ∧ (R x).stoppedAt V ∧
      (R x).admissibleTo ((R x).exitTime V) ∧ s≤(R x).exitTime V) :
    let T (x : Ω) := ((planeContinuous (R x)).exitTime V-s).toNNReal
    let d (u : ℝ) (x : Ω) : Fin 3→ℝ :=
      ![1,Real.exp (s+u)*Real.cos ((planeContinuous (R x)).U (s+u))*C,
        -Real.exp (s+u)*Real.sin ((planeContinuous (R x)).U (s+u))*C]
    let a (i j : Fin 3) (u : ℝ) (x : Ω) :=
      if x∈E ∧ u∈Icc 0 (T x:ℝ) then d u x i*d u x j else 0
    (∀ (i j : Fin 3) u x,|a i j u x|≤(max 1 (B*|C|))^2) ∧
      (∀ i u x,0≤a i i u x) ∧ (∀ i j x,Measurable (a i j · x)) := by
  intro T d a
  let L := max 1 (B*|C|)
  have hL : 0≤L := le_trans zero_le_one (le_max_left _ _)
  have hd (i : Fin 3) (u : ℝ) (x : Ω) (hx : x∈E ∧ u∈Icc 0 (T x:ℝ)) : |d u x i|≤L := by
    have he := hE x hx.1
    have hT : (T x:ℝ)=(R x).exitTime V-s := by
      change (((planeContinuous (R x)).exitTime V-s).toNNReal:ℝ)=_
      rw [planeContinuous,if_pos he.1,Real.coe_toNNReal _ (sub_nonneg.2 he.2.2.2)]
    have hu : s+u≤(R x).exitTime V := by linarith [hx.2.2]
    have hCap := (stopped_capacity_upper hV he.2.1 he.2.2.1 hB hVB).1
    have hExp : Real.exp (s+u)≤B := by rw [←Real.exp_log hB]; exact Real.exp_le_exp.mpr (hu.trans hCap)
    fin_cases i
    · change |(1:ℝ)|≤L
      rw [abs_one]
      exact le_max_left _ _
    · change |Real.exp (s+u)*Real.cos ((planeContinuous (R x)).U (s+u))*C|≤L
      rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right
        (by nlinarith [Real.abs_cos_le_one ((planeContinuous (R x)).U (s+u)),
          abs_nonneg (Real.cos ((planeContinuous (R x)).U (s+u))),Real.exp_pos (s+u)])
        (abs_nonneg C)).trans (show B*|C|≤L from le_max_right _ _)
    · change |-Real.exp (s+u)*Real.sin ((planeContinuous (R x)).U (s+u))*C|≤L
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right
        (by nlinarith [Real.abs_sin_le_one ((planeContinuous (R x)).U (s+u)),
          abs_nonneg (Real.sin ((planeContinuous (R x)).U (s+u))),Real.exp_pos (s+u)])
        (abs_nonneg C)).trans (show B*|C|≤L from le_max_right _ _)
  refine ⟨?_,?_,?_⟩
  · intro i j u x
    by_cases hx:x∈E ∧ u∈Icc 0 (T x:ℝ)
    · rw [show a i j u x=d u x i*d u x j from if_pos hx,abs_mul,pow_two]
      exact mul_le_mul (hd i u x hx) (hd j u x hx) (abs_nonneg _) hL
    · rw [show a i j u x=0 from if_neg hx,abs_zero]
      exact sq_nonneg _
  · intro i u x
    by_cases hx:x∈E ∧ u∈Icc 0 (T x:ℝ)
    · rw [show a i i u x=d u x i*d u x i from if_pos hx]
      exact mul_self_nonneg _
    · rw [show a i i u x=0 from if_neg hx]
  · intro i j x
    have hdc (i : Fin 3) : Continuous fun u : ℝ=>d u x i := by
      have hUc := (planeContinuous_cont (R x)).1.1
      fin_cases i <;> simp only [d,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
      all_goals fun_prop
    have hmem : MeasurableSet {u : ℝ | x∈E} := by
      by_cases hx:x∈E <;> simp [hx]
    exact Measurable.ite (hmem.inter measurableSet_Icc) ((hdc i).measurable.mul (hdc j).measurable) measurable_const

end IGBlueprint.Lib.N22_1
