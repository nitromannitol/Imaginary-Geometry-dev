import IGBlueprint.Lib.N21_1PairPositiveWidth

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- The straight segment from v to w, with the parameter cut off at one
for indices beyond the end of a subdivision. -/
def subdivisionState {E : Type*} [AddCommGroup E] [Module ℝ E] (N j : ℕ) (v w : E) : E :=
  let θ := min ((j:ℝ)/N) 1
  (1-θ) • v+θ • w

theorem subdivisionState_of_le {E : Type*} [AddCommGroup E] [Module ℝ E] {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) (v w : E) :
    subdivisionState N j v w = (1-(j:ℝ)/N) • v+((j:ℝ)/N) • w := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  simp [subdivisionState,min_eq_left ((div_le_one hN').2 (Nat.cast_le.2 hj))]

theorem subdivisionState_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} (v w : E) :
    subdivisionState N 0 v w = v := by simp [subdivisionState]

theorem subdivisionState_last {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} (hN : 0 < N) (v w : E) :
    subdivisionState N N v w = w := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [subdivisionState,hN']

theorem subdivisionState_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N j : ℕ} {v w : E} {A : ℝ}
    (hv : ‖v‖ ≤ A) (hw : ‖w‖ ≤ A) : ‖subdivisionState N j v w‖ ≤ A := by
  let θ := min ((j:ℝ)/N) 1
  have hθ₀ : 0 ≤ θ := le_min (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one
  have hθ₁ : θ ≤ 1 := min_le_right _ _
  change ‖(1-θ) • v+θ • w‖ ≤ A
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hθ₁),abs_of_nonneg hθ₀]
  have h₁ := mul_le_mul_of_nonneg_left hv (sub_nonneg.2 hθ₁)
  have h₂ := mul_le_mul_of_nonneg_left hw hθ₀
  nlinarith

theorem subdivisionState_nonneg_width {E : Type*} [AddCommGroup E] [Module ℝ E] {N j : ℕ} {v w : ℝ × (ℝ × E)} {m : ℝ}
    (hv : 0 ≤ v.1 ∧ 0 ≤ v.2.1) (hw : 0 ≤ w.1 ∧ 0 ≤ w.2.1)
    (hv' : m ≤ v.1+v.2.1) (hw' : m ≤ w.1+w.2.1) :
    0 ≤ (subdivisionState N j v w).1 ∧ 0 ≤ (subdivisionState N j v w).2.1 ∧
      m ≤ (subdivisionState N j v w).1+(subdivisionState N j v w).2.1 := by
  let θ := min ((j:ℝ)/N) 1
  have hθ₀ : 0 ≤ θ := le_min (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one
  have hθ₁ : θ ≤ 1 := min_le_right _ _
  change 0 ≤ (1-θ)*v.1+θ*w.1 ∧ 0 ≤ (1-θ)*v.2.1+θ*w.2.1 ∧
    m ≤ ((1-θ)*v.1+θ*w.1)+((1-θ)*v.2.1+θ*w.2.1)
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hθ₁) hv.1) (mul_nonneg hθ₀ hw.1),
    add_nonneg (mul_nonneg (sub_nonneg.2 hθ₁) hv.2) (mul_nonneg hθ₀ hw.2),?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hv' (sub_nonneg.2 hθ₁)
  have h₂ := mul_le_mul_of_nonneg_left hw' hθ₀
  nlinarith

theorem subdivisionState_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N j : ℕ} (hj : j < N) (v w : E) :
    ‖subdivisionState N j v w-subdivisionState N (j+1) v w‖ = ‖v-w‖/(N:ℝ) := by
  have hN : 0 < N := Nat.zero_lt_of_lt hj
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [subdivisionState_of_le hN hj.le,subdivisionState_of_le hN (Nat.succ_le_of_lt hj)]
  have he : ((1-(j:ℝ)/N) • v+((j:ℝ)/N) • w)-
      ((1-((j+1:ℕ):ℝ)/N) • v+(((j+1:ℕ):ℝ)/N) • w) =
      (1/(N:ℝ)) • (v-w) := by
    rw [show ((1-(j:ℝ)/N) • v+((j:ℝ)/N) • w)-
      ((1-((j+1:ℕ):ℝ)/N) • v+(((j+1:ℕ):ℝ)/N) • w) =
      ((1-(j:ℝ)/N) • v-(1-((j+1:ℕ):ℝ)/N) • v)+
        (((j:ℝ)/N) • w-(((j+1:ℕ):ℝ)/N) • w) by abel]
    rw [← sub_smul,← sub_smul,smul_sub]
    rw [show 1-(j:ℝ)/N-(1-((j+1:ℕ):ℝ)/N) = 1/(N:ℝ) by push_cast; ring,
      show (j:ℝ)/N-((j+1:ℕ):ℝ)/N = -(1/(N:ℝ)) by push_cast; ring,neg_smul,sub_eq_add_neg]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (one_div_nonneg.2 hN'.le)]
  ring

/-- Construct all the countably many subdivision paths on the same
filtered Brownian experiment with a common lower initial width. -/
theorem exists_extended_subdivision {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r m : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r) (hm : 0 < m)
    {z₀ z₁ : Ω → ℝ × (ℝ × ℝ)} (hzm₀ : Measurable[F 0] z₀) (hzm₁ : Measurable[F 0] z₁)
    (hz₀ : ∀ ω, 0 ≤ (z₀ ω).1 ∧ 0 ≤ (z₀ ω).2.1) (hz₁ : ∀ ω, 0 ≤ (z₁ ω).1 ∧ 0 ≤ (z₁ ω).2.1)
    (hw₀ : ∀ ω, m ≤ (z₀ ω).1+(z₀ ω).2.1) (hw₁ : ∀ ω, m ≤ (z₁ ω).1+(z₁ ω).2.1)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {R : ℝ → ℝ} (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRpos : ∀ x > 0, 1/x ≤ 2/x+R x) (T : ℝ≥0) (N : ℕ → ℕ) :
    ∃ U : ∀ n j, IterPaths F (fun ω => subdivisionState (N n) j (z₀ ω) (z₁ ω)),
    ∀ᵐ ω ∂P, ∀ n j, ExtendedPairPath q μ l r R (B · ω)
      (fun t => ((U n j).1 t ω).1) (fun t => ((U n j).1 t ω).2.1)
      (fun t => ((U n j).1 t ω).2.2) T := by
  have hExists (n j : ℕ) := exists_extended_positive_width (μ := μ) (l := l) (r := r) hq hl hr hm
    (z := fun ω => subdivisionState (N n) j (z₀ ω) (z₁ ω))
    (by
      let θ : ℝ := min ((j:ℝ)/(N n:ℝ)) 1
      change Measurable[F 0] (fun ω => (1-θ) • z₀ ω+θ • z₁ ω)
      exact ((measurable_const (a := 1-θ)).smul hzm₀).add ((measurable_const (a := θ)).smul hzm₁))
    (fun ω => ⟨(subdivisionState_nonneg_width (hz₀ ω) (hz₁ ω) (hw₀ ω) (hw₁ ω)).1,
      (subdivisionState_nonneg_width (hz₀ ω) (hz₁ ω) (hw₀ ω) (hw₁ ω)).2.1⟩)
    (fun ω => (subdivisionState_nonneg_width (hz₀ ω) (hz₁ ω) (hw₀ ω) (hw₁ ω)).2.2)
    hnull hB hBc hB₀ hR hRb hRpos T
  choose U hU using hExists
  exact ⟨U,ae_all_iff.2 fun n => ae_all_iff.2 fun j => hU n j⟩

end IGBlueprint.Lib.N21_1Pair
