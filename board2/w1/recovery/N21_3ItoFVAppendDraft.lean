import IGBlueprint.Lib.N21_3CrossTelescope
import IGBlueprint.Lib.N21_3SqMartLocalize

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N2_2Ito Semimart

theorem martingale_mul_initial_bdd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {M C : ℝ≥0 → Ω → ℝ}
    (hM : IsSqMart F P M C) {g : Ω → ℝ} (hg : StronglyMeasurable[F 0] g)
    {R : ℝ} (hb : ∀ x,|g x|≤R) : Martingale (fun t x=>g x*M t x) F P := by
  have hg2 : MemLp g 2 P := MemLp.of_bound (hg.mono (F.le 0)).aestronglyMeasurable R (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs] using hb x)
  have hi (t : ℝ≥0) : Integrable (fun x=>g x*M t x) P := hg2.integrable_mul (hM.memLp t)
  refine martingale_iff_setIntegral_eq.2 ⟨fun t=>(hg.mono (F.mono (zero_le : (0:ℝ≥0) ≤ t))).mul (hM.mart.1 t),hi,?_⟩
  intro s t hst A hA
  have hh := setIntegral_mul_martingale_incr hM hst hA (hg.mono (F.mono (zero_le : (0:ℝ≥0) ≤ s))) hg2
  simp only [mul_sub] at hh
  rw [integral_sub (hi t).restrict (hi s).restrict,sub_eq_zero] at hh
  exact hh.symm

/-- Append adapted finite-variation coordinates with bounded, measurable
densities and bounded initial values to existing Itô data. -/
theorem ItoData_append_fv {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
    {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P F X M b a K)
    {g : κ → Ω → ℝ} {d : κ → ℝ → Ω → ℝ} {R : ℝ} (hR : 0≤R)
    (hg : ∀ j,StronglyMeasurable[F 0] (g j)) (hgb : ∀ j x,|g j x|≤R)
    (hdb : ∀ j u x,|d j u x|≤R) (hdm : ∀ j x,Measurable fun u=>d j u x)
    (had : ∀ j t,StronglyMeasurable[F t] (fun x=>g j x+∫ u in (0:ℝ)..t,d j u x)) :
    let N : ι ⊕ κ → ℝ≥0 → Ω → ℝ := Sum.elim M (fun j _=>g j)
    let D : ι ⊕ κ → ℝ → Ω → ℝ := Sum.elim b d
    let A : (ι ⊕ κ) → (ι ⊕ κ) → ℝ → Ω → ℝ := fun i j=>match i,j with
      | .inl i,.inl j=>a i j
      | _,_=>fun _ _=>0
    ItoData P F (fun t x=>Sum.elim (X t x) (fun j=>g j x+∫ u in (0:ℝ)..t,d j u x)) N D A (max K R) := by
  intro N D A
  have hKR : 0 ≤ max K R := (h.K_nonneg).trans (le_max_left _ _)
  have hgi (j : κ) : Integrable (g j) P := Integrable.of_bound ((hg j).mono (F.le 0)).aestronglyMeasurable R (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs] using hgb j x)
  refine ⟨hKR,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | inl i=>exact h.mart i
    | inr j=>exact martingale_const_fun F P (hg j) (hgi j)
  · intro i t x
    cases i with
    | inl i=>exact (h.bdd i t x).trans (le_max_left _ _)
    | inr j=>exact (hgb j x).trans (le_max_right _ _)
  · intro i x
    cases i with
    | inl i=>exact h.cont i x
    | inr j=>exact continuous_const
  · intro i j
    cases i <;> cases j
    · exact h.bracket _ _
    · simp only [N,A,Semimart.Ab,Sum.elim_inl,Sum.elim_inr,intervalIntegral.integral_zero,sub_zero]
      simpa only [mul_comm] using martingale_mul_initial_bdd (mode_isSqMart_of_ItoData h _) (hg _) (hgb _)
    · simp only [N,A,Semimart.Ab,Sum.elim_inl,Sum.elim_inr,intervalIntegral.integral_zero,sub_zero]
      exact martingale_mul_initial_bdd (mode_isSqMart_of_ItoData h _) (hg _) (hgb _)
    · simp only [N,A,Semimart.Ab,Sum.elim_inl,Sum.elim_inr,intervalIntegral.integral_zero,sub_zero]
      apply martingale_const_fun F P ((hg _).mul (hg _))
      exact Integrable.of_bound (((hg _).mul (hg _)).mono (F.le 0)).aestronglyMeasurable (R*R)
        (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul];gcongr <;> apply hgb)
  · intro i j u x
    cases i <;> cases j <;> first | exact (h.a_bdd _ _ u x).trans (le_max_left _ _) | simpa [A] using hKR
  · intro i u x
    cases i <;> first | exact h.a_nonneg _ u x | exact le_rfl
  · intro i j x
    cases i <;> cases j <;> first | exact h.a_meas _ _ x | exact measurable_const
  · intro i u x
    cases i <;> first | exact (h.b_bdd _ u x).trans (le_max_left _ _) | exact (hdb _ u x).trans (le_max_right _ _)
  · intro i x
    cases i <;> first | exact h.b_meas _ x | exact hdm _ x
  · intro t x
    funext i
    cases i with
    | inl i=>exact congrFun (h.eq t x) i
    | inr j=>rfl
  · intro t
    letI := F t
    apply Measurable.stronglyMeasurable
    apply measurable_pi_iff.2
    intro i
    cases i with
    | inl i=>exact ((continuous_apply i).comp_stronglyMeasurable (h.adapted t)).measurable
    | inr j=>exact (had j t).measurable

end IGBlueprint.Lib.N21_3
