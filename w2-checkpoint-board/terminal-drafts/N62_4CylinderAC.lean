import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N62_4

/-- A uniform square-root bound on finite-coordinate cylinders extends to
absolute continuity on the full countable product. Approximate in the
sum of the two measures so the same cylinder works for both. -/
theorem ac_of_cylinder_bound {μ ν : Measure (ℕ → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C : ℝ} (hC : 0≤C)
    (h : ∀ A ∈ measurableCylinders (fun _ : ℕ => ℝ), μ.real A≤C*Real.sqrt (ν.real A)) : μ≪ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hν
  by_contra hn
  have hδ : 0<μ.real E := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm (fun he => hn ((measureReal_eq_zero_iff).1 he)))
  let δ := μ.real E
  let a := δ/(2*(C+1))
  have ha : 0<a := div_pos hδ (by positivity)
  let ε := min (δ/2) (a^2)
  have hε : 0<ε := lt_min (by positivity) (sq_pos_of_pos ha)
  have hcover : ∃ D : Set (Set (ℕ → ℝ)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ℕ => ℝ) ∧ (μ+ν) (⋃₀ D)ᶜ=0 := by
    refine ⟨{univ},Set.countable_singleton _,singleton_subset_iff.2 (univ_mem_measurableCylinders _),?_⟩
    simp
  obtain ⟨A,hA,hAε⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ+ν) isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hE
    (ENNReal.ofReal_pos.2 hε)
  have ht : (μ+ν).real (A ∆ E)<ε := by
    change ((μ+ν) (A ∆ E)).toReal<ε
    rw [←ENNReal.toReal_ofReal hε.le]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hAε
  rw [measureReal_add_apply] at ht
  have hmA : μ.real (A ∆ E)<ε := lt_of_le_of_lt (le_add_of_nonneg_right measureReal_nonneg) ht
  have hnA : ν.real (A ∆ E)<ε := lt_of_le_of_lt (le_add_of_nonneg_left measureReal_nonneg) ht
  have hνA : ν.real A ≤ ν.real (A ∆ E) := by
    calc ν.real A ≤ ν.real (E ∪ (A ∆ E)) := measureReal_mono (by
           intro x hx; by_cases he : x∈E; exact Or.inl he; exact Or.inr (Or.inl ⟨hx,he⟩))
      _ ≤ ν.real E+ν.real (A ∆ E) := measureReal_union_le _ _
      _ = ν.real (A ∆ E) := by simp [Measure.real,hν]
  have hsqrt : Real.sqrt (ν.real A)<a := (Real.sqrt_lt' ha).2
    ((hνA.trans_lt hnA).trans_le (min_le_right _ _))
  have hmE : δ≤μ.real A+μ.real (A ∆ E) :=
    (measureReal_mono (show E⊆A∪(A ∆ E) from by
      intro x hx; by_cases hxa : x∈A; exact Or.inl hxa; exact Or.inr (Or.inr ⟨hx,hxa⟩))).trans
      (measureReal_union_le _ _)
  have hA' := (h A hA).trans (mul_le_mul_of_nonneg_left hsqrt.le hC)
  have haeq : a*(2*(C+1))=δ := div_mul_cancel₀ _ (by positivity)
  have hlt := hmA.trans_le (min_le_left (δ/2) (a^2))
  nlinarith

end IGBlueprint.Lib.N62_4
