import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Q007 §1: absolute continuity on the sequence space from a cylinder bound

Advisor answer 007 §1 ("the stopped law is absolutely continuous on the full sequence space, for
example by the uniform cylinder bound `e^{M/2} γ(E)^{1/2}` and monotone class"). The route
follows W2's board-only draft `N62_4CylinderAC` (handed off per lead PLAN 16:09 EST):
approximate a measurable set by a cylinder in `μ + ν`. The bound is taken in the form
`μ A ≤ C (t ν A + 1/t)` for every `t > 0`, which is what the arithmetic-geometric mean form of
the finite estimate gives directly (its optimum over `t` is the square-root bound).

* `ac_of_cylinder_bound`: such a uniform bound on measurable cylinders gives `μ ≪ ν`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace IGBlueprint.Lib.N62_4ChartLaw

/-- **A uniform cylinder bound gives absolute continuity** on the sequence space. -/
theorem ac_of_cylinder_bound {μ ν : Measure (ℕ → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ A ∈ measurableCylinders (fun _ : ℕ => ℝ), ∀ t : ℝ, 0 < t →
      μ.real A ≤ C * (t * ν.real A + 1 / t)) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun E hE hν => ?_
  by_contra hn
  have hδ : 0 < μ.real E :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm fun he => hn ((measureReal_eq_zero_iff).1 he))
  set δ := μ.real E with hδdef
  set t : ℝ := 4 * C / δ + 1 with htdef
  have ht : 0 < t := by positivity
  have hCt : C / t < δ / 4 := by
    rw [div_lt_iff₀ ht]
    have : δ / 4 * t = C + δ / 4 := by
      rw [htdef]
      field_simp
    linarith
  set ε : ℝ := min (δ / 2) (δ / (4 * (C + 1) * t)) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hcover : ∃ D : Set (Set (ℕ → ℝ)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ℕ => ℝ) ∧ (μ + ν) (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.2 (univ_mem_measurableCylinders _),
      by simp⟩
  obtain ⟨A, hA, hAε⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ + ν) isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hE
    (ENNReal.ofReal_pos.2 hε)
  have hsum : (μ + ν).real (A ∆ E) < ε := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hε.le]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hAε
  rw [measureReal_add_apply] at hsum
  have hmA : μ.real (A ∆ E) < ε := lt_of_le_of_lt (le_add_of_nonneg_right measureReal_nonneg) hsum
  have hnA : ν.real (A ∆ E) < ε := lt_of_le_of_lt (le_add_of_nonneg_left measureReal_nonneg) hsum
  have hνA : ν.real A ≤ ν.real (A ∆ E) := by
    calc ν.real A ≤ ν.real (E ∪ (A ∆ E)) := measureReal_mono (fun x hx => by
            by_cases he : x ∈ E
            · exact Or.inl he
            · exact Or.inr (Or.inl ⟨hx, he⟩))
      _ ≤ ν.real E + ν.real (A ∆ E) := measureReal_union_le _ _
      _ = ν.real (A ∆ E) := by simp [Measure.real, hν]
  have hmE : δ ≤ μ.real A + μ.real (A ∆ E) :=
    (measureReal_mono (show E ⊆ A ∪ (A ∆ E) from fun x hx => by
      by_cases hxa : x ∈ A
      · exact Or.inl hxa
      · exact Or.inr (Or.inr ⟨hx, hxa⟩))).trans (measureReal_union_le _ _)
  have hbound := h A hA t ht
  have hε1 : ε ≤ δ / 2 := min_le_left _ _
  have hε2 : ε ≤ δ / (4 * (C + 1) * t) := min_le_right _ _
  have hνA' : ν.real A < δ / (4 * (C + 1) * t) := (hνA.trans_lt hnA).trans_le hε2
  have hC1 : C * (t * ν.real A) ≤ δ / 4 := by
    have h1 : t * ν.real A ≤ δ / (4 * (C + 1)) := by
      have := mul_le_mul_of_nonneg_left hνA'.le ht.le
      calc t * ν.real A ≤ t * (δ / (4 * (C + 1) * t)) := this
        _ = δ / (4 * (C + 1)) := by field_simp
    calc C * (t * ν.real A) ≤ C * (δ / (4 * (C + 1))) := mul_le_mul_of_nonneg_left h1 hC
      _ ≤ δ / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hC2 : C * (1 / t) < δ / 4 := by rw [mul_one_div]; exact hCt
  have : μ.real A < δ / 2 := by
    calc μ.real A ≤ C * (t * ν.real A + 1 / t) := hbound
      _ = C * (t * ν.real A) + C * (1 / t) := by ring
      _ < δ / 4 + δ / 4 := by linarith
      _ = δ / 2 := by ring
  linarith

end IGBlueprint.Lib.N62_4ChartLaw
