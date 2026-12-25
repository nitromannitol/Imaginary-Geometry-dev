import Mathlib

/-!
# 3.J4, part C: push-forward of a measure, jointly measurable

`(m, s) ↦ (F s)_* m` need not be measurable on the space of all measures `m`. It becomes measurable after the change `fine`, which
keeps every measure that is finite near almost all of its points (`fine_eq`). The weight `wt m x = ∑ c_j (1 + m B_j)⁻¹ 1_{B_j}(x)`, for the
sets `B_j` of a countable basis, makes `m` finite; it is divided out again.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace MoT.S03J1

/-- The index set of a countable basis of the plane. -/
abbrev Bas : Type := ↥(countableBasis ℂ)

instance : Countable Bas := (countable_countableBasis ℂ).to_subtype

theorem exists_cf : ∃ c : Bas → ℝ≥0∞, (∀ j, 0 < c j) ∧ ∑' j, c j < 1 :=
  ENNReal.exists_pos_sum_of_countable' one_ne_zero Bas

/-- Positive coefficients with a finite sum. -/
def cf : Bas → ℝ≥0∞ := exists_cf.choose

theorem cf_pos (j : Bas) : 0 < cf j := exists_cf.choose_spec.1 j
theorem cf_sum : ∑' j, cf j < 1 := exists_cf.choose_spec.2

theorem bas_meas (j : Bas) : MeasurableSet (j : Set ℂ) := (isOpen_of_mem_countableBasis j.2).measurableSet

/-- The weight. -/
def wt (m : Measure ℂ) (x : ℂ) : ℝ≥0∞ := ∑' j : Bas, cf j * (1 + m j)⁻¹ * (j : Set ℂ).indicator 1 x

theorem wt_meas : Measurable fun p : Measure ℂ × ℂ => wt p.1 p.2 := by
  refine Measurable.tsum fun j => ?_
  refine ((((Measure.measurable_coe (bas_meas j)).const_add 1).inv.const_mul (cf j)).comp measurable_fst).mul ?_
  exact (measurable_one.indicator (bas_meas j)).comp measurable_snd

theorem wt_meas' (m : Measure ℂ) : Measurable (wt m) := by
  unfold wt
  exact Measurable.tsum fun j => (measurable_one.indicator (bas_meas j)).const_mul _

theorem wt_top (m : Measure ℂ) (x : ℂ) : wt m x ≠ ⊤ := by
  refine ne_top_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) (cf_sum.trans ENNReal.one_lt_top))
  calc cf j * (1 + m j)⁻¹ * (j : Set ℂ).indicator 1 x ≤ cf j * 1 * 1 := by
        gcongr
        · exact ENNReal.inv_le_one.2 le_self_add
        · exact indicator_le_self' (fun _ _ => zero_le) x
    _ = cf j := by rw [mul_one, mul_one]

theorem wt_ne {m : Measure ℂ} {x : ℂ} {V : Set ℂ} (hV : IsOpen V) (hx : x ∈ V) (hm : m V < ⊤) : wt m x ≠ 0 := by
  obtain ⟨B, hB, hxB, hBV⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open hx hV
  have hB' : m B ≠ ⊤ := ((measure_mono hBV).trans_lt hm).ne
  intro h0
  have h1 := ENNReal.tsum_eq_zero.1 h0 ⟨B, hB⟩
  rw [indicator_of_mem hxB, Pi.one_apply, mul_one] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact (cf_pos _).ne' h
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hB'⟩ (ENNReal.inv_eq_zero.1 h)

theorem lint_wt (m : Measure ℂ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(m.withDensity (wt m)) = ∑' j : Bas, cf j * (1 + m j)⁻¹ * ∫⁻ x, (j : Set ℂ).indicator f x ∂m := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (wt_meas' m) hf]
  have e : ∀ x, (wt m * f) x = ∑' j : Bas, cf j * (1 + m j)⁻¹ * (j : Set ℂ).indicator f x := fun x => by
    rw [Pi.mul_apply, wt, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun j => ?_
    rw [mul_assoc]
    congr 1
    by_cases h : x ∈ (j : Set ℂ)
    · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  simp only [e]
  rw [lintegral_tsum fun j => ((hf.indicator (bas_meas j)).const_mul _).aemeasurable]
  exact tsum_congr fun j => lintegral_const_mul _ (hf.indicator (bas_meas j))

/-- `m` with its weight: a finite kernel. -/
def wk : Kernel (Measure ℂ) ℂ where
  toFun m := m.withDensity (wt m)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 : Measurable (B.indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator hB
    have e : ∀ m : Measure ℂ, m.withDensity (wt m) B =
        ∑' j : Bas, cf j * (1 + m j)⁻¹ * ∫⁻ x, (j : Set ℂ).indicator (B.indicator 1) x ∂m := fun m => by
      rw [← lint_wt m h1, lintegral_indicator_one hB]
    simp only [e]
    refine Measurable.tsum fun j => ?_
    exact (((Measure.measurable_coe (bas_meas j)).const_add 1).inv.const_mul (cf j)).mul
      (Measure.measurable_lintegral (h1.indicator (bas_meas j)))

instance : IsFiniteKernel wk := by
  refine ⟨1, ENNReal.one_lt_top, fun m => ?_⟩
  have e : wk m univ = ∑' j : Bas, cf j * (1 + m j)⁻¹ * m j := by
    show m.withDensity (wt m) univ = _
    have h1 := lint_wt m (f := 1) measurable_one
    simp only [Pi.one_apply, lintegral_one] at h1
    rw [h1]
    exact tsum_congr fun j => by rw [lintegral_indicator_one (bas_meas j)]
  rw [e]
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) cf_sum.le
  rw [mul_assoc]
  refine mul_le_of_le_one_right' ?_
  rw [mul_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)

/-- `m`, made harmless: the weight is divided out again. -/
def fine (m : Measure ℂ) : Measure ℂ := (wk m).withDensity fun x => (wt m x)⁻¹

/-- A measure which is finite near almost all of its points is kept. -/
theorem fine_eq {m : Measure ℂ} (h : ∀ᵐ x ∂m, ∃ V, IsOpen V ∧ x ∈ V ∧ m V < ⊤) : fine m = m :=
  withDensity_inv_same (wt_meas' m) (h.mono fun _ ⟨_, hV, hx, hm⟩ => wt_ne hV hx hm) (ae_of_all _ (wt_top m))

/-- **Joint measurability of the push-forward.** -/
theorem push_meas {S : Type} [MeasurableSpace S] {F : S → ℂ → ℂ} (hF : Measurable fun p : S × ℂ => F p.1 p.2) :
    Measurable fun p : Measure ℂ × S => (fine p.1).map (F p.2) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  let G : (Measure ℂ × S) × ℂ → ℝ≥0∞ := fun q => (wt q.1.1 q.2)⁻¹ * B.indicator 1 (F q.1.2 q.2)
  have hG : Measurable G := by
    refine (wt_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inv.mul ?_
    exact (measurable_one.indicator hB).comp (hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h1 := Measurable.lintegral_kernel_prod_right' (κ := wk.comap Prod.fst (measurable_fst (α := Measure ℂ) (β := S))) hG
  suffices e : (fun p : Measure ℂ × S => (fine p.1).map (F p.2) B) =
      fun p => ∫⁻ x, G (p, x) ∂(wk.comap Prod.fst (measurable_fst (α := Measure ℂ) (β := S)) p) by rw [e]; exact h1
  funext p
  have hs : Measurable (F p.2) := hF.comp measurable_prodMk_left
  rw [Measure.map_apply hs hB, fine, withDensity_apply _ (hs hB), ← lintegral_indicator (hs hB), Kernel.comap_apply]
  refine lintegral_congr fun x => ?_
  show _ = (wt p.1 x)⁻¹ * B.indicator 1 (F p.2 x)
  by_cases h : F p.2 x ∈ B
  · rw [indicator_of_mem h, indicator_of_mem (show x ∈ F p.2 ⁻¹' B from h), Pi.one_apply, mul_one]
  · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ F p.2 ⁻¹' B from h), mul_zero]

end MoT.S03J1
