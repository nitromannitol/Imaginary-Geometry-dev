import MoT.S04L6C
import MoT.S04L6D

/-!
# 4.L6, part E: area and length are finite near the insertion

That the measures are Borel functions of the field is `S03A2M.choice_borel`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S04L6

open MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S03S2

variable {γ α : ℝ}

theorem qArea_off {U : Window} (γ : ℝ) (h : Fld U) : qArea γ h (points U)ᶜ = 0 := by
  unfold qArea
  split_ifs with H
  · exact H.choose_spec.1
  · rfl

theorem measurable_area {U : Window} (γ : ℝ) {B : Set ℂ} (mB : MeasurableSet B) : Measurable fun h : Fld U => qArea γ h B :=
  (Measure.measurable_coe mB).comp ((S03A2M.choice_borel γ).1 U).1

theorem measurable_len (γ : ℝ) {B : Set ℝ} (mB : MeasurableSet B) : Measurable fun h : HField => qLen γ h B := by
  have h := ((S03A2M.choice_borel γ).2 hWin {0}ᶜ flat_zero).1
  have e : (edgeLen γ {0}ᶜ : HField → Measure ℝ) = qLen γ := funext fun h => (qLen_edge γ h).symm
  rw [e] at h
  exact (Measure.measurable_coe mB).comp h

theorem ball_fin {M : Measure ℂ} (h0 : M {0} = 0)
    (h : ∀ S : Set ℂ, ∀ N : ℕ, S ⊆ (⋃ j : ℕ, bnd ℂ (-(j + 1))) ∪ ⋃ j ∈ Finset.range N, bnd ℂ (j : ℕ) → M S < ⊤) (R : ℝ) :
    M (Metric.ball 0 R) < ⊤ := by
  obtain ⟨N, hN⟩ := cover (E := ℂ) R
  refine (measure_mono (t := {0} ∪ (Metric.ball 0 R \ {0})) fun z hz => ?_).trans_lt ((measure_union_le _ _).trans_lt ?_)
  · by_cases h : z = 0
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  · rw [h0, zero_add]
    refine h _ N fun z hz => ?_
    rcases hN z hz.2 (mem_ball_zero_iff.1 hz.1) with ⟨j, hj⟩ | ⟨j, hj, hz⟩
    · exact Or.inl (mem_iUnion.2 ⟨j, hj⟩)
    · exact Or.inr (mem_biUnion hj hz)

/-- **Finiteness, area on `ℍ`.** -/
theorem finite_H (hγ : γ ∈ Ioo 0 2) (hα : α < Q γ) : ∀ᵐ h ∂modelH α, ∀ R : ℝ, qArea γ h (Metric.ball 0 R) < ⊤ := by
  have h0 := hγ.1
  obtain ⟨p, p0, p1, p2⟩ := small_order (lam := γ) (d := Q γ - α) (w := γ ^ 2) (m := min 1 (2 / γ ^ 2)) h0 (by linarith) (by positivity)
    (lt_min one_pos (by positivity))
  obtain ⟨⟨C, hC, h1⟩, h2⟩ := moment_H hγ hα p0 p1
  filter_upwards [ae_finite (fun x => measurable_area γ (measurableSet_bnd x)) p0 (p1.le.trans (min_le_left _ _)) p2 hC h1 h2] with h hh
  exact ball_fin (measure_mono_null (fun z hz h => half_nz h hz) (qArea_off γ h)) hh

/-- **Finiteness, area on `ℂ`.** -/
theorem finite_C (hγ : γ ∈ Ioo 0 2) (hα : α < Q γ) : ∀ᵐ h ∂modelC α, ∀ R : ℝ, planeArea γ h (Metric.ball 0 R) < ⊤ := by
  have h0 := hγ.1
  obtain ⟨p, p0, p1, p2⟩ := small_order (lam := γ) (d := Q γ - α) (w := γ ^ 2 / 2) (m := 1) h0 (by linarith) (by positivity) one_pos
  obtain ⟨⟨C, hC, h1⟩, h2⟩ := moment_C hγ hα p0 p1.le
  have p2' : -(p * γ * (Q γ - α)) + p ^ 2 * γ ^ 2 / 2 < 0 := by rw [mul_div_assoc]; exact p2
  filter_upwards [ae_finite (M := fun h : PlaneField => planeArea γ h)
    (fun x => (measurable_area γ (measurableSet_bnd x)).comp (Lib.N2_3R.measurable_restrictField le_top)) p0 p1.le p2' hC h1 h2] with h hh
  exact ball_fin (measure_mono_null (fun z hz h => (mem_deleted z).1 h hz) (qArea_off γ (restrictField deletedPlane h))) hh

/-- **Finiteness, length.** -/
theorem finite_L (hγ : γ ∈ Ioo 0 2) (hα : α < Q γ) : ∀ᵐ h ∂modelH α, ∀ (R : ℝ) (s : Side), bankLen γ h s (Ioc 0 R) < ⊤ := by
  have h0 := hγ.1
  obtain ⟨p, p0, p1, p2⟩ := small_order (lam := γ / 2) (d := Q γ - α) (w := (γ / 2) ^ 2) (m := 1) (by positivity) (by linarith)
    (by positivity) one_pos
  obtain ⟨⟨C, hC, h1⟩, h2⟩ := moment_L hγ hα p0 p1.le
  have h3 : ∀ s : Side, ∀ᵐ h ∂modelH α, ∀ S : Set ℝ, ∀ N : ℕ,
      S ⊆ (⋃ j : ℕ, side s (-(j + 1))) ∪ ⋃ j ∈ Finset.range N, side s j → qLen γ h S < ⊤ := fun s =>
    ae_finite (fun x => measurable_len γ (measurableSet_side s x)) p0 p1.le p2 hC (h1 s) (h2 s)
  filter_upwards [h3 .left, h3 .right] with h hl hr R s
  rw [bankLen_apply γ h s measurableSet_Ioc]
  obtain ⟨N, hN⟩ := cover (E := ℝ) (R + 1)
  have hh : ∀ S : Set ℝ, ∀ N : ℕ, S ⊆ (⋃ j : ℕ, side s (-(j + 1))) ∪ ⋃ j ∈ Finset.range N, side s j → qLen γ h S < ⊤ := by
    cases s <;> assumption
  refine hh _ N fun t ht => ?_
  have t0 : 0 < s.sign * t := ht.2
  have t1 : s.sign * t ≤ R := ht.1.2
  have e : ‖t‖ = s.sign * t := by rw [← sign_norm s, Real.norm_of_nonneg t0.le]
  have tz : t ≠ 0 := fun h => by rw [h, mul_zero] at t0; exact lt_irrefl _ t0
  have key : ∀ x : ℝ, t ∈ bnd ℝ x → t ∈ side s x := fun x hx => by
    have : ‖t‖ ∈ Icc (Real.exp x) (Real.exp (x + 1)) := hx
    rw [e] at this; exact ⟨this, t0⟩
  rcases hN t tz (by rw [e]; linarith) with ⟨j, hj⟩ | ⟨j, hj, hz⟩
  · exact Or.inl (mem_iUnion.2 ⟨j, key _ hj⟩)
  · exact Or.inr (mem_biUnion hj (key _ hz))

end MoT.S04L6
