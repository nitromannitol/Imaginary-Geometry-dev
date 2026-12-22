import IGBlueprint.S10EndData
import IGBlueprint.Lib.N10_7FinCin

/-!
# Node 10.7: description of a side near a strip end

`n10_7`: the frozen statement, with no hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint

/-- **10.7.** Near a strip end a side is a boundary ray or one piece that a conditionally sampled chord
follows, up to an exponentially small probability. -/
theorem n10_7 (k : ℝ) (hk : ordinary k) (s : Side) (e : End) (u : Wall) (hu : u.valid) :
    ∃ (m : ℕ) (C c ε : ℝ), 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ v : Wall, v.valid → v.bottom = u.bottom →
      v.steps.map Prod.snd = u.steps.map Prod.snd →
      e.markFree v → ∀ M, Middle M → ∀ d : ℝ, 0 < d →
        let r : SideRun := ⟨k,s,v,M⟩
        ∃ (T : TailPlan) (P : Measure (HField × (Leg → Curve))),
          T.allowed r ∧ T.samples r e m P ∧
          P.real {p | ¬ T.success r e m d ε p} ≤ C * Real.exp (-c*d) := by
  obtain ⟨m, K, C, c, ε, hK, hC, hc, hε, H⟩ := core hk s e u.bottom (u.steps.map Prod.snd)
  refine ⟨m, C + Real.exp c, c / (2 * K), ε, by positivity, by positivity, hε,
    fun v hv hb hj hfree M hM d hd => ?_⟩
  have hr : Drn k s u.bottom (u.steps.map Prod.snd) (⟨k, s, v, M⟩ : SideRun) := ⟨rfl, rfl, hv, hM, hb, hj⟩
  rcases le_total (2 * K) d with h | h
  · obtain ⟨T, P, h1, h2, h3⟩ := H _ hr hfree (d / (2 * K)) ((one_le_div (by positivity)).2 h)
    refine ⟨T, P, h1, h2, ?_⟩
    have h4 := h3 d (le_of_eq (by field_simp))
    have h5 : -c * (d / (2 * K)) = -(c / (2 * K)) * d := by ring
    rw [h5] at h4
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h4).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le
  · obtain ⟨T, P, h1, h2, -⟩ := H _ hr hfree 1 le_rfl
    refine ⟨T, P, h1, h2, ?_⟩
    have := h2.1
    refine measureReal_le_one.trans ?_
    have h6 : (1 : ℝ) ≤ Real.exp c * Real.exp (-(c / (2 * K)) * d) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h7 : c / (2 * K) * d ≤ c := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h hc.le
      linarith
    exact h6.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_pos _).le)

end IGBlueprint.Lib.N10_7Fin
