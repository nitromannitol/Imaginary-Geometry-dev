import IGBlueprint.Lib.N10_9MkFinDefs
import IGBlueprint.Lib.N10_9MkFinTop
import IGBlueprint.Lib.N10_9MkFinCin

/-!
# Node 10.9, step S1: node 10.7 for marks beyond an arbitrary position

`n10_7_marks`: the statement needed for 10.9; `marksStatement`: the same as the compiled Prop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_9MkFin

open IGBlueprint IGBlueprint.Lib.N10_7Fin

/-- **Node 10.7 for marks beyond an arbitrary position.** -/
theorem n10_7_marks (k : ℝ) (hk : ordinary k) (s : Side) (e : End) (u : Wall) (hu : u.valid)
    (c₀ : ℝ) (h₀ : 0 < c₀) : ∃ (m : ℕ) (C c ε : ℝ), 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ v : Wall, v.valid → v.bottom = u.bottom → v.steps.map Prod.snd = u.steps.map Prod.snd →
      (∀ i, if e = .bottom then c₀ ≤ v.pos i else v.pos i ≤ c₀⁻¹) → ∀ M, Middle M → ∀ d : ℝ, 0 < d →
        let r : SideRun := ⟨k,s,v,M⟩
        ∃ (T : TailPlan) (P : Measure (HField × (Leg → Curve))), T.allowed r ∧ T.samples r e m P ∧
          P.real {p | ¬ T.success r e m d ε p} ≤ C * Real.exp (-c*d) := by
  obtain ⟨m, K, C, c, ε, hK, hC, hc, hε, H⟩ := coreF
    (F₀ := fun w => ∀ m ∈ w.steps, if e = .bottom then c₀ ≤ m.1 else m.1 ≤ c₀⁻¹) hk s
    (state_le_at hk u.bottom (u.steps.map Prod.snd) e h₀)
  refine ⟨m, C + Real.exp c, c / (2 * K), ε, by positivity, by positivity, hε,
    fun v hv hb hj hpos M hM d hd => ?_⟩
  have hfree : ∀ m ∈ v.steps, if e = .bottom then c₀ ≤ m.1 else m.1 ≤ c₀⁻¹ := fun m hm => by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
    exact hpos i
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

theorem marksStatement : MarksStatement := n10_7_marks

end IGBlueprint.Lib.N10_9MkFin
