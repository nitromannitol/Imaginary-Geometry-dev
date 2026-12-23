import IGBlueprint.Lib.N55_1FinDefs

/-!
# Node 55.1: the assembly

`par_r`, `par_dim`, `par_ceil`: the parameters. `n55_1_of_steps`: the statement of the node from the steps and the law of the trace.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib

variable {K ρ μ : ℝ}

theorem dual_pos (hK : 4 < K) : 0 < dual K := div_pos (by norm_num) (by linarith)

theorem lam_dual (hK : 4 < K) : lam K = lam (dual K) * (4 / K) := by
  have h0 : 0 < K := by linarith
  have hs := Real.sqrt_pos.2 h0
  have h5 : Real.sqrt K ^ 2 = K := Real.sq_sqrt h0.le
  have h4 : Real.sqrt (dual K) = 4 / Real.sqrt K := by
    show Real.sqrt (16 / K) = _
    rw [Real.sqrt_div (by norm_num), show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  show π / Real.sqrt K = π / Real.sqrt (dual K) * (4 / K)
  rw [h4]
  field_simp
  exact h5.symm

theorem par_r (hK : 4 < K) : (counterSource K ρ μ).r = (ρ + 2) * lam K := by
  have h : 0 < lam (dual K) := div_pos Real.pi_pos (Real.sqrt_pos.2 (dual_pos hK))
  show ((ρ + 2) * lam K / lam (dual K) - 2 + 2) * lam (dual K) = _
  rw [sub_add_cancel, div_mul_cancel₀ _ h.ne']

theorem par_pos (hK : 4 < K) (hr : crit K < ρ) : 0 < ρ + 2 := by unfold crit at hr; linarith

theorem par_low (hK : 4 < K) (hr : crit K < ρ) : period (dual K) / 2 < (ρ + 2) * lam K := by
  rw [period_dual hK]
  exact mul_lt_mul_of_pos_right (by unfold crit at hr; linarith) (lam_pos hK)

theorem par_sector (hK : 4 < K) (hr : crit K < ρ) : (counterSource K ρ μ).sector K := by
  have h : 0 < lam (dual K) := div_pos Real.pi_pos (Real.sqrt_pos.2 (dual_pos hK))
  refine ⟨hK, rfl, ⟨dual_pos hK, ?_⟩, ?_⟩
  · show -2 < (ρ + 2) * lam K / lam (dual K) - 2
    have := div_pos (mul_pos (par_pos hK hr) (lam_pos hK)) h
    linarith
  · rw [par_r hK]; exact (par_low hK hr).le

/-- The dimension of the level. -/
theorem par_dim (hK : 4 < K) (ρ : ℝ) (j : ℕ) :
    contactDimension (dual K) (((j : ℝ) - 1) * ((ρ + 2) * lam K) - period (dual K) / 2) = bankDimension K ρ j := by
  have h : 0 < lam (dual K) := div_pos Real.pi_pos (Real.sqrt_pos.2 (dual_pos hK))
  have h0 : K ≠ 0 := by linarith
  have e : (((j : ℝ) - 1) * ((ρ + 2) * lam K) - period (dual K) / 2) / lam (dual K) = (((j : ℝ) - 1) * (ρ + 2) - (K / 2 - 2)) * (4 / K) := by
    rw [period_dual hK, lam_dual hK, div_eq_iff h.ne']; ring
  unfold contactDimension bankDimension
  simp only
  rw [e]
  unfold dual
  field_simp
  ring

/-- The number of levels. -/
theorem par_ceil (hK : 4 < K) (hr : crit K < ρ) :
    bankJ K ρ = ⌈(2 * lam K + period (dual K) / 2) / ((ρ + 2) * lam K)⌉₊ := by
  have h1 := lam_pos hK
  have h2 := par_pos hK hr
  unfold bankJ
  congr 1
  rw [period_dual hK]
  field_simp
  ring

/-- Below the last level the walls are closer than the threshold, and only there. -/
theorem lt_J_iff (hK : 4 < K) (hr : crit K < ρ) (j : ℕ) :
    j < bankJ K ρ ↔ (j : ℝ) * ((ρ + 2) * lam K) - period (dual K) / 2 < 2 * lp (dual K) := by
  have h1 := mul_pos (par_pos hK hr) (lam_pos hK)
  rw [par_ceil hK hr, Nat.lt_ceil, lt_div_iff₀ h1, lp_dual, sub_lt_iff_lt_add]

/-- **The assembly.** -/
theorem n55_1_of_steps (s3 : ViewStep) (s4 : ContactStep) (s5 : MissStep) (s6 : CountStep) (s7 : MoveStep) (h : TraceLaw) :
    Shared55_1 := by
  intro K ρ μ hK hr
  set p := counterSource K ρ μ with hpd
  have hp : p.sector K := par_sector hK hr
  have hpr : p.r = (ρ + 2) * lam K := par_r hK
  have hl := lam_pos hK
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hlow : period p.q / 2 < p.r := by rw [hpr]; exact par_low hK hr
  have eρ : p.r / lam K - 2 = ρ := by rw [hpr, mul_div_cancel_right₀ _ hl.ne']; ring
  have eμ : -p.b / Real.sqrt K = μ := by
    show -(-μ * Real.sqrt K) / Real.sqrt K = μ
    rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hs.ne']
  have hall : ∀ᵐ x ∂wpField p.r, bankLevels K ρ p x.rep ∧ (Pj K p x.rep).maxVisits (({pt 0, pole} : Region)ᶜ) (counterMax K ρ) := by
    filter_upwards [s3 K p hp, s4 K p hp hlow, s5 K p hp hlow (h K p hp)] with x a1 a2 a3
    obtain ⟨⟨b1, b2, b3⟩, b4⟩ := s6 K ρ p _ _ _ hK hr rfl hpr a1.1 a2 a3
    refine ⟨⟨fun j h1 h2 => ⟨(b1 j h1 h2).1, (b1 j h1 h2).2, ?_⟩, b2, b3⟩, b4⟩
    rw [hpr]; exact par_dim hK ρ j
  have hplane : ∀ᵐ a ∂wpLaw K ρ μ, planeMultiplicity a (counterMax K ρ) := by
    have := s7 K p (counterMax K ρ) hp (h K p hp) (hall.mono fun x hx => hx.2)
    rwa [eρ, eμ] at this
  refine ⟨hp, eρ, ?_, ?_, hall.mono fun x hx => hx.1, hplane, ?_⟩
  · exact eμ
  · show bankJ K ρ = ⌈(2 * lam K + period p.q / 2) / p.r⌉₊
    rw [hpr]; exact par_ceil hK hr
  · exact (N38_6Fin.n38_6 K ρ μ _ hK hr hplane).1

end IGBlueprint.Lib.N55_1Fin
