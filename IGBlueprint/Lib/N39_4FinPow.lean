import IGBlueprint.Lib.N39_4FinEnt

/-!
# Node 39.4: the power bound

`entryStep : EntryStep`: the bound of `ent_core` with geometric radii between `ρ` and the distance of `z` from the boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib

/-- Geometric decay in the number of scales is a power of the smallest scale. -/
theorem pow_scale {q l R ρ c : ℝ} (hq : 0 < q) (hq1 : q < 1) (hρ : 0 < ρ) (hR : 0 < R) {n : ℕ}
    (hn : Real.log (R / ρ) / l - 1 - c ≤ n) : q ^ n ≤ Real.exp ((1 + c) * -Real.log q) * R⁻¹ ^ (-Real.log q / l) * ρ ^ (-Real.log q / l) := by
  have h1 := Real.log_neg hq hq1
  have e1 : q ^ n = Real.exp (n * Real.log q) := by rw [Real.exp_nat_mul, Real.exp_log hq]
  have e2 : R⁻¹ ^ (-Real.log q / l) * ρ ^ (-Real.log q / l) = Real.exp (Real.log (R / ρ) / l * Real.log q) := by
    rw [← Real.mul_rpow (inv_nonneg.2 hR.le) hρ.le, Real.rpow_def_of_pos (by positivity)]
    congr 1
    rw [show R⁻¹ * ρ = (R / ρ)⁻¹ by field_simp, Real.log_inv]
    ring
  rw [mul_assoc, e2, ← Real.exp_add, e1]
  refine Real.exp_le_exp.2 ?_
  nlinarith

theorem entryStep : EntryStep := by
  intro θ U hb hU z hz M
  obtain ⟨a, b, C₁, δ, C, q, ha, hab, hC₁, hδ, hC, hq, hq1, H⟩ := ent_core θ
  have ha0 : 0 < a := one_pos.trans ha
  have hb0 : 0 < b := ha0.trans hab
  have hΛ : 1 < b / a := (one_lt_div ha0).2 hab
  have hl : 0 < Real.log (b / a) := Real.log_pos hΛ
  have hne : (points U)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro h
    rw [h] at hb
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  set R := infDist z (points U)ᶜ with hR
  have hR0 : 0 < R := (U.isOpen.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hz
  have hRb : 0 < R / b := by positivity
  set p := -Real.log q / Real.log (b / a) with hp
  have hp0 : 0 < p := div_pos (neg_pos.2 (Real.log_neg hq hq1)) hl
  refine ⟨C * (Real.exp ((1 + C₁ * M / δ) * -Real.log q) * (R / b)⁻¹ ^ p), p, R / b, by positivity, hp0, hRb, fun x hx ρ hρ => ?_⟩
  have hxU : x ∉ points U := N39_1Thin.notMem_of_frontier hx
  have hzx : R ≤ ‖z - x‖ := by rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hxU
  have hratio : 1 < R / b / ρ := (one_lt_div hρ.1).2 hρ.2
  set N := ⌊Real.log (R / b / ρ) / Real.log (b / a)⌋₊ with hN
  have hNle : (N : ℝ) ≤ Real.log (R / b / ρ) / Real.log (b / a) := Nat.floor_le (div_nonneg (Real.log_nonneg hratio.le) hl.le)
  have hNge : Real.log (R / b / ρ) / Real.log (b / a) - 1 ≤ N := by linarith [Nat.lt_floor_add_one (Real.log (R / b / ρ) / Real.log (b / a))]
  have hpowN : (b / a) ^ N ≤ R / b / ρ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact (le_div_iff₀ hl).1 hNle
  let r : Fin N → ℝ := fun j => ρ * (b / a) ^ (j : ℕ)
  obtain ⟨N', h1, h2⟩ := H U hb hU z hz x M ρ N r (fun j => by
      have h3 : (b / a) ^ (j : ℕ) ≤ (b / a) ^ N := pow_le_pow_right₀ hΛ.le j.2.le
      have h4 : 1 ≤ (b / a) ^ (j : ℕ) := one_le_pow₀ hΛ.le
      have hρ0 := hρ.1
      refine ⟨by show 0 < ρ * _; positivity, le_mul_of_one_le_right hρ0.le h4, le_trans ?_ hzx⟩
      have h5 : ρ * (b / a) ^ (j : ℕ) ≤ R / b := by
        have := (h3.trans hpowN)
        rw [le_div_iff₀ hρ0] at this
        linarith
      calc ρ * (b / a) ^ (j : ℕ) * b ≤ R / b * b := mul_le_mul_of_nonneg_right h5 hb0.le
        _ = R := by field_simp)
    (fun i j hij => by
      have h3 : (b / a) ^ ((i : ℕ) + 1) ≤ (b / a) ^ (j : ℕ) := pow_le_pow_right₀ hΛ.le hij
      have hρ0 := hρ.1
      calc ρ * (b / a) ^ (i : ℕ) * b = ρ * (b / a) ^ ((i : ℕ) + 1) * a := by rw [pow_succ]; field_simp
        _ ≤ _ := by
          show _ ≤ ρ * (b / a) ^ (j : ℕ) * a
          gcongr)
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 := pow_scale (n := N') (c := C₁ * M / δ) hq hq1 hρ.1 hRb (by linarith)
  calc C * q ^ N' ≤ C * _ := mul_le_mul_of_nonneg_left h3 hC.le
    _ = _ := by ring

end IGBlueprint.Lib.N39_4Fin
