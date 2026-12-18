import IGBlueprint.Lib.N29_1BankVariance

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint
open QuantumZipper (zeroGFFTestCov)

/-- The actual frozen sequence of bank tests has half-plane Dirichlet variance
tending to zero for every valid opening. -/
theorem bank_variance_tendsto_zero {o : Opening} (hv : o.valid) :
    Tendsto (fun n => zeroGFFTestCov QuantumZipper.H
      (bankTest (hCap (2*o.R)) (bumpIn o.interval) n)
      (bankTest (hCap (2*o.R)) (bumpIn o.interval) n)) atTop (𝓝 0) := by
  let ψ := bumpIn o.interval
  let b := bumpIn (Ioo (1/2 : ℝ) 1)
  obtain ⟨-, -,hψs,hψc,-,hψ0,hψint⟩ := BankTest.bump_spec hv
  have hb := N26_6.bumpIn_spec
  obtain ⟨M,hM⟩ := (hψc.isCompact_range hψs.continuous).isBounded.exists_norm_le
  have hMb (x : ℝ) : ψ x ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM _ (mem_range_self x))
  have hvar (n : ℕ) : 0 ≤ zeroGFFTestCov QuantumZipper.H (BankTest.bankFun ψ n) (BankTest.bankFun ψ n) ∧
      zeroGFFTestCov QuantumZipper.H (BankTest.bankFun ψ n) (BankTest.bankFun ψ n) ≤ 2*π*((2 : ℝ)^n)⁻¹*M := by
    let d := (2 : ℝ)^n
    let η := fun y => d*b (d*y)
    have hd : 0 < d := by dsimp [d]; positivity
    have hηc : Continuous η := continuous_const.mul (hb.1.continuous.comp (continuous_const.mul continuous_id))
    have hη0 (y : ℝ) : 0 ≤ η y := mul_nonneg hd.le (hb.2.2.2.1 _)
    have hηint : ∫ y, η y = 1 := by
      dsimp [η]
      rw [integral_const_mul,Measure.integral_comp_mul_left b,hb.2.2.2.2,abs_inv,abs_of_pos hd,smul_eq_mul,mul_one,mul_inv_cancel₀ hd.ne']
    have hηsupp (y : ℝ) (hy : η y ≠ 0) : 0 < y ∧ y ≤ d⁻¹ := by
      have hby : b (d*y) ≠ 0 := fun h => hy (by simp [η,h])
      have h := hb.2.2.1 (subset_tsupport _ (show d*y ∈ Function.support b from hby))
      refine ⟨?_,?_⟩
      · exact pos_of_mul_pos_right (by linarith [h.1]) hd.le
      · rw [← one_div,le_div_iff₀ hd]
        nlinarith [h.2]
    have he : (fun z : ℂ => ψ z.re*η z.im) = BankTest.bankFun ψ n := by
      funext z
      dsimp [η,d,BankTest.bankFun,b]
      ring
    have h := separated_bank_cov_le hψs.continuous hηc hψ0 hη0 hψint hηint hMb (inv_pos.2 hd) hηsupp
    rw [he] at h
    exact h
  have hlim : Tendsto (fun n : ℕ => 2*π*((2 : ℝ)^n)⁻¹*M) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    simpa using (h.const_mul (2*π)).mul_const M
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [BankTest.eventually_bankTest_eq_bankFun hv] with n hn
    rw [hn]
    exact (hvar n).1
  · filter_upwards [BankTest.eventually_bankTest_eq_bankFun hv] with n hn
    rw [hn]
    exact (hvar n).2

end IGBlueprint.Lib.N29_1
