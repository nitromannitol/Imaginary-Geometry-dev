import IGBlueprint.Lib.BankTest
import Mathlib.Topology.MetricSpace.Thickening

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- A zero interior limit at every point of the compact anchoring interval
forces the actual shrinking transverse unit-mass averages to vanish. -/
theorem bank_integral_tendsto_zero {o : Opening} (hv : o.valid) {f : ℂ → ℝ}
    (hlim : ∀ x ∈ tsupport (bumpIn o.interval), Tendsto f (𝓝[H] (x : ℂ)) (𝓝 0)) :
    Tendsto (fun n => ∫ z, f z * bankTest (hCap (2*o.R)) (bumpIn o.interval) n z)
      atTop (𝓝 0) := by
  let ψ := bumpIn o.interval
  obtain ⟨-, -, -,hψcs,-,hψnon,-⟩ := BankTest.bump_spec hv
  have hb := N26_6.bumpIn_spec
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K := Complex.ofReal '' tsupport ψ
  have hK : IsCompact K := hψcs.image Complex.continuous_ofReal
  let W := {z : ℂ | ∃ r > 0, ∀ w ∈ ball z r ∩ H, |f w| < ε/2}
  have hWo : IsOpen W := by
    apply isOpen_iff_mem_nhds.2
    intro z hz
    obtain ⟨r,hr,h⟩ := hz
    refine mem_of_superset (ball_mem_nhds z (show 0 < r/2 by positivity)) ?_
    intro w hw
    refine ⟨r/2,by positivity,fun v hv => ?_⟩
    refine h v ⟨?_,hv.2⟩
    have h1 := mem_ball.1 hw
    have h2 := mem_ball.1 hv.1
    exact mem_ball.2 ((dist_triangle v w z).trans_lt (by linarith))
  have hKW : K ⊆ W := by
    rintro z ⟨x,hx,rfl⟩
    have h := hlim x hx
    rw [Metric.tendsto_nhdsWithin_nhds] at h
    obtain ⟨r,hr,h⟩ := h (ε/2) (by positivity)
    exact ⟨r,hr,fun w hw => by simpa [Real.dist_eq] using h hw.2 hw.1⟩
  obtain ⟨r,hr,hrcov⟩ := hK.exists_thickening_subset_open hWo hKW
  have hp : Tendsto (fun n : ℕ => ((2 : ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hpow := hp.eventually (eventually_lt_nhds hr)
  have hevent := (BankTest.eventually_bankTest_eq_bankFun hv).and ((BankTest.eventually_mass_bankTest hv).and hpow)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hevent
  refine ⟨N,fun n hn => ?_⟩
  rcases hN n hn with ⟨he,hm,hsmall⟩
  let φ := bankTest (hCap (2*o.R)) ψ n
  have hφnon (z : ℂ) : 0 ≤ φ z := by
    change 0 ≤ (φ : ℂ → ℝ) z
    rw [he]
    unfold BankTest.bankFun
    exact mul_nonneg (mul_nonneg (hψnon _) (by positivity)) (hb.2.2.2.1 _)
  have hφsupp (z : ℂ) (hz : z ∈ tsupport φ) : |f z| < ε/2 := by
    have hz' : z ∈ tsupport (BankTest.bankFun ψ n) := by rwa [← he]
    obtain ⟨hre,him⟩ := BankTest.tsupport_bankFun ψ n hz'
    have hband := hb.2.2.1 him
    have hd : 0 < (2 : ℝ)^n := by positivity
    have hy : 0 < z.im := by
      exact pos_of_mul_pos_right (by linarith [hband.1]) hd.le
    have hy' : z.im ≤ ((2 : ℝ)^n)⁻¹ := by
      rw [← one_div,le_div_iff₀ hd]
      nlinarith [hband.2]
    have hdist : dist z (z.re : ℂ) = z.im := by
      rw [dist_eq_norm]
      have heq : z-(z.re : ℂ) = (z.im : ℂ)*Complex.I := Complex.ext (by simp) (by simp)
      rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,Complex.norm_I,mul_one]
    have hzW : z ∈ W := hrcov (mem_thickening_iff.2 ⟨z.re,⟨z.re,hre,rfl⟩,by rw [hdist]; exact hy'.trans_lt hsmall⟩)
    obtain ⟨δ,hδ,hf⟩ := hzW
    exact hf z ⟨mem_ball_self hδ,hy⟩
  have hint : Integrable (fun z => ε/2*φ z) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport |>.const_mul _
  have hbound : ∀ᵐ z ∂(volume : Measure ℂ), ‖f z*φ z‖ ≤ ε/2*φ z := Eventually.of_forall fun z => by
    by_cases h : z ∈ tsupport φ
    · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hφnon z)]
      exact mul_le_mul_of_nonneg_right (hφsupp z h).le (hφnon z)
    · rw [image_eq_zero_of_notMem_tsupport h,mul_zero,mul_zero,norm_zero]
  have h := norm_integral_le_of_norm_le hint hbound
  rw [integral_const_mul,show ∫ z, φ z = 1 from hm,mul_one] at h
  rw [dist_zero_right]
  exact h.trans_lt (by linarith)

end IGBlueprint.Lib.N29_1
