import IGBlueprint.Lib.N29_1BankIntegral

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- If every anchoring point has a relative upper half-plane neighborhood in a
set, the compact transverse bank tests eventually have their supports there. -/
theorem eventually_bank_support_subset {o : Opening} (hv : o.valid) {A : Set ℂ}
    (hA : ∀ x ∈ tsupport (bumpIn o.interval), A ∈ 𝓝[H] (x : ℂ)) :
    ∀ᶠ n in atTop, tsupport (bankTest (hCap (2*o.R)) (bumpIn o.interval) n) ⊆ A := by
  let ψ := bumpIn o.interval
  let K := Complex.ofReal '' tsupport ψ
  let W := {z : ℂ | ∃ r > 0, ball z r ∩ H ⊆ A}
  have hK : IsCompact K := (BankTest.bump_spec hv).2.2.2.1.image Complex.continuous_ofReal
  have hWo : IsOpen W := by
    apply isOpen_iff_mem_nhds.2
    intro z hz
    obtain ⟨r,hr,h⟩ := hz
    refine mem_of_superset (ball_mem_nhds z (show 0 < r/2 by positivity)) ?_
    intro w hw
    refine ⟨r/2,by positivity,fun v hv => h ⟨?_,hv.2⟩⟩
    exact mem_ball.2 ((dist_triangle v w z).trans_lt (by linarith [mem_ball.1 hv.1,mem_ball.1 hw]))
  have hKW : K ⊆ W := by
    rintro z ⟨x,hx,rfl⟩
    exact Metric.mem_nhdsWithin_iff.1 (hA x hx)
  obtain ⟨r,hr,hrcov⟩ := hK.exists_thickening_subset_open hWo hKW
  have hpower : Tendsto (fun n : ℕ => ((2 : ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [BankTest.eventually_bankTest_eq_bankFun hv,
    hpower.eventually (eventually_lt_nhds hr)] with n hn hsmall
  intro z hz
  change z ∈ tsupport ((bankTest (hCap (2*o.R)) ψ n : ℂ → ℝ)) at hz
  rw [hn] at hz
  obtain ⟨hre,him⟩ := BankTest.tsupport_bankFun ψ n hz
  have hband := N26_6.bumpIn_spec.2.2.1 him
  have hd : 0 < (2 : ℝ)^n := by positivity
  have hy : 0 < z.im := pos_of_mul_pos_right (by linarith [hband.1]) hd.le
  have hy' : z.im ≤ ((2 : ℝ)^n)⁻¹ := by
    rw [← one_div,le_div_iff₀ hd]
    nlinarith [hband.2]
  have hdist : dist z (z.re : ℂ) = z.im := by
    rw [dist_eq_norm,show z-(z.re : ℂ) = (z.im : ℂ)*Complex.I from Complex.ext (by simp) (by simp),
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,Complex.norm_I,mul_one]
  have hzW : z ∈ W := hrcov (mem_thickening_iff.2 ⟨z.re,⟨z.re,hre,rfl⟩,by rw [hdist]; exact hy'.trans_lt hsmall⟩)
  obtain ⟨δ,hδ,h⟩ := hzW
  exact h ⟨mem_ball_self hδ,hy⟩

end IGBlueprint.Lib.N29_1
