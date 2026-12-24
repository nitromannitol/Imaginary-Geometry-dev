import IGBlueprint.Lib.N51_2FinEnD

/-!
# Node 51.2, the length–area estimate in the half-plane

`energy`: let `f` be a holomorphic injective map of the upper half-plane `H` into itself with `‖f‖ < 2 r` near the positive
axis (apart from one point), and let `G` be a random set which comes within `3 h |x|` of `x < 0` with probability at most
`C h ^ c`.  Then `G` comes near a point `ζ` (within `2 Im ζ`) with `‖f ζ‖ ≥ R` with probability at most `C' / log (R / r)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N51_2Fin

/-- The upper half-plane. -/
abbrev UH : Set ℂ := {z | 0 < z.im}

theorem zeta_mem {ξ : ℂ} (h : ξ ∈ Strip) : zeta ξ ∈ UH := by
  have e : ξ = pnt ξ.re ξ.im := rfl
  rw [e]
  show 0 < (zeta _).im
  rw [zeta_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)

theorem zeta_inj : InjOn zeta Strip := by
  intro ξ h ξ' h' he
  have h1 : Complex.exp (-ξ) = Complex.exp (-ξ') := neg_injective he
  have h2 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := -ξ) (y := -ξ') (by simpa using h.2)
    (by simpa using (neg_nonpos.2 h.1.le).trans Real.pi_pos.le) (by simpa using h'.2)
    (by simpa using (neg_nonpos.2 h'.1.le).trans Real.pi_pos.le) h1
  exact neg_injective h2

theorem zeta_surj {ζ : ℂ} (h : ζ ∈ UH) : ∃ ξ ∈ Strip, zeta ξ = ζ := by
  have h0 : (-ζ).im < 0 := by simpa using h
  have hne : -ζ ≠ 0 := fun h1 => by rw [h1] at h0; simp at h0
  refine ⟨-Complex.log (-ζ), ⟨?_, ?_⟩, ?_⟩
  · rw [Complex.neg_im, Complex.log_im]
    have := Complex.arg_neg_iff.2 h0
    linarith
  · rw [Complex.neg_im, Complex.log_im]
    have := Complex.neg_pi_lt_arg (-ζ)
    linarith
  · rw [zeta, neg_neg, Complex.exp_log hne, neg_neg]

theorem log_mem {w : ℂ} (h : w ∈ UH) : Complex.log w ∈ Strip := by
  have h1 : 0 ≤ w.arg := Complex.arg_nonneg_iff.2 (le_of_lt h)
  have hw : w.im ≠ 0 := ne_of_gt h
  refine ⟨?_, ?_⟩
  · rw [Complex.log_im]
    refine lt_of_le_of_ne h1 fun h2 => hw ?_
    exact (Complex.arg_eq_zero_iff.1 h2.symm).2
  · rw [Complex.log_im]
    refine lt_of_le_of_ne (Complex.arg_le_pi w) fun h2 => hw ?_
    exact (Complex.arg_eq_pi_iff.1 h2).2

theorem energy {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f UH) (hi : InjOn f UH) (hm : MapsTo f UH UH)
    {c C r R q : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hC : 0 < C) (hr : 0 < r)
    (hrR : Real.exp (2 * (Real.log 2 + 2 * Real.exp π)) * r < R)
    (hbd : ∀ x : ℝ, 0 < x → x ≠ q → ∀ᶠ z in 𝓝[UH] (x : ℂ), ‖f z‖ < 2 * r)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {G : Ω → Set ℂ}
    (hGm : ∀ z, Measurable fun ω => Metric.infDist z (G ω))
    (hGp : ∀ x : ℝ, x < 0 → ∀ h : ℝ, 0 < h →
      P {ω | Metric.infDist (x : ℂ) (G ω) ≤ 3 * h * |x|} ≤ ENNReal.ofReal (C * h ^ c)) :
    P {ω | ∃ ζ ∈ UH, R ≤ ‖f ζ‖ ∧ ∃ z ∈ G ω, ‖z - ζ‖ ≤ 2 * ζ.im} ≤
      ENNReal.ofReal (72 * π ^ 2 * C / c / Real.log (R / r)) := by
  have hπ := Real.pi_pos
  set Φ : ℂ → ℂ := fun ξ => Complex.log (f (zeta ξ)) with hΦ
  have hR : 0 < R := lt_trans (by positivity) hrR
  have hfz : ∀ ξ ∈ Strip, f (zeta ξ) ∈ UH := fun ξ hξ => hm (zeta_mem hξ)
  have hne : ∀ w ∈ UH, w ≠ 0 := fun w hw h => by
    have : (0 : ℝ) < w.im := hw
    rw [h] at this
    simp at this
  have hzd : Differentiable ℂ zeta := by
    unfold zeta
    fun_prop
  have hd' : DifferentiableOn ℂ Φ Strip := by
    intro ξ hξ
    have h1 : DifferentiableWithinAt ℂ (fun ξ => f (zeta ξ)) Strip ξ :=
      (hd _ (zeta_mem hξ)).comp ξ (hzd ξ).differentiableWithinAt fun _ h => zeta_mem h
    exact h1.clog (Or.inr (ne_of_gt (hfz ξ hξ)))
  have hi' : InjOn Φ Strip := by
    intro ξ h ξ' h' he
    have h1 := congrArg Complex.exp he
    simp only [hΦ] at h1
    rw [Complex.exp_log (hne _ (hfz _ h)), Complex.exp_log (hne _ (hfz _ h'))] at h1
    exact zeta_inj h h' (hi (zeta_mem h) (zeta_mem h') h1)
  have hm' : MapsTo Φ Strip Strip := fun ξ hξ => log_mem (hfz ξ hξ)
  set α := Real.log (2 * r) with hα
  set β := Real.log R - 2 * Real.exp π with hβ
  set L := Real.log (R / r) with hL
  have hLe : L = Real.log R - Real.log r := Real.log_div hR.ne' hr.ne'
  have hα' : α = Real.log 2 + Real.log r := Real.log_mul two_ne_zero hr.ne'
  have hL2 : 2 * (Real.log 2 + 2 * Real.exp π) < L := by
    rw [hL, Real.lt_log_iff_exp_lt (div_pos hR hr), lt_div_iff₀ hr]
    exact hrR
  have hab : L / 2 ≤ β - α := by
    rw [hα', hβ]
    linarith
  have hL0 : 0 < L := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := Real.exp_pos π
    linarith
  have hαβ : α < β := by linarith
  have h := energy_strip hd' hi' hm' (p := -Real.log q) hc0 hc1 hC hαβ (fun a ha => by
    have e1 : zeta (pnt a π) = ((Real.exp (-a) : ℝ) : ℂ) := by
      rw [zeta_pnt, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    have h1 : Real.exp (-a) ≠ q := fun h2 => ha (by rw [← h2, Real.log_exp, neg_neg])
    have h2 : Tendsto zeta (𝓝[Strip] (pnt a π)) (𝓝[UH] ((Real.exp (-a) : ℝ) : ℂ)) := by
      rw [← e1]
      exact tendsto_nhdsWithin_iff.2 ⟨(hzd.continuous.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun ξ hξ => zeta_mem hξ⟩
    filter_upwards [h2.eventually (hbd _ (Real.exp_pos _) h1), self_mem_nhdsWithin] with ξ h3 h4
    show (Complex.log (f (zeta ξ))).re < α
    rw [Complex.log_re]
    exact Real.log_lt_log (norm_pos_iff.2 (hne _ (hfz ξ h4))) h3) hGm hGp
  refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨ζ, hζ, h1, h2⟩
    obtain ⟨ξ, hξ, rfl⟩ := zeta_surj hζ
    refine ⟨ξ.re, ξ.im, hξ.1, hξ.2, ?_, h2⟩
    show β + 2 * Real.exp π ≤ (Complex.log (f (zeta ξ))).re
    rw [Complex.log_re, hβ, sub_add_cancel]
    exact Real.log_le_log hR h1
  · rw [div_div, div_le_div_iff₀ (by have : 0 < β - α := by linarith
                                     positivity) (by positivity)]
    have : c * L ≤ c * (2 * (β - α)) := mul_le_mul_of_nonneg_left (by linarith) hc0.le
    have h3 : 0 < 36 * π ^ 2 * C := by positivity
    nlinarith

end IGBlueprint.Lib.N51_2Fin
