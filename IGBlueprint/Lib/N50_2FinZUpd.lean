import IGBlueprint.Lib.N50_2FinZSid

/-!
# Node 50.2, step `LastStep`: above and below a proper line

`up_iff`, `down_iff`: the turn of the line is one above the line and zero below. `side_lam`: the map `lam` keeps the sides of a line which has
a common end with another one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {x y : ℝ} {z w ζ ζ' : ℂ} {f h : ℝ → ℂ} {n m : ℤ}

theorem trn_near (hf : ProperLine f) (hd : ∀ t, 3 * ‖ζ - ζ'‖ ≤ ‖f t - ζ‖) (T : Trn f ζ n) : Trn f ζ' n := by
  obtain ⟨r, hr⟩ := eventually_atBot.1 ((re_bot hf ζ).and (re_bot hf ζ'))
  have h0 : ∀ t, f t - ζ ≠ 0 := fun t => by obtain ⟨θ, -, hA, -⟩ := T; exact (hA t).1
  refine T.move hf hf (OrderIso.refl (Ici r)) (fun t ht => ?_) (fun t ht => ?_) fun t => ?_
  · have := (hr t ht).1; rw [Complex.sub_re] at this; linarith
  · have := (hr t ht).2; rw [Complex.sub_re] at this; linarith
  · have e : (f t - ζ') / (f t - ζ) - 1 = (ζ - ζ') / (f t - ζ) := by have := h0 t; field_simp; ring
    show ‖(f t - ζ') / (f t - ζ) - 1‖ ≤ _
    rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 (h0 t))]
    linarith [hd t]

theorem isClosed_range (hf : ProperLine f) : IsClosed (range f) := by
  obtain ⟨h1, h2, -, h4, -⟩ := hf.sides
  rw [← isOpen_compl_iff, ← h4]; exact h1.union h2

theorem open_trn (hf : ProperLine f) (n : ℤ) : IsOpen {ζ | ζ ∉ range f ∧ Trn f ζ n} := by
  rw [Metric.isOpen_iff]
  rintro ζ ⟨h1, h2⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isClosed_range hf).isOpen_compl ζ h1
  refine ⟨ε / 3, by positivity, fun ζ' hζ' => ⟨hb (ball_subset_ball (by linarith) hζ'), trn_near hf (fun t => ?_) h2⟩⟩
  have h3 : ε ≤ ‖f t - ζ‖ := by
    by_contra h4; push Not at h4
    exact hb (mem_ball_iff_norm.2 h4) ⟨t, rfl⟩
  rw [mem_ball_iff_norm, norm_sub_rev] at hζ'
  linarith

theorem const_trn (hf : ProperLine f) {S : Set ℂ} (hS : IsPreconnected S) (hd : ∀ z ∈ S, z ∉ range f) (h0 : ζ ∈ S) (hT : Trn f ζ n) :
    ∀ z ∈ S, Trn f z n := by
  have h1 := open_trn hf n
  have h2 : IsOpen (⋃ (m : ℤ) (_ : m ≠ n), {ζ | ζ ∉ range f ∧ Trn f ζ m}) := isOpen_iUnion fun m => isOpen_iUnion fun _ => open_trn hf m
  intro z hz
  by_contra hn
  obtain ⟨w, hw, ⟨a1, a2⟩, a3⟩ := hS _ _ h1 h2 (fun x hx => by
    obtain ⟨m, hm⟩ := exists_trn hf (hd x hx)
    by_cases e : m = n
    · exact Or.inl ⟨hd x hx, e ▸ hm⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨m, e, hd x hx, hm⟩)) ⟨ζ, h0, hd ζ h0, hT⟩ ⟨z, hz, by
      obtain ⟨m, hm⟩ := exists_trn hf (hd z hz)
      exact mem_iUnion₂.2 ⟨m, fun e => hn (e ▸ hm), hd z hz, hm⟩⟩
  obtain ⟨m, hm, -, h4⟩ := mem_iUnion₂.1 a3
  exact hm (trn_unique h4 a2)

/-- A centre from which the upward half-line does not meet the line. -/
theorem trn_free (hf : ProperLine f) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hr : ∀ (t s : ℝ), 0 ≤ s → f t - ζ ≠ σ * s * Complex.I) : Trn f ζ (if σ = 1 then 1 else 0) := by
  have hp := Real.pi_pos
  have hs2 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs2' : (σ : ℂ) * σ = 1 := by exact_mod_cast hs2
  let N : ℝ → ℂ := fun t => (f t - ζ) * (σ * Complex.I)
  have hN : ∀ t, N t ∈ Complex.slitPlane := fun t => by
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    intro h
    obtain ⟨h1, h2⟩ := Complex.le_def.1 h
    refine hr t (-(N t).re) (by simpa using h1) ?_
    have e : N t = ((N t).re : ℂ) := Complex.ext rfl (by simpa using h2)
    have e2 : f t - ζ = N t * (-(σ * Complex.I)) := by
      show _ = (f t - ζ) * (σ * Complex.I) * (-(σ * Complex.I))
      linear_combination (f t - ζ) * Complex.I ^ 2 * hs2' + (f t - ζ) * Complex.I_sq
    rw [e2]; nth_rewrite 1 [e]; push_cast; ring
  have hNc : Continuous N := (hf.cont.sub continuous_const).mul continuous_const
  let c : ℝ := if σ = 1 then 3 * π / 2 else π / 2
  have hc : (σ * Complex.I) * cis c = 1 := by
    have e1 : cis (π / 2) = Complex.I := by unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I
    have e2 : cis (3 * π / 2) = -Complex.I := by
      have : (3 * π / 2 : ℝ) = π + π / 2 := by ring
      have e3 : cis π = -1 := by unfold cis; exact Complex.exp_pi_mul_I
      rw [this, cis_ad, e1, e3]; ring
    rcases hσ with rfl | rfl
    · simp only [c, ite_true, e2]; simp
    · simp only [c, show ¬ ((-1 : ℤ) = 1) by decide, ite_false, e1]; simp
  have hA : ∀ t, ArgOf ((N t).arg + c) (f t - ζ) := fun t => by
    have := arg_mul (arg_self (Complex.slitPlane_ne_zero (hN t))) (arg_cis c)
    have e : N t * cis c = f t - ζ := by
      show (f t - ζ) * (σ * Complex.I) * cis c = _
      rw [mul_assoc, hc, mul_one]
    rwa [e] at this
  have hm : ∀ t, (N t).arg ∈ Ioo (-π) π := fun t => ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 (hN t)).1⟩
  refine ⟨fun t => (N t).arg + c, (continuous_iff_continuousAt.2 fun t => (Complex.continuousAt_arg (hN t)).comp hNc.continuousAt).add
    continuous_const, hA, ?_, ?_⟩
  · filter_upwards [re_bot hf ζ] with t ht
    have h1 := hm t
    rcases hσ with rfl | rfl
    · have ec : c = 3 * π / 2 := by simp [c]
      have hA := hA t
      rw [ec] at hA ⊢
      by_cases h2 : (N t).arg + 3 * π / 2 < 2 * π
      · exact pin_neg hA ht ⟨by linarith [h1.1], h2⟩
      · have h3 := arg_re hA
        have h4 : 0 ≤ Real.cos ((N t).arg + 3 * π / 2) := by
          rw [← Real.cos_sub_two_pi]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [h1.2]⟩
        rw [h3] at ht
        exact absurd ht (not_lt.2 (mul_nonneg (norm_nonneg _) h4))
    · have ec : c = π / 2 := by simp [c]
      have hA := hA t
      rw [ec] at hA ⊢
      by_cases h2 : 0 < (N t).arg + π / 2
      · exact pin_neg hA ht ⟨h2, by linarith [h1.2]⟩
      · have h3 := arg_re hA
        have h4 : 0 ≤ Real.cos ((N t).arg + π / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [h1.1], by linarith⟩
        rw [h3] at ht
        exact absurd ht (not_lt.2 (mul_nonneg (norm_nonneg _) h4))
  · filter_upwards [re_top hf ζ] with t ht
    have h1 := hm t
    rcases hσ with rfl | rfl
    · have ec : c = 3 * π / 2 := by simp [c]
      have hA := hA t
      rw [ec] at hA ⊢
      refine pin_pos hA ht ⟨?_, by simp; linarith [h1.2]⟩
      by_contra h2
      simp at h2
      have h3 := arg_re hA
      have h4 : Real.cos ((N t).arg + 3 * π / 2) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [h1.1]) (by linarith)
      rw [h3] at ht
      exact absurd ht (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h4))
    · have ec : c = π / 2 := by simp [c]
      have hA := hA t
      rw [ec] at hA ⊢
      refine pin_pos hA ht ⟨by simp; linarith [h1.1], ?_⟩
      by_contra h2
      simp at h2
      have h3 := arg_re hA
      have h4 : Real.cos ((N t).arg + π / 2) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [h1.2])
      rw [h3] at ht
      exact absurd ht (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h4))

theorem trn_up (hf : ProperLine f) (h : ζ ∈ upSet f) : Trn f ζ 1 := by
  obtain ⟨hU, -, -, h4, hc, -, ⟨Y, hY⟩, -⟩ := hf.sides
  obtain ⟨B, hB⟩ := hf.exists_im_bound 0 0
  set y := max Y B with hy
  have h1 : Trn f (y * Complex.I) 1 := by
    have := trn_free (ζ := y * Complex.I) hf 1 (Or.inl rfl) fun t s hs e => by
      have e1 : f t = ((y + s : ℝ) : ℂ) * Complex.I := by rw [sub_eq_iff_eq_add] at e; rw [e]; push_cast; ring
      have h2 := hB t (by rw [e1]; simp)
      rw [e1] at h2
      simp at h2
      linarith [(abs_lt.1 h2).2, le_max_right Y B]
    simpa using this
  exact const_trn hf hc (fun z hz hr => by
    have : z ∈ (range f)ᶜ := h4 ▸ Or.inl hz
    exact this hr) (hY y (le_max_left _ _)) h1 ζ h

theorem trn_down (hf : ProperLine f) (h : ζ ∈ downSet f) : Trn f ζ 0 := by
  obtain ⟨-, hU, -, h4, -, hc, -, ⟨Y, hY⟩⟩ := hf.sides
  obtain ⟨B, hB⟩ := hf.exists_im_bound 0 0
  set y := min Y (-B) with hy
  have h1 : Trn f (y * Complex.I) 0 := by
    have := trn_free (ζ := y * Complex.I) hf (-1) (Or.inr rfl) fun t s hs e => by
      have e1 : f t = ((y - s : ℝ) : ℂ) * Complex.I := by rw [sub_eq_iff_eq_add] at e; rw [e]; push_cast; ring
      have h2 := hB t (by rw [e1]; simp)
      rw [e1] at h2
      simp at h2
      linarith [(abs_lt.1 h2).1, min_le_right Y (-B)]
    simpa using this
  exact const_trn hf hc (fun z hz hr => by
    have : z ∈ (range f)ᶜ := h4 ▸ Or.inr hz
    exact this hr) (hY y (min_le_left _ _)) h1 ζ h

theorem up_iff (hf : ProperLine f) (h : ζ ∉ range f) : ζ ∈ upSet f ↔ Trn f ζ 1 := by
  refine ⟨trn_up hf, fun h1 => ?_⟩
  have : ζ ∈ upSet f ∪ downSet f := hf.sides.2.2.2.1 ▸ h
  exact this.resolve_right fun h2 => absurd (trn_unique h1 (trn_down hf h2)) (by decide)

theorem down_iff (hf : ProperLine f) (h : ζ ∉ range f) : ζ ∈ downSet f ↔ Trn f ζ 0 := by
  refine ⟨trn_down hf, fun h1 => ?_⟩
  have : ζ ∈ upSet f ∪ downSet f := hf.sides.2.2.2.1 ▸ h
  exact this.resolve_left fun h2 => absurd (trn_unique h1 (trn_up hf h2)) (by decide)

end IGBlueprint.Lib.N50_2Fin.LastZ
