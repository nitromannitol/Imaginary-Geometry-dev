import IGBlueprint.Lib.N30_1FinKoebeReflect

/-!
A conformal map of the ring `exp (-m) < ‖z‖ < 1` into the punctured disk which tends to the unit
circle at the inner circle reflects across that circle and stays injective there. So two heights of
the inner edge of the strip at which the map has one limit differ by whole turns.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N79_1TipTurn

theorem same_turn {m : ℝ} (hm : 0 < m) {H : ℂ → ℂ}
    (hd : DifferentiableOn ℂ H {z : ℂ | Real.exp (-m) < ‖z‖ ∧ ‖z‖ < 1})
    (hinj : InjOn H {z : ℂ | Real.exp (-m) < ‖z‖ ∧ ‖z‖ < 1})
    (h0 : ∀ z : ℂ, Real.exp (-m) < ‖z‖ → ‖z‖ < 1 → H z ≠ 0)
    (h1 : ∀ z : ℂ, Real.exp (-m) < ‖z‖ → ‖z‖ < 1 → ‖H z‖ < 1)
    (hlim : ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, Real.exp (-m) < ‖z‖ → ‖z‖ < 1 → ‖z‖ < Real.exp (-m) + δ →
      1 - ε < ‖H z‖)
    {d d' : ℝ} {c : ℂ} (hc : c ≠ 0)
    (hd1 : Tendsto (fun w : ℂ => H (Complex.exp (w - (m : ℂ)))) (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] (d * Complex.I)) (𝓝 c))
    (hd2 : Tendsto (fun w : ℂ => H (Complex.exp (w - (m : ℂ)))) (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] (d' * Complex.I)) (𝓝 c)) :
    ∃ k : ℤ, d' = d + k * (2 * Real.pi) := by
  set q : ℝ := Real.exp m with hq
  have hq1 : 1 < q := Real.one_lt_exp_iff.2 hm
  have hq0 : 0 < q := Real.exp_pos m
  set e : ℂ := Complex.exp (-(m : ℂ)) with he
  have hen : ‖e‖ = Real.exp (-m) := by rw [he, Complex.norm_exp]; simp
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hring : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < q → Real.exp (-m) < ‖ζ * e‖ ∧ ‖ζ * e‖ < 1 := by
    intro ζ h1ζ hqζ
    rw [norm_mul, hen]
    refine ⟨?_, ?_⟩
    · exact lt_mul_of_one_lt_left (Real.exp_pos _) h1ζ
    · have := mul_lt_mul_of_pos_right hqζ (Real.exp_pos (-m))
      rwa [hq, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  have hopen : IsOpen {z : ℂ | Real.exp (-m) < ‖z‖ ∧ ‖z‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  set u : ℂ → ℂ := fun ζ => (H (ζ * e))⁻¹ with hu
  have hud : DifferentiableOn ℂ u (N30_1FinKoebe.Ann 1 q) := by
    intro ζ hζ
    have hz := hring ζ hζ.1 hζ.2
    have hH : DifferentiableAt ℂ H (ζ * e) := hd.differentiableAt (hopen.mem_nhds hz)
    have hc' : DifferentiableAt ℂ (fun y : ℂ => H (y * e)) ζ :=
      DifferentiableAt.comp (𝕜 := ℂ) (f := fun y : ℂ => y * e) ζ hH (by fun_prop)
    exact (hc'.inv (h0 _ hz.1 hz.2)).differentiableWithinAt
  have hui : InjOn u (N30_1FinKoebe.Ann 1 q) := by
    intro a ha b hb hab
    have h := hinj (hring a ha.1 ha.2) (hring b hb.1 hb.2) (inv_injective hab)
    exact mul_right_cancel₀ he0 h
  have hout : ∀ ζ ∈ N30_1FinKoebe.Ann 1 q, (1 : ℝ) < ‖u ζ - 0‖ := by
    intro ζ hζ
    have hz := hring ζ hζ.1 hζ.2
    rw [sub_zero, hu]
    simp only [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 (h0 _ hz.1 hz.2))).2 (h1 _ hz.1 hz.2)
  have hbd : ∀ ε > 0, ∃ s > 1, ∀ ζ ∈ N30_1FinKoebe.Ann 1 s, ‖u ζ - 0‖ < 1 + ε := by
    intro ε hε
    have hε1 : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    obtain ⟨δ, hδ, h⟩ := hlim (1 - (1 + ε)⁻¹) (by linarith)
    refine ⟨min q (1 + δ * q), lt_min hq1 (lt_add_of_pos_right _ (mul_pos hδ hq0)), fun ζ hζ => ?_⟩
    have hz := hring ζ hζ.1 (hζ.2.trans_le (min_le_left _ _))
    have hζδ : ‖ζ * e‖ < Real.exp (-m) + δ := by
      rw [norm_mul, hen]
      have h2 := mul_lt_mul_of_pos_right (hζ.2.trans_le (min_le_right _ _)) (Real.exp_pos (-m))
      have h3 : q * Real.exp (-m) = 1 := by rw [hq, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [add_mul, one_mul, mul_assoc, h3, mul_one] at h2
      exact h2
    have h4 := h _ hz.1 hz.2 hζδ
    rw [sub_sub_cancel] at h4
    have h5 : 0 < ‖H (ζ * e)‖ := norm_pos_iff.2 (h0 _ hz.1 hz.2)
    rw [sub_zero, hu]
    simp only [norm_inv]
    exact (inv_lt_comm₀ (by linarith) h5).1 h4
  obtain ⟨v, hvd, hvi, hvu, -⟩ :=
    N30_1FinKoebe.goalReflect q u 0 1 hq1 one_pos hud hui hout hbd
  have key : ∀ t : ℝ, Tendsto (fun w : ℂ => H (Complex.exp (w - (m : ℂ)))) (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] (t * Complex.I)) (𝓝 c) →
      v (Complex.exp (t * Complex.I)) = c⁻¹ ∧ Complex.exp (t * Complex.I) ∈ N30_1FinKoebe.Ann q⁻¹ q := by
    intro t ht
    have hn : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hmem : Complex.exp (t * Complex.I) ∈ N30_1FinKoebe.Ann q⁻¹ q := by
      refine ⟨?_, ?_⟩
      · rw [hn]; exact inv_lt_one_of_one_lt₀ hq1
      · rw [hn]; exact hq1
    refine ⟨?_, hmem⟩
    have hAo : IsOpen (N30_1FinKoebe.Ann q⁻¹ q) :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hvc : ContinuousAt v (Complex.exp (t * Complex.I)) :=
      (hvd.differentiableAt (hAo.mem_nhds hmem)).continuousAt
    have hne : (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] (t * Complex.I)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have : {w : ℂ | w.re ∈ Ioo 0 m} = Complex.re ⁻¹' Ioo 0 m := rfl
      rw [this, Complex.closure_preimage_re, closure_Ioo hm.ne]
      show ((t : ℂ) * Complex.I).re ∈ Icc 0 m
      simp [hm.le]
    have hl : Tendsto (fun w => v (Complex.exp w)) (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] (t * Complex.I))
        (𝓝 (v (Complex.exp (t * Complex.I)))) :=
      (hvc.tendsto.comp Complex.continuous_exp.continuousAt).mono_left nhdsWithin_le_nhds
    have hr : Tendsto (fun w => v (Complex.exp w)) (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] (t * Complex.I))
        (𝓝 c⁻¹) := by
      refine (ht.inv₀ hc).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hA : Complex.exp w ∈ N30_1FinKoebe.Ann 1 q := by
        refine ⟨?_, ?_⟩
        · rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hw.1
        · rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 hw.2
      rw [hvu hA, hu]
      show _ = (H (Complex.exp w * e))⁻¹
      rw [he, ← Complex.exp_add, ← sub_eq_add_neg]
    exact tendsto_nhds_unique hl hr
  obtain ⟨a1, a2⟩ := key d hd1
  obtain ⟨b1, b2⟩ := key d' hd2
  have heq := hvi b2 a2 (b1.trans a1.symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

end IGBlueprint.Lib.N79_1TipTurn
