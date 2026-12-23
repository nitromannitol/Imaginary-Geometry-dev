import IGBlueprint.Lib.N11_1FinFinA

/-! # Node 79.1: the reference line as the lift of the radial tip

The line of the radial reference is the radial tip read back in the strip of the cut, up to its first visit
of the level `x`. This file has the three steps which do not use the geometry of the chart: the continuous
lift of a measurable family of paths is measurable; a path in the closed upper half plane which starts left
of the level and goes to infinity has a first visit of the level while it stays in the domain of the inverse
chart; and the curve of the path up to that visit is a simple curve from the start point, stopped at its
first visit of the level. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Lift

open IGBlueprint IGBlueprint.Lib.N11_1FinFin

local notation "I₁" => unitInterval

/-- **The continuous lift of a measurable family of paths is measurable.** -/
theorem aemeasurable_lift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℂ}
    (hX : ∀ t, Measurable (X t)) {L : Ω → ℝ≥0 → ℂ} {c : Ω → ℂ} (hc : Measurable c)
    (h : ∀ᵐ ω ∂P, Continuous (L ω) ∧ (∀ t, Complex.exp (Complex.I * L ω t) = X t ω) ∧ L ω 0 = c ω) (t : ℝ≥0) :
    AEMeasurable (fun ω => L ω t) P := by
  set s : ℕ → ℕ → ℝ≥0 := fun n k => t * (k : ℝ≥0) / ((n : ℝ≥0) + 1) with hs
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun n ω => c ω - Complex.I * ∑ k ∈ Finset.range (n + 1), Complex.log (X (s n (k + 1)) ω / X (s n k) ω))
    (fun n => (hc.sub (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      Complex.measurable_log.comp ((hX _).div (hX _))))).aemeasurable) ?_
  filter_upwards [h] with ω hω
  obtain ⟨hL, he, h0⟩ := hω
  refine tendsto_nhds_of_eventually_eq ?_
  have hu : UniformContinuousOn (L ω) (Icc 0 t) := isCompact_Icc.uniformContinuousOn_of_continuous hL.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hu 1 one_pos
  have hsmall : ∀ᶠ n : ℕ in atTop, (t : ℝ) / ((n : ℝ) + 1) < δ := by
    have : Tendsto (fun n : ℕ => (t : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((t : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at this
    exact (this.eventually_lt_const hδ).mono fun n hn => by rwa [mul_one_div] at hn
  filter_upwards [hsmall] with n hn
  have hmem : ∀ k ≤ n + 1, s n k ∈ Icc 0 t := by
    intro k hk
    refine ⟨zero_le, ?_⟩
    have hk' : (k : ℝ≥0) ≤ (n : ℝ≥0) + 1 := by exact_mod_cast hk
    calc t * (k : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ t * ((n : ℝ≥0) + 1) / ((n : ℝ≥0) + 1) := by gcongr
      _ = t := mul_div_cancel_right₀ t (by positivity)
  have hstep : ∀ k ∈ Finset.range (n + 1),
      Complex.log (X (s n (k + 1)) ω / X (s n k) ω) = Complex.I * L ω (s n (k + 1)) - Complex.I * L ω (s n k) := by
    intro k hk
    have hk1 : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 hk)
    have hdist : dist (s n (k + 1)) (s n k) < δ := by
      have e : (s n (k + 1) : ℝ) - (s n k : ℝ) = (t : ℝ) / ((n : ℝ) + 1) := by
        simp only [hs, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
          Nat.cast_add, Nat.cast_one]
        ring
      rw [NNReal.dist_eq, e, abs_of_nonneg (by positivity)]
      exact hn
    have hb := hd _ (hmem _ hk1) _ (hmem k (by omega)) hdist
    rw [dist_eq_norm] at hb
    have him : |(Complex.I * L ω (s n (k + 1)) - Complex.I * L ω (s n k)).im| < π := by
      refine lt_of_le_of_lt (Complex.abs_im_le_norm _) ?_
      rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]
      exact hb.trans (by linarith [Real.pi_gt_three])
    rw [← he, ← he, ← Complex.exp_sub, Complex.log_exp (abs_lt.1 him).1 (abs_lt.1 him).2.le]
  have hz : s n 0 = 0 := by simp [hs]
  have hl : s n (n + 1) = t := by
    simp only [hs, Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel_right₀ t (by positivity)
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun k => Complex.I * L ω (s n k)), hz, hl, h0, mul_sub,
    ← mul_assoc, ← mul_assoc, Complex.I_mul_I]
  ring

/-- **The first visit of the level.** `N` is the domain of the inverse chart `Φ` in the closed upper half plane,
open there left of the level; a path which starts left of the level and goes to infinity reaches the level
before it leaves `N`. -/
theorem first_hit {N : Set ℂ} {Φ : ℂ → ℂ} {x C : ℝ} (hN : IsClosed N) (hΦ : ContinuousOn Φ N)
    (hopen : ∀ z ∈ N, (Φ z).re < x → ∀ᶠ z' in 𝓝[{z : ℂ | 0 ≤ z.im}] z, z' ∈ N) (hC : ∀ z ∈ N, z.im ≤ C)
    {L : ℝ≥0 → ℂ} (hL : Continuous L) (him : ∀ t, 0 ≤ (L t).im) (h0 : L 0 ∈ N) (h0x : (Φ (L 0)).re < x)
    (hesc : Tendsto (fun t => (L t).im) atTop atTop) :
    ∃ τ : ℝ≥0, 0 < τ ∧ (∀ t ≤ τ, L t ∈ N) ∧ (Φ (L τ)).re = x ∧ ∀ t < τ, (Φ (L t)).re < x := by
  set S : Set ℝ≥0 := {t | ¬ (L t ∈ N ∧ (Φ (L t)).re < x)} with hS
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t0 ht0
    obtain ⟨h1, h2⟩ := not_not.1 ht0
    have hmaps : Tendsto L (𝓝 t0) (𝓝[{z : ℂ | 0 ≤ z.im}] (L t0)) :=
      tendsto_nhdsWithin_iff.2 ⟨hL.tendsto t0, Eventually.of_forall him⟩
    have hNt : ∀ᶠ t in 𝓝 t0, L t ∈ N := hmaps.eventually (hopen _ h1 h2)
    have hre : Tendsto (fun t => (Φ (L t)).re) (𝓝 t0) (𝓝 (Φ (L t0)).re) :=
      (Complex.continuous_re.tendsto _).comp
        ((hΦ _ h1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hL.tendsto t0, hNt⟩))
    filter_upwards [hNt, hre.eventually_lt_const h2] with t ha hb
    exact not_not.2 ⟨ha, hb⟩
  have hne : S.Nonempty := by
    obtain ⟨t, ht⟩ := (hesc.eventually_gt_atTop C).exists
    exact ⟨t, fun h => (hC _ h.1).not_gt ht⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hclosed.csInf_mem hne (OrderBot.bddBelow S)
  have hbefore : ∀ t < τ, L t ∈ N ∧ (Φ (L t)).re < x := fun t ht =>
    not_not.1 (notMem_of_lt_csInf ht (OrderBot.bddBelow S))
  have hpos : 0 < τ := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h] at hτS
    exact hτS ⟨h0, h0x⟩
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
  have hlim : Tendsto L (𝓝[<] τ) (𝓝 (L τ)) := (hL.tendsto τ).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[<] τ, L t ∈ N := eventually_mem_nhdsWithin.mono fun t ht => (hbefore t ht).1
  have hmem : L τ ∈ N := hN.mem_of_tendsto hlim hev
  refine ⟨τ, hpos, fun t ht => ?_, le_antisymm ?_ ?_, fun t ht => (hbefore t ht).2⟩
  · rcases ht.lt_or_eq with h | h
    · exact (hbefore t h).1
    · exact h ▸ hmem
  · have hre : Tendsto (fun t => (Φ (L t)).re) (𝓝[<] τ) (𝓝 (Φ (L τ)).re) :=
      (Complex.continuous_re.tendsto _).comp ((hΦ _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hev⟩))
    exact le_of_tendsto hre (eventually_mem_nhdsWithin.mono fun t ht => (hbefore t ht).2.le)
  · exact le_of_not_gt fun h => hτS ⟨hmem, h⟩

/-- A curve of an injective path is simple and has the ends of the path. -/
theorem simple_ends {F : ℝ → Sph} (hF : ContinuousOn F I₁) (hi : InjOn F I₁) :
    (Curve.ofFun F).Simple ∧ (Curve.ofFun F).start = F 0 ∧ (Curve.ofFun F).finish = F 1 ∧
      (Curve.ofFun F).trace ⊆ F '' I₁ ∧
      ∀ A : Set Sph, (∀ s ∈ I₁, F s ∈ A → s = 1) → F 1 ∈ A → (Curve.ofFun F).firstTime A = 1 := by
  obtain ⟨φ, h1, h2, h3, h4, h4', h5, h6⟩ := clock_exists hF
  have a := h6 0 ⟨le_rfl, zero_le_one⟩
  have b := h6 1 ⟨zero_le_one, le_rfl⟩
  rw [h4] at a
  rw [h4'] at b
  refine ⟨fun t ht t' ht' e => ?_, a, b, ?_, fun A hA hA1 => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := h5 t ht
    obtain ⟨s', hs', rfl⟩ := h5 t' ht'
    rw [h6 s hs, h6 s' hs'] at e
    rw [hi hs hs' e]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := h5 t ht
    exact ⟨s, hs, (h6 s hs).symm⟩
  · have e : insert (1 : ℝ) {t ∈ I₁ | (Curve.ofFun F).run t ∈ A} = {1} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_insert _ _))
      rintro t (rfl | ⟨ht, hA'⟩)
      · exact rfl
      · obtain ⟨s, hs, rfl⟩ := h5 t ht
        rw [h6 s hs] at hA'
        rw [mem_singleton_iff, hA s hs hA', h4']
    rw [Curve.firstTime, e, csInf_singleton]

#print axioms aemeasurable_lift
#print axioms first_hit
#print axioms simple_ends

end IGBlueprint.Lib.N79_1Lift
