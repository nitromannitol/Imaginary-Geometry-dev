import IGBlueprint.Lib.N79_1FobUnq

/-!
# Node 79.1, second line: `eq_of_same`

A function on the domain of a radial path which grows at most like the logarithm of the distance to the boundary, and has the boundary values of the survivor mean at all prime ends
but finitely many, is the survivor mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fob

open IGBlueprint IGBlueprint.Lib

variable {r : Radial} {t : ℝ≥0}

theorem H_ball_halfDisk {R x : ℝ} (hx : x ∈ Ioo (-R) R) : ∀ᶠ w in 𝓝[H] (x : ℂ), w ∈ halfDisk R := by
  have h : ball (0 : ℂ) R ∈ 𝓝 (x : ℂ) := isOpen_ball.mem_nhds (by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with w h1 h2 using ⟨h1, h2⟩

/-- The bound of the survivor mean in the chart of the circle. -/
theorem chart_grow {G : ℂ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hG : ∀ w ∈ D, |G w| ≤ B * (1 - Real.log (1 - ‖w‖))) (a : ℝ) {R : ℝ} (hR : R ≤ 1) :
    chartBound (G ∘ ech a) R := by
  intro u hu
  refine ⟨B * (1 + Real.log 2) + 1, by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity, fun z hz => ?_⟩
  have hy : 0 < z.im := hz.1
  have hy1 : z.im < 1 := ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans_lt ((mem_ball_zero_iff.1 hz.2).trans (hu.2.trans_le hR))
  have h1 : z.im / 2 ≤ 1 - ‖ech a z‖ := by
    rw [ech_norm]
    have h2 : Real.exp (-z.im) ≤ 1 / (1 + z.im) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp z.im])
    have h3 : 1 / (1 + z.im) ≤ 1 - z.im / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have h2 := Real.log_le_log (by linarith) h1
  rw [Real.log_div hy.ne' (by norm_num)] at h2
  have h3 : -Real.log z.im ≤ max 0 (-Real.log z.im) := le_max_right _ _
  have h4 : 0 ≤ max 0 (-Real.log z.im) := le_max_left _ _
  have h5 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine (hG _ (ech_mem hz.1)).trans ?_
  calc B * (1 - Real.log (1 - ‖ech a z‖)) ≤ B * ((1 + Real.log 2) * (1 + max 0 (-Real.log z.im))) := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        nlinarith [mul_nonneg h5 h4]
    _ ≤ _ := by nlinarith

theorem bound_sub {f g : ℂ → ℝ} {R : ℝ} (hf : chartBound f R) (hg : chartBound g R) : chartBound (fun z => f z - g z) R := by
  intro u hu
  obtain ⟨A, hA, h1⟩ := hf u hu
  obtain ⟨B, hB, h2⟩ := hg u hu
  refine ⟨A + B, by positivity, fun z hz => (abs_sub _ _).trans ?_⟩
  have := h1 z hz
  have := h2 z hz
  linarith [add_mul A B (1 + max 0 (-Real.log z.im))]

/-- **A mean is fixed by its boundary values.** -/
theorem eq_of_same (hc : Continuous r.W) (hg : diskGenerated r.W t) {f : ℂ → ℝ} (hf : Harmonic (r.dom t) f) (hl : logBound f D (r.dom t)ᶜ)
    (a : CircleWord) (q C : ℝ) {E : Set ℂ} (hE : E.Finite) (h : ∀ θ : ℝ, cis θ ∉ E → Same r t θ f (r.survivorMean a q 0 C t)) :
    ∀ z ∈ r.dom t, f z = r.survivorMean a q 0 C t z := by
  have hW : ContinuousOn (fun s : ℝ => r.W s.toNNReal) (Icc 0 (t : ℝ)) := (hc.comp continuous_real_toNNReal).continuousOn
  have hd : DifferentiableOn ℂ (r.inv t) D := hg.2.1
  have hb : BijOn (r.inv t) D (r.dom t) := hg.2.2.1
  set G : ℂ → ℝ := fun w => r.survivorMean a q 0 C t (r.inv t w) with hG
  set F : ℂ → ℝ := fun w => f (r.inv t w) - G w with hF
  have ho : IsOpen (r.dom t) := RadGen.isOpen_radialDomain hW
  have hFh : Harmonic D F := fun w hw => by
    have h1 := N21_3.harmonicAt_comp ho hf (hd.analyticAt (isOpen_ball.mem_nhds hw)) (hb.mapsTo hw)
    have h2 := N21_3.harmonicAt_comp ho (N21_1Pair.survivorMean_harmonic r hc a q 0 C t) (hd.analyticAt (isOpen_ball.mem_nhds hw)) (hb.mapsTo hw)
    exact h1.sub h2
  obtain ⟨B, hB, hGb⟩ := surv_grow hc hg a q C
  have key : ∀ x ∈ frontier D, Tendsto F (𝓝[D] x) (𝓝 0) := by
    intro x hx
    obtain ⟨α, rfl⟩ : ∃ α : ℝ, cis α = x := by
      have h1 : ‖x‖ = 1 := by
        rw [IGBlueprint.D, frontier_ball (0 : ℂ) one_ne_zero] at hx
        exact mem_sphere_zero_iff_norm.1 hx
      refine ⟨x.arg, ?_⟩
      have := Complex.norm_mul_exp_arg_mul_I x
      rwa [h1, Complex.ofReal_one, one_mul] at this
    -- near `α` no other exceptional point
    obtain ⟨R, hR0, hR1, hR⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ x ∈ Ioo (-R) R, x ≠ 0 → cis (α + x) ∉ E := by
      have h1 : IsOpen (E \ {cis α})ᶜ := (hE.subset sdiff_subset).isClosed.isOpen_compl
      have h2 : Continuous fun x : ℝ => cis (α + x) := by unfold cis; fun_prop
      have h3 := (h1.preimage h2).mem_nhds (show (0 : ℝ) ∈ _ by simp)
      obtain ⟨ε, hε, h4⟩ := Metric.mem_nhds_iff.1 h3
      refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun x hx hx0 hxE => ?_⟩
      refine h4 (show x ∈ ball (0 : ℝ) ε from ?_) ⟨hxE, fun he => ?_⟩
      · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hx.1, min_le_left ε 1], by linarith [hx.2, min_le_left ε 1]⟩
      · obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp ((α + x : ℝ) * Complex.I) = Complex.exp (α * Complex.I) from he)
        have h5 : x = n * (2 * π) := by
          have h6 : ((x : ℂ) - n * (2 * π)) * Complex.I = 0 := by push_cast at hn; linear_combination hn
          have h7 : ((x - n * (2 * π) : ℝ) : ℂ) = 0 := by
            push_cast; exact (mul_eq_zero.1 h6).resolve_right Complex.I_ne_zero
          linarith [Complex.ofReal_eq_zero.1 h7]
        have h8 : n ≠ 0 := by rintro rfl; exact hx0 (by simpa using h5)
        have h9 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h8
        have h10 : |x| < 1 := abs_lt.2 ⟨by linarith [hx.1, min_le_right ε 1], by linarith [hx.2, min_le_right ε 1]⟩
        rw [h5, abs_mul, abs_of_pos Real.two_pi_pos] at h10
        nlinarith [Real.pi_gt_three]
    have hsub : halfDisk R ⊆ halfDisk 1 := fun z hz => ⟨hz.1, ball_subset_ball hR1 hz.2⟩
    have hed : DifferentiableOn ℂ (ech α) (halfDisk R) := by unfold ech; fun_prop
    have hem : MapsTo (ech α) (halfDisk R) D := fun z hz => ech_mem hz.1
    have hho : IsOpen (halfDisk R) := QuantumZipper.isOpen_H.inter isOpen_ball
    have c1 : Harmonic (halfDisk R) (F ∘ ech α) := fun w hw =>
      N21_3.harmonicAt_comp isOpen_ball hFh (hed.analyticAt (hho.mem_nhds hw)) (hem hw)
    have c2 : N26_2.chartBound (f ∘ (r.inv t ∘ ech α)) R := N26_2.chartBound_of_logBound' hl (hd.comp hed hem)
      (hb.injOn.comp ((ech_injOn α).mono hsub) hem) fun z hz => by
        have h1 := hb.mapsTo (hem hz)
        refine ⟨?_, fun h2 => h2 h1⟩
        have h3 : r.dom t = connectedComponentIn (D \ radialTip r.W '' Icc 0 t) 0 := hg.2.2.2.2.2
        rw [h3] at h1
        exact (connectedComponentIn_subset _ _ h1).1
    have c3 : chartBound (F ∘ ech α) R := bound_sub (f := f ∘ (r.inv t ∘ ech α)) (g := G ∘ ech α) c2 (chart_grow hB hGb α hR1)
    have c4 := N26_2.removable_access R hR0 (F ∘ ech α) c1 c3 0 ⟨by linarith, hR0⟩ fun x hx hx0 =>
      (h (α + x) (hR x hx hx0)).comp (ech_tendsto α x)
    exact ech_back α c4.1
  have hz := N80GreenUnique.eq_zero_of_boundary isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected isBounded_ball hFh key
  intro z hz'
  obtain ⟨w, hw, rfl⟩ := hb.surjOn hz'
  linarith [show f (r.inv t w) - r.survivorMean a q 0 C t (r.inv t w) = 0 from hz w hw]

end IGBlueprint.Lib.N79_1Fob
