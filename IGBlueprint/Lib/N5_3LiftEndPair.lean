import IGBlueprint.Lib.N5_3LiftRoundBase

/-! Continuation from finite directed real-base pairs to both distinguished round ends. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N5_3LiftEndPair

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftTransport
open QuantumZipper.CA (cayley)

/-- Finite distinct directed pairs on either real ray approach the two distinguished
round ends. The source end pair is therefore in the closure of these base pairs. -/
theorem round_ray_end_pair_mem_closure {σ : ℝ} (hσ : |σ| = 1) :
    ((-1 : ℂ), (1 : ℂ)) ∈ closure {p : ℂ × ℂ | ∃ r t : ℝ, 0 < r ∧ r < t ∧
      p = (cayley ((σ*r : ℝ) : ℂ), cayley ((σ*t : ℝ) : ℂ))} := by
  let c := fun r : ℝ => (cayley ((σ*r⁻¹ : ℝ) : ℂ), cayley ((σ*r : ℝ) : ℂ))
  have hfirst : Tendsto (fun r : ℝ => cayley ((σ*r⁻¹ : ℝ) : ℂ)) atTop (𝓝 (-1 : ℂ)) := by
    have h₀ : Tendsto (fun r : ℝ => σ*r⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul σ
    have h₁ : Tendsto (fun r : ℝ => ((σ*r⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have h := (continuous_ofReal.tendsto (0 : ℝ)).comp h₀
      change Tendsto (fun r : ℝ => ((σ*r⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) at h
      simpa only [ofReal_zero] using h
    have hc : ContinuousAt cayley 0 :=
      (QuantumZipper.CA.differentiableAt_cayley (by simp : (0 : ℂ)+I ≠ 0)).continuousAt
    have hzero : cayley 0 = -1 := by unfold cayley; simp [I_ne_zero]
    have h := hc.tendsto.comp h₁
    change Tendsto (fun r : ℝ => cayley ((σ*r⁻¹ : ℝ) : ℂ)) atTop (𝓝 (cayley 0)) at h
    rwa [hzero] at h
  have hlast : Tendsto (fun r : ℝ => cayley ((σ*r : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    refine QuantumZipper.CA.tendsto_cayley_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
    have hnorm (r : ℝ) : ‖((σ*r : ℝ) : ℂ)‖ = |r| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ, one_mul]
    simpa only [hnorm] using (tendsto_abs_atTop_atTop : Tendsto (fun r : ℝ => |r|) atTop atTop)
  refine mem_closure_of_tendsto (f := c) (hfirst.prodMk_nhds hlast) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  exact ⟨t⁻¹,t,inv_pos.2 ht0,(inv_lt_one_of_one_lt₀ ht).trans ht,rfl⟩

/-- If the continuous boundary divided-difference lift is correctly calibrated on finite
base pairs approaching the end pair, then it transports the principal end secant too. -/
theorem boundary_end_pair_calibration {D : Set ℂ} (hD : Convex ℝ D) (ho : IsOpen D)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hfc : ContinuousOn f (closure D))
    (hfi : InjOn f (closure D)) {b : ℂ × ℂ → ℝ} (hb : ContinuousOn b (D ×ˢ D))
    (hb' : ∀ p ∈ D ×ˢ D, ArgOf (b p) (dd f p.1 p.2))
    {S : Set (ℂ × ℂ)} (hS : S ⊆ distinctClosurePairs D) {q : ℂ × ℂ}
    (hq : q ∈ distinctClosurePairs D) (hcl : q ∈ closure S)
    (hpos : 0 < (q.2-q.1).re) (hpos' : 0 < (f q.2-f q.1).re)
    (hbase : ∀ p ∈ S, extendFrom (D ×ˢ D) b p = arg (f p.2-f p.1) - arg (p.2-p.1)) :
    extendFrom (D ×ˢ D) b q = arg (f q.2-f q.1) - arg (q.2-q.1) := by
  have he := continuous_extended_dd_lift hD ho hf hfc hfi hb hb'
  have hL : Tendsto (extendFrom (D ×ˢ D) b) (𝓝[S] q) (𝓝 (extendFrom (D ×ˢ D) b q)) :=
    ((he.1 q hq).mono hS).tendsto
  have h1 : ContinuousWithinAt (fun p : ℂ × ℂ => f p.1) S q :=
    (hfc q.1 hq.1).comp continuous_fst.continuousWithinAt fun p hp => (hS hp).1
  have h2 : ContinuousWithinAt (fun p : ℂ × ℂ => f p.2) S q :=
    (hfc q.2 hq.2.1).comp continuous_snd.continuousWithinAt fun p hp => (hS hp).2.1
  have hfarg : ContinuousWithinAt (fun p : ℂ × ℂ => arg (f p.2-f p.1)) S q :=
    (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl hpos'))).comp_continuousWithinAt_of_eq
      (show ContinuousWithinAt (fun p : ℂ × ℂ => f p.2-f p.1) S q from h2.sub h1) rfl
  have hsarg : ContinuousWithinAt (fun p : ℂ × ℂ => arg (p.2-p.1)) S q :=
    (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl hpos))).comp_continuousWithinAt_of_eq
      (show ContinuousWithinAt (fun p : ℂ × ℂ => p.2-p.1) S q from
        (continuous_snd.sub continuous_fst).continuousWithinAt) rfl
  have ht := hfarg.sub hsarg
  haveI : (𝓝[S] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact tendsto_nhds_unique (hL.congr' (Filter.mem_of_superset self_mem_nhdsWithin hbase)) ht.tendsto

end IGBlueprint.Lib.N5_3LiftEndPair
