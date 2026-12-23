import IGBlueprint.Lib.N29_7FinOld
import InteractingSLE.Spec.Sec5.Aux61CptMirror

/-!
# Node 29.8: comparison of a second chart with the logarithmic cover

`exists_zeta`: a univalent map `g` of the half-plane whose exponential stays in the exterior of the trace factors
through the cover map, `Psi (ζ y) = g y`. `zeta_im`: `Im ζ → 0` where `exp g` tends to the trace.
`exists_edge`: then `ζ` extends conformally across the real interval, with increasing real values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_7Fin
open InteractingSLE.Sec5

variable {e : PlaneRay}

theorem Psi_surj (hg : e.generated) (s : ℝ) {u : ℂ} (hu : cexp u ∈ e.exterior s) :
    ∃ y ∈ H, Psi e s y = u := by
  have hf := gen_disk hg s
  have hw := N21_3.jCoord_mem hf hu
  have hc := N21_3.chart_jCoord hf hu
  set w := e.jCoord s (cexp u) with hwd
  have hw0 : w ≠ 0 := hw.2
  have hw1 : ‖w‖ < 1 := by simpa using hw.1
  set y₀ := -I * Complex.log w with hy0
  have hIy : I * y₀ = Complex.log w := by rw [hy0]; linear_combination (-Complex.log w) * Complex.I_mul_I
  have hyim : 0 < y₀.im := by
    have h1 : y₀.im = -Real.log ‖w‖ := by simp [hy0, Complex.log_re]
    rw [h1]; linarith [Real.log_neg (norm_pos_iff.2 hw0) hw1]
  have h1 : cexp (Psi e s y₀) = cexp u := by
    have h2 := inv_exp hg (vis_of_pos hg s hyim)
    rw [hIy, Complex.exp_log hw0] at h2
    rw [← hc]
    unfold N21_3.chart
    rw [h2]; exact (value_pt _).symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨y₀ + 2 * π * n, ?_, ?_⟩
  · show 0 < (y₀ + 2 * π * n).im
    simpa using hyim
  · rw [Psi_period, hn]; ring

theorem exists_zeta (hg : e.generated) (s : ℝ) {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g H) (hi : InjOn g H)
    (hm : ∀ y ∈ H, cexp (g y) ∈ e.exterior s) :
    ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ H ∧ MapsTo ζ H H ∧ InjOn ζ H ∧ ∀ y ∈ H, Psi e s (ζ y) = g y := by
  set ψ := Function.invFunOn (Psi e s) H with hψ
  have hl : ∀ z ∈ H, ψ (Psi e s z) = z := fun z hz => (Psi_inj hg s).leftInvOn_invFunOn hz
  have hr : ∀ y ∈ H, ψ (g y) ∈ H ∧ Psi e s (ψ (g y)) = g y := fun y hy => by
    obtain ⟨z, hz, hze⟩ := Psi_surj hg s (hm y hy)
    exact ⟨Function.invFunOn_mem ⟨z, hz, hze⟩, Function.invFunOn_eq ⟨z, hz, hze⟩⟩
  refine ⟨ψ ∘ g, fun y hy => ?_, fun y hy => (hr y hy).1, fun y hy z hz h => ?_, fun y hy => (hr y hy).2⟩
  · have h1 := SmallGammaGeodesics.CC.hasDerivAt_leftInv H_open (Psi_diff hg s) (Psi_inj hg s) hl
      (y := g y) ⟨_, (hr y hy).1, (hr y hy).2⟩
    exact (h1.differentiableAt.comp y (hd.differentiableAt (H_open.mem_nhds hy))).differentiableWithinAt
  · refine hi hy hz ?_
    rw [← (hr y hy).2, ← (hr z hz).2]
    exact congrArg (Psi e s) h

/-- **The chart reaches the line where the physical point reaches the trace.** -/
theorem zeta_im (hg : e.generated) (s : ℝ) {g ζ : ℂ → ℂ} (hm : MapsTo ζ H H)
    (he : ∀ y ∈ H, Psi e s (ζ y) = g y) {F : Filter ℂ} (hF : F ≤ 𝓟 H) {a : ℂ} (ha : a ∈ e.trace s)
    (h : Tendsto (fun y => cexp (g y)) F (𝓝 a)) : Tendsto (fun y => (ζ y).im) F (𝓝 0) := by
  have hf := gen_disk hg s
  have hH : ∀ᶠ y in F, y ∈ H := hF (mem_principal_self _)
  have key : ∀ T > 0, ∀ᶠ y in F, (ζ y).im < T := by
    intro T hT
    have hK : IsCompact (closedBall (0 : ℂ) (Real.exp (-T))) := isCompact_closedBall _ _
    have hKD : closedBall (0 : ℂ) (Real.exp (-T)) ⊆ D := closedBall_subset_ball (by
      rw [Real.exp_lt_one_iff]; linarith)
    have hKc : IsCompact ((fun q : ℂ => e.inv s (pt q)) '' closedBall (0 : ℂ) (Real.exp (-T))) := by
      refine hK.image_of_continuousOn ?_
      exact hf.1.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn fun q hq => mem_image_of_mem pt (hKD hq)
    have hna : pt a ∉ (fun q : ℂ => e.inv s (pt q)) '' closedBall (0 : ℂ) (Real.exp (-T)) := by
      rintro ⟨q, hq, hqa⟩
      have h1 : e.inv s (pt q) ∈ unboundedComp (e.trace s) := hf.1.1.2.2.1.mapsTo (mem_image_of_mem pt (hKD hq))
      rw [show e.inv s (pt q) = pt a from hqa] at h1
      exact connectedComponentIn_subset _ _ h1 (mem_image_of_mem pt ha)
    have h1 : Tendsto (fun y => pt (cexp (g y))) F (𝓝 (pt a)) :=
      (OnePoint.continuous_coe.tendsto a).comp h
    filter_upwards [h1.eventually (hKc.isClosed.isOpen_compl.mem_nhds hna), hH] with y hy hyH
    by_contra hc
    refine hy ⟨cexp (I * ζ y), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_exp, Real.exp_le_exp]
      simpa using hc
    · show e.inv s (pt (cexp (I * ζ y))) = _
      rw [inv_exp hg (vis_of_pos hg s (hm hyH)), he y hyH]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [key ε hε, hH] with y hy hyH
  rw [Real.dist_eq, sub_zero, abs_of_pos (hm hyH)]
  exact hy

/-- The real values of a conformal extension across an interval. -/
structure Edge (ζ : ℂ → ℂ) (a b : ℝ) (z : ℝ → ℝ) : Prop where
  lim : ∀ x ∈ Ioo a b, Tendsto ζ (𝓝[H] (x : ℂ)) (𝓝 (z x : ℂ))
  cont : ContinuousOn z (Ioo a b)
  mono : StrictMonoOn z (Ioo a b)
  onto : ∀ x ∈ Ioo a b, ∀ ε > 0, ∃ δ > 0, ∀ w ∈ H ∩ ball (z x : ℂ) δ, ∃ y ∈ H ∩ ball (x : ℂ) ε, ζ y = w
  slope : ∀ x ∈ Ioo a b, ∃ c : ℝ, 0 < c ∧
    Tendsto (fun p : ℂ × ℂ => dslope ζ p.1 p.2) (𝓝[H ×ˢ H] ((x : ℂ), (x : ℂ))) (𝓝 (c : ℂ))

theorem exists_edge {ζ : ℂ → ℂ} (hd : DifferentiableOn ℂ ζ H) (hm : MapsTo ζ H H) (hi : InjOn ζ H) {a b : ℝ}
    (him : ∀ x ∈ Ioo a b, Tendsto (fun y => (ζ y).im) (𝓝[H] (x : ℂ)) (𝓝 0)) : ∃ z, Edge ζ a b z := by
  have hG : ∀ v r : ℝ, 0 < r → Ioo (v - r) (v + r) ⊆ Ioo a b → ∃ G, Aux61TwoS.IsPosReflect ζ G v r := by
    intro v r hr hsub
    refine Aux61TwoS.exists_isPosReflect hr (hd.mono inter_subset_left) (fun y hy => hm hy.1)
      (hi.mono inter_subset_left) fun x hx => him x (hsub ?_)
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hx
    constructor <;> linarith [hx.1, hx.2]
  have hrad : ∀ x ∈ Ioo a b, ∃ r > 0, Ioo (x - r) (x + r) ⊆ Ioo a b := fun x hx => by
    refine ⟨min (x - a) (b - x), lt_min (by linarith [hx.1]) (by linarith [hx.2]), fun y hy => ⟨?_, ?_⟩⟩
    · linarith [hy.1, min_le_left (x - a) (b - x)]
    · linarith [hy.2, min_le_right (x - a) (b - x)]
  have hself : ∀ (x r : ℝ), 0 < r → ((x : ℝ) : ℂ) ∈ ball (x : ℂ) r := fun x r hr => mem_ball_self hr
  have hne : ∀ x : ℝ, (𝓝[H] (x : ℂ)).NeBot := fun x => mem_closure_iff_nhdsWithin_neBot.1 (H_mem_closure (by simp))
  set z : ℝ → ℝ := fun x => (limUnder (𝓝[H] (x : ℂ)) ζ).re with hz
  have hval : ∀ {v r : ℝ} {G : ℂ → ℂ}, Aux61TwoS.IsPosReflect ζ G v r → ∀ x : ℝ, (x : ℂ) ∈ ball (v : ℂ) r →
      G x = (z x : ℂ) := fun {v r G} h x hx => by
    have : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := hne x
    have h1 : limUnder (𝓝[H] (x : ℂ)) ζ = G x := (h.tendsto hx).limUnder_eq
    rw [hz]; simp only; rw [h1]
    exact Complex.ext (by simp) (by simpa using h.im_eq_zero hx)
  have hdz : ∀ x ∈ Ioo a b, ∃ c : ℝ, 0 < c ∧ HasDerivAt z c x ∧
      Tendsto (fun p : ℂ × ℂ => dslope ζ p.1 p.2) (𝓝[H ×ˢ H] ((x : ℂ), (x : ℂ))) (𝓝 (c : ℂ)) := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := hrad x hx
    obtain ⟨G, h⟩ := hG x r hr hsub
    have hpos := h.deriv_pos (hself x r hr)
    have hGd : HasDerivAt G (deriv G x) x :=
      (h.diff.differentiableAt (isOpen_ball.mem_nhds (hself x r hr))).hasDerivAt
    refine ⟨(deriv G x).re, hpos.2, ?_, ?_⟩
    · refine hGd.real_of_complex.congr_of_eventuallyEq ?_
      have h1 : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ ball (x : ℂ) r :=
        Complex.continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds (hself x r hr))
      filter_upwards [h1] with y hy
      rw [hval h y hy]; simp
    · have h2 := (N29_5Fin.continuousOn_dslope isOpen_ball h.diff) ((x : ℂ), (x : ℂ))
        ⟨hself x r hr, hself x r hr⟩
      have h3 : Tendsto (fun p : ℂ × ℂ => dslope G p.1 p.2) (𝓝[H ×ˢ H] ((x : ℂ), (x : ℂ)))
          (𝓝 (dslope G (x : ℂ) (x : ℂ))) :=
        (h2.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hself x r hr, hself x r hr⟩)).tendsto.mono_left
          nhdsWithin_le_nhds
      rw [dslope_same, show deriv G (x : ℂ) = (((deriv G (x : ℂ)).re : ℝ) : ℂ) from
        Complex.ext (by simp) (by simpa using hpos.1)] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hself x r hr, hself x r hr⟩)] with p hp hpb
      by_cases h4 : p.2 = p.1
      · rw [h4, dslope_same, dslope_same]
        refine Filter.EventuallyEq.deriv_eq ?_
        exact eventuallyEq_of_mem ((H_open.inter isOpen_ball).mem_nhds ⟨hp.1, hpb.1⟩) h.eqOn
      · rw [dslope_of_ne _ h4, dslope_of_ne _ h4, slope_def_field, slope_def_field,
          h.eqOn ⟨hp.1, hpb.1⟩, h.eqOn ⟨hp.2, hpb.2⟩]
  refine ⟨z, fun x hx => ?_, fun x hx => ?_, ?_, fun x hx ε hε => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, hsub⟩ := hrad x hx
    obtain ⟨G, h⟩ := hG x r hr hsub
    rw [← hval h x (hself x r hr)]
    exact h.tendsto (hself x r hr)
  · obtain ⟨c, -, hc, -⟩ := hdz x hx
    exact hc.continuousAt.continuousWithinAt
  · refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨c, -, hc, -⟩ := hdz x hx
      exact hc.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hx
      obtain ⟨c, h0, hc, -⟩ := hdz x hx
      rw [hc.deriv]; exact h0
  · obtain ⟨r, hr, hsub⟩ := hrad x hx
    have hr' : 0 < min r ε := lt_min hr hε
    obtain ⟨G, h⟩ := hG x _ hr' ((Ioo_subset_Ioo (by linarith [min_le_left r ε])
      (by linarith [min_le_left r ε])).trans hsub)
    obtain ⟨δ, hδ, h1⟩ := InteractingSLE.Sec5.Aux61Cpt.IsPosReflect.exists_local_preimage h
    refine ⟨δ, hδ, fun w hw => ?_⟩
    rw [← hval h x (hself x _ hr')] at hw
    obtain ⟨t, ht, hte, hpos, -⟩ := h1 w hw.2
    have htH : t ∈ H := hpos hw.1
    exact ⟨t, ⟨htH, ball_subset_ball (min_le_right _ _) ht⟩, by rw [← hte]; exact (h.eqOn ⟨htH, ht⟩).symm⟩
  · obtain ⟨c, h0, -, hc⟩ := hdz x hx
    exact ⟨c, h0, hc⟩

end IGBlueprint.Lib.N29_8Fin
