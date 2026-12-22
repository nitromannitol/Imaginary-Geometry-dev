import IGBlueprint.Lib.N27_1Pieces2
import IGBlueprint.Lib.N27_1_ExpTurn
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1
namespace Items

variable {s x' : ℝ} {b : PlaneRay} {f g : ℂ → ℂ} {a : ℂ → ℝ} {δ θ : ℂ → ℝ} {q : ℂ → ℂ}

/-- IG 27.1 piece 2.09: the direction of the inner logarithm up to its two real endpoints. -/
theorem innerPhase {v : ℂ} (hg : DiskData b s f a g δ θ)
    (hq : OpenLog b s x' g v δ q) :
    ∃ β : ℂ → ℝ, Lift (ends x') q β ∧ β 0 = -(π/2) ∧
      ∀ z ∈ IGBlueprint.H, β z = θ z - δ z - π := by
  obtain ⟨hgd, -, hgm, -, -, hδc, hδa, hθ, hδ0, hθ0, -, -⟩ := hg
  obtain ⟨⟨O, hO, hsub, hqO⟩, -, hqne, -, -, hqe, -⟩ := hq
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hHc : Convex ℝ IGBlueprint.H := convex_halfSpace_im_gt 0
  have hHsub : IGBlueprint.H ⊆ ends x' := fun z hz => Or.inr (Or.inr hz)
  have hcl : ∀ z : ℂ, 0 ≤ z.im → z ∈ closure IGBlueprint.H := by
    intro z hz
    rw [show IGBlueprint.H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOf_lt_im]
    exact hz
  have hends : ends x' ⊆ closure IGBlueprint.H := by
    rintro z (rfl | rfl | hz)
    · exact hcl 0 (by simp)
    · exact hcl _ (by simp)
    · exact subset_closure hz
  have hdq : ContinuousOn (deriv q) O := ((hqO.analyticOnNhd hO).deriv).continuousOn
  set β0 : ℂ → ℝ := fun z => θ z - δ z - π with hβ0
  have hβc : ContinuousOn β0 IGBlueprint.H := (hθ.1.sub hδc).sub continuousOn_const
  have hβa : ∀ z ∈ IGBlueprint.H, ArgOf (β0 z) (deriv q z) := by
    intro z hz
    have hzO : z ∈ O := hsub (hHsub hz)
    have hqd : HasDerivAt q (deriv q z) z :=
      (hqO.differentiableAt (hO.mem_nhds hzO)).hasDerivAt
    have hgd' : HasDerivAt g (deriv g z) z :=
      (hgd.differentiableAt (hHo.mem_nhds hz)).hasDerivAt
    have hg0 : g z ≠ 0 := fun h0 => (hgm hz).2 h0
    have h1 : HasDerivAt g
        (Complex.exp (-(b.U s:ℂ)*Complex.I - q z) * -deriv q z) z := by
      refine ((hqd.const_sub (-(b.U s:ℂ)*Complex.I)).cexp).congr_of_eventuallyEq ?_
      filter_upwards [hHo.mem_nhds hz] with w hw
      exact ((hqe w hw).1).symm
    have h2 := h1.unique hgd'
    rw [(hqe z hz).1] at h2
    have h3 : deriv q z = -1 * deriv g z * (g z)⁻¹ := by
      rw [← h2]
      field_simp
    have a1 : ArgOf (-π) (-1 : ℂ) := by
      refine ⟨neg_ne_zero.2 one_ne_zero, ?_⟩
      show (-1:ℂ) = (‖(-1:ℂ)‖ : ℂ) * Complex.exp (((-π : ℝ) : ℂ) * I)
      rw [norm_neg, norm_one, Complex.ofReal_one, one_mul, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg]
    have a2 : ArgOf (θ z) (deriv g z) := hθ.2 z hz
    have a3 : ArgOf (-δ z) (g z)⁻¹ := by
      refine ⟨inv_ne_zero hg0, ?_⟩
      show (g z)⁻¹ = (‖(g z)⁻¹‖ : ℂ) * Complex.exp (((-δ z : ℝ) : ℂ) * I)
      have h4 : g z = (‖g z‖ : ℂ) * Complex.exp ((δ z : ℂ) * I) := (hδa z hz).2
      rw [norm_inv, Complex.ofReal_inv, Complex.ofReal_neg, neg_mul, Complex.exp_neg, ← mul_inv,
        ← h4]
    have a4 := argOf_mul (argOf_mul a1 a2) a3
    rw [h3]
    have h5 : β0 z = -π + θ z + -δ z := by rw [hβ0]; ring
    rw [h5]
    exact a4
  have hlim : ∀ p ∈ ends x', ∃ k, Tendsto β0 (𝓝[IGBlueprint.H] p) (𝓝 k) := by
    intro p hp
    have hpO : p ∈ O := hsub hp
    have hG0 : deriv q p ≠ 0 := hqne p hp
    have hGt : Tendsto (deriv q) (𝓝 p) (𝓝 (deriv q p)) :=
      (hdq.continuousAt (hO.mem_nhds hpO)).tendsto
    have h1 : Tendsto (fun w => deriv q w / deriv q p) (𝓝 p) (𝓝 1) := by
      have := hGt.div_const (deriv q p)
      rwa [div_self hG0] at this
    have h2 : ∀ᶠ w in 𝓝 p, ‖deriv q w / deriv q p - 1‖ < 1/2 ∧ w ∈ O := by
      refine Filter.Eventually.and ?_ (hO.mem_nhds hpO)
      have h3 := Metric.tendsto_nhds.1 h1 (1/2) (by norm_num)
      simpa [dist_eq_norm] using h3
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1 h2
    set V : Set ℂ := ball p ε ∩ IGBlueprint.H with hV
    have hVpre : IsPreconnected V := ((convex_ball _ _).inter hHc).isPreconnected
    have hsl : ∀ x : ℂ, ‖x - 1‖ ≤ 1/2 → x ∈ slitPlane := by
      intro x hx
      refine Or.inl ?_
      have h3 := (Complex.abs_re_le_norm (x - 1)).trans hx
      rw [sub_re, one_re, abs_le] at h3
      linarith
    set h : ℂ → ℝ := fun w => β0 w - (deriv q w / deriv q p).arg with hh
    have hhc : ContinuousOn h V := by
      refine (hβc.mono inter_subset_right).sub fun w hw => ?_
      have h3 : ContinuousWithinAt (fun x => deriv q x / deriv q p) V w :=
        ((hdq.continuousAt (hO.mem_nhds (hεs w hw.1).2)).div_const _).continuousWithinAt
      exact (Complex.continuousAt_arg (hsl _ (hεs w hw.1).1.le)).comp_continuousWithinAt
        (f := fun x => deriv q x / deriv q p) h3
    have hturn : ∀ w ∈ V, ∃ n : ℤ, h w - (deriv q p).arg = n * (2*π) := by
      intro w hw
      have a1 := hβa w hw.2
      have hQn : (‖deriv q w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 a1.1
      have h2' : cis (β0 w) = cis ((deriv q w / deriv q p).arg + (deriv q p).arg) := by
        refine mul_left_cancel₀ hQn (a1.2.symm.trans ?_)
        have h3 := Complex.norm_mul_exp_arg_mul_I (deriv q w / deriv q p)
        have h4 := Complex.norm_mul_exp_arg_mul_I (deriv q p)
        have h5 : (‖deriv q w‖ : ℂ) =
            (‖deriv q w / deriv q p‖ : ℂ) * (‖deriv q p‖ : ℂ) := by
          rw [← Complex.ofReal_mul, ← norm_mul, div_mul_cancel₀ _ hG0]
        show deriv q w = (‖deriv q w‖ : ℂ) * Complex.exp
          ((((deriv q w / deriv q p).arg + (deriv q p).arg : ℝ) : ℂ) * I)
        rw [h5, Complex.ofReal_add, add_mul, Complex.exp_add, mul_mul_mul_comm, h3, h4,
          div_mul_cancel₀ _ hG0]
      have h6 : Complex.exp (((h w - (deriv q p).arg : ℝ) : ℂ) * I) = 1 := by
        have h7 : h w - (deriv q p).arg =
            β0 w - ((deriv q w / deriv q p).arg + (deriv q p).arg) := by rw [hh]; ring
        rw [h7, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        show cis (β0 w) / cis ((deriv q w / deriv q p).arg + (deriv q p).arg) = 1
        rw [h2', div_self (show cis ((deriv q w / deriv q p).arg + (deriv q p).arg) ≠ 0 from
          Complex.exp_ne_zero _)]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h6
      refine ⟨n, ?_⟩
      have h8 := congrArg Complex.im hn
      simpa using h8
    have hnb : (𝓝[IGBlueprint.H] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hends hp)
    have hVev : ∀ᶠ w in 𝓝[IGBlueprint.H] p, w ∈ V :=
      inter_mem (nhdsWithin_le_nhds (ball_mem_nhds p hε)) self_mem_nhdsWithin
    obtain ⟨w0, hw0⟩ := hVev.exists
    refine ⟨h w0, ?_⟩
    have h3 : Tendsto (fun w => h w0 + (deriv q w / deriv q p).arg) (𝓝[IGBlueprint.H] p)
        (𝓝 (h w0)) := by
      have h4 := ((Complex.continuousAt_arg (hsl 1 (by norm_num))).tendsto.comp
        (h1.mono_left (nhdsWithin_le_nhds (s := IGBlueprint.H)))).const_add (h w0)
      rwa [Complex.arg_one, add_zero] at h4
    refine h3.congr' ?_
    filter_upwards [hVev] with w hw
    have h5 : h w - (deriv q p).arg = h w0 - (deriv q p).arg :=
      const_of_turns hVpre (hhc.sub continuousOn_const) hturn hw hw0
    have h6 : h w = h w0 := by linarith
    have h7 : h w = β0 w - (deriv q w / deriv q p).arg := by rw [hh]
    linarith
  set β : ℂ → ℝ := extendFrom IGBlueprint.H β0 with hβ
  have hβt : ∀ p ∈ ends x', Tendsto β0 (𝓝[IGBlueprint.H] p) (𝓝 (β p)) := by
    intro p hp
    obtain ⟨k, hk⟩ := hlim p hp
    have h1 : β p = k := extendFrom_eq (hends hp) hk
    rwa [h1]
  have hβH : ∀ z ∈ IGBlueprint.H, β z = β0 z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hβc z hz)
  have hβB : ContinuousOn β (ends x') := continuousOn_extendFrom hends hlim
  refine ⟨β, ⟨hβB, fun p hp => ?_⟩, ?_, fun z hz => hβH z hz⟩
  · refine ⟨hqne p hp, ?_⟩
    show deriv q p = (‖deriv q p‖ : ℂ) * Complex.exp ((β p : ℂ) * I)
    have hnb : (𝓝[IGBlueprint.H] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hends hp)
    have h1 : Tendsto (deriv q) (𝓝[IGBlueprint.H] p) (𝓝 (deriv q p)) :=
      (hdq.continuousAt (hO.mem_nhds (hsub hp))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w => (‖deriv q w‖ : ℂ) * Complex.exp ((β0 w : ℂ) * I))
        (𝓝[IGBlueprint.H] p)
        (𝓝 ((‖deriv q p‖ : ℂ) * Complex.exp ((β p : ℂ) * I))) :=
      ((Complex.continuous_ofReal.tendsto _).comp h1.norm).mul
        ((Complex.continuous_exp.tendsto _).comp
          (((Complex.continuous_ofReal.tendsto _).comp (hβt p hp)).mul_const I))
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ((hβa w hw).2).symm
  · have h0 : (0:ℂ) ∈ ends x' := Or.inl rfl
    have hnb : (𝓝[IGBlueprint.H] (0:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hends h0)
    have h1 : Tendsto β0 (𝓝[IGBlueprint.H] (0:ℂ)) (𝓝 (-b.U s + π/2 - -b.U s - π)) :=
      (hθ0.sub hδ0).sub_const π
    have h2 := tendsto_nhds_unique (hβt 0 h0) h1
    rw [h2]
    ring

end Items
end IGBlueprint.Lib.N27_1.Q025
