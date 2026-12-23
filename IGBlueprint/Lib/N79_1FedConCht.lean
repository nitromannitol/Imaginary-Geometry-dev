import IGBlueprint.Lib.N79_1PosStaMat
import IGBlueprint.Lib.N79_1FedCht

/-!
# `ContactStep` of node 79.1: the chart in the coordinate of a small half disc

`near Υ x r z = Υ (x + r z) - Υ x`. `near_flat`: this map is a launch of the disc of radius 4. `back_arg`: the argument of `Φ'` at the image point
and the argument of the derivative of this map add up to 0.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedCon

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Cht Back)
open IGBlueprint.Lib.N79_1PosSta (flatB isOpen_half4 half4_near near_bot)
open IGBlueprint.Lib.N6_3Nest (semiNest)
open IGBlueprint.AnnularCut (halfDisc)

variable {Υ Φ : ℂ → ℂ} {a : ℂ → ℝ} {x₀ δ c ε x r : ℝ}

/-- The point of the small coordinate. -/
def spot (x r : ℝ) (z : ℂ) : ℂ := (x : ℂ) + r * z

def near (Υ : ℂ → ℂ) (x r : ℝ) (z : ℂ) : ℂ := Υ (spot x r z) - Υ x

theorem spot_im (z : ℂ) : (spot x r z).im = r * z.im := by simp [spot]
theorem spot_real (t : ℝ) : spot x r t = ((x + r * t : ℝ) : ℂ) := by simp [spot]
theorem spot_diff (x r : ℝ) : Differentiable ℂ (spot x r) := by unfold spot; fun_prop
theorem spot_inj (hr : 0 < r) : Function.Injective (spot x r) := fun _ _ h =>
  mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel h)

theorem spot_deriv (z : ℂ) : HasDerivAt (spot x r) (r : ℂ) z := by
  have h := ((hasDerivAt_id z).const_mul (r : ℂ)).const_add (x : ℂ)
  rwa [mul_one] at h

theorem spot_norm (hr : 0 < r) (z : ℂ) : ‖spot x r z - x‖ = r * ‖z‖ := by
  rw [spot, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem spot_mem (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ) {z : ℂ} (hz : ‖z‖ < 4) : spot x r z ∈ ball (x₀ : ℂ) δ := by
  rw [mem_ball, dist_eq_norm]
  have h1 : ‖spot x r z - x₀‖ ≤ ‖spot x r z - x‖ + ‖((x - x₀ : ℝ) : ℂ)‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1; push_cast; ring
  rw [spot_norm hr, Complex.norm_real, Real.norm_eq_abs] at h1
  nlinarith

theorem near_flat (hC : Cht Υ x₀ δ) (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ) :
    DifferentiableOn ℂ (near Υ x r) (ball 0 4) ∧ InjOn (near Υ x r) (ball 0 4) ∧
      (∀ t ∈ Ioo (-4 : ℝ) 4, ∃ d : ℝ, 0 < d ∧ deriv (near Υ x r) (t : ℂ) = (d : ℂ)) ∧ near Υ x r 0 = 0 ∧ MapsTo (near Υ x r) (halfDisk 4) H ∧
      (∀ t ∈ Ioo (-4 : ℝ) 4, (near Υ x r t).im = 0) ∧ StrictMonoOn (fun t : ℝ => (near Υ x r t).re) (Ioo (-4) 4) := by
  have hm : MapsTo (spot x r) (ball 0 4) (ball (x₀ : ℂ) δ) := fun z hz => spot_mem hr hin (mem_ball_zero_iff.1 hz)
  have hd : DifferentiableOn ℂ (near Υ x r) (ball 0 4) := (hC.diff.comp (spot_diff x r).differentiableOn hm).sub_const _
  have hi : InjOn (near Υ x r) (ball 0 4) := fun u hu v hv h => spot_inj hr (hC.inj (hm hu) (hm hv) (sub_left_injective h))
  have hx0 : (Υ x).im = 0 := hC.real x (by linarith)
  have hab : ∀ t ∈ Ioo (-4 : ℝ) 4, (t : ℂ) ∈ ball (0 : ℂ) 4 := fun t ht => by
    rw [mem_ball_zero_iff, Complex.norm_real]; exact abs_lt.2 ht
  have hre : ∀ t ∈ Ioo (-4 : ℝ) 4, (near Υ x r t).im = 0 := fun t ht => by
    rw [near, Complex.sub_im, hx0, sub_zero, spot_real]
    refine hC.real _ ?_
    have h := hm (hab t ht)
    rwa [spot_real, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at h
  have hsub : halfDisk 4 ⊆ ball 0 4 := inter_subset_right
  have hH : MapsTo (near Υ x r) (halfDisk 4) H := fun z hz => by
    show 0 < (near Υ x r z).im
    rw [near, Complex.sub_im, hx0, sub_zero]
    exact hC.up _ (hm (hsub hz)) (by rw [spot_im]; exact mul_pos hr hz.1)
  have hl : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) 4 → Tendsto (fun z => (near Υ x r z).im) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
    have h1 := (Complex.continuous_im.continuousAt.comp (hd.continuousOn.continuousAt (isOpen_ball.mem_nhds ht))).tendsto
    have h2 : (near Υ x r t).im = 0 := hre t (by rw [mem_ball_zero_iff, Complex.norm_real] at ht; exact abs_lt.1 ht)
    rw [Function.comp_apply, h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨G, g1, g2, -, g4, g5, -⟩ := N27_4.flat_reflect (hd.mono hsub) (hi.mono hsub) hH hl
  have hz0 : (Complex.I : ℂ) ∈ halfDisk 4 := ⟨by show 0 < Complex.I.im; simp, by simp⟩
  have he : EqOn G (near Υ x r) (ball 0 4) := (g1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hz0.2 (Filter.eventuallyEq_of_mem (isOpen_half4.mem_nhds hz0) g2)
  refine ⟨hd, hi, fun t ht => ?_, by simp [near, spot], hH, hre, g5.congr fun t ht => congrArg Complex.re (he (hab t ht))⟩
  rw [← (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hab t ht))).deriv_eq]; exact g4 t ht

theorem near_launch (hC : Cht Υ x₀ δ) (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ) {W : Word} (hW : W.ready) :
    ∃ α : ℂ → ℝ, Lift (ball 0 4) (near Υ x r) α ∧ (∀ t ∈ Ioo (-4 : ℝ) 4, α t = 0) ∧ (flatB W (near Υ x r) α).valid (semiNest 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := near_flat hC hr hin
  obtain ⟨α, a1, a2, -, a3⟩ := N27_4.reflected_launch hW h1 h2 h3 h4 h5 h6 h7
  exact ⟨α, a1, a2, a3⟩

theorem mem_disc {ζ : ℂ} {ρ : ℝ} : ζ ∈ points (halfDisc c ρ) ↔ 0 < ζ.im ∧ ‖ζ + c‖ < ρ := by
  rw [N79_1PosSta.halfDisc_eq, N79_1PosSta.mem_half, Complex.ofReal_neg, sub_neg_eq_add, and_comm]

theorem back_diff (hC : Cht Υ x₀ δ) (hB : Back Υ Φ a x₀ δ c ε) {ζ : ℂ} (hζ : ‖ζ + c‖ < 2 * ε) : ∃ z ∈ ball (x₀ : ℂ) δ, Υ z = ζ ∧ Φ ζ = z ∧
    HasDerivAt Φ (deriv Υ z)⁻¹ ζ ∧ deriv Υ z ≠ 0 := by
  obtain ⟨z, hz, rfl⟩ := hB.cov ζ hζ
  have hne : deriv Υ z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hC.diff hC.inj hz
  have hd := (hC.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hs : HasStrictDerivAt Υ (deriv Υ z) z := (hC.diff.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
  refine ⟨z, hz, rfl, hB.left z hz, ?_, hne⟩
  exact (hs.to_local_left_inverse hne (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun u hu => hB.left u hu)).hasDerivAt

/-- **The two arguments add up to 0.** -/
theorem back_arg (hC : Cht Υ x₀ δ) (hB : Back Υ Φ a x₀ δ c ε) (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ)
    (hD : ∀ z : ℂ, ‖z‖ < 4 → ‖Υ (spot x r z) + c‖ < ε) {α : ℂ → ℝ} (hα : Lift (ball 0 4) (near Υ x r) α)
    (hα0 : ∀ t ∈ Ioo (-4 : ℝ) 4, α t = 0) : ∀ z ∈ halfDisk 4, a (Υ (spot x r z)) + α z = 0 := by
  have hε := hB.pos
  have hsub : halfDisk 4 ⊆ ball 0 4 := inter_subset_right
  have hm : ∀ z ∈ halfDisk 4, spot x r z ∈ ball (x₀ : ℂ) δ := fun z hz => spot_mem hr hin (mem_ball_zero_iff.1 (hsub hz))
  have hO : ∀ z ∈ halfDisk 4, Υ (spot x r z) ∈ points (halfDisc c (2 * ε)) := fun z hz => mem_disc.2
    ⟨hC.up _ (hm z hz) (by rw [spot_im]; exact mul_pos hr hz.1), by have := hD z (mem_ball_zero_iff.1 (hsub hz)); linarith⟩
  have hYc : ContinuousOn (fun z => Υ (spot x r z)) (ball 0 4) := hC.diff.continuousOn.comp (spot_diff x r).continuous.continuousOn
    fun z hz => spot_mem hr hin (mem_ball_zero_iff.1 hz)
  have hc : ContinuousOn (fun z => a (Υ (spot x r z)) + α z) (halfDisk 4) := (hB.lift.1.comp (hYc.mono hsub) hO).add (hα.1.mono hsub)
  have hexp : ∀ z ∈ halfDisk 4, Complex.exp (((a (Υ (spot x r z)) + α z : ℝ) : ℂ) * Complex.I) = 1 := fun z hz => by
    obtain ⟨u, hu, e1, -, d1, hne⟩ := back_diff hC hB (mem_disc.1 (hO z hz)).2
    have hu' : u = spot x r z := hC.inj hu (hm z hz) e1
    rw [hu'] at d1 hne
    have d2 : HasDerivAt (near Υ x r) (deriv Υ (spot x r z) * r) z :=
      ((hC.diff.differentiableAt (isOpen_ball.mem_nhds (hm z hz))).hasDerivAt.comp z (spot_deriv z)).sub_const _
    obtain ⟨n1, q1⟩ := hB.lift.2 _ (hO z hz)
    obtain ⟨n2, q2⟩ := hα.2 _ (hsub hz)
    rw [d1.deriv] at n1 q1
    rw [d2.deriv] at n2 q2
    have hp : (deriv Υ (spot x r z))⁻¹ * (deriv Υ (spot x r z) * r) = (r : ℂ) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hn : ‖(deriv Υ (spot x r z))⁻¹‖ * ‖deriv Υ (spot x r z) * r‖ = r := by
      rw [← norm_mul, hp, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have e3 : (r : ℂ) * (cis (a (Υ (spot x r z))) * cis (α z)) = r * 1 := by
      have e5 : (r : ℂ) = (‖(deriv Υ (spot x r z))⁻¹‖ : ℂ) * (‖deriv Υ (spot x r z) * r‖ : ℂ) := by
        rw [← Complex.ofReal_mul, hn]
      calc (r : ℂ) * (cis (a (Υ (spot x r z))) * cis (α z))
          = ((‖(deriv Υ (spot x r z))⁻¹‖ : ℂ) * (‖deriv Υ (spot x r z) * r‖ : ℂ)) * (cis (a (Υ (spot x r z))) * cis (α z)) :=
            congrArg (· * (cis (a (Υ (spot x r z))) * cis (α z))) e5
        _ = r * 1 := by rw [mul_mul_mul_comm, ← q1, ← q2, hp, mul_one]
    have e4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') e3
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    exact e4
  have hpre : IsPreconnected (halfDisk 4) := ((convex_halfSpace_im_gt 0).inter (convex_ball 0 4)).isPreconnected
  have hconst : ∀ z ∈ halfDisk 4, ∀ w ∈ halfDisk 4, a (Υ (spot x r z)) + α z = a (Υ (spot x r w)) + α w := fun z hz w hw => by
    have k := N78_Member.const_of_exp_eq_one isOpen_half4 hpre (φ := fun z => ((a (Υ (spot x r z)) + α z : ℝ) : ℂ) * Complex.I)
      ((Complex.continuous_ofReal.comp_continuousOn hc).mul continuousOn_const) hexp hz hw
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero k)
  intro z hz
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 4 := mem_ball_self (by norm_num)
  have hb := near_bot (x := 0) (by simp)
  have hnear : ∀ᶠ u in 𝓝[H] (0 : ℂ), u ∈ halfDisk 4 := half4_near m0 ▸ self_mem_nhdsWithin
  have hs0 : spot x r 0 = x := by simp [spot]
  have hyr : Υ x = (((Υ x).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hC.real x (by linarith)])
  have t1 : Tendsto (fun z => Υ (spot x r z)) (𝓝[H] 0) (𝓝[points (halfDisc c (2 * ε))] (((Υ x).re : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hnear.mono hO⟩
    have := (hYc.continuousAt (isOpen_ball.mem_nhds m0)).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    rwa [hs0, hyr] at this
  have hy : |(Υ x).re + c| < 2 * ε := by
    have h1 := hD 0 (by simp)
    rw [hs0, hyr, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  have t2 : Tendsto α (𝓝[H] 0) (𝓝 0) := by
    have := (hα.1.continuousAt (isOpen_ball.mem_nhds m0)).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    rwa [show α 0 = 0 by simpa using hα0 0 (by norm_num)] at this
  have t3 := ((hB.zero _ hy).comp t1).add t2
  rw [add_zero] at t3
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hnear.mono fun u hu => hconst z hz u hu)) t3

end IGBlueprint.Lib.N79_1FedCon
