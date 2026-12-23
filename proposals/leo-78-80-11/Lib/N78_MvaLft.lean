import IGBlueprint.Lib.N78_MvaRef
import IGBlueprint.Lib.N29_5FinLog

/-!
# Node 78.1: the argument of the chart of the larger domain

`lift_H`: a chart of the half plane has an argument. `lift_norm`: if `φ = ψ ∘ μ` and `μ` has positive real reflections along an interval, then `ψ` has an
argument `b` with `a - b ∘ μ → 0` along the whole interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mva

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec5.Aux61TwoS (IsPosReflect)

theorem cis_real (x : ℝ) : cis x = Complex.exp (x * Complex.I) := rfl

theorem cis_int (n : ℤ) (x : ℝ) : cis (x + 2 * π * n) = cis x := by
  rw [cis_real, cis_real]
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by push_cast; ring⟩

theorem lift_H {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ H) (hi : InjOn ψ H) : ∃ b, Lift H ψ b := by
  have ho := QuantumZipper.isOpen_H
  have hne : ∀ z ∈ H, deriv ψ z ≠ 0 := fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn ho hd hi hz
  obtain ⟨ℓ, h1, h2⟩ := N29_5Fin.exists_log_convex (convex_halfSpace_im_gt 0) ho
    ⟨Complex.I, by show 0 < Complex.I.im; simp⟩ (hd.deriv ho).continuousOn hne
  refine ⟨fun z => (ℓ z).im, Complex.continuous_im.comp_continuousOn h1, fun z hz => ⟨hne z hz, ?_⟩⟩
  rw [← h2 z hz, Complex.norm_exp, cis_real, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

theorem lift_add_int {ψ : ℂ → ℂ} {b : ℂ → ℝ} (h : Lift H ψ b) (n : ℤ) : Lift H ψ fun z => b z + 2 * π * n :=
  ⟨h.1.add continuousOn_const, fun z hz => ⟨(h.2 z hz).1, by rw [cis_int]; exact (h.2 z hz).2⟩⟩

/-- The quotient of two arguments. -/
theorem argOf_mul {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hzw : ArgOf y (z * w)) : ArgOf (y - x) w := by
  have hw : w ≠ 0 := right_ne_zero_of_mul hzw.1
  have hcx : cis x ≠ 0 := Complex.exp_ne_zero _
  have hnz : (‖z‖ : ℂ) ≠ 0 := by simpa using hz.1
  refine ⟨hw, ?_⟩
  have e : cis (y - x) * cis x = cis y := by
    rw [cis_real, cis_real, cis_real, ← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : z * w = (‖z‖ : ℂ) * (‖w‖ : ℂ) * cis y := by
    have := hzw.2
    rwa [norm_mul, Complex.ofReal_mul] at this
  refine mul_left_cancel₀ (mul_ne_zero hnz hcx) ?_
  calc (‖z‖ : ℂ) * cis x * w = z * w := by rw [← hz.2]
    _ = (‖z‖ : ℂ) * (‖w‖ : ℂ) * cis y := h1
    _ = (‖z‖ : ℂ) * cis x * ((‖w‖ : ℂ) * cis (y - x)) := by rw [← e]; ring

variable {s t : ℝ}

/-- A continuous argument of `μ'` has one value `2 π n` along the interval. -/
theorem arg_const {μ : ℂ → ℂ} {A : ℂ → ℝ} (hA : Lift H μ A) (hst : s < t)
    (hr : ∀ x ∈ Ioo s t, ∃ G r, IsPosReflect μ G x r) : ∃ n : ℤ, ∀ x ∈ Ioo s t, Tendsto A (𝓝[H] (x : ℂ)) (𝓝 (2 * π * n)) := by
  have key : ∀ x : ℝ, ∃ n : ℤ, x ∈ Ioo s t → Tendsto A (𝓝[H] (x : ℂ)) (𝓝 (2 * π * n)) := fun x => by
    by_cases hx : x ∈ Ioo s t
    · obtain ⟨G, r, h⟩ := hr x hx
      have hne : ∀ z ∈ H, deriv μ z ≠ 0 := fun z hz => (hA.2 z hz).1
      -- the logarithm of the derivative
      obtain ⟨n, hn⟩ := h.exists_int_tendsto_im (L := fun z => ((Real.log ‖deriv μ z‖ : ℝ) : ℂ) + (A z : ℂ) * Complex.I) (by
          have ho : IsOpen (H ∩ ball (x : ℂ) r) := QuantumZipper.isOpen_H.inter isOpen_ball
          have hd : ContinuousOn (deriv μ) (H ∩ ball (x : ℂ) r) := ((h.diff.mono inter_subset_right).congr
            (fun z hz => (h.eqOn hz).symm)).deriv ho |>.continuousOn
          exact (Complex.continuous_ofReal.comp_continuousOn (hd.norm.log fun z hz => norm_ne_zero_iff.2 (hne z hz.1))).add
            ((Complex.continuous_ofReal.comp_continuousOn (hA.1.mono inter_subset_left)).mul continuousOn_const))
        fun z hz => by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne z hz.1))]
          exact (hA.2 z hz.1).2.symm
      exact ⟨n, fun _ => hn.congr fun z => by simp⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose n hn using key
  have hloc : ContinuousOn n (Ioo s t) := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ∀ᶠ u in 𝓝[H] (x : ℂ), |A u - 2 * π * n x| < 1 := by
      have := (hn x hx).eventually (Metric.ball_mem_nhds _ one_pos)
      exact this.mono fun u hu => by rwa [Real.dist_eq] at hu
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have h3 : ∀ᶠ y : ℝ in 𝓝 x, n y = n x := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2, Metric.ball_mem_nhds x hε] with y hy hyε
      have hyb : (y : ℂ) ∈ ball (x : ℂ) ε := by
        rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]; exact hyε
      have h4 : ∀ᶠ u in 𝓝[H] (y : ℂ), |A u - 2 * π * n x| ≤ 1 := by
        filter_upwards [inter_mem_nhdsWithin H (isOpen_ball.mem_nhds hyb)] with u hu
        exact (h2 ⟨hu.2, hu.1⟩ : |A u - 2 * π * n x| < 1).le
      have := bot_real' y
      have h5 : |2 * π * n y - 2 * π * n x| ≤ 1 := le_of_tendsto ((hn y hy).sub_const _).abs h4
      by_contra hne
      have h6 : (1 : ℝ) ≤ |((n y - n x : ℤ) : ℝ)| := by
        have := Int.one_le_abs (sub_ne_zero.2 hne)
        exact_mod_cast this
      rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos, ← Int.cast_sub] at h5
      nlinarith [Real.pi_gt_three]
    exact (tendsto_const_nhds (x := n x)).congr' (h3.mono fun _ h => h.symm)
  refine ⟨n ((s + t) / 2), fun x hx => ?_⟩
  rw [isPreconnected_Ioo.constant hloc (x := (s + t) / 2) ⟨by linarith, by linarith⟩ hx]
  exact hn x hx

/-- **The argument of the second chart.** -/
theorem lift_norm {φ ψ μ : ℂ → ℂ} {a : ℂ → ℝ} (ha : Lift H φ a) (hψd : DifferentiableOn ℂ ψ H) (hψi : InjOn ψ H) (hμd : DifferentiableOn ℂ μ H)
    (hμ : MapsTo μ H H) (he : ∀ u ∈ H, ψ (μ u) = φ u) (hst : s < t) (hr : ∀ x ∈ Ioo s t, ∃ G r, IsPosReflect μ G x r) :
    ∃ b, Lift H ψ b ∧ ∀ x ∈ Ioo s t, Tendsto (fun u => a u - b (μ u)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have ho := QuantumZipper.isOpen_H
  obtain ⟨b₀, hb₀⟩ := lift_H hψd hψi
  have hA : Lift H μ fun u => a u - b₀ (μ u) := by
    refine ⟨ha.1.sub (hb₀.1.comp hμd.continuousOn hμ), fun u hu => argOf_mul (hb₀.2 _ (hμ hu)) ?_⟩
    have h1 : deriv φ u = deriv ψ (μ u) * deriv μ u := by
      have h2 : φ =ᶠ[𝓝 u] ψ ∘ μ := mem_of_superset (ho.mem_nhds hu) fun v hv => (he v hv).symm
      rw [h2.deriv_eq]
      exact ((hψd.differentiableAt (ho.mem_nhds (hμ hu))).hasDerivAt.comp u (hμd.differentiableAt (ho.mem_nhds hu)).hasDerivAt).deriv
    rw [← h1]; exact ha.2 u hu
  obtain ⟨n, hn⟩ := arg_const hA hst hr
  refine ⟨_, lift_add_int hb₀ n, fun x hx => ?_⟩
  have := (hn x hx).sub_const (2 * π * n)
  rw [sub_self] at this
  exact this.congr fun u => by ring

end IGBlueprint.Lib.N78_Mva
