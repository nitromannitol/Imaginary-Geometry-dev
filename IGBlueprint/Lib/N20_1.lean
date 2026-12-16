import IGBlueprint.PlaneGrowth
import IGBlueprint.Lib.RadSewB
import QuantumZipper.Proofs.Complex.KoebeBasic

/-!
# Node 20.1: the Schwarz–Harnack bound for the radial inverse maps

The reduction of IG.tex 8710–8718 ("Reduction to a compact tail") uses, for the inverse map
`f_t` of the radial evolution (`f_t(0) = 0`, `f_t'(0) = e^{-t}`, univalent from `D` into `D`),
$$\sup_{|z|\le r}|f_t(z)|\le r\exp\{-t(1-r)/(1+r)\}.$$
Proof: `g = f(z)/z` is holomorphic, nonvanishing (univalence), `|g| ≤ 1` (Schwarz), so
`g = exp(-φ)` with `Re φ ≥ 0`, `φ(0) = t`; Harnack for `Re φ` is Schwarz applied to the Cayley
transform `(φ - t)/(φ + t)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N20_1

/-- Harnack's lower bound for a holomorphic function with nonnegative real part on the unit disk,
real at the center. -/
theorem harnack_re {φ : ℂ → ℂ} {t : ℝ} (ht : 0 < t) (hd : DifferentiableOn ℂ φ (ball 0 1))
    (h0 : φ 0 = t) (hre : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (φ z).re) {z : ℂ} (hz : ‖z‖ < 1) :
    t * (1 - ‖z‖) / (1 + ‖z‖) ≤ (φ z).re := by
  have hne : ∀ w ∈ ball (0 : ℂ) 1, φ w + t ≠ 0 := by
    intro w hw h
    have := congrArg Complex.re h
    simp at this
    linarith [hre w hw]
  set ψ : ℂ → ℂ := fun w => (φ w - t) / (φ w + t) with hψ
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) :=
    (hd.sub_const _).div (hd.add_const _) hne
  have hle : ∀ w ∈ ball (0 : ℂ) 1, ‖φ w - t‖ ≤ ‖φ w + t‖ := by
    intro w hw
    have h1 := hre w hw
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  have hmaps : MapsTo ψ (ball 0 1) (closedBall 0 1) := by
    intro w hw
    rw [mem_closedBall_zero_iff, hψ]
    simp only
    rw [norm_div, div_le_one (norm_pos_iff.2 (hne w hw))]
    exact hle w hw
  have hψ0 : ψ 0 = 0 := by simp [hψ, h0]
  have hs := Complex.norm_le_norm_of_mapsTo_ball hψd hmaps hψ0 hz
  have hz' : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
  have hpos : 0 < ‖φ z + t‖ := norm_pos_iff.2 (hne z hz')
  have hs' : ‖φ z - t‖ ≤ ‖z‖ * ‖φ z + t‖ := by
    have : ‖ψ z‖ = ‖φ z - t‖ / ‖φ z + t‖ := by rw [hψ]; simp only; rw [norm_div]
    rw [this, div_le_iff₀ hpos] at hs
    linarith
  set s := ‖z‖ with hsdef
  have hs0 : 0 ≤ s := norm_nonneg _
  have ha : 0 ≤ (φ z).re := hre z hz'
  have hsq : ‖φ z - t‖ ^ 2 ≤ s ^ 2 * ‖φ z + t‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hs' 2
  set a := (φ z).re
  set b := (φ z).im
  have e1 : ‖φ z - t‖ ^ 2 = (a - t) ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [a, b]; ring
  have e2 : ‖φ z + t‖ ^ 2 = (a + t) ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [a, b]; ring
  rw [e1, e2] at hsq
  rw [div_le_iff₀ (by linarith)]
  by_contra hc
  push_neg at hc
  have h1 : s * (t + a) < t - a := by nlinarith
  have h2 : s ^ 2 * (t + a) ^ 2 < (t - a) ^ 2 := by
    have : 0 ≤ s * (t + a) := by positivity
    nlinarith
  have h3 : s ^ 2 * b ^ 2 ≤ b ^ 2 := by
    have : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg b]
  nlinarith

/-- The decreasing factor of the Harnack bound. -/
theorem harnack_factor_anti {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    (1 - r) / (1 + r) ≤ (1 - s) / (1 + s) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The Schwarz–Harnack bound for a univalent self-map of the disk fixing `0`, with derivative
`e^{-t}` there. -/
theorem norm_le_harnack {f : ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t) (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (hi : InjOn f (ball 0 1)) (h0 : f 0 = 0)
    (hd0 : deriv f 0 = (Real.exp (-t) : ℂ)) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z‖ ≤ ‖z‖ * Real.exp (-(t * (1 - ‖z‖) / (1 + ‖z‖))) := by
  have hz' : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
  set g := dslope f 0 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hd
  have hfg : ∀ w, f w = w * g w := by
    intro w
    have := sub_smul_dslope f 0 w
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hmaps : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    intro w hw
    rw [h0]
    exact ball_subset_closedBall (hm hw)
  have hg1 : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ 1 := by
    intro w hw
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hd hmaps hw
    simpa using this
  have hg0 : g 0 = (Real.exp (-t) : ℂ) := by rw [hg, dslope_same, hd0]
  rw [hfg z, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases ht.eq_or_lt with rfl | htp
  · simpa using hg1 z hz'
  have hgne : ∀ w ∈ ball (0 : ℂ) 1, g w ≠ 0 := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [hg0]; exact_mod_cast (Real.exp_pos _).ne'
    · intro h
      have : f w = f 0 := by rw [hfg w, h, h0, mul_zero]
      exact hw0 (hi hw (mem_ball_self one_pos) this)
  obtain ⟨L, hLd, hL⟩ := QuantumZipper.CA.Koebe.exists_log_of_ne_zero_ball hgd hgne
  set φ : ℂ → ℂ := fun w => L 0 + t - L w with hφ
  have hL0 : Complex.exp (L 0) = (Real.exp (-t) : ℂ) := by
    rw [hL 0 (mem_ball_self one_pos), hg0]
  have hexp : ∀ w ∈ ball (0 : ℂ) 1, g w = Complex.exp (-φ w) := by
    intro w hw
    have e : -φ w = L w + (-(L 0) + -t) := by rw [hφ]; ring
    rw [e, Complex.exp_add, Complex.exp_add, hL w hw, Complex.exp_neg, hL0, Complex.exp_neg]
    rw [Complex.ofReal_exp, Complex.ofReal_neg, ← mul_inv, ← Complex.exp_add]
    simp
  have hnorm : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ = Real.exp (-(φ w).re) := by
    intro w hw
    rw [hexp w hw, Complex.norm_exp, Complex.neg_re]
  have hre : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (φ w).re := by
    intro w hw
    have := hg1 w hw
    rw [hnorm w hw, Real.exp_le_one_iff] at this
    linarith
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    rw [hφ]; exact (differentiableOn_const _).sub hLd
  have hφ0 : φ 0 = t := by rw [hφ]; ring
  have hh := harnack_re htp hφd hφ0 hre hz
  rw [hnorm z hz']
  exact Real.exp_le_exp.2 (by linarith)

/-- Uniform version on the closed disk of radius `r < 1`. -/
theorem norm_le_harnack_of_le {f : ℂ → ℂ} {t r : ℝ} (ht : 0 ≤ t) (hr : r < 1)
    (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (hi : InjOn f (ball 0 1)) (h0 : f 0 = 0)
    (hd0 : deriv f 0 = (Real.exp (-t) : ℂ)) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ r * Real.exp (-(t * (1 - r) / (1 + r))) := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz hr
  refine (norm_le_harnack ht hd hm hi h0 hd0 hz1).trans ?_
  have hfac := harnack_factor_anti (norm_nonneg z) hz
  have : t * (1 - r) / (1 + r) ≤ t * (1 - ‖z‖) / (1 + ‖z‖) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hfac ht
  exact mul_le_mul hz (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    ((norm_nonneg z).trans hz)


/-! ## The radial inverse maps -/

section Radial

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadGen IGBlueprint.Lib.RadSew
open scoped NNReal

variable {W : Angle} {T : ℝ≥0}

theorem radialDomain_subset : radialDomain W T ⊆ D := by
  rintro z ⟨y, hy0, hyD, -⟩
  rw [← hy0]; exact hyD ⟨le_rfl, T.coe_nonneg⟩

/-- The inverse radial map has derivative `e^{-T}` at the center. -/
theorem deriv_radialInv_zero (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    deriv (radialInv W T) 0 = (Real.exp (-(T : ℝ)) : ℂ) := by
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hf : DifferentiableAt ℂ (radialInv W T) 0 :=
    (radialInv_differentiableOn hW 0 h0D).differentiableAt (isOpen_ball.mem_nhds h0D)
  have hg : HasDerivAt (radialMap W T) (Real.exp T : ℂ) (radialInv W T 0) := by
    rw [radialInv_zero hW]; exact hasDerivAt_radialMap_zero hW
  have hc := hg.comp 0 hf.hasDerivAt
  have hid : HasDerivAt (radialMap W T ∘ radialInv W T) 1 0 := by
    refine (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds h0D] with z hz
    exact (invOn_radial hW).1 hz
  have e := hc.unique hid
  have hne : (Real.exp T : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [Real.exp_neg, Complex.ofReal_inv]
  exact eq_inv_of_mul_eq_one_right e

/-- The Schwarz–Harnack bound for the inverse radial map. -/
theorem norm_radialInv_le (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖radialInv W T z‖ ≤ r * Real.exp (-((T : ℝ) * (1 - r) / (1 + r))) := by
  refine norm_le_harnack_of_le T.coe_nonneg hr (radialInv_differentiableOn hW) ?_
    (injOn_radialInv hW) (radialInv_zero hW) (deriv_radialInv_zero hW) hz
  intro w hw
  exact radialDomain_subset (radialInv_spec hW hw).1

/-- Restart: a tail of the restarted tip in the disk of radius `r < 1` is carried by the inverse
map at the restart time into the disk of radius `r e^{-s(1-r)/(1+r)}`. -/
theorem norm_radialTip_add_le (hW : Continuous W) {s u : ℝ≥0}
    (hcs : ContinuousOn (radialInv W s) (closure D))
    (hcr : ContinuousOn (radialInv (shiftW W s) u) (closure D)) {r : ℝ} (hr : r < 1)
    (hb : ‖radialTip (shiftW W s) u‖ ≤ r) :
    ‖radialTip W (s + u)‖ ≤ r * Real.exp (-((s : ℝ) * (1 - r) / (1 + r))) := by
  rw [radialTip_add hW hcs hcr]
  exact norm_radialInv_le (contW hW s) hr hb

/-- The same in the notation of `Radial`. -/
theorem norm_tip_add_le (x : Radial) (hW : Continuous x.W) {s u : ℝ≥0}
    (hcs : ContinuousOn (x.inv s) (closure D))
    (hcr : ContinuousOn ((x.rest s).inv u) (closure D)) {r : ℝ} (hr : r < 1)
    (hb : ‖(x.rest s).tip u‖ ≤ r) :
    ‖x.tip (s + u)‖ ≤ r * Real.exp (-((s : ℝ) * (1 - r) / (1 + r))) :=
  norm_radialTip_add_le hW hcs hcr hr hb

/-- Restart for the target domains: the domain at `s + u` is the image of the restarted domain. -/
theorem radialDomain_add (hW : Continuous W) (s u : ℝ≥0) :
    radialDomain W (s + u) = radialInv W s '' radialDomain (shiftW W s) u := by
  rw [← (bijOn_radialInv (contW hW (s + u))).image_eq,
    ← (bijOn_radialInv (contW (continuous_shiftW hW s) u)).image_eq, image_image]
  exact image_congr fun w hw => radialInv_add hW hw

/-- The closure of a target domain is compact. -/
theorem isCompact_closure_radialDomain : IsCompact (closure (radialDomain W T)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure
    ((Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset radialDomain_subset).closure

/-- Compact containment of a target closure is carried through a restart. -/
theorem closure_radialDomain_add_subset (hW : Continuous W) {s u : ℝ≥0}
    (h : closure (radialDomain (shiftW W s) u) ⊆ D) :
    closure (radialDomain W (s + u)) ⊆ D := by
  have hc : ContinuousOn (radialInv W s) D :=
    (radialInv_differentiableOn (contW hW s)).continuousOn
  have hK : IsCompact (radialInv W s '' closure (radialDomain (shiftW W s) u)) :=
    isCompact_closure_radialDomain.image_of_continuousOn (hc.mono h)
  rw [radialDomain_add hW]
  refine (closure_minimal (image_mono subset_closure) hK.isClosed).trans ?_
  rintro _ ⟨w, hw, rfl⟩
  exact radialDomain_subset (radialInv_spec (contW hW s) (h hw)).1

end Radial

/-! ## The whole-plane trace from its first inward chart -/

section Plane

open IGBlueprint
open scoped NNReal

theorem pt_mem_closure_disc {z : ℂ} (hz : ‖z‖ < 1) : pt z ∈ closure disc :=
  subset_closure ⟨z, mem_ball_zero_iff.2 hz, rfl⟩

/-- On a generated whole-plane ray, convergence of the inward tip at cut `0` to the center gives
convergence of the trace to infinity. -/
theorem tendsto_pole_of_inward (a : PlaneRay) (hg : a.generated)
    (h : Tendsto (a.inward 0).tip atTop (𝓝 0)) : Tendsto (pt ∘ a.η) atTop (𝓝 pole) := by
  obtain ⟨-, -, -, hs⟩ := hg 0
  obtain ⟨-, ⟨⟨⟨-, hcont⟩, hpole, -⟩, -⟩, -, -⟩ := hs 0 le_rfl
  set r := a.inward 0
  have hstep : ∀ t : ℝ≥0, a.inv 0 (pt (r.tip t)) = pt (a.η (0 + (t : ℝ))) := by
    intro t
    obtain ⟨-, -, -, hs'⟩ := hg t
    exact ((hs' 0 t.coe_nonneg).2.2.2 t (by simp)).2.1
  have h1 : Tendsto (fun t : ℝ≥0 => pt (r.tip t)) atTop (𝓝[closure disc] (pt 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto 0).comp h, ?_⟩
    have := h.eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos)
    filter_upwards [this] with t ht
    exact pt_mem_closure_disc (mem_ball_zero_iff.1 ht)
  have h2 : ContinuousWithinAt (a.inv 0) (closure disc) (pt 0) :=
    hcont (pt 0) (pt_mem_closure_disc (by simp))
  have h3 := (hpole ▸ h2.tendsto).comp h1
  have h4 := h3.comp tendsto_real_toNNReal_atTop
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply]
  rw [hstep, Real.coe_toNNReal _ ht, zero_add]

end Plane

end IGBlueprint.Lib.N20_1
