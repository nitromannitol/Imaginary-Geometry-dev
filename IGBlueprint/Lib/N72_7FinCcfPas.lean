import IGBlueprint.Lib.N72_7FinCcfFld

/-!
# Node 72.7, `CcpField`: the passage field in the chart of the corner, with its turns

`ac_lift`: `ac` is an argument of the chart. `ac_zero`: it vanishes on the negative line, so it is the argument of `FlatArg`. `field_cor`: the passage field on the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ccf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_5Fin (mE passageField)
open IGBlueprint.Lib.N72_0Fin.Ltc (Us norm_inv pts_Us dom_sub)
open IGBlueprint.Lib.N72_6Fin (up_sub)
open IGBlueprint.Lib.N72_6Fin.Car (padd passage_eq padd_cont proj_val)
open IGBlueprint.Lib.N47_2FinLaw (ar0 ar0_eq_arg ar0_argOf ar0_cont ar0_pos argMul argDiv)
open IGBlueprint.Lib.N72_7Fin.Abf
open IGBlueprint.Lib.N72_7Fin.Abt (yy yy_H yy_cont yy_up th cov cov_log ar_F_cont mu_H ne_of_H exp_D arg_ninv ls)
open QuantumZipper (Hbar)

variable {v : ℝ≥0} {p : ConeProfile} {x : DiskPair} {ρ : ℝ}

local notation "A₀" => corA p x v

theorem loc_eq (hρ : 0 < ρ) (hA : AllGen x.1.W) {z : ℂ} (hz : z ∈ H) : localCoord (corF p x v ρ) z = -((radialCoverInv x.1.W v) (xi A₀ ρ z))⁻¹ := congrArg value (corF_pt hρ hA hz).2

theorem loc_H (hρ : 0 < ρ) (hA : AllGen x.1.W) : MapsTo (localCoord (corF p x v ρ)) H H := fun z hz => by
  rw [loc_eq hρ hA hz]; exact N47_2FinLaw.conf_neginv.maps (corF_pt (p := p) (v := v) hρ hA hz).1

theorem loc_pt (hρ : 0 < ρ) (hA : AllGen x.1.W) {z : ℂ} (hz : z ∈ H) : corF p x v ρ (pt z) = pt (localCoord (corF p x v ρ) z) := by
  rw [loc_eq hρ hA hz]; exact (corF_pt hρ hA hz).2

theorem loc_deriv (hρ : 0 < ρ) (hA : AllGen x.1.W) {z : ℂ} (hz : z ∈ H) : HasDerivAt (localCoord (corF p x v ρ))
    (deriv (radialCoverInv x.1.W v) (xi A₀ ρ z) / ((radialCoverInv x.1.W v) (xi A₀ ρ z) * (radialCoverInv x.1.W v) (xi A₀ ρ z)) * deriv (xi A₀ ρ) z) z := by
  have hP := (cov (v := v) hA).plate
  have hH : IsOpen H := N59_2Fin.isOpen_uh
  have hY := xi_H (A := A₀) hρ hz
  have n1 : (radialCoverInv x.1.W v) (xi A₀ ρ z) ≠ 0 := ne_of_H (hP.up hY)
  have d1 : HasDerivAt (radialCoverInv x.1.W v) (deriv (radialCoverInv x.1.W v) (xi A₀ ρ z)) (xi A₀ ρ z) := (hP.hol.differentiableAt (hH.mem_nhds hY)).hasDerivAt
  have d2 := (xi_deriv (A := A₀) (ρ := ρ) z hz).differentiableAt.hasDerivAt
  have d3 := ((d1.comp z d2).fun_inv n1).neg
  have h1 : localCoord (corF p x v ρ) =ᶠ[𝓝 z] fun z => -(((radialCoverInv x.1.W v) ∘ xi A₀ ρ) z)⁻¹ := by
    filter_upwards [hH.mem_nhds hz] with u hu using loc_eq hρ hA hu
  refine (d3.congr_of_eventuallyEq h1).congr_deriv ?_
  simp only [Function.comp]
  field_simp

theorem loc_diff (hρ : 0 < ρ) (hA : AllGen x.1.W) : DifferentiableOn ℂ (localCoord (corF p x v ρ)) H := fun _ hz =>
  (loc_deriv hρ hA hz).differentiableAt.differentiableWithinAt

/-- **`ac` is an argument of the chart.** -/
theorem ac_lift (hρ : 0 < ρ) (hA : AllGen x.1.W) : Lift H (localCoord (corF p x v ρ)) (ac x.1.W v A₀ ρ) := by
  have hP := (cov (v := v) hA).plate
  have cx : ContinuousOn (xi A₀ ρ) H := xi_cont.mono up_ne
  have hm : MapsTo (xi A₀ ρ) H H := fun z hz => xi_H hρ hz
  refine ⟨((hP.lift.1.comp cx hm).sub (continuousOn_const.mul ((ar_F_cont hP).comp cx hm))).add (bc_lift hρ).1, fun z hz => ?_⟩
  have hY := xi_H (A := A₀) hρ hz
  have n1 : (radialCoverInv x.1.W v) (xi A₀ ρ z) ≠ 0 := ne_of_H (hP.up hY)
  rw [(loc_deriv hρ hA hz).deriv]
  convert argMul (argDiv (hP.lift.2 _ hY) (argMul (ar0_argOf n1) (ar0_argOf n1))) ((bc_lift (A := A₀) hρ).2 z hz) using 1
  unfold ac; ring

/-- **It vanishes on the negative line.** -/
theorem ac_zero (hρ : 0 < ρ) (hA : AllGen x.1.W) (hr : ∀ s ∈ Ioo (A₀ - ρ) A₀, ∃ b : ℝ, 0 < b ∧ (radialCoverInv x.1.W v) (s : ℂ) = b) {y : ℝ} (hy : y < 0) :
    Tendsto (ac x.1.W v A₀ ρ) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  have hP := (cov (v := v) hA).plate
  obtain ⟨θ, hθ, e⟩ := xi_neg (A := A₀) hρ hy
  obtain ⟨b, hb, eb⟩ := hr θ hθ
  have hy8 : (y : ℂ) ≠ 8 := fun h => by
    have h1 : y = 8 := by exact_mod_cast h
    linarith
  have hyu : (y : ℂ) ∈ {z : ℂ | 0 ≤ z.im} ∩ {8}ᶜ := ⟨(Complex.ofReal_im y).ge, hy8⟩
  have c1 : Tendsto (xi A₀ ρ) (𝓝[H] (y : ℂ)) (𝓝[H] (θ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using xi_H hρ hz⟩
    have := (xi_cont (A := A₀) (ρ := ρ) (y : ℂ) hyu).tendsto
    rw [e] at this
    exact this.mono_left (nhdsWithin_mono _ up_ne)
  have t1 := (th_arc hA (v := v) (l := A₀ - ρ) (r := A₀) (fun s hs => by obtain ⟨b, -, h⟩ := hr s hs; rw [h]; exact Complex.ofReal_im b) hθ).comp c1
  have t2 : Tendsto (fun z => ar0 ((radialCoverInv x.1.W v) (xi A₀ ρ z))) (𝓝[H] (y : ℂ)) (𝓝 0) := by
    have h1 : ContinuousWithinAt (radialCoverInv x.1.W v) H (θ : ℂ) := (hP.cont _ (real_mem θ)).mono fun _ => up_sub
    have h2 : ContinuousAt ar0 ((radialCoverInv x.1.W v) (θ : ℂ)) := by rw [eb]; exact ar0_cont (Complex.ofReal_im b).ge (Complex.ofReal_ne_zero.2 hb.ne')
    have h3 := (h2.comp_continuousWithinAt h1).tendsto
    simp only [Function.comp_apply] at h3
    rw [eb, ar0_pos hb] at h3
    exact h3.comp c1
  have h0 := mo_neg hy
  have h1 : |y / (16 - 2 * y)| < 1 / 2 := abs_lt.2 ⟨h0.1, by linarith [h0.2]⟩
  have t3 : Tendsto (bc A₀ ρ) (𝓝[H] (y : ℂ)) (𝓝 0) := by
    have hs : 16 - 2 * (y : ℂ) = ((16 - 2 * y : ℝ) : ℂ) := by push_cast; ring
    have a1 : ContinuousWithinAt am H (y : ℂ) := (am_at (by rw [hs]; exact Complex.ofReal_mem_slitPlane.2 (by linarith))).continuousWithinAt
    have a2 : ContinuousWithinAt (fun z => ta A₀ ρ (mo z)) H (y : ℂ) := by
      have h2 : ContinuousWithinAt mo H (y : ℂ) := (mo_deriv hy8).continuousAt.continuousWithinAt
      have h3 : ContinuousWithinAt (ta A₀ ρ) {z | 0 ≤ z.im} (mo y) := ta_at (mo_up (Complex.ofReal_im y).ge) (by
        rw [mo_real]; exact mu_lt (Complex.ofReal_im _).ge (by rwa [Complex.norm_real]))
      exact h3.comp h2 fun z hz => mo_up (up_sub hz)
    have a3 : ContinuousWithinAt (fun z => (xi A₀ ρ z).re) H (y : ℂ) := (Complex.continuous_re.continuousAt.comp_continuousWithinAt (xi_cont (y : ℂ) hyu)).mono up_ne
    have a4 : ContinuousWithinAt (bc A₀ ρ) H (y : ℂ) := (a2.add a1).sub (continuousWithinAt_const.add a3)
    have a5 : bc A₀ ρ y = 0 := by
      have b1 := ta_real (y := A₀) (ρ := ρ) h1
      have b2 : am y = 0 := by unfold am; rw [hs, Complex.arg_ofReal_of_nonneg (by linarith)]; simp
      unfold bc twc
      rw [mo_real, b1, b2, (xi_real h1).1, Complex.ofReal_re, mo_real]; ring
    have := a4.tendsto
    rwa [a5] at this
  have := (t1.sub (t2.const_mul 2)).add t3
  rw [mul_zero, sub_zero, add_zero] at this
  exact this

/-- The argument of `FlatArg` is `ac`. -/
theorem flat_eq (hρ : 0 < ρ) (hA : AllGen x.1.W) (hr : ∀ s ∈ Ioo (A₀ - ρ) A₀, ∃ b : ℝ, 0 < b ∧ (radialCoverInv x.1.W v) (s : ℂ) = b) {a : ℂ → ℝ} (ha : FlatArg (corF p x v ρ) a) :
    EqOn a (ac x.1.W v A₀ ρ) H := by
  have h1 := ac_lift (p := p) (v := v) hρ hA
  have hc : ((-1 : ℝ) : ℂ) ∈ closure H := N47_2FinLaw.cl_iff.2 (by simp)
  exact N5_3LiftDivide.arg_lifts_eq_of_boundary_limit N72_6Fin.conv_H.isPreconnected ha.1.1 h1.1 ha.1.2 h1.2 hc (ha.2 (-1) (by norm_num)).2 (ac_zero hρ hA hr (by norm_num))

/-- **The passage field in the chart of the corner.** -/
theorem field_cor (hK : 0 < p.K) (hρ : 0 < ρ) (hπ : ρ ≤ π) (hA : AllGen x.1.W) {a : ℂ → ℝ} (ha : EqOn a (ac x.1.W v A₀ ρ) H) :
    passageField p x (corF p x v ρ) a =
      pullAdd hWin (phc A₀ ρ) (adc p A₀ ρ) (-(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2)) := by
  have hN := norm_inv (T := v) hA
  obtain ⟨⟨l1, -⟩, l2, -⟩ := logs_spec hN
  have l1 : DifferentiableOn ℂ (logRatio D (x.1.inv v) (-(v:ℝ))) D := l1
  have l2 : DifferentiableOn ℂ (logDeriv D (x.1.inv v) (-(v:ℝ))) D := l2
  obtain ⟨i1, i2⟩ := N46_3Fin.chart_conf hN
  have i1 : DifferentiableOn ℂ (x.1.inv v) D := i1
  have i3 : InjOn (x.1.inv v) D := i2.injOn
  have i4 : MapsTo (x.1.inv v) D D := fun z hz => by
    have h1 : x.1.inv v z ∈ points (Us x.1.W v) := i2.mapsTo hz
    rw [pts_Us hA] at h1; exact dom_sub hA h1
  have hD : points dWin = D := N46_1Noise.dpts
  have hφ : MapsTo (phc A₀ ρ) H D := fun z hz => phc_D hρ hz
  set C : ℂ → ℝ := fun z => p.circular.strength p.K * (logRatio D (x.1.inv v) (-(v:ℝ)) z).im - chi p.K * (logDeriv D (x.1.inv v) (-(v:ℝ)) z).im +
    -p.b * (logRatio D (x.1.inv v) (-(v:ℝ)) z).re with hC
  have cC : ContinuousOn C (points dWin) := by
    rw [hD]
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn l1.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn l2.continuousOn))).add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn l1.continuousOn))
  rw [← hD] at i1 i3
  have i4' : MapsTo (x.1.inv v) (points dWin) (points dWin) := by rw [hD]; exact i4
  have cN : ContinuousOn (fun z => -C z) (points dWin) := cC.neg
  have e1 : -(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2) = pullAdd dWin (x.1.inv v) (fun z => -C z) (-x.2) := by
    have h1 := N34_5FinDsk.pull_neg (h := x.2) i1 i3 i4' cN
    simp only [neg_neg] at h1
    exact h1.symm
  have hφ' : MapsTo (phc A₀ ρ) (points hWin) (points dWin) := fun z hz => by rw [hD]; exact hφ hz
  have cx : ContinuousOn (xi A₀ ρ) (points hWin) := xi_cont.mono up_ne
  have cad : ContinuousOn (adc p A₀ ρ) (points hWin) :=
    ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cx))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cx))).sub (continuousOn_const.mul (twc_lift hρ).1)
  -- the turn of the chart
  have ht : ∀ z ∈ H, coverTurn (localCoord (corF p x v ρ) z) = logRatio D (x.1.inv v) (-(v:ℝ)) (phc A₀ ρ z) + Complex.I * xi A₀ ρ z := fun z hz => by
    have h1 := ne_of_H (corF_pt (p := p) (v := v) hρ hA hz).1
    have h2 : coverTurn (localCoord (corF p x v ρ) z) = Complex.I * (radialCoverInv x.1.W v) (xi A₀ ρ z) := by
      rw [loc_eq hρ hA hz]; unfold coverTurn; field_simp
    rw [h2, cov_log hA (xi_H hρ hz)]; rfl
  have hv : ∀ z ∈ H, localCoord (coneProjection ∘ corF p x v ρ) z = x.1.inv v (phc A₀ ρ z) := fun z hz => by
    rw [proj_val (fun _ hz => loc_pt hρ hA hz) (loc_H hρ hA) hz]
    have h1 := ne_of_H (corF_pt (p := p) (v := v) hρ hA hz).1
    have h2 : coverTurn (localCoord (corF p x v ρ) z) = Complex.I * (radialCoverInv x.1.W v) (xi A₀ ρ z) := by
      rw [loc_eq hρ hA hz]; unfold coverTurn; field_simp
    rw [h2]
    exact (radialCoverInv_spec hA.cont (hA.gen0 v)).2.2.2.2.2.1 _ (up_sub (xi_H hρ hz))
  rw [e1, N4_6FieldCompose.pullAdd_comp i1 i3 i4' cN phc_diff (phc_inj hρ hπ) hφ' cad, passage_eq]
  refine N14_1.pullAdd_congrOn (show EqOn _ _ (points hWin) from fun z hz => hv z hz) (fun z hz => ?_) _
  have h1 := ht z hz
  have h3 : (coverTurn (localCoord (corF p x v ρ) z)).im = (logRatio D (x.1.inv v) (-(v:ℝ)) (phc A₀ ρ z)).im + (xi A₀ ρ z).re := by rw [h1]; simp
  have h4 : (coverTurn (localCoord (corF p x v ρ) z)).re = (logRatio D (x.1.inv v) (-(v:ℝ)) (phc A₀ ρ z)).re - (xi A₀ ρ z).im := by rw [h1]; simp; ring
  have h5 : (localCoord (corF p x v ρ) z).arg = π - ar0 ((radialCoverInv x.1.W v) (xi A₀ ρ z)) := by rw [loc_eq hρ hA hz]; exact arg_ninv (corF_pt (p := p) (v := v) hρ hA hz).1
  have h6 : th x.1.W v (xi A₀ ρ z) = (logDeriv D (x.1.inv v) (-(v:ℝ)) (phc A₀ ρ z)).im - (logRatio D (x.1.inv v) (-(v:ℝ)) (phc A₀ ρ z)).im := by
    unfold th ls; rw [Complex.sub_im]; rfl
  show padd p (corF p x v ρ) a z = -C (phc A₀ ρ z) + adc p A₀ ρ z
  unfold padd adc
  simp only [hC]
  rw [ha hz, h3, h4, h5, N72_5Fin.chi_dual' hK]
  unfold ac bc
  rw [h6]
  ring

end IGBlueprint.Lib.N72_7Fin.Ccf
