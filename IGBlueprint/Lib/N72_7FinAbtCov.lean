import IGBlueprint.Lib.N72_7FinAbtAng
import IGBlueprint.Lib.N72_7FinAbfId
import IGBlueprint.Lib.N23_1FinFold

/-!
# Node 72.7, `AbvTurn`: the lifted chart at a time

`th W v`: the argument of the derivative of `radialCoverInv W v`, normalised at `i ∞`. `cov`: the lifted chart is a `Cov`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_0Fin.Ltc (norm_inv)
open QuantumZipper (Hbar)

variable {W : Angle} {v : ℝ≥0}

/-- The logarithm of the derivative, on the disc. -/
def ls (W : Angle) (v : ℝ≥0) (ζ : ℂ) : ℂ := logDeriv D (radialInv W v) (-(v : ℝ)) ζ - logRatio D (radialInv W v) (-(v : ℝ)) ζ

/-- **The normalised argument of the derivative of the lifted chart.** -/
def th (W : Angle) (v : ℝ≥0) (ξ : ℂ) : ℝ := (ls W v (Complex.exp (Complex.I * ξ))).im

theorem exp_D {ξ : ℂ} (h : ξ ∈ H) : Complex.exp (Complex.I * ξ) ∈ D := by
  refine mem_ball_zero_iff.2 ?_
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have : (Complex.I * ξ).re = -ξ.im := by simp
  rw [this]; exact neg_lt_zero.2 h

theorem logs (hA : AllGen W) : (DifferentiableOn ℂ (logRatio D (radialInv W v) (-(v:ℝ))) D ∧
    ∀ z ∈ D, z ≠ 0 → Complex.exp (logRatio D (radialInv W v) (-(v:ℝ)) z) = radialInv W v z / z) ∧
      DifferentiableOn ℂ (logDeriv D (radialInv W v) (-(v:ℝ))) D ∧ ∀ z ∈ D, Complex.exp (logDeriv D (radialInv W v) (-(v:ℝ)) z) = deriv (radialInv W v) z :=
  Abf.logs_spec (norm_inv (T := v) hA)

/-- The two logarithms agree at the centre. -/
theorem ls_zero (hA : AllGen W) : ls W v 0 = 0 := by
  have hn := norm_inv (T := v) hA
  obtain ⟨hd, hb⟩ := N46_3Fin.chart_conf hn
  have hd : DifferentiableOn ℂ (radialInv W v) D := hd
  have hb : InjOn (radialInv W v) D := hb.injOn
  have h00 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hF0 : radialInv W v 0 = 0 := congrArg value hn.2.1
  have hne : ∀ w ∈ D, deriv (radialInv W v) w ≠ 0 := fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hb hw
  have h0 : deriv (radialInv W v) 0 = Complex.exp ((-(v:ℝ) : ℝ) : ℂ) := hn.2.2.trans (Complex.ofReal_exp _)
  have hq : DifferentiableOn ℂ (fun z => if z = 0 then deriv (radialInv W v) 0 else radialInv W v z / z) D := by
    have h1 : DifferentiableOn ℂ (dslope (radialInv W v) 0) D := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hd
    refine h1.congr fun z _ => ?_
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hz, dslope_same]
    · rw [ite_eq_right hz, dslope_of_ne _ hz, slope_def_field, hF0, sub_zero, sub_zero]
  have k1 := N21_1Pair.logAt_disk_spec (v := ((-(v:ℝ) : ℝ) : ℂ)) hq (fun w hw => by
    by_cases hz : w = 0
    · simp only [hz, ite_eq_left]; exact hne 0 h00
    · simp only [hz, ite_eq_right, not_false_eq_true]
      exact div_ne_zero (fun e => hz (hb hw h00 (e.trans hF0.symm))) hz) (by rw [ite_eq_left rfl]; exact h0)
  have k2 := N21_1Pair.logAt_disk_spec (hd.deriv isOpen_ball) hne h0
  have e1 : logRatio D (radialInv W v) (-(v:ℝ)) 0 = _ := k1.2.1
  have e2 : logDeriv D (radialInv W v) (-(v:ℝ)) 0 = _ := k2.2.1
  unfold ls
  rw [e1, e2, sub_self]

/-- The derivative of the lifted chart. -/
theorem deriv_ph (hA : AllGen W) {ξ : ℂ} (h : ξ ∈ H) : deriv (radialCoverInv W v) ξ = Complex.exp (ls W v (Complex.exp (Complex.I * ξ))) := by
  obtain ⟨-, s2, -, -, -, s6, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  obtain ⟨⟨-, l2⟩, -, l4⟩ := logs (v := v) hA
  have hO : IsOpen H := N59_2Fin.isOpen_uh
  have hζ := exp_D h
  set ζ := Complex.exp (Complex.I * ξ) with hz
  have hz0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hd : DifferentiableOn ℂ (radialInv W v) D := (N46_3Fin.chart_conf (norm_inv (T := v) hA)).1
  have d1 : HasDerivAt (fun ξ => Complex.exp (Complex.I * radialCoverInv W v ξ)) (Complex.exp (Complex.I * radialCoverInv W v ξ) * (Complex.I * deriv (radialCoverInv W v) ξ)) ξ :=
    (((s2.differentiableAt (hO.mem_nhds h)).hasDerivAt).const_mul Complex.I).cexp
  have d2 : HasDerivAt (fun ξ : ℂ => Complex.exp (Complex.I * ξ)) (ζ * (Complex.I * 1)) ξ := ((hasDerivAt_id ξ).const_mul Complex.I).cexp
  have d3 := ((hd.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt).comp ξ d2
  have d4 := d1.unique (d3.congr_of_eventuallyEq (eventuallyEq_of_mem (hO.mem_nhds h) fun u hu => s6 u (le_of_lt (show 0 < u.im from hu))))
  have e1 := s6 ξ (le_of_lt (show 0 < ξ.im from h))
  have e2 := l2 ζ hζ hz0
  have n1 : radialInv W v ζ ≠ 0 := by rw [← e1]; exact Complex.exp_ne_zero _
  unfold ls
  rw [Complex.exp_sub, l4 ζ hζ, e2]
  rw [e1] at d4
  have h5 : Complex.I * (radialInv W v ζ * deriv (radialCoverInv W v) ξ) = Complex.I * (deriv (radialInv W v) ζ * ζ) := by linear_combination d4
  have h6 := mul_left_cancel₀ Complex.I_ne_zero h5
  field_simp
  linear_combination h6

theorem ls_cont (hA : AllGen W) : ContinuousOn (ls W v) D := (logs (v := v) hA).2.1.continuousOn.sub (logs (v := v) hA).1.1.continuousOn

/-- High up the logarithm is small. -/
theorem ls_small (hA : AllGen W) {ε : ℝ} (hε : 0 < ε) : ∃ R, 0 ≤ R ∧ ∀ ξ : ℂ, R < ξ.im → ‖ls W v (Complex.exp (Complex.I * ξ))‖ < ε := by
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 ((ls_cont (v := v) hA).continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))) ε hε
  refine ⟨max 0 (-Real.log δ), le_max_left _ _, fun ξ hξ => ?_⟩
  have h2 := h1 (x := Complex.exp (Complex.I * ξ)) (by
    rw [dist_zero_right, Complex.norm_exp]
    have : (Complex.I * ξ).re = -ξ.im := by simp
    rw [this, ← Real.lt_log_iff_exp_lt hδ]
    linarith [(le_max_right 0 (-Real.log δ)).trans_lt hξ])
  rwa [ls_zero hA, dist_zero_right] at h2

/-- **The lifted chart.** -/
theorem cov (hA : AllGen W) : Cov (radialCoverInv W v) (th W v) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  obtain ⟨C, hC⟩ := N23_1Fin.exists_displacement hA.cont (hA.gen0 v)
  have cE : Continuous fun ξ : ℂ => Complex.exp (Complex.I * ξ) := by fun_prop
  refine ⟨⟨s1, s2, s5, s4, ?_, ⟨?_, fun ξ hξ => ?_⟩⟩, ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩, ?_, ?_⟩
  · have h1 : Tendsto (fun z : ℂ => ‖z‖ + -C) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [mem_inf_of_right (mem_principal_self Hbar)] with z hz
    have h2 := norm_sub_norm_le z (radialCoverInv W v z)
    rw [norm_sub_rev] at h2
    linarith [hC z hz]
  · exact Complex.continuous_im.comp_continuousOn ((ls_cont hA).comp cE.continuousOn fun ξ hξ => exp_D hξ)
  · rw [deriv_ph hA hξ]; exact N49_1Fin.argOf_exp _
  · have h1 : ContinuousAt Complex.exp 0 := Complex.continuous_exp.continuousAt
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 (1 / 2) (by norm_num)
    obtain ⟨R, hR0, hR⟩ := ls_small (v := v) hA hδ
    refine ⟨R, hR0, fun w hw => ?_⟩
    have h3 := h2 (x := ls W v (Complex.exp (Complex.I * w))) (by rw [dist_zero_right]; exact hR w hw)
    rw [Complex.exp_zero, dist_eq_norm] at h3
    rw [deriv_ph hA (show 0 < w.im from hR0.trans_lt hw)]; exact h3.le
  · obtain ⟨R, -, hR⟩ := ls_small (v := v) hA one_pos
    exact ⟨R, fun w hw => (Complex.abs_im_le_norm _).trans_lt (hR w hw)⟩

end IGBlueprint.Lib.N72_7Fin.Abt
