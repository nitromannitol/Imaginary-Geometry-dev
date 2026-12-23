import IGBlueprint.Lib.N44_2FinSem
import IGBlueprint.Lib.N33_1FinBdField
import IGBlueprint.Lib.N33_1FinBdWord
import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.N29_8FinValue

/-!
# Node 44.2, step `EdgeStep`: the frame of the boundary target

`psi e`: the map of the target. `fr X t e`: the chart of the part of the half-plane which the path `X`, read in the frame of the target `e`,
has not swallowed at the time `t`; `Fe` in finite coordinates, `Th` its argument.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N33_1FinBd (mob_target coord_target cont_targetArgument turnAt add_ne)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {e : ℝ}

/-! ### The map of the target -/

/-- The map of the target in finite coordinates. -/
def psi (e : ℝ) : ℂ → ℂ := localCoord (targetMap e)

theorem target_pt {z : ℂ} (hz : z ≠ -e) : targetMap e (pt z) = pt (e * z / (e + z)) := by
  show (if z = -(e : ℂ) then pole else pt (e * z / (e + z))) = _
  rw [ite_eq_right hz]

theorem psi_val {z : ℂ} (hz : z ≠ -e) : psi e z = e * z / (e + z) := by
  show value (targetMap e (pt z)) = _
  rw [target_pt hz]; rfl

theorem H_ne {z : ℂ} (hz : z ∈ H) (x : ℝ) : z ≠ x := by
  rintro rfl
  have h : 0 < (x : ℂ).im := hz
  simp at h

theorem H_ne' {z : ℂ} (hz : z ∈ H) : z ≠ -e := by have := H_ne hz (-e); push_cast at this; exact this

theorem real_ne {x : ℝ} (hx : x ≠ -e) : (x : ℂ) ≠ -e := by intro h; apply hx; exact_mod_cast h

theorem psi_real {x : ℝ} (hx : x ≠ -e) : psi e x = ((e * x / (e + x) : ℝ) : ℂ) := by rw [psi_val (real_ne hx)]; push_cast; rfl

theorem sum_ne {z : ℂ} (hz : z ≠ -e) : (e : ℂ) + z ≠ 0 := fun h => hz (by linear_combination h)

theorem psi_deriv {z : ℂ} (hz : z ≠ -e) : HasDerivAt (psi e) (e * e / ((z + e) * (z + e))) z := by
  have h0 := sum_ne hz
  have h1 : HasDerivAt (fun z : ℂ => (e : ℂ) * z / (e + z)) ((e * 1 * (e + z) - e * z * 1) / (e + z) ^ 2) z :=
    ((hasDerivAt_id z).const_mul (e : ℂ)).div ((hasDerivAt_id z).const_add (e : ℂ)) h0
  have h2 : psi e =ᶠ[𝓝 z] fun z : ℂ => (e : ℂ) * z / (e + z) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with v hv using psi_val hv
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  rw [add_comm z, ← pow_two ((e : ℂ) + z)]
  congr 1; ring

theorem psi_cont {z : ℂ} (hz : z ≠ -e) : ContinuousAt (psi e) z := (psi_deriv hz).continuousAt

theorem psi_im {z : ℂ} (hz : z ≠ -e) : (psi e z).im = e ^ 2 * z.im / normSq (e + z) := by
  have h0 := sum_ne hz
  have h1 : normSq ((e : ℂ) + z) ≠ 0 := fun h => h0 (normSq_eq_zero.1 h)
  rw [psi_val hz, Complex.div_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
  field_simp
  ring

theorem psi_H (he : e ≠ 0) {z : ℂ} (hz : z ∈ H) : psi e z ∈ H := by
  show 0 < (psi e z).im
  rw [psi_im (H_ne' hz)]
  exact div_pos (mul_pos (by positivity) hz) (normSq_pos.2 (add_ne hz))

theorem psi_inj {z v : ℂ} (he : e ≠ 0) (hz : z ≠ -e) (hv : v ≠ -e) (h : psi e z = psi e v) : z = v := by
  have h1 : targetMap e (pt z) = targetMap e (pt v) := by rw [target_pt hz, target_pt hv, ← psi_val hz, ← psi_val hv, h]
  exact OnePoint.coe_injective ((mob_target he).bij.1 h1)

theorem targ_lift (he : e ≠ 0) : Lift H (psi e) (targetArgument e) := by
  refine ⟨cont_targetArgument, fun z hz => ?_⟩
  rw [(psi_deriv (H_ne' hz)).deriv]
  have hw : z + e ≠ 0 := by rw [add_comm]; exact add_ne hz
  have h0 : ArgOf (2 * (z + e).arg) ((z + e) * (z + e)) := by
    have h1 : ArgOf (z + e).arg (z + e) := ⟨hw, (norm_mul_exp_arg_mul_I _).symm⟩
    have := N4_5X.argOf_mul h1 h1
    rwa [← two_mul] at this
  have h2 : ArgOf (2 * (if e < 0 then π else 0)) ((e : ℂ) * e) := by
    refine ⟨by simpa using he, ?_⟩
    have : cis (2 * (if e < 0 then π else 0)) = 1 := by
      split_ifs
      · unfold cis; push_cast; exact exp_two_pi_mul_I
      · unfold cis; simp
    rw [this, mul_one, norm_mul, norm_real, Real.norm_eq_abs, abs_mul_abs_self]; push_cast; rfl
  have h3 := N5_3LiftDivide.argOf_quotient h2 h0
  have e1 : targetArgument e z = 2 * (if e < 0 then π else 0) - 2 * (z + e).arg := by unfold targetArgument; ring
  rw [e1]; exact h3

theorem targ_lim {y : ℝ} (hy : y ≠ -e) : Tendsto (targetArgument e) (𝓝[H] (y : ℂ)) (𝓝 (-turnAt e y)) := by
  have h1 := arg_lim (x := y) (c := -e) hy
  have h2 : (fun z : ℂ => (z - ((-e : ℝ) : ℂ)).arg) = fun z : ℂ => (z + e).arg := funext fun z => by push_cast; rw [sub_neg_eq_add]
  rw [h2] at h1
  have h3 := (h1.sub_const (if e < 0 then π else 0)).const_mul (-2)
  have h5 : -2 * ((if y < -e then π else 0) - if e < 0 then π else 0) = -turnAt e y := by
    unfold turnAt
    have h4 : y < -e ↔ y + e < 0 := by constructor <;> intro h <;> linarith
    simp only [h4]; ring
  rw [h5] at h3; exact h3

/-! ### The chart -/

variable {X : HalfPath} {t : ℝ≥0}

/-- The chart of the part which is not swallowed, in the frame of the target. -/
def fr (X : HalfPath) (t : ℝ≥0) (e : ℝ) : SphereMap := targetMap e ∘ X.f t

/-- The chart in finite coordinates. -/
def Fe (X : HalfPath) (t : ℝ≥0) (e : ℝ) : ℂ → ℂ := localCoord (fr X t e)

/-- The part which is not swallowed, in the original half-plane. -/
def Ve (X : HalfPath) (t : ℝ≥0) (e : ℝ) : Set ℂ := psi e '' (H \ Kf X t)

/-- The argument of the chart. -/
def Th (X : HalfPath) (t : ℝ≥0) (e : ℝ) (y : ℂ) : ℝ := targetArgument e (Fi X t y) + -al X t y

section
variable (ha : X.valid)
include ha

theorem f_pt {y : ℂ} (hy : 0 ≤ y.im) : X.f t (pt y) = pt (Fi X t y) := by
  have hE := (hydro ha t).1
  obtain ⟨C, hC, hn⟩ := Fi_near ha t
  have hne : (𝓝[QuantumZipper.H] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    have : y ∈ QuantumZipper.Hbar := hy
    rwa [← InteractingSLE.closure_H] at this)
  -- the value is finite: it is a limit of bounded points
  have h1 : Tendsto (fun v : ℂ => X.f t (pt v)) (𝓝[QuantumZipper.H] y) (𝓝 (X.f t (pt y))) := by
    refine (hE.2 (pt y) (N4_5.pt_mem_closure_half hy)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto y).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact subset_closure ⟨v, hv, rfl⟩
  have h2 : ∀ᶠ v in 𝓝[QuantumZipper.H] y, X.f t (pt v) ∈ pt '' closedBall y (C + 1) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y one_pos)] with v hv hvb
    obtain ⟨w, hw, he⟩ := hE.1.2.2.1.mapsTo (show pt v ∈ half from ⟨v, hv, rfl⟩)
    refine ⟨w, ?_, he⟩
    have h3 := hn v hv
    rw [show Fi X t v = w from Hydro.localCoord_pt he.symm] at h3
    rw [mem_closedBall, dist_eq_norm]
    calc ‖w - y‖ = ‖(w - v) + (v - y)‖ := by ring_nf
      _ ≤ ‖w - v‖ + ‖v - y‖ := norm_add_le _ _
      _ ≤ C + 1 := add_le_add h3 (by rw [← dist_eq_norm]; exact (mem_ball.1 hvb).le)
  have hcl : IsClosed (pt '' closedBall y (C + 1)) := ((isCompact_closedBall y (C + 1)).image OnePoint.continuous_coe).isClosed
  obtain ⟨w, -, hw⟩ := hcl.mem_of_tendsto h1 h2
  show _ = pt (value (X.f t (pt y)))
  rw [← hw]; rfl

theorem Fe_val {y : ℂ} (hy : 0 ≤ y.im) (hn : Fi X t y ≠ -e) : fr X t e (pt y) = pt (Fe X t e y) ∧ Fe X t e y = psi e (Fi X t y) := by
  have h1 : fr X t e (pt y) = pt (psi e (Fi X t y)) := by
    show targetMap e (X.f t (pt y)) = _
    rw [f_pt ha hy, target_pt hn, psi_val hn]
  have h2 : Fe X t e y = psi e (Fi X t y) := by show value (fr X t e (pt y)) = _; rw [h1]; rfl
  exact ⟨by rw [h1, h2], h2⟩

theorem Fi_H {y : ℂ} (hy : y ∈ H) : Fi X t y ∈ H \ Kf X t := (Fi_conf ha t).2.mapsTo hy

theorem Fe_H {y : ℂ} (hy : y ∈ H) : Fe X t e y = psi e (Fi X t y) := (Fe_val ha (le_of_lt hy) (H_ne' (Fi_H ha hy).1)).2

theorem fr_ext (he : e ≠ 0) : Extended (fr X t e) half (pt '' Ve X t e) := by
  have h1 : Extended (X.f t) half (pt '' (H \ Kf X t)) := (hydro ha t).1
  have h2 := (mob_target he).post (image_mono sdiff_subset) h1
  have e1 : targetMap e '' (pt '' (H \ Kf X t)) = pt '' Ve X t e := by
    unfold Ve
    rw [image_image, image_image]
    refine image_congr fun z hz => ?_
    rw [target_pt (H_ne' hz.1), psi_val (H_ne' hz.1)]
  rw [e1] at h2; exact h2

theorem Fe_conf (he : e ≠ 0) : IsConformalBijection (Fe X t e) H (Ve X t e) := N43_5Fin.conf_of_ext (fr_ext ha he)

theorem Th_lift (he : e ≠ 0) : Lift H (Fe X t e) (Th X t e) := by
  have h1 : Lift H (Fi X t) fun y => -al X t y := by
    refine ⟨((Complex.continuous_im.comp_continuousOn (alc_diff ha t).continuousOn).neg : ContinuousOn (fun y => -al X t y) H), fun y hy => ?_⟩
    rw [← exp_alc ha hy]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (cexp (-alc X t y))]
    have h2 : cexp (-alc X t y) = ‖cexp (-alc X t y)‖ * cis (-al X t y) := by
      rw [Complex.norm_exp]
      unfold cis N29_8Fin.al
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp
    rw [Complex.norm_mul_exp_arg_mul_I]; exact h2
  have h3 : DifferentiableOn ℂ (psi e) H := fun z hz => (psi_deriv (H_ne' hz)).differentiableAt.differentiableWithinAt
  have h4 := N6_4Fin.lift_comp (f := psi e) (g := Fi X t) QuantumZipper.isOpen_H h3 (Fi_conf ha t).1 (fun y hy => (Fi_H ha hy).1) (targ_lift he) h1
  exact N6_4Fin.lift_congr h4 fun y hy => Fe_H ha hy

/-- The chart is continuous at a real point which is not sent to infinity. -/
theorem Fe_lim {y : ℝ} (hn : Fi X t y ≠ -e) : Tendsto (Fe X t e) (𝓝[H] (y : ℂ)) (𝓝 (Fe X t e y)) := by
  rw [(Fe_val ha (by simp) hn).2]
  refine ((psi_cont hn).tendsto.comp (Fi_lim ha t y)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz using (Fe_H ha hz).symm

theorem Fe_contAt {y : ℂ} (hy : 0 ≤ y.im) (hn : Fi X t y ≠ -e) : ContinuousWithinAt (Fe X t e) {z | 0 ≤ z.im} y := by
  have h1 : ContinuousWithinAt (Fi X t) {z | 0 ≤ z.im} y := (Fi_nearId ha t).cont y hy
  have h2 : ∀ᶠ z in 𝓝[{z | 0 ≤ z.im}] y, Fi X t z ≠ -e := h1.eventually_ne hn
  refine ((psi_cont hn).comp_continuousWithinAt h1).congr_of_eventuallyEq ?_ (Fe_val ha hy hn).2
  filter_upwards [h2, self_mem_nhdsWithin] with z hz hz' using (Fe_val ha hz' hz).2

end

end IGBlueprint.Lib.N44_2Fin
