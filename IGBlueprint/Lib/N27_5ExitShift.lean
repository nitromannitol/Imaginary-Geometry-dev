import IGBlueprint.Lib.N25_2TestIntegrable
import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.CommonGate
import IGBlueprint.RayFamilies
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-! # Node 27.5, exit light: the helper chart field on a small disk is a conformal pull

A logarithm on a disk missing its branch point extends to any larger disk still missing it, up to
a multiple of the period. The translated field plus the singular and level terms is then the pull
of the field by the translation, with a harmonic correction. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N25_2
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- Extension of a logarithm of `w - z` from a disk to a larger disk missing `z`. -/
theorem exit_log_extension {w0 z : ℂ} {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r')
    (hz : r' < ‖z - w0‖) {log : ℂ → ℂ} (hd : DifferentiableOn ℂ log (ball w0 r))
    (he : ∀ w ∈ ball w0 r, Complex.exp (log w) = w - z) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball w0 r') ∧
      (∀ w ∈ ball w0 r', Complex.exp (L w) = w - z) ∧
      ∃ c : ℂ, ∀ w ∈ ball w0 r, log w = L w + c := by
  have hw0z : w0 - z ≠ 0 := by
    intro h
    have : z - w0 = 0 := by linear_combination -h
    rw [this, norm_zero] at hz
    linarith [hr.trans_le hrr]
  have hslit : ∀ w ∈ ball w0 r', (w - z) / (w0 - z) ∈ Complex.slitPlane := by
    intro w hw
    have he1 : (w - z) / (w0 - z) = 1 + (w - w0) / (w0 - z) := by
      rw [eq_comm, ← sub_eq_zero]
      field_simp
      ring
    have hlt : ‖(w - w0) / (w0 - z)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hw0z)]
      rw [mem_ball, dist_eq_norm] at hw
      rw [norm_sub_rev w0 z]
      exact hw.trans hz
    rw [he1]
    refine Or.inl ?_
    have hab := (abs_le.1 (Complex.abs_re_le_norm ((w - w0) / (w0 - z)))).1
    rw [Complex.add_re, Complex.one_re]
    linarith
  set L : ℂ → ℂ := fun w => Complex.log (w0 - z) + Complex.log ((w - z) / (w0 - z)) with hL
  have hLd : ∀ w ∈ ball w0 r', HasDerivAt L (1 / (w - z)) w := by
    intro w hw
    have h1 : HasDerivAt (fun w => (w - z) / (w0 - z)) (1 / (w0 - z)) w :=
      ((hasDerivAt_id w).sub_const z).div_const (w0 - z)
    have h2 := (h1.clog (hslit w hw)).const_add (Complex.log (w0 - z))
    have hwz : w - z ≠ 0 := by
      intro h
      exact Complex.slitPlane_ne_zero (hslit w hw) (by rw [h, zero_div])
    have h3 : (1 / (w0 - z)) / ((w - z) / (w0 - z)) = 1 / (w - z) := by
      field_simp
    rw [h3] at h2
    exact h2
  have hLe : ∀ w ∈ ball w0 r', Complex.exp (L w) = w - z := by
    intro w hw
    rw [hL]
    simp only
    rw [Complex.exp_add, Complex.exp_log hw0z,
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit w hw))]
    field_simp
  have hLdiff : DifferentiableOn ℂ L (ball w0 r') := fun w hw =>
    (hLd w hw).differentiableAt.differentiableWithinAt
  have hsub : ball w0 r ⊆ ball w0 r' := ball_subset_ball hrr
  have hzero : EqOn (deriv fun w => log w - L w) 0 (ball w0 r) := by
    intro w hw
    have hlw : HasDerivAt log (deriv log w) w :=
      (hd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have h1 : HasDerivAt (fun w => Complex.exp (log w)) 1 w := by
      refine ((hasDerivAt_id w).sub_const z).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      exact he v hv
    have h2 := h1.unique hlw.cexp
    rw [he w hw] at h2
    have hwz : w - z ≠ 0 := by
      rw [← he w hw]
      exact Complex.exp_ne_zero _
    have h3 : deriv log w = 1 / (w - z) := by
      rw [eq_div_iff hwz, mul_comm]
      exact h2.symm
    have h4 := hlw.sub (hLd w (hsub hw))
    rw [h3, sub_self] at h4
    exact h4.deriv
  obtain ⟨c, hc⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball w0 r).isPreconnected
    (f := fun w => log w - L w) (hd.sub (hLdiff.mono hsub)) hzero
  exact ⟨L, hLdiff, hLe, c, fun w hw => by rw [← hc w hw]; ring⟩

/-- The singular term of a sheet, plus a level, is the restriction of a harmonic function on any
larger disk missing the branch point. -/
theorem exit_insertion_harmonic {D D' : Window} {w0 : ℂ} {r r' c : ℝ} (hr : 0 < r) (hrr : r ≤ r')
    (hD : points D = ball w0 r) (hD' : points D' = ball w0 r') (l : Sheet)
    (hz : r' < ‖l.z - w0‖) (hl : l.«over» D) (p : Seed) :
    ∃ β : ℂ → ℝ, Harmonic (points D') β ∧ ∀ w ∈ points D, β w = l.insertion p w + c := by
  obtain ⟨hd, he⟩ := hl
  rw [hD] at hd he
  obtain ⟨L, hLd, -, q, hq⟩ := exit_log_extension hr hrr hz hd he
  refine ⟨fun w => ((-p.A) • fun w => (L w + q).im) w + ((-p.b) • fun w => (L w + q).re) w + c,
    ?_, fun w hw => ?_⟩
  · rw [hD']
    intro w hw
    have ha : AnalyticAt ℂ (fun w => L w + q) w :=
      (hLd.analyticOnNhd isOpen_ball w hw).add analyticAt_const
    exact ((ha.harmonicAt_im.const_smul.add ha.harmonicAt_re.const_smul).add
      (InnerProductSpace.harmonicAt_const c))
  · rw [hD] at hw
    simp only [Pi.smul_apply, smul_eq_mul, Sheet.insertion, hq w hw]
    ring

/-- The translated field plus the singular and level terms is a pull of the field. -/
theorem exit_shift_pull {U D : Window} (z : ℂ) (hW : ∀ w ∈ points D, w - z ∈ points U)
    (ins β : ℂ → ℝ) (c : ℝ) (hβ : ContinuousOn β (points D))
    (he : ∀ w ∈ points D, β w = ins w + c) (T : Fld U) :
    shift (moveField D (-z) 0 T + regular D ins) c = pullAdd (U := U) D (fun w => w - z) β T := by
  have hf : (fun w : ℂ => w + -z) = fun w => w - z := funext fun w => (sub_eq_add_neg w z).symm
  have hd : DifferentiableOn ℂ (fun w : ℂ => w - z) (points D) :=
    differentiableOn_id.sub_const z
  have hi : InjOn (fun w : ℂ => w - z) (points D) := fun a _ b _ h => sub_left_inj.1 h
  have hWU : N4_1.imgWin D (fun w => w - z) hd hi ≤ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact hW w hw
  have hd0 : ∀ w ∈ points D, deriv (fun w : ℂ => w - z) w ≠ 0 := fun w _ => by
    have h : deriv (fun w : ℂ => w - z) w = 1 := ((hasDerivAt_id w).sub_const z).deriv
    rw [h]
    exact one_ne_zero
  have hβl : LocallyIntegrableOn β (points D) := hβ.locallyIntegrableOn D.isOpen.measurableSet
  have hcl : LocallyIntegrableOn (fun _ : ℂ => c) (points D) :=
    continuousOn_const.locallyIntegrableOn D.isOpen.measurableSet
  have hinsc : ContinuousOn ins (points D) :=
    (hβ.sub continuousOn_const (g := fun _ => c)).congr fun w hw => by
      rw [Pi.sub_apply, he w hw]
      ring
  have hil : LocallyIntegrableOn ins (points D) := hinsc.locallyIntegrableOn D.isOpen.measurableSet
  have h0 := N4_1.pullAdd_eq_pull hd hi hWU le_rfl hd0 (g := fun _ => (0 : ℝ))
    locallyIntegrableOn_zero T
  have h1 := N4_1.pullAdd_eq_pull hd hi hWU le_rfl hd0 hβl T
  have hsum : regular D β = regular D ins + regular D (fun _ => c) := by
    refine fld_ext fun φ => ?_
    change regular D β φ = regular D ins φ + regular D (fun _ => c) φ
    have hint : ∀ g : ℂ → ℝ, ContinuousOn g (points D) →
        Integrable (fun w => g w * φ w) := fun g hg => N25_2.integrable_mul_test hg φ
    rw [regular_apply hβl, regular_apply hil, regular_apply hcl,
      ← integral_add (hint _ hinsc) (hint _ continuousOn_const)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change β w * φ w = ins w * φ w + c * φ w
    by_cases hw : w ∈ points D
    · rw [he w hw]
      ring
    · have : φ w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (φ.tsupport_subset h)
      simp [this]
  unfold shift moveField
  rw [hf, h0, h1, regular_zero, hsum, add_zero, add_assoc]

end IGBlueprint.Lib.N27_5
