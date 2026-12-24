import IGBlueprint.Lib.N79_1ForSca
import IGBlueprint.Lib.N79_1DiskCharts

/-!
# Node 79.1, second line: the field of the disc near one point of the second line

`exists_local`: on a small disc of a piece of the chart, the field of the piece plus the argument of the insertion is the plane field divided by `R`,
plus `-A arg` in the branch of the second line, plus whole periods of the angle 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1For

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay
open IGBlueprint.Lib.N21_3 (puncDisc)
open IGBlueprint.Lib.N79_1ForP (pull_restrict)

/-! ### The chart -/

section Chart

variable {p : PairParameters} {v : ℝ} {k : Smp p}

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem cis_ne (x : ℝ) : cis x ≠ 0 := Complex.exp_ne_zero _

theorem open_D : IsOpen (D \ {0} : Set ℂ) := puncDisc.isOpen

theorem turn_mem (x : ℝ) {u : ℂ} (hu : u ∈ D \ {0}) : cis x * u ∈ (puncDisc : Set ℂ) := by
  refine ⟨?_, mul_ne_zero (cis_ne x) hu.2⟩
  have h : ‖u‖ < 1 := by simpa [D] using hu.1
  rw [mem_ball_zero_iff, norm_mul, norm_cis, one_mul]; exact h

variable (hf : reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1))
include hf

theorem chart_diff : DifferentiableOn ℂ (chart p v k) (D \ {0}) :=
  (N21_3.isConformalBijection_chart hf).1.comp (differentiableOn_id.const_mul _) fun _ hu => turn_mem _ hu

theorem chart_inj : InjOn (chart p v k) (D \ {0}) := fun _ hx _ hy h =>
  mul_left_cancel₀ (cis_ne _) ((N21_3.isConformalBijection_chart hf).2.injOn (turn_mem _ hx) (turn_mem _ hy) h)

theorem chart_ne {u : ℂ} (hu : u ∈ D \ {0}) : chart p v k u ≠ 0 :=
  N21_3.chart_ne_zero hf (N21_3.zero_mem_trace _ _) (turn_mem _ hu)

theorem chart_ext {u : ℂ} (hu : u ∈ D \ {0}) : chart p v k u ∈ (one p k).exterior 1 := N21_3.chart_mem_exterior hf (turn_mem _ hu)

theorem jc_chart {u : ℂ} (hu : u ∈ D \ {0}) : (one p k).jCoord 1 (chart p v k u) = cis (rot p v k) * u := N21_3.jCoord_chart hf (turn_mem _ hu)

theorem open_ext : IsOpen ((one p k).exterior 1) := hf.1.1.2.1.1.preimage OnePoint.continuous_coe

theorem deriv_jc {u : ℂ} (hu : u ∈ D \ {0}) : deriv ((one p k).jCoord 1) (chart p v k u) * deriv (chart p v k) u = cis (rot p v k) := by
  have h1 := ((N21_3.differentiableOn_jCoord hf).differentiableAt ((open_ext hf).mem_nhds (chart_ext hf (v := v) hu))).hasDerivAt
  have h2 := ((chart_diff hf (v := v)).differentiableAt (open_D.mem_nhds hu)).hasDerivAt
  have h3 := h1.comp u h2
  have h4 : HasDerivAt ((one p k).jCoord 1 ∘ chart p v k) (cis (rot p v k)) u := by
    have h5 : HasDerivAt (fun x => cis (rot p v k) * x) (cis (rot p v k)) u := by simpa using (hasDerivAt_id u).const_mul (cis (rot p v k))
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [open_D.mem_nhds hu] with x hx
    exact jc_chart hf hx
  exact h3.unique h4

/-- The argument of `Q`. -/
theorem ang_Q {u : ℂ} (hu : u ∈ D \ {0}) :
    ((outLog p k (chart p v k u)).im : Real.Angle) = ang (chart p v k u) + (rot p v k : Real.Angle) + ang u := by
  have h := (N21_3.extLog_Q_spec hf).2.2 _ (chart_ext hf (v := v) hu)
  have e : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos 1).ne'
  rw [← ang_exp]
  change ang (Complex.exp ((one p k).extLog 1 _ _)) = _
  rw [h, jc_chart hf hu, ang_div (mul_ne_zero (chart_ne hf hu) (mul_ne_zero (cis_ne _) hu.2)) e,
    ang_mul (chart_ne hf hu) (mul_ne_zero (cis_ne _) hu.2), ang_mul (cis_ne _) hu.2, ang_cis, ang_pos (Real.exp_pos 1), sub_zero, add_assoc]

/-- The argument of `L`. -/
theorem ang_L {u : ℂ} (hu : u ∈ D \ {0}) {R : ℕ} (hR : 0 < R) {l : ℂ} (hl : deriv (fun x => chart p v k x / (R : ℂ)) u = Complex.exp (-l)) :
    ((((one p k).extLog 1 fun x => -x ^ 2 * deriv ((one p k).jCoord 1) x / Real.exp 1) (chart p v k u)).im : Real.Angle) =
      (π : Real.Angle) + (ang (chart p v k u) + ang (chart p v k u)) + (rot p v k : Real.Angle) + (l.im : Real.Angle) := by
  have h := (N21_3.extLog_L_spec hf).2.2 _ (chart_ext hf (v := v) hu)
  have e : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos 1).ne'
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hd : deriv (chart p v k) u = R * Complex.exp (-l) := by
    rw [← hl, deriv_div_const]; field_simp
  have hj : deriv ((one p k).jCoord 1) (chart p v k u) = cis (rot p v k) * Complex.exp l / R := by
    have h1 := deriv_jc hf (v := v) hu
    rw [hd] at h1
    rw [eq_div_iff hRc, ← h1, mul_assoc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hc := chart_ne hf (v := v) hu
  have hz : -chart p v k u ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hc)
  have hj0 : cis (rot p v k) * Complex.exp l ≠ 0 := mul_ne_zero (cis_ne _) (Complex.exp_ne_zero _)
  rw [← ang_exp, h, hj, ang_div (mul_ne_zero hz (div_ne_zero hj0 hRc)) e, ang_mul hz (div_ne_zero hj0 hRc), ang_div hj0 hRc,
    ang_mul (cis_ne _) (Complex.exp_ne_zero _), ang_neg (pow_ne_zero 2 hc), sq, ang_mul hc hc, ang_cis, ang_exp, ang_pos (Real.exp_pos 1),
    show ang (R : ℂ) = 0 from by simpa using ang_pos (x := (R : ℝ)) (Nat.cast_pos.2 hR)]
  abel

/-- The chart term along the chart is continuous. -/
theorem term_cont : ContinuousOn (fun u => (one p k).chartTerm (ps p) 1 (chart p v k u)) (D \ {0}) := by
  have hc := (chart_diff hf (v := v)).continuousOn
  have hm : MapsTo (chart p v k) (D \ {0}) ((one p k).exterior 1) := fun _ hu => chart_ext hf hu
  have q := (N21_3.extLog_Q_spec hf).1.continuousOn.comp hc hm
  have l := (N21_3.extLog_L_spec hf).1.continuousOn.comp hc hm
  exact (((((Complex.continuous_im.comp_continuousOn q).const_mul _).sub ((Complex.continuous_im.comp_continuousOn l).const_mul _)).add
    ((Complex.continuous_re.comp_continuousOn q).const_mul _)).add continuousOn_const).sub continuousOn_const

end Chart

theorem points_ball (c : ℂ) (r : ℝ) : points (win (ball c r)) = ball c r := isOpen_ball.interior_eq

theorem points_punct : points punctured = D \ {0} := open_D.interior_eq

theorem points_dW : points dWin = D := (isOpen_ball : IsOpen (ball (0 : ℂ) 1)).interior_eq

theorem restrict_twice {U V W : Window} (hVU : V ≤ U) (hWV : W ≤ V) (h : Fld U) : restrictField W (restrictField V h) = restrictField W h := by
  rw [← N21_2.pullAdd_id_restrict hWV, ← N21_2.pullAdd_id_restrict (hWV.trans hVU)]
  exact pull_restrict hVU differentiableOn_id (injOn_id _) hWV continuousOn_const h

end IGBlueprint.Lib.N79_1For
