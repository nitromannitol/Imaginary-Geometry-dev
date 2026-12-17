import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N21_3Meas
import IGBlueprint.Lib.N24_5E

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The measurable log lift based at the principal argument of the time-zero tip. -/
def phaseLog (e : PlaneRay) (t : ℝ) : ℂ :=
  let z := fun s => e.η s / (‖e.η s‖ : ℂ)
  let a := if 0 ≤ t then N21_3.liftInc z 0 t else -N21_3.liftInc z t (-t)
  (Real.log ‖e.η t‖ : ℂ) + (((e.η 0).arg + a : ℝ) : ℂ) * Complex.I

private theorem measurable_normalizedTip (t : ℝ) :
    Measurable (fun e : PlaneRay => e.η t / (‖e.η t‖ : ℂ)) := by
  have hη := N24_5.measurable_rayη t
  have hnorm : Measurable (fun e : PlaneRay => ‖e.η t‖) := hη.norm
  exact hη.div (Complex.continuous_ofReal.measurable.comp hnorm)

private def phaseRecord (e : PlaneRay) (s : ℝ) : ℂ × ℂ :=
  (e.η s / (‖e.η s‖ : ℂ), 0)

private theorem measurable_phaseRecord : Measurable phaseRecord :=
  Measurable.of_eval fun s => (measurable_normalizedTip s).prodMk measurable_const

private theorem measurable_phaseInc (c r : ℝ) : Measurable (fun e : PlaneRay =>
    N21_3.liftInc (fun s => e.η s / (‖e.η s‖ : ℂ)) c r) := by
  have hm : Measurable ((fun y : ℝ → ℂ × ℂ =>
      N21_3.liftInc (fun s => (y s).1) c r) ∘ phaseRecord) :=
    (N21_3.measurable_liftInc c r).comp measurable_phaseRecord
  have he : ((fun y : ℝ → ℂ × ℂ => N21_3.liftInc (fun s => (y s).1) c r) ∘ phaseRecord) =
      (fun e : PlaneRay => N21_3.liftInc (fun s => e.η s / (‖e.η s‖ : ℂ)) c r) := by
    funext e
    rfl
  exact he ▸ hm

private theorem measurable_phaseOffset (t : ℝ) : Measurable (fun e : PlaneRay =>
    if 0 ≤ t then N21_3.liftInc (fun s => e.η s / (‖e.η s‖ : ℂ)) 0 t else
      -N21_3.liftInc (fun s => e.η s / (‖e.η s‖ : ℂ)) t (-t)) := by
  by_cases ht : 0 ≤ t
  · simpa only [ite_eq_left ht] using measurable_phaseInc 0 t
  · simp only [ite_eq_right ht]
    exact measurable_neg.comp (measurable_phaseInc t (-t))

/-- The log lift based at zero is measurable at each fixed capacity time. -/
theorem measurable_phaseLog_at (t : ℝ) : Measurable (fun e : PlaneRay => phaseLog e t) := by
  have hbase : Measurable (fun e : PlaneRay => (e.η 0).arg) :=
    Complex.measurable_arg.comp (N24_5.measurable_rayη 0)
  have hlog : Measurable (fun e : PlaneRay => Real.log ‖e.η t‖) :=
    Real.measurable_log.comp (N24_5.measurable_rayη t).norm
  unfold phaseLog
  exact (Complex.continuous_ofReal.measurable.comp hlog).add
    ((Complex.continuous_ofReal.measurable.comp (hbase.add (measurable_phaseOffset t))).mul_const
      Complex.I)

/-- For a genuine continuous logarithm of the observed tip, the measurable version differs by
one constant deck translation. The integer is already determined at time zero. -/
theorem tipLog_eq_deck_phaseLog {e : PlaneRay} (hc : Continuous e.tipLog)
    (hexp : ∀ t, Complex.exp (e.tipLog t) = e.η t) :
    ∃ j : ℤ, e.tipLog = deck j ∘ phaseLog e := by
  let v := Complex.im ∘ e.tipLog
  have hvc : Continuous v := Complex.continuous_im.comp hc
  have hnorm (s : ℝ) : ‖e.η s‖ = Real.exp (e.tipLog s).re := by
    rw [← hexp, Complex.norm_exp]
  have hphase : (fun s => e.η s / (‖e.η s‖ : ℂ)) = fun s => cis (v s) := by
    funext s
    have ha := argOf_exp_im (e.tipLog s)
    rw [hexp s] at ha
    change e.η s / (‖e.η s‖ : ℂ) = cis (e.tipLog s).im
    have hN : (‖e.η s‖ : ℂ) ≠ 0 := by rw [hnorm]; exact_mod_cast (Real.exp_ne_zero _)
    calc e.η s / (‖e.η s‖ : ℂ) = ((‖e.η s‖ : ℂ) * cis (e.tipLog s).im) / (‖e.η s‖ : ℂ) :=
           congrArg (fun z => z / (‖e.η s‖ : ℂ)) ha.2
      _ = cis (e.tipLog s).im := by rw [mul_comm, mul_div_cancel_right₀ _ hN]
  have hη : e.η 0 ≠ 0 := hexp 0 ▸ Complex.exp_ne_zero _
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hexp 0).trans (Complex.exp_log hη).symm)
  have h0 : v 0 = (e.η 0).arg + j * fullTurn := by
    have him := congrArg Complex.im hj
    simpa [v, fullTurn, Complex.mul_im, Complex.log_im] using him
  refine ⟨j, funext fun s => ?_⟩
  have hinc : (if 0 ≤ s then N21_3.liftInc (fun t => e.η t / (‖e.η t‖ : ℂ)) 0 s else
      -N21_3.liftInc (fun t => e.η t / (‖e.η t‖ : ℂ)) s (-s)) = v s - v 0 := by
    rw [hphase]
    split_ifs with hs
    · rw [N21_3.liftInc_eq hvc 0 hs, zero_add]
    · rw [N21_3.liftInc_eq hvc s (by linarith [lt_of_not_ge hs]), add_neg_cancel]
      ring
  have hre : Real.log ‖e.η s‖ = (e.tipLog s).re := by rw [hnorm, Real.log_exp]
  apply Complex.ext
  · simp [deck, phaseLog, hre, Complex.mul_re]
  · simp [deck, phaseLog, hinc, Complex.mul_im]
    change v s = _
    linarith

/-- Normalizing the lift at time zero preserves continuity. -/
theorem continuous_phaseLog {e : PlaneRay} (hc : Continuous e.tipLog)
    (hexp : ∀ t, Complex.exp (e.tipLog t) = e.η t) : Continuous (phaseLog e) := by
  obtain ⟨j, hj⟩ := tipLog_eq_deck_phaseLog hc hexp
  have he : phaseLog e = fun t => e.tipLog t - (fullTurn : ℂ) * (j : ℂ) * Complex.I := by
    funext t
    have ht := congrFun hj t
    change e.tipLog t = deck j (phaseLog e t) at ht
    rw [ht, deck]
    ring
  rw [he]
  exact hc.sub continuous_const

/-- The zero-based lift can be evaluated measurably at a variable capacity time on a family of
rays with continuous lifted tips. -/
theorem measurable_phaseLog {Ω : Type} [MeasurableSpace Ω] {E : Ω → PlaneRay} (hE : Measurable E)
    (hc : ∀ ω, Continuous (E ω).tipLog)
    (hexp : ∀ ω t, Complex.exp ((E ω).tipLog t) = (E ω).η t) :
    Measurable (fun p : Ω × ℝ => phaseLog (E p.1) p.2) := by
  have h : Measurable (Function.uncurry (fun (t : ℝ) (ω : Ω) => phaseLog (E ω) t)) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => continuous_phaseLog (hc ω) (hexp ω))
      (fun t => (measurable_phaseLog_at t).comp hE)
  exact h.comp measurable_swap

end IGBlueprint.Lib.N29_1
