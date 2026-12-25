import MoT.S03A10AB
import MoT.S03A10AE

/-!
# A10a, part C: the oscillation of the harmonic part

The text: "This has bounded second moment since after subtracting the value at the center its variance is bounded on `B_{3ε/2}(z)` [...], followed
by the submean inequality."
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A10A

open MoT.Anc MoT.S03A1A MoT.S03S2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {Z Y : Ω → Fld U} {w : ℂ} {R : ℝ} {Z' : Ω → Fld (ballW w R)}
  {g : Ω → ℂ → ℝ}

/-- The submean inequality. -/
theorem submean {M : ℝ} (hM : ∀ z, |rb z| ≤ M) {u : ℂ → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball w R)) {ρ : ℝ} (hρ : 0 < ρ)
    (hR : 2 * ρ ≤ R) {x : ℂ} (hx : x ∈ Metric.ball w ρ) :
    ‖u x - u w‖ₑ ≤ ENNReal.ofReal (4 * M / ρ ^ 2) * ∫⁻ y in Metric.closedBall w (3 * ρ / 2), ‖u y - u w‖ₑ := by
  have hx' := Metric.mem_ball.1 hx
  have he : Real.exp (-(-Real.log (ρ / 2))) = ρ / 2 := by rw [neg_neg, Real.exp_log (by positivity)]
  have he' : Real.exp (-Real.log (ρ / 2)) = 2 / ρ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hsub : Metric.closedBall x (Real.exp (-(-Real.log (ρ / 2)))) ⊆ Metric.closedBall w (3 * ρ / 2) := by
    rw [he]; exact Metric.closedBall_subset_closedBall' (by linarith)
  have hb : Metric.closedBall w (3 * ρ / 2) ⊆ Metric.ball w R := Metric.closedBall_subset_ball (by linarith)
  have h1 := mean_harm isMoll_rb Metric.isOpen_ball (hu.sub (InnerProductSpace.harmonicOnNhd_const (u w))) (hsub.trans hb)
  simp only [Pi.sub_apply] at h1
  rw [← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
  by_cases hy : y ∈ Metric.closedBall x (Real.exp (-(-Real.log (ρ / 2))))
  · rw [indicator_of_mem (hsub hy), enorm_mul, mul_comm]
    refine mul_le_mul' ?_ le_rfl
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold atScale
    rw [he', norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    calc (2 / ρ) ^ 2 * |rb _| ≤ (2 / ρ) ^ 2 * M := by gcongr; exact hM _
      _ = _ := by rw [div_pow]; ring
  · rw [atScale_off isMoll_rb (by rw [mem_closedBall_iff_norm, not_le] at hy; exact hy.le)]
    simp

/-- The increment as a measurable function of the event and the point. -/
def incM (U : Window) (Y : Ω → Fld U) (s : ℝ) (w : ℂ) (p : Ω × ℂ) : ℝ := ev U rb ((s, p.2), Y p.1) - ev U rb ((s, w), Y p.1)

theorem meas_ev2 {Y : Ω → Fld U} (hY : Measurable Y) (s : ℝ) {q : Ω × ℂ → ℂ} (hq : Measurable q) :
    Measurable fun p : Ω × ℂ => ev U rb ((s, q p), Y p.1) := by
  have h2 : Measurable fun p : Ω × ℂ => (((s, q p), Y p.1) : (ℝ × ℂ) × Fld U) :=
    Measurable.prodMk (Measurable.prodMk measurable_const hq) (hY.comp measurable_fst)
  exact Measurable.comp (g := ev U rb) (measurable_ev isMoll_rb U) h2

theorem meas_incM {Y : Ω → Fld U} (hY : Measurable Y) (s : ℝ) (w : ℂ) : Measurable (incM U Y s w) :=
  (meas_ev2 hY s measurable_snd).sub (meas_ev2 hY s measurable_const)

theorem ev_eq {s : ℝ} {x : ℂ} (hx : Metric.closedBall x (Real.exp (-s)) ⊆ points U) (h : Fld U) : ev U rb ((s, x), h) = h (mt U rb s x) := by
  unfold ev
  exact ite_eq_left hx

/-- `T` is at most the oscillation of `g` on `B_ρ(w)`; the increments of `g` have second moments at most `B`. -/
theorem Spl.osc (H : Spl P Z w R Z' Y g) (hw : ballW w R ≤ U) {M : ℝ} (hM : ∀ z, |rb z| ≤ M) (hM0 : 0 < M) [SFinite P] {ρ : ℝ} (hρ : 0 < ρ)
    (hR : 2 * ρ ≤ R) {B s : ℝ} (hs : Real.exp (-s) = ρ / 4)
    (hB : ∀ x ∈ Metric.closedBall w (3 * ρ / 2), MemLp (inc Y s w x) 2 P ∧ ∫ ω, inc Y s w x ω ^ 2 ∂P ≤ B)
    {T : Ω → ℝ} (hT : ∀ᵐ ω ∂P, ∀ t, (∀ x ∈ Metric.ball w ρ, |g ω x - g ω w| ≤ t) → |T ω| ≤ t) :
    eLpNorm T 2 P ≤ ENNReal.ofReal (9 * Real.pi * M * √B) := by
  have hSm : MeasurableSet (Metric.closedBall w (3 * ρ / 2)) := Metric.isClosed_closedBall.measurableSet
  have hin : ∀ x ∈ Metric.closedBall w (3 * ρ / 2), Metric.closedBall x (Real.exp (-s)) ⊆ Metric.ball w R := fun x hx => by
    rw [hs]; exact Metric.closedBall_subset_ball' (by linarith [Metric.mem_closedBall.1 hx])
  have hwS : w ∈ Metric.closedBall w (3 * ρ / 2) := Metric.mem_closedBall_self (by positivity)
  have hfi : ∀ x ∈ Metric.closedBall w (3 * ρ / 2), ∀ ω, incM U Y s w (ω, x) = inc Y s w x ω := fun x hx ω => by
    unfold incM inc
    rw [ev_eq ((hin x hx).trans hw), ev_eq ((hin w hwS).trans hw)]
  have hB0 : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans (hB w hwS).2
  refine l2_disk (w := w) (meas_incM H.mY s w) hρ hM0 hB0 (fun x hx => ?_) ?_
  · obtain ⟨b1, b2⟩ := hB x hx
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal b2)
    rw [ofReal_integral_eq_lintegral_ofReal b1.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [hfi x hx, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  · filter_upwards [H.harm, H.ev hw, hT] with ω k1 k2 k3
    have e : ∫⁻ x in Metric.closedBall w (3 * ρ / 2), ‖incM U Y s w (ω, x)‖ₑ = ∫⁻ y in Metric.closedBall w (3 * ρ / 2), ‖g ω y - g ω w‖ₑ :=
      setLIntegral_congr_fun hSm fun y hy => by
        rw [hfi y hy, inc, (k2 y s (hin y hy)).2, (k2 w s (hin w hwS)).2]
    rw [e]
    by_cases hL : ENNReal.ofReal (4 * M / ρ ^ 2) * ∫⁻ y in Metric.closedBall w (3 * ρ / 2), ‖g ω y - g ω w‖ₑ = ⊤
    · rw [hL]; exact le_top
    have h4 := k3 _ fun x hx => by
      have h5 := ENNReal.toReal_mono hL (submean hM k1 hρ hR hx)
      rwa [toReal_enorm, Real.norm_eq_abs] at h5
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_of_le_toReal h4

end MoT.S03A10A
