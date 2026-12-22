import IGBlueprint.Lib.N33_1FinIDom
import IGBlueprint.Lib.N33_1FinDetCirc
import IGBlueprint.Lib.N42_1FinWMean
import IGBlueprint.Lib.N24_2FinSurv
import InteractingSLE.Spec.Sec4.HistBorel

/-!
# Node 33.1: the mean of the survivors in the chart

`mean_chart`: at every radial time the mean of the survivors of the radial path is the mean of the chord at the clock,
read in the chart, minus `chi (π/2 - 2 arg (1 - z))`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open IGBlueprint.Lib.N6_3 (seeded)
open IGBlueprint.Lib.N24_1Fin (ang cHarm arg_mob_pos arg_mob_neg harmonic_atCut)
open scoped NNReal ENNReal Real Interval Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ} {u : ℂ} {τ : ℝ}

/-- The harmonic mean of the chord at the time `r`, in the centred coordinate. -/
def stMean (K : ℝ) (w : Word) (a : Drive) (r : ℝ≥0) : ℂ → ℝ :=
  InteractingSLE.Ito.meanHarmonic K (seeded w).ρL (seeded w).ρR (fun i => a.V .left i r - a.W r)
    (fun i => a.V .right i r - a.W r)

/-- The mean of the chord at the time `r`, in the half-plane. -/
def chMean (K : ℝ) (w : Word) (a : Drive) (r : ℝ) (z : ℂ) : ℝ :=
  stMean K w a r.toNNReal (fwdMap a.realDriver r z) - chi K * (logDerivFwd a.realDriver r z).im

theorem half_arg (z : ℂ) (hz : 0 < z.im) (x : ℝ) : (z - x).arg ∈ Ioo 0 π ∧
    Real.cot (π - (z - x).arg) = -((z.re - x) / z.im) := by
  have h1 : 0 < (z - x).im := by simpa using hz
  have h0 : z - x ≠ 0 := fun e => by rw [e] at h1; simp at h1
  refine ⟨⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun e => ?_, Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')⟩, ?_⟩
  · have := (Complex.arg_eq_zero_iff.1 e.symm).2; linarith
  · rw [cot_pi_sub_arg h1]; simp

theorem mean_cut (h : Blow a.realDriver u τ) (hK : 0 < K)
    (hstr : (w.circular K u).strength K = 0) (C : ℝ) (s : ℝ≥0) {z : ℂ} (hz : z ∈ radialDomain (rW a.realDriver u) s) :
    cHarm K C (rW a.realDriver u s) (fun i : (w.circular K u).Idx => (rad a w u).V i.val s) (w.circular K u).ρ
        (radialMap (rW a.realDriver u) s z) =
      stMean K w a (tm a.realDriver u s).toNNReal (fwdMap a.realDriver (tm a.realDriver u s) (dh u z)) +
        chi K * (rTh a.realDriver u s + 2 * ang (rTh a.realDriver u s) (radialMap (rW a.realDriver u) s z)) +
        (C + π / Real.sqrt K) := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hY := h.im_pos s.coe_nonneg
  set y := radialMap (rW a.realDriver u) s z with hy
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (radialMap_mem hz)
  set r := tm a.realDriver u s with hr
  set θ := rTh a.realDriver u s with hθ
  set A := rA a.realDriver u s with hA
  set C' := rC a.realDriver u s with hC'
  set Φ := fwdMap a.realDriver r (dh u z) with hΦ
  set Z := fwdMap a.realDriver r u with hZ
  have hAY : A = Z.im := rfl
  have hzc : SW.zc (rTh a.realDriver u) (rW a.realDriver u) s = -(Z.re / Z.im) := h.zc_eq s.coe_nonneg
  have hF : Φ = SW.mob A C' (cis θ) y - ((A * -(Z.re / Z.im) + C' : ℝ) : ℂ) := by rw [← hzc]; exact h.fwd_chart s hz
  -- the arguments seen from the marks
  have key : ∀ x V : ℝ, V = 2 * (Z - x).arg - dl a.realDriver u r →
      (Φ - x).arg = (V / 2 + ang V y) - (θ / 2 + ang θ y) + π := fun x V hV => by
    obtain ⟨m, c⟩ := half_arg Z hY x
    have hg : θ - V = 2 * (π - (Z - x).arg) := by rw [hθ, rTh, hV]; show 2 * π - _ - _ = _; ring
    have h1 := arg_mob_pos (A := A) (C := C') (h.im_pos s.coe_nonneg : 0 < A) (θ := θ) (v := V)
      (by rw [hg]; exact ⟨by linarith [m.2], by linarith [m.1]⟩) hy1
    rw [show (θ - V) / 2 = π - (Z - x).arg by rw [hg]; ring, c] at h1
    have e : Φ - x = SW.mob A C' (cis θ) y - ((A * -((Z.re - x) / Z.im) + C' : ℝ) : ℂ) := by
      rw [hF, hAY, sub_sub]
      congr 1
      have := hY.ne'
      rw [← Complex.ofReal_add]
      congr 1
      field_simp
      ring
    rw [e, h1]
    have : (Z - x).arg = (V + dl a.realDriver u r) / 2 := by rw [hV]; ring
    rw [this, hθ, rTh]
    show _ = _
    unfold fullTurn
    ring
  have e0 := key 0 (rW a.realDriver u s) (by rw [rW]; simp [hZ, hr])
  rw [Complex.ofReal_zero, sub_zero] at e0
  have eR : ∀ j : Fin (seeded w).right.length, (Φ - ((a.V .right j r.toNNReal - a.W r.toNNReal : ℝ) : ℂ)).arg =
      ((rad a w u).V j.val s / 2 + ang ((rad a w u).V j.val s) y) - (θ / 2 + ang θ y) + π := fun j =>
    key _ _ (by show radV a _ _ u j.val s = _; rw [radV_right j.2]; rfl)
  have eL : ∀ j : Fin (seeded w).left.length, (Φ - ((a.V .left j r.toNNReal - a.W r.toNNReal : ℝ) : ℂ)).arg =
      ((rad a w u).V ((seeded w).right.length + (seeded w).left.length - j) s / 2 +
        ang ((rad a w u).V ((seeded w).right.length + (seeded w).left.length - j) s) y) - (θ / 2 + ang θ y) := fun j => by
    have h1 := key (a.V .left j r.toNNReal - a.W r.toNNReal)
      ((rad a w u).V ((seeded w).right.length + (seeded w).left.length - j) s - 2 * π) (by
        show radV a _ _ u _ s - _ = _
        rw [radV_left j.2]
        show 2 * _ - _ + 2 * π - 2 * π = _
        rw [add_sub_cancel_right]; rfl)
    have h2 := N24_1Fin.ang_add_turn ((rad a w u).V ((seeded w).right.length + (seeded w).left.length - j) s - 2 * π) 1 y
    rw [show (rad a w u).V ((seeded w).right.length + (seeded w).left.length - j) s - 2 * π + 2 * π * ((1 : ℤ) : ℝ) =
      (rad a w u).V ((seeded w).right.length + (seeded w).left.length - j) s by push_cast; ring] at h2
    rw [h1, ← h2]; ring
  have eC : (rad a w u).V (seeded w).right.length s = θ := radV_mid s
  -- the sums
  have s1 := circ_sum w K u fun n => (rad a w u).V n s / 2 + ang ((rad a w u).V n s) y
  have s2 := circ_sum w K u fun _ => 1
  simp only [mul_one, eC] at s1 s2
  have hst : (w.circular K u).total = -(2 * Real.sqrt K * chi K) - 2 := by
    have : chi K + (2 + (w.circular K u).total) / (2 * Real.sqrt K) = 0 := hstr
    field_simp at this
    linarith
  have hL : cHarm K C (rW a.realDriver u s) (fun i : (w.circular K u).Idx => (rad a w u).V i.val s)
      (w.circular K u).ρ y = C - (rW a.realDriver u s + 2 * ang (rW a.realDriver u s) y +
        ∑ i, (w.circular K u).ρ i * ((rad a w u).V i.val s / 2 + ang ((rad a w u).V i.val s) y)) / Real.sqrt K := by
    unfold cHarm
    have e1 : ∑ i, (w.circular K u).ρ i * ((rad a w u).V i.val s / 2 + ang ((rad a w u).V i.val s) y) =
        (∑ i, (w.circular K u).ρ i * (rad a w u).V i.val s) / 2 +
        (∑ i, (w.circular K u).ρ i / Real.sqrt K * ang ((rad a w u).V i.val s) y) * Real.sqrt K := by
      rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [e1]
    field_simp
    ring
  have t1 : ∑ j, (seeded w).ρR j * ((rad a w u).V j.val s / 2 + ang ((rad a w u).V j.val s) y) =
      (∑ j, (seeded w).ρR j * (Φ - ((a.V .right j r.toNNReal - a.W r.toNNReal : ℝ) : ℂ)).arg) +
        (θ / 2 + ang θ y - π) * ∑ j, (seeded w).ρR j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [eR j]; ring
  have t2 : ∑ j : Fin (seeded w).left.length, (seeded w).ρL j *
        ((rad a w u).V ((seeded w).right.length + (seeded w).left.length - j) s / 2 +
          ang ((rad a w u).V ((seeded w).right.length + (seeded w).left.length - j) s) y) =
      (∑ j, (seeded w).ρL j * (Φ - ((a.V .left j r.toNNReal - a.W r.toNNReal : ℝ) : ℂ)).arg) +
        (θ / 2 + ang θ y) * ∑ j, (seeded w).ρL j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [eL j]; ring
  rw [hL, s1, t1, t2]
  have hw : rW a.realDriver u s + 2 * ang (rW a.realDriver u s) y = 2 * Φ.arg + 2 * (θ / 2 + ang θ y) - 2 * π := by
    rw [e0]; ring
  rw [hw]
  have hb : w.balance K = (w.circular K u).total - (∑ j, (seeded w).ρR j) - ∑ j, (seeded w).ρL j := by
    have : (w.circular K u).total = ∑ i, (w.circular K u).ρ i := rfl
    rw [this, s2]; ring
  rw [hb, hst]
  unfold stMean InteractingSLE.Ito.meanHarmonic
  field_simp
  ring

theorem mean_seeded (K : ℝ) (w : Word) {z : ℂ} (hz : 0 < z.im) :
    w.mean K z = InteractingSLE.Ito.meanHarmonic K (seeded w).ρL (seeded w).ρR (fun i => min 0 ((seeded w).xL i))
      (fun i => max 0 ((seeded w).xR i)) z := by
  rw [N42_1Fin.mean_eq_wm K w hz, ← InteractingSLE.Sec4.eq_meanHarmonic_of_isBoundedHarmonicExtension K (seeded w).ρL
    (seeded w).ρR (N37_3.mean_spec K (seeded w)) (show z ∈ QuantumZipper.H from hz), N42_1Fin.mean_eq_wm K (seeded w) hz]
  simp [N42_1Fin.wm, seeded]

/-- The mean at time zero. -/
theorem stMean_zero (hc : Chord K w a b) (hw : w.ordered) {z : ℂ} (hz : 0 < z.im) : stMean K w a 0 z = w.mean K z := by
  obtain ⟨h0, hL, hR, -⟩ := hc.path
  have ho := N6_3.ordered_more hw
  rw [mean_seeded K w hz, stMean]
  congr 1 <;> funext i
  · show a.V .left i 0 - a.W 0 = _
    rw [h0, sub_zero, min_eq_right (ho.2.1 i)]; exact hL i
  · show a.V .right i 0 - a.W 0 = _
    rw [h0, sub_zero, max_eq_right (ho.2.2.2 i)]; exact hR i

/-- The constant of the disk kernel. -/
theorem const_eq (hc : Chord K w a b) (hw : w.ordered) (h : Blow a.realDriver u τ) (hK : 0 < K)
    (hstr : (w.circular K u).strength K = 0) :
    w.diskConstant K u = -(chi K * (2 * π)) - π / Real.sqrt K - chi K * (π / 2) := by
  have h0 : (0 : ℂ) ∈ radialDomain (rW a.realDriver u) 0 := by
    rw [N24_2Fin.dom_zero]; exact Metric.mem_ball_self one_pos
  have h1 := mean_cut h hK hstr 0 0 h0
  have hm : radialMap (rW a.realDriver u) 0 0 = 0 := by
    obtain ⟨y, hy⟩ := h0
    rw [radialMap_eq hy, NNReal.coe_zero, hy.1]
  have hV : (fun i : (w.circular K u).Idx => (rad a w u).V i.val 0) = (w.circular K u).v := by
    funext i
    rw [(rad_entry hc h i).1.eq 0]
    simp [cotInt]
  have hW : rW a.realDriver u 0 = (w.circular K u).w := h.rW_zero
  have hdh : dh u 0 = u := by simp [dh]
  rw [hm, hV, hW, NNReal.coe_zero, h.tm_zero, hdh, h.fwd_zero, h.at_zero.2.2, Real.toNNReal_zero,
    stMean_zero hc hw h.mem, ← N24_1Fin.harmonic_eq] at h1
  have ha : ang fullTurn 0 = 0 := by simp [N24_1Fin.ang]
  rw [ha] at h1
  unfold Word.diskConstant
  simp only
  rw [h1]
  unfold fullTurn
  ring

/-- **The mean of the survivors in the chart.** -/
theorem mean_chart (hc : Chord K w a b) (hw : w.ordered) (h : Blow a.realDriver u τ) (hK : 0 < K)
    (hstr : (w.circular K u).strength K = 0) (s : ℝ≥0) {z : ℂ} (hz : z ∈ radialDomain (rW a.realDriver u) s) :
    (rad a w u).survivorMean (w.circular K u) K 0 (w.diskConstant K u) s z =
      chMean K w a (tm a.realDriver u s) (dh u z) - chi K * (π / 2 - 2 * (1 - z).arg) := by
  have h1 := mean_cut h hK hstr (w.diskConstant K u) s hz
  have h2 := h.log_chart s hz
  unfold Radial.survivorMean
  simp only
  rw [harmonic_atCut, hstr, zero_mul, zero_mul, add_zero, add_zero]
  show cHarm K _ (rW a.realDriver u s) _ _ (radialMap (rW a.realDriver u) s z) -
    chi K * (logDeriv (radialDomain (rW a.realDriver u) s) (radialMap (rW a.realDriver u) s) s z).im = _
  rw [h1, chMean, h2, const_eq hc hw h hK hstr]
  ring

end IGBlueprint.Lib.N33_1Fin
