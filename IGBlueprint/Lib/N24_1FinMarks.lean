import IGBlueprint.Lib.N24_1FinTime
import IGBlueprint.Lib.N21_1PairChartGap
import InteractingSLE.WangWu.SideValues

/-!
# Node 24.1: the marks in the chordal chart

Along a solution of the radial equations of the opening word, up to the exit of the half disk, the
marks on the two sides of the pole keep their sides (`polePos`), and in the chart they are the
images of their initial positions under the chordal flow (`mark_right`, `mark_left`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)

/-- The marks to the right of the tip in the chart. -/
def Rt (o : Opening) (i : o.a.Idx) : Prop := o.a.gap i < o.pivot

instance (o : Opening) : DecidablePred (Rt o) := Classical.decPred _

/-- The chordal driver of the opening, frozen at the exit. -/
def Do (o : Opening) (r : Radial) : ℝ → ℝ :=
  chordDriver (Ao o r.W) (Co o r.W) (Θo o r.W) r.W (Uo o r.W) (o.time r)

/-- The gap of a mark as a path on the real line. -/
def gp (o : Opening) (r : Radial) (i : o.a.Idx) : ℝ → ℝ := fun x => r.gap o.a i x.toNNReal

theorem gap_ne_pivot {o : Opening} (hz : 0 < o.z.im) (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage)
    (i : o.a.Idx) : o.a.gap i ≠ o.pivot := by
  intro h
  refine hm i ?_
  rw [← (pivot_spec o hz).2, th0, ← h, CircleWord.gap, CircleWord.offset]
  have : o.a.w + (o.a.v i + 2 * Real.pi * (o.a.turns i : ℝ) - o.a.w) =
      o.a.v i + o.a.turns i * (2 * Real.pi) := by ring
  rw [this]
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add, show (o.a.turns i : ℂ) * (2 * Real.pi) * Complex.I =
    (o.a.turns i : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

section Marks

variable {o : Opening} {r : Radial} (h : Reg o r) (hz : 8 * o.R < o.z.im) (hR : 0 < o.R)
  (hord : o.a.ordered) (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage) {q μ : ℝ} {B : Angle}
  (hs : r.solves q μ o.a B)
include h hz hR hs

theorem V_zero (i : o.a.Idx) : r.V i.val 0 = o.a.v i := by
  have := (((hs.2 0 (by simp)).2.2.1 i).2)
  simpa [cotInt] using this

theorem gp_zero (i : o.a.Idx) : gp o r i 0 = o.a.gap i := by
  simp only [gp, Real.toNNReal_zero, Radial.gap, V_zero h hz hR hs, h.zero, CircleWord.gap]

theorem gapOn (i : o.a.Idx) : GapOn (wp r.W) (gp o r i) (o.time r) :=
  radial_solves_gapOn hs i (by rw [h.life]; exact le_top) fun _ _ => rfl

theorem bb_zero (i : o.a.Idx) :
    bb (eps o) o.pivot (wp r.W) (gp o r i) 0 = (o.pivot - o.a.gap i) / 2 := by
  rw [bb, gp_zero h hz hR hs, Yp_zero (continuous_wp h.cont) (eps_pos o) (eps_lt_pi hR)]

/-- The angle of the pole seen from a mark is twice `bb`. -/
theorem two_bb (i : o.a.Idx) (s : ℝ) : Θo o r.W s - (r.V i.val s.toNNReal + o.a.offset i) =
    2 * bb (eps o) o.pivot (wp r.W) (gp o r i) s := by
  have := Θo_sub hz hR h.cont h.zero s
  simp only [bb, gp, Radial.gap]
  linarith

include hord

theorem bb_range (i : o.a.Idx) {s : ℝ} (hs' : s ∈ Icc 0 (o.time r : ℝ)) :
    bb (eps o) o.pivot (wp r.W) (gp o r i) s ∈ Ioo (-Real.pi) Real.pi := by
  have h1 := (h.inside hz hR le_rfl) s hs'
  have h2 := (gapOn h hz hR hs i).range s
  have he := eps_pos o
  have hpi := Real.pi_pos
  unfold bb
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem sin_right {i : o.a.Idx} (hi : Rt o i) :
    0 < Real.sin (bb (eps o) o.pivot (wp r.W) (gp o r i) 0) := by
  rw [bb_zero h hz hR hs]
  have h1 := (pivot_spec o (by linarith)).1
  have h2 := hord.2 i
  have hi' : o.a.gap i < o.pivot := hi
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h1.2, h2.1])

include hm in
theorem sin_left {i : o.a.Idx} (hi : ¬ Rt o i) :
    Real.sin (bb (eps o) o.pivot (wp r.W) (gp o r i) 0) < 0 := by
  rw [bb_zero h hz hR hs]
  have h1 := (pivot_spec o (by linarith)).1
  have h2 := hord.2 i
  have hi' : o.pivot < o.a.gap i :=
    lt_of_le_of_ne (not_lt.1 hi) (gap_ne_pivot (by linarith) hm i).symm
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [h1.1, h2.2])

include hm in
/-- **The marks keep their sides.** -/
theorem polePos : PolePos r o.a (Θo o r.W) (Rt o) (o.time r) := by
  have hwc := continuous_wp h.cont
  have hin := h.inside hz hR le_rfl
  have hT := (o.time r).coe_nonneg
  refine ⟨fun s hs' => ?_, fun s hs' i hi => ?_, fun s hs' i hi => ?_⟩
  · rw [Θo_sub hz hR h.cont h.zero]
    have := hin s hs'
    have he := eps_pos o
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have h1 := sin_bb_pos hwc (eps_pos o) (eps_lt_pi hR) hT (gapOn h hz hR hs i) hin
      (sin_right h hz hR hord hs hi) hs'
    have h2 := bb_range h hz hR hord hs i hs'
    rw [two_bb h hz hR hs]
    have h3 : 0 < bb (eps o) o.pivot (wp r.W) (gp o r i) s := by
      by_contra hc
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc) h2.1.le
      linarith
    exact ⟨by linarith, by linarith [h2.2]⟩
  · have h1 := sin_bb_neg hwc (eps_pos o) (eps_lt_pi hR) hT (gapOn h hz hR hs i) hin
      (sin_left h hz hR hord hm hs hi) hs'
    have h2 := bb_range h hz hR hord hs i hs'
    rw [two_bb h hz hR hs]
    have h3 : bb (eps o) o.pivot (wp r.W) (gp o r i) s < 0 := by
      by_contra hc
      have := Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hc) h2.2.le
      linarith
    exact ⟨by linarith [h2.1], by linarith⟩

/-- The data of the chart path of one mark. -/
theorem clockPath (i : o.a.Idx)
    (h0 : Real.sin (bb (eps o) o.pivot (wp r.W) (gp o r i) 0) ≠ 0) :
    ClockPath 1 0 (eps o) o.pivot o.z.im (wp r.W) (gp o r i) (o.time r)
      (invClock (Uo o r.W) (o.time r)) (fun s =>
        Wh o.z.im (eps o) o.pivot (wp r.W) (invClock (Uo o r.W) (o.time r) s) -
          Rp 0 (eps o) o.pivot o.z.im (wp r.W) (gp o r i) (invClock (Uo o r.W) (o.time r) s)) := by
  have hw := h.window hz hR le_rfl
  exact ⟨continuous_wp h.cont, eps_pos o, eps_lt_pi hR, (o.time r).coe_nonneg, by linarith,
    gapOn h hz hR hs i, h.inside hz hR le_rfl, h0,
    fun v hv => invClock_spec hw.nonneg hw.continuousOn_u hw.u_zero hv,
    (continuous_invClock hw.nonneg hw.continuousOn_u hw.strictMonoOn_u hw.u_zero).continuousOn,
    fun s _ => by rw [Real.sqrt_one, one_mul]⟩

omit hord in
theorem Do_eq {v : ℝ} (hv : v ∈ Icc 0 (Uo o r.W (o.time r))) :
    Do o r v = Wh o.z.im (eps o) o.pivot (wp r.W) (invClock (Uo o r.W) (o.time r) v) := by
  have hw := h.window hz hR le_rfl
  have hv' := (invClock_spec hw.nonneg hw.continuousOn_u hw.u_zero hv).1
  rw [Do, hw.chordDriver_eq hv, wch, Wh, zc, Θo_sub hz hR h.cont h.zero, Zp,
    gDrift_of_mem ((h.inside hz hR le_rfl) _ hv')]
  simp only [Ao, Co, one_mul, sub_zero]

omit hord in
theorem Do_clock {s : ℝ} (hs' : s ∈ Icc 0 (o.time r : ℝ)) :
    Do o r (Uo o r.W s) = Wh o.z.im (eps o) o.pivot (wp r.W) s := by
  have hw := h.window hz hR le_rfl
  rw [Do_eq h hz hR hs (clock_mem hw.nonneg hw.strictMonoOn_u hw.u_zero hs'),
    invClock_clock hw.nonneg hw.continuousOn_u hw.strictMonoOn_u hw.u_zero hs']

omit hord hs in
theorem Do_cont : Continuous (Do o r) := (h.window hz hR le_rfl).continuous_chordDriver

omit hord hs in
theorem Do_zero : Do o r 0 = 0 :=
  driver_zero hz hR h.cont h.zero (o.time r).coe_nonneg (h.inside hz hR le_rfl)

/-- The chart position of a mark minus the driver is `relMark`. -/
theorem relMark_eq (i : o.a.Idx) {s : ℝ} (hs' : s ∈ Icc 0 (o.time r : ℝ)) :
    relMark r o.a (Θo o r.W) (Ao o r.W) s i =
      Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) s - Do o r (Uo o r.W s) := by
  rw [Do_clock h hz hR hs hs', relMark, two_bb h hz hR hs, mul_div_cancel_left₀ _ two_ne_zero,
    Θo_sub hz hR h.cont h.zero, Vh, Wh, Zp, gDrift_of_mem ((h.inside hz hR le_rfl) _ hs')]
  simp only [Ao]
  ring

/-- **The marks on the right are images under the chordal flow.** -/
theorem mark_right {i : o.a.Idx} (hi : Rt o i) {s : ℝ} (hs' : s ∈ Icc 0 (o.time r : ℝ)) :
    0 ≤ Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) 0 ∧
    Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) s =
      rightImg (Do o r) (Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) 0) (Uo o r.W s) := by
  have hw := h.window hz hR le_rfl
  have hp := sin_right h hz hR hord hs hi
  have hc := clockPath h hz hR hord hs i hp.ne'
  set τ := invClock (Uo o r.W) (o.time r) with hτ
  have hu0 : (0 : ℝ) ∈ Icc 0 (Uo o r.W (o.time r)) :=
    ⟨le_rfl, (hw.u_mem (right_mem_Icc.2 hw.nonneg)).1⟩
  have hD0 := Do_eq h hz hR hs hu0
  rw [Do_zero h hz hR, ← hτ, hc.tau_zero] at hD0
  have hx : 0 ≤ Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) 0 := by
    have := hc.Wh_le_Vh hp (left_mem_Icc.2 hw.nonneg)
    rwa [← hD0] at this
  refine ⟨hx, ?_⟩
  have hus := clock_mem hw.nonneg hw.strictMonoOn_u hw.u_zero hs'
  have e : ∀ v ∈ Icc 0 (Uo o r.W (o.time r)), Do o r v =
      Wh o.z.im (eps o) o.pivot (wp r.W) (τ v) := fun v hv => Do_eq h hz hR hs hv
  have key := WangWu.eq_rightImg_of_forceEq (w := Do o r)
    (v := fun v => Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) (τ v)) (T := Uo o r.W (o.time r))
    (Do_cont h hz hR) (Do_zero h hz hR) hx
    (hc.continuousOn_Vh.comp hc.cont fun v hv => hc.tau_mem hv)
    (fun v hv => by rw [e v hv]; exact hc.Wh_le_Vh hp (hc.tau_mem hv)) ?_ ?_ ?_ hus
  · rw [← key]
    show _ = Vh _ _ _ _ _ (τ (Uo o r.W s))
    rw [hτ, invClock_clock hw.nonneg hw.continuousOn_u hw.strictMonoOn_u hw.u_zero hs']
  · have h1 := (hc.integrable_gap (s := (Uo o r.W (o.time r)).toNNReal)
      (by rw [Real.coe_toNNReal _ hu0.2]; exact le_rfl)).const_mul (-2)
    rw [Real.coe_toNNReal _ hu0.2] at h1
    refine h1.congr fun v hv => ?_
    rw [uIoc_of_le hu0.2] at hv
    show -2 * (_ - _)⁻¹ = 2 / (_ - _)
    rw [e v ⟨hv.1.le, hv.2⟩, div_eq_mul_inv, ← neg_sub (Wh _ _ _ _ _) (Vh _ _ _ _ _ _), inv_neg]
    ring
  · intro v hv
    have h1 := hc.V_eq (s := v.toNNReal) (by rw [Real.coe_toNNReal _ hv.1]; exact hv.2)
    rw [Real.coe_toNNReal _ hv.1] at h1
    show Vh _ _ _ _ _ (τ v) = _
    rw [h1]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hv.1] at hx
    show _ = 2 / (_ - Do o r x)
    rw [e x ⟨hx.1, hx.2.trans hv.2⟩]
  · refine measure_mono_null (fun v hv => ?_) hc.volume_collision
    refine ⟨hv.1.1, hv.1.2, ?_⟩
    rw [← e v hv.1]
    exact hv.2

include hm in
/-- **The marks on the left are images under the chordal flow.** -/
theorem mark_left {i : o.a.Idx} (hi : ¬ Rt o i) {s : ℝ} (hs' : s ∈ Icc 0 (o.time r : ℝ)) :
    Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) 0 ≤ 0 ∧
    Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) s =
      -rightImg (fun v => -Do o r v) (-Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) 0)
        (Uo o r.W s) := by
  have hw := h.window hz hR le_rfl
  have hp := sin_left h hz hR hord hm hs hi
  have hc := clockPath h hz hR hord hs i hp.ne
  set τ := invClock (Uo o r.W) (o.time r) with hτ
  have hu0 : (0 : ℝ) ∈ Icc 0 (Uo o r.W (o.time r)) :=
    ⟨le_rfl, (hw.u_mem (right_mem_Icc.2 hw.nonneg)).1⟩
  have hD0 := Do_eq h hz hR hs hu0
  rw [Do_zero h hz hR, ← hτ, hc.tau_zero] at hD0
  have hx : Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) 0 ≤ 0 := by
    have := hc.Vh_le_Wh hp (left_mem_Icc.2 hw.nonneg)
    rwa [← hD0] at this
  refine ⟨hx, ?_⟩
  have hus := clock_mem hw.nonneg hw.strictMonoOn_u hw.u_zero hs'
  have e : ∀ v ∈ Icc 0 (Uo o r.W (o.time r)), Do o r v =
      Wh o.z.im (eps o) o.pivot (wp r.W) (τ v) := fun v hv => Do_eq h hz hR hs hv
  have key := WangWu.eq_rightImg_of_forceEq (w := fun v => -Do o r v)
    (v := fun v => -Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) (τ v))
    (T := Uo o r.W (o.time r))
    (Do_cont h hz hR).neg (by rw [Do_zero h hz hR, neg_zero]) (neg_nonneg.2 hx)
    (hc.continuousOn_Vh.comp hc.cont fun v hv => hc.tau_mem hv).neg
    (fun v hv => by
      show -Do o r v ≤ -Vh _ _ _ _ _ (τ v)
      rw [e v hv]; exact neg_le_neg (hc.Vh_le_Wh hp (hc.tau_mem hv))) ?_ ?_ ?_ hus
  · rw [← key]
    show _ = - -Vh _ _ _ _ _ (τ (Uo o r.W s))
    rw [neg_neg, hτ, invClock_clock hw.nonneg hw.continuousOn_u hw.strictMonoOn_u hw.u_zero hs']
  · have h1 := (hc.integrable_gap (s := (Uo o r.W (o.time r)).toNNReal)
      (by rw [Real.coe_toNNReal _ hu0.2]; exact le_rfl)).const_mul 2
    rw [Real.coe_toNNReal _ hu0.2] at h1
    refine h1.congr fun v hv => ?_
    rw [uIoc_of_le hu0.2] at hv
    show 2 * (_ - _)⁻¹ = 2 / (-_ - -Do o r v)
    rw [e v ⟨hv.1.le, hv.2⟩, div_eq_mul_inv]
    congr 2
    ring
  · intro v hv
    have h1 := hc.V_eq (s := v.toNNReal) (by rw [Real.coe_toNNReal _ hv.1]; exact hv.2)
    rw [Real.coe_toNNReal _ hv.1] at h1
    show -Vh _ _ _ _ _ (τ v) = _
    rw [h1, neg_add, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hv.1] at hx
    show _ = 2 / (-_ - -Do o r x)
    rw [e x ⟨hx.1, hx.2.trans hv.2⟩, ← div_neg]
    congr 1
    ring
  · refine measure_mono_null (fun v hv => ?_) hc.volume_collision
    refine ⟨hv.1.1, hv.1.2, ?_⟩
    rw [← e v hv.1]
    exact neg_injective hv.2

end Marks

end IGBlueprint.Lib.N24_1Fin
