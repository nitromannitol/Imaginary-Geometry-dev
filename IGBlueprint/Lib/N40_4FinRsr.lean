import IGBlueprint.Lib.N40_4FinRdr
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N8_2FinMk
import IGBlueprint.Lib.N9_4FinCnjA

/-!
# Node 40.4: the restart of a stage

`same_past`: two stages with the same simple past have the same time and the same driver up to it. `rest_unzip`, `rest_log`: the
chart of a stage at a later time is the chart at `t` after the chart of the restarted stage. `zip_eq`: equal pasts give the
same chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open InteractingSLE (IsGeneratingTrace fillH)
open InteractingSLE.Sec7 (shiftNN)
open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd)
open QuantumZipper.RS (shiftDrive)

variable {a b c e : Stage} {t t' v : ℝ≥0}

theorem good_cont (ha : a ∈ GoodSt) : Continuous a.η := N2_5.continuous_eta_of_generated ha.1

theorem good_zero (ha : a ∈ GoodSt) : a.η 0 = 0 := ha.1.1.1

theorem seg_simple (ha : a ∈ GoodSt) (hi : InjOn a.η (Icc 0 t)) (ht : 0 < t) : (a.segment t).Simple := by
  refine N11_3Fin.simple_ofFun (F := fun u : ℝ => pt (a.η ((t : ℝ) * u).toNNReal)) ?_ fun u hu v hv e => ?_
  · exact (OnePoint.continuous_coe.comp ((good_cont ha).comp (continuous_real_toNNReal.comp (by fun_prop)))).continuousOn
  · have ht' : (0 : ℝ) < t := ht
    have hm : ∀ u ∈ unitInterval, ((t : ℝ) * u).toNNReal ∈ Icc 0 t := fun u hu =>
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 (by nlinarith [hu.2])⟩
    have h1 := hi (hm u hu) (hm v hv) (OnePoint.coe_injective e)
    rw [Real.toNNReal_eq_toNNReal_iff (mul_nonneg ht'.le hu.1) (mul_nonneg ht'.le hv.1)] at h1
    exact mul_left_cancel₀ ht'.ne' h1

theorem seg_ends (ha : a ∈ GoodSt) (t : ℝ≥0) : (a.segment t).start = pt 0 ∧ (a.segment t).finish = pt (a.η t) := by
  rw [N8_2Fin.segment_raw (good_cont ha), N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw]
  constructor
  · show pt (a.η ((t : ℝ) * (0 : ℝ)).toNNReal) = _
    rw [mul_zero, Real.toNNReal_zero, good_zero ha]
  · show pt (a.η ((t : ℝ) * (1 : ℝ)).toNNReal) = _
    rw [mul_one, Real.toNNReal_coe]

/-- **The same past**: the same time and the same driver. -/
theorem same_past (ha : a ∈ GoodSt) (hb : b ∈ GoodSt) (ht : 0 < t) (ht' : 0 < t') (hi : InjOn a.η (Icc 0 t))
    (hi' : InjOn b.η (Icc 0 t')) (h : a.η '' Icc 0 t = b.η '' Icc 0 t') (he : a.η t = b.η t') :
    t = t' ∧ EqOn a.toDrive.realDriver b.toDrive.realDriver (Icc 0 t) ∧ EqOn (a.zipChart t) (b.zipChart t') (closure half) := by
  have hs : a.segment t = b.segment t' := by
    refine N9_4Fin.simple_eq (seg_simple ha hi ht) (seg_simple hb hi' ht') ?_ ?_ ?_
    · rw [StrongMarkov.trace_segment ha ht, StrongMarkov.trace_segment hb ht', h]
    · rw [(seg_ends ha t).1, (seg_ends hb t').1]
    · rw [(seg_ends ha t).2, (seg_ends hb t').2, he]
  exact ⟨(StrongMarkov.driver_eq_of_segment ha hb ht ht' hs).1, (StrongMarkov.driver_eq_of_segment ha hb ht ht' hs).2,
    (StrongMarkov.zipChart_eqOn_of_segment ha hb ht ht' hs).2⟩

/-- Stages with the same driver up to `t` have the same trace up to `t`. -/
theorem trace_of_driver (ha : a ∈ GoodSt) (hb : b ∈ GoodSt) (h : ∀ r < t, a.W r = b.W r) : ∀ r ≤ t, a.η r = b.η r := by
  have h1 : IsGeneratingTrace a.W t a.η := ((ha.2.1 ▸ ha.1.1 : IsGeneratingTrace a.W ⊤ a.η)).mono_horizon le_top
  have h2 : IsGeneratingTrace b.W t b.η := ((hb.2.1 ▸ hb.1.1 : IsGeneratingTrace b.W ⊤ b.η)).mono_horizon le_top
  intro r hr
  exact h1.eq_of_le (InteractingSLE.Sec7.IsGeneratingTrace.congr_lt h2 fun r hr => h r (ENNReal.coe_lt_coe.1 hr))
    ha.2.2.1.1.continuousOn ha.2.2.2 (ENNReal.coe_le_coe.2 hr)

theorem shift_real (h : e.W = shiftNN c.W t) {r : ℝ} (hr : 0 ≤ r) : e.toDrive.realDriver r = shiftDrive c.toDrive.realDriver t r := by
  show e.W r.toNNReal = c.W (t + r : ℝ).toNNReal - c.W (t : ℝ).toNNReal
  rw [h, Real.toNNReal_add t.coe_nonneg hr, Real.toNNReal_coe]; rfl

section
variable (hc : c ∈ GoodSt) (he : e ∈ GoodSt) (h : e.W = shiftNN c.W t)
include hc he h

theorem rest_unzip {y : ℂ} (hy : y ∈ H) : c.unzip (t + v) y = c.unzip t (e.unzip v y) := by
  have e1 : e.unzip v = fwdMapInv (shiftDrive c.toDrive.realDriver t) v :=
    InteractingSLE.fwdMapInv_eq_of_eqOn v.coe_nonneg (lt_add_one (v : ℝ)) fun r hr => shift_real h hr.1
  rw [e1]
  exact QuantumZipper.RS.fwdMapInv_add_shift (StrongMarkov.continuous_realDriver hc) (StrongMarkov.realDriver_zero hc)
    t.coe_nonneg v.coe_nonneg hy

theorem rest_log {y : ℂ} (hy : y ∈ H) : logDerivFwd c.toDrive.realDriver (t + v : ℝ≥0) (c.unzip (t + v) y) =
    logDerivFwd c.toDrive.realDriver t (c.unzip t (e.unzip v y)) + logDerivFwd e.toDrive.realDriver v (e.unzip v y) := by
  have hW := StrongMarkov.continuous_realDriver hc
  have hW0 := StrongMarkov.realDriver_zero hc
  have hq := t.coe_nonneg
  have hu := v.coe_nonneg
  have e2 : logDerivFwd e.toDrive.realDriver v =
      logDerivFwd (fun r => c.toDrive.realDriver (t + r) - c.toDrive.realDriver t) v :=
    QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn hu fun r hr => shift_real h hr.1
  have h1 : c.unzip (t + v) y ∈ QuantumZipper.H \ fwdHull c.toDrive.realDriver (t + v) :=
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 (add_nonneg hq hu) hy
  have h2 := InteractingSLE.Sec5.Markov.logDerivFwd_add hW hq hu h1
  have hm : e.unzip v y ∈ QuantumZipper.H := QuantumZipper.RS.fwdMapInv_mem_H (StrongMarkov.continuous_realDriver he)
    (StrongMarkov.realDriver_zero he) hu hy
  have h3 : fwdMap c.toDrive.realDriver t (c.unzip (t + v) y) = e.unzip v y := by
    rw [rest_unzip hc he h hy]; exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hq hm
  rw [h3] at h2
  rw [NNReal.coe_add, h2, e2, rest_unzip hc he h hy]

end

theorem unzip_congr (h : EqOn a.toDrive.realDriver b.toDrive.realDriver (Icc 0 t)) (ha : a ∈ GoodSt) (hb : b ∈ GoodSt) (y : ℂ) :
    a.unzip t y = b.unzip t y := by
  unfold Stage.unzip
  rw [InteractingSLE.Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc (V := a.toDrive.realDriver)
    (V' := b.toDrive.realDriver) (StrongMarkov.continuous_realDriver ha) (StrongMarkov.continuous_realDriver hb) t.coe_nonneg h]

theorem log_congr (h : EqOn a.toDrive.realDriver b.toDrive.realDriver (Icc 0 t)) :
    logDerivFwd a.toDrive.realDriver t = logDerivFwd b.toDrive.realDriver t :=
  QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn t.coe_nonneg h

end IGBlueprint.Lib.N40_4Fin
