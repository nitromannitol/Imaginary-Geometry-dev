import IGBlueprint.Lib.N40_1FinTrace
import IGBlueprint.Lib.N42_3FinDefs
import InteractingSLE.Spec.Supplement.GB6Past
import InteractingSLE.Spec.Supplement.SB2PqPull
import InteractingSLE.Spec.Supplement.GW2ScheduleRun

/-!
# Node 47.2, the charts of the first paper and of the walk

`Cht c ch f`: the state `c` has the chart `ch` of the first paper, and its field is the transport of `f` by it.
`Cht.transport`: any chart transport of `f` is the field of the state. `Cht.cut`: the next cut, when the driver
of the first paper agrees with the strand.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open InteractingSLE.Exist.StagedLaw (stopDrv stopTime)
open IGBlueprint.Lib.N42_1Fin (Conf Reg)
open IGBlueprint.Lib.N40_1Fin (cut ad tm)
open QuantumZipper (fwdMapInv logDerivFwd)

variable {k : ℝ} {c : SwitchState} {ch : Chart} {f : HField}

theorem conf_inv (h : ch.IsConformal) : Conf ch.2.1 := ⟨h.1, h.injOn, h.2.1⟩

/-- The state has the chart `ch`. -/
structure Cht (k : ℝ) (c : SwitchState) (ch : Chart) (f : HField) : Prop where
  conf : ch.IsConformal
  lift : ContinuousOn (fun w => ch.2.2 (ch.2.1 w)) IGBlueprint.H
  map : ∀ z ∈ IGBlueprint.H, c.chart (pt z) = pt (ch.2.1 z)
  fld : c.h = pullAdd hWin ch.2.1 (fun z => chi k * ch.2.2 (ch.2.1 z)) f

theorem deriv_mul_inv (h : ch.IsConformal) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    deriv ch.1 (ch.2.1 z) * deriv ch.2.1 z = 1 := by
  have hfz : ch.2.1 z ∈ ch.dom := h.inv_mem_dom hz
  have hd1 : DifferentiableAt ℂ ch.1 (ch.2.1 z) := h.differentiableOn_fwd.differentiableAt (ch.dom.isOpen.mem_nhds hfz)
  have hd2 : DifferentiableAt ℂ ch.2.1 z := h.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
  have hcomp := hd1.hasDerivAt.comp z hd2.hasDerivAt
  have hid : HasDerivAt (ch.1 ∘ ch.2.1) 1 z := by
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
    exact h.2.2 w hw
  exact hcomp.unique hid

/-- **A chart transport is the field of the state.** -/
theorem Cht.transport (h : Cht k c ch f) {h' : HField}
    (ht : IsChartTransport ch 1 0 (QuantumZipper.chiC k) f h') : h' = c.h := by
  have h1 : PullAdd ch.2.1 (fun z => chi k * ch.2.2 (ch.2.1 z)) f h' := fun φ => by
    refine ⟨Chart.pushTest h.conf φ, ?_, fun z hz => ?_, ?_⟩
    · have h1 := Chart.tsupport_pushTest_subset h.conf φ
      rw [h.conf.coe_dom] at h1
      exact h1
    · rw [Chart.pushTest_apply_of_mem h.conf φ (h.conf.inv_mem_dom hz), h.conf.2.2 z hz, mul_comm _ (φ z), mul_assoc,
        ← mul_pow, ← norm_mul, deriv_mul_inv h.conf hz, norm_one, one_pow, mul_one]
    · rw [ht.apply_eq h.conf, one_mul, zero_mul, add_zero, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only
      ring
  rw [h.fld]
  refine N4_1.pullAdd_unique (fun z hz h0 => ?_) h1 (Classical.epsilon_spec ⟨h', h1⟩)
  have h2 := deriv_mul_inv h.conf hz
  rw [h0, mul_zero] at h2
  exact zero_ne_one h2

/-- **The initial state.** -/
theorem cht_root (k : ℝ) (w : Word) (ℓ : ℝ) (f : HField) :
    Cht k (N42_3Fin.root w ℓ f) (Chart.id.recenter 0) f := by
  refine ⟨Chart.isConformal_id.recenter 0, Chart.continuousOn_recenter_lift Chart.continuousOn_id_lift, fun z _ => ?_, ?_⟩
  · show pt z = pt (z + ((0 : ℝ) : ℂ))
    simp
  · show f = pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => chi k * 0) f
    rw [mul_zero]
    have h1 : PullAdd (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) f f := fun φ => by
      refine ⟨φ, ?_, fun z _ => ?_, ?_⟩
      · have e : (fun z : ℂ => z + ((0 : ℝ) : ℂ)) '' points hWin = points hWin := by simp
        rw [e]
        exact φ.tsupport_subset
      · simp
      · simp
    exact (N4_1.pullAdd_unique (fun z _ => by simp) (Classical.epsilon_spec ⟨f, h1⟩) h1).symm

/-! ### The driver -/

/-- The driver of the first paper agrees with the strand up to its stop. -/
structure Drv (e : (ℝ≥0 → ℝ) × ℝ≥0∞) (a : Stage) (S : ℝ≥0∞) : Prop where
  life : e.2 = a.life
  eq : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ S → e.1 t = a.W t

variable {e : (ℝ≥0 → ℝ) × ℝ≥0∞} {a : Stage} {w : Word} {q : ℝ≥0}

theorem Drv.eqOn (h : Drv e a (min (q : ℝ≥0∞) e.2)) {t : ℝ} (ht : t ≤ stopTime q e) :
    ∀ r ∈ Icc (0 : ℝ) t, stopDrv q e r = a.toDrive.realDriver r := by
  intro r hr
  have hne : min (q : ℝ≥0∞) e.2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  have h1 : ((r.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ min (q : ℝ≥0∞) e.2 := by
    rw [← ENNReal.coe_toNNReal hne, ENNReal.coe_le_coe]
    exact Real.toNNReal_le_iff_le_coe.2 (hr.2.trans ht)
  show e.1 (min ((r.toNNReal : ℝ≥0) : ℝ≥0∞) (min (q : ℝ≥0∞) e.2)).toNNReal = a.W r.toNNReal
  rw [min_eq_left h1, ENNReal.toNNReal_coe]
  exact h.eq _ h1

theorem Drv.unzip (h : Drv e a (min (q : ℝ≥0∞) e.2)) (hr : Reg w a)
    (hp : Theorem14.GW1P.PieceRegular e.1 (min (q : ℝ≥0∞) e.2)) {t : ℝ≥0} (ht : (t : ℝ) ≤ stopTime q e) :
    fwdMapInv (stopDrv q e) t = a.unzip t :=
  Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc hp.continuous_stoppedReal.1 hr.drv t.coe_nonneg (h.eqOn ht)

theorem stopTime_eq (h : (q : ℝ≥0∞) < e.2) : stopTime q e = q := by
  unfold stopTime
  rw [min_eq_left h.le, ENNReal.toNNReal_coe]

/-- **The next cut.** -/
theorem Cht.cut (h : Cht k c ch f) {θ : ℝ} (hr : Reg w (c.strand k θ)) (hq : (q : ℝ≥0∞) < e.2)
    (hd : Drv e (c.strand k θ) (min (q : ℝ≥0∞) e.2)) (hp : Theorem14.GW1P.PieceRegular e.1 (min (q : ℝ≥0∞) e.2)) :
    Cht k (cut c k (θ, fun _ _ => (q : ℝ≥0∞))) (ch.loewner (stopDrv q e) (stopTime q e)) f := by
  set a := c.strand k θ with ha
  obtain ⟨hU, hU0⟩ := hp.continuous_stoppedReal
  have hT : 0 ≤ stopTime q e := NNReal.coe_nonneg _
  have ht : ((q : ℝ≥0) : ℝ≥0∞) ≤ a.life := by rw [← hd.life]; exact hq.le
  have he : stopTime q e = q := stopTime_eq hq
  have hz : fwdMapInv (stopDrv q e) (stopTime q e) = a.unzip q := by
    rw [he]; exact hd.unzip hr hp he.ge
  have hL : logDerivFwd (stopDrv q e) (stopTime q e) = logDerivFwd a.toDrive.realDriver q := by
    rw [he]
    exact QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn q.coe_nonneg (hd.eqOn he.ge)
  have hc := N40_1Fin.conf_unzip hr ht
  refine ⟨h.conf.loewner hU hU0 hT, h.conf.continuousOn_loewner_lift h.lift hU hU0 hT, fun z hzH => ?_, ?_⟩
  · show c.chart (a.zipChart q (pt z)) = pt (ch.2.1 (fwdMapInv (stopDrv q e) (stopTime q e) z))
    rw [hz, (hr.unzip ht).1 z hzH, h.map _ (hc.maps hzH)]
  · show a.active k c.h q = _
    have hl : ContinuousOn (fun z => chi k * ch.2.2 (ch.2.1 z)) IGBlueprint.H := continuousOn_const.mul h.lift
    rw [N40_1Fin.active_eq, h.fld, (conf_inv h.conf).pullAdd_comp hc hl (N40_1Fin.cont_ad hr _) f]
    refine N42_1Fin.pullAdd_congr (fun z hzH => ?_) (fun z hzH => ?_) f
    · show ch.2.1 (a.unzip q z) = ch.2.1 (fwdMapInv (stopDrv q e) (stopTime q e) z)
      rw [hz]
    · show chi k * ch.2.2 (ch.2.1 (a.unzip q z)) + chi k * (logDerivFwd a.toDrive.realDriver q (a.unzip q z)).im =
        chi k * ((logDerivFwd (stopDrv q e) (stopTime q e) (ch.1 (ch.2.1 (fwdMapInv (stopDrv q e) (stopTime q e) z)))).im +
          ch.2.2 (ch.2.1 (fwdMapInv (stopDrv q e) (stopTime q e) z)))
      rw [hz, hL, h.conf.2.2 _ (hc.maps hzH)]
      ring

end IGBlueprint.Lib.N47_2FinTip
