import IGBlueprint.Lib.N8_2ArcShift
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N37_3Hcap
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1StageChartCode
import IGBlueprint.Lib.N42_1RecordOperations
import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N62_4RestartRead
import InteractingSLE.Spec.Sec5.MarkovFlow
import QuantumZipper.Proofs.RS.TraceShift

/-! The word, the chart and the field of a stage cut at time `t` compose to those of the stage. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (fwdMap fwdMapInv logDerivFwd H)
open QuantumZipper.RS (shiftDrive continuous_shiftDrive shiftDrive_zero)

namespace IGBlueprint.Lib.N8_2Arc

open IGBlueprint N42_1ChartRead

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The pullback depends on the map and the correction only through their values on the window. -/
theorem pullAdd_congr {U V : Window} {f f' : ℂ → ℂ} {c c' : ℂ → ℝ} (hf : EqOn f f' (points V))
    (hc : EqOn c c' (points V)) (h : Fld U) : pullAdd V f c h = pullAdd V f' c' h := by
  unfold pullAdd
  congr 1
  funext k
  refine propext (forall_congr' fun φ => exists_congr fun ψ => ?_)
  have hi : ∫ z, c z * φ z = ∫ z, c' z * φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points V
    · simp only [hc hz]
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      simp only [h0, mul_zero]
  have hd : (∀ z ∈ points V, ψ (f z) * ‖deriv f z‖ ^ 2 = φ z) ↔
      (∀ z ∈ points V, ψ (f' z) * ‖deriv f' z‖ ^ 2 = φ z) := by
    refine forall₂_congr fun z hz => ?_
    rw [hf hz, (hf.eventuallyEq_of_mem (V.isOpen.mem_nhds hz)).deriv_eq]
  rw [hf.image_eq, hd, hi]

/-- The shifted driver agrees with the real driver of the restarted stage. -/
theorem realDriver_shift {a a' : Stage} {t : ℝ≥0}
    (hd : ∀ s, a'.W s = a.W (t + s) - a.W t) {r : ℝ} (hr : 0 ≤ r) :
    a'.toDrive.realDriver r = shiftDrive a.toDrive.realDriver t r := by
  show a'.W r.toNNReal = a.W ((t : ℝ) + r).toNNReal - a.W (t : ℝ).toNNReal
  rw [Real.toNNReal_add t.coe_nonneg hr, Real.toNNReal_coe, hd]

/-- Two successive Loewner transports are one transport. -/
theorem active_compose {a a' : Stage} {t : ℝ≥0} (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hW' : Continuous a'.W) (hd : ∀ s, a'.W s = a.W (t + s) - a.W t) (q : ℝ) (h : HField)
    (s : ℝ≥0) : a'.active q (a.active q h t) s = a.active q h (t + s) := by
  set W := a.toDrive.realDriver with hWd
  set S := shiftDrive W t with hSd
  have hc : Continuous W := hW.comp continuous_real_toNNReal
  have hc0 : W 0 = 0 := by simpa [W, Drive.realDriver] using hW0
  have hc' : Continuous a'.toDrive.realDriver := hW'.comp continuous_real_toNNReal
  have hS : Continuous S := continuous_shiftDrive hc t
  have hS0 : S 0 = 0 := shiftDrive_zero W t
  have hag : ∀ r ∈ Icc (0 : ℝ) s, a'.toDrive.realDriver r = S r := fun r hr =>
    realDriver_shift hd hr.1
  have e1 : fwdMapInv a'.toDrive.realDriver s = fwdMapInv S s :=
    N37_3Hc.fwdMapInv_eq_loc hc' hS s.2 hag
  have e2 : logDerivFwd a'.toDrive.realDriver s = logDerivFwd S s :=
    QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn s.2 hag
  have hf : ∀ (V : ℝ → ℝ), Continuous V → V 0 = 0 → ∀ u : ℝ, 0 ≤ u →
      DifferentiableOn ℂ (fwdMapInv V u) (points hWin) ∧ InjOn (fwdMapInv V u) (points hWin) ∧
      MapsTo (fwdMapInv V u) (points hWin) (points hWin) ∧
      ContinuousOn (fun z => chi q * N37_3.logTerm V u z) (points hWin) := by
    intro V hV hV0 u hu
    exact ⟨QuantumZipper.RS.differentiableOn_fwdMapInv hV hV0 hu,
      QuantumZipper.RS.injOn_fwdMapInv hV hV0 hu,
      fun z hz => QuantumZipper.RS.fwdMapInv_mem_H hV hV0 hu hz,
      continuousOn_const.mul (N37_3.continuousOn_logTerm hV hV0 hu)⟩
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hf W hc hc0 t t.2
  obtain ⟨hg1, hg2, hg3, hg4⟩ := hf S hS hS0 s s.2
  have ea' : ∀ g : HField, a'.active q g s =
      pullAdd hWin (fwdMapInv S s) (fun z => chi q * N37_3.logTerm S s z) g := by
    intro g
    simp only [Stage.active, Stage.unzip, e1, e2]
    rfl
  have ea : ∀ (g : HField) (u : ℝ≥0), a.active q g u =
      pullAdd hWin (fwdMapInv W u) (fun z => chi q * N37_3.logTerm W u z) g := fun _ _ => rfl
  rw [ea', ea, ea, N4_6FieldCompose.pullAdd_comp hf1 hf2 hf3 hf4 hg1 hg2 hg3 hg4]
  have hz' : ∀ z ∈ points hWin,
      fwdMapInv W t (fwdMapInv S s z) = fwdMapInv W ((t + s : ℝ≥0) : ℝ) z := by
    intro z hz
    rw [NNReal.coe_add]
    exact (QuantumZipper.RS.fwdMapInv_add_shift hc hc0 t.2 s.2 hz).symm
  refine pullAdd_congr hz' (fun z hz => ?_) h
  have hgz : fwdMapInv S s z ∈ H := hg3 hz
  have hx := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hc hc0
    (show (0 : ℝ) ≤ (t : ℝ) + s by positivity) (w := z) hz
  have hadd := InteractingSLE.Sec5.Markov.logDerivFwd_add hc t.coe_nonneg s.coe_nonneg hx
  have hx' : fwdMapInv W ((t : ℝ) + s) z = fwdMapInv W t (fwdMapInv S s z) :=
    QuantumZipper.RS.fwdMapInv_add_shift hc hc0 t.2 s.2 hz
  have hb : fwdMap W t (fwdMapInv W ((t : ℝ) + s) z) = fwdMapInv S s z := by
    rw [hx']
    exact QuantumZipper.RS.fwdMap_fwdMapInv hc hc0 t.2 hgz
  rw [hb] at hadd
  simp only [N37_3.logTerm, NNReal.coe_add]
  rw [hadd, hx']
  show chi q * _ + chi q * _ = chi q * (_ + logDerivFwd S s (fwdMapInv S s z)).im
  rw [Complex.add_im, mul_add]

/-- The chart of the whole stage is the chart at the cut after the chart of the restarted
stage. -/
theorem chart_compose {a a' : Stage} {t s : ℝ≥0} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (hg' : a'.generated) (hW' : Continuous a'.W) (hW0' : a'.W 0 = 0)
    (hd : ∀ u, a'.W u = a.W (t + u) - a.W t) (ht : 0 < t) (hs : 0 < s)
    (hl : ((t + s : ℝ≥0) : ℝ≥0∞) ≤ a.life) (hl' : (s : ℝ≥0∞) ≤ a'.life) :
    N42_1StageChartCode.chartCode a (t + s) =
      N42_1RecordOperations.compCode
        (N42_1StageChartCode.chartCode a t, N42_1StageChartCode.chartCode a' s) := by
  have htl : (t : ℝ≥0∞) ≤ a.life := le_trans (by exact_mod_cast le_self_add) hl
  have hts : 0 < t + s := lt_of_lt_of_le ht le_self_add
  have h1 := N42_1ClosedChart.zipChart_closed hg hW hW0 ht htl
  have h2 := N42_1ClosedChart.zipChart_closed hg' hW' hW0' hs hl'
  have h3 := N42_1ClosedChart.zipChart_closed hg hW hW0 hts hl
  have e1 := N42_1StageChartCode.chartCode_eq hW hW0 t h1.1 h1.2.2.1
  have e2 := N42_1StageChartCode.chartCode_eq hW' hW0' s h2.1 h2.2.2.1
  have e3 := N42_1StageChartCode.chartCode_eq hW hW0 (t + s) h3.1 h3.2.2.1
  have hm : ∀ z : K, N42_1StageChartCode.chartCode a' s z ∈ closure half := fun z => by
    rw [e2 z]; exact h2.2.1 z.2
  have heq : EqOn (a.zipChart (t + s)) (a.zipChart t ∘ a'.zipChart s) (closure half) := by
    refine Set.EqOn.of_subset_closure (s := half) ?_ h3.1 (h1.1.comp h2.1 h2.2.1)
      subset_closure Subset.rfl
    rintro _ ⟨w, hw, rfl⟩
    have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
    have hc0 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
    have hc' : Continuous a'.toDrive.realDriver := hW'.comp continuous_real_toNNReal
    have hc0' : a'.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0'
    have hS : Continuous (shiftDrive a.toDrive.realDriver t) := continuous_shiftDrive hc t
    have e : fwdMapInv a'.toDrive.realDriver s =
        fwdMapInv (shiftDrive a.toDrive.realDriver t) s :=
      N37_3Hc.fwdMapInv_eq_loc hc' hS s.2 fun r hr => realDriver_shift hd hr.1
    have hu : a'.unzip s w ∈ H := QuantumZipper.RS.fwdMapInv_mem_H hc' hc0' s.2 hw
    show a.zipChart (t + s) (pt w) = a.zipChart t (a'.zipChart s (pt w))
    rw [h2.2.2.1 w hw, h1.2.2.1 _ hu, h3.2.2.1 w hw]
    congr 1
    show fwdMapInv a.toDrive.realDriver ((t + s : ℝ≥0) : ℝ) w =
      fwdMapInv a.toDrive.realDriver t (fwdMapInv a'.toDrive.realDriver s w)
    rw [e, NNReal.coe_add]
    exact QuantumZipper.RS.fwdMapInv_add_shift hc hc0 t.2 s.2 hw
  refine ContinuousMap.ext fun z => ?_
  rw [N42_1RecordOperations.compCode_eq hm z, e3 z, e1 ⟨_, hm z⟩]
  show a.zipChart (t + s) z = a.zipChart t (N42_1StageChartCode.chartCode a' s z)
  rw [e2 z]
  exact heq z.2

/-- **20d**, from the shift relation between the stage and its restart. -/
theorem compose_of_shift {nL nR : ℕ} {a a' : Stage} {t : ℝ≥0} (ha : a ∈ N4_6Gen.Gen)
    (hS : Shifted nL nR a t a') (hl : a.life ≠ ⊤) (k : ℝ) (h : HField)
    (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (xL yL : Fin nL → ℝ) (xR yR : Fin nR → ℝ) :
    N42_1WordReads.rewordC a' (mkWord ρL ρR yL yR) a'.life.toNNReal =
        N42_1WordReads.rewordC a (mkWord ρL ρR xL xR) a.life.toNNReal ∧
      N42_1StageChartCode.chartCode a a.life.toNNReal =
        N42_1RecordOperations.compCode
          (N42_1StageChartCode.chartCode a t,
            N42_1StageChartCode.chartCode a' a'.life.toNNReal) ∧
      N62_4.activeCode k a' (N62_4.activeCode k a h t) a'.life.toNNReal =
        N62_4.activeCode k a h a.life.toNNReal := by
  have hW : Continuous a.W := ha.1.1.1
  have hW0 : a.W 0 = 0 := ha.1.2.1
  have hW' : Continuous a'.W := hS.gen.1.1.1
  have hW0' : a'.W 0 = 0 := hS.gen.1.2.1
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, a.life = L := ⟨_, (ENNReal.coe_toNNReal hl).symm⟩
  have htL : t < L := by
    have := hS.lt
    rw [hL] at this
    exact_mod_cast this
  have hL' : a'.life = ((L - t : ℝ≥0) : ℝ≥0∞) := by
    rw [hS.life, hL, ENNReal.coe_sub]
  have e1 : a.life.toNNReal = L := by rw [hL, ENNReal.toNNReal_coe]
  have e2 : a'.life.toNNReal = L - t := by rw [hL', ENNReal.toNNReal_coe]
  have hts : t + (L - t) = L := add_tsub_cancel_of_le htL.le
  rw [e1, e2]
  refine ⟨?_, ?_, ?_⟩
  · have hrW : ∀ u, StageLaw.reg a.W u = a.W u := fun u => by rw [StageLaw.reg_eq hW]
    have hrW' : ∀ u, StageLaw.reg a'.W u = a'.W u := fun u => by rw [StageLaw.reg_eq hW']
    have hrV : ∀ side i u, StageLaw.reg (a.V side i) u = a.V side i u := fun side i u => by
      rw [StageLaw.reg_eq (ha.1.1.2.1 side i)]
    have hrV' : ∀ side i u, StageLaw.reg (a'.V side i) u = a'.V side i u := fun side i u => by
      rw [StageLaw.reg_eq (hS.gen.1.1.2.1 side i)]
    unfold N42_1WordReads.rewordC
    congr 1
    · refine List.ext_getElem (by simp [mkWord]) fun i h1 h2 => ?_
      have hi : i < nL := by simpa [mkWord] using h1
      simp only [List.getElem_ofFn, hrW, hrW', hrV, hrV', hS.left i hi, hS.drive, hts]
      refine Prod.ext (by simp) ?_
      simp [mkWord, Word.ρL]
    · refine List.ext_getElem (by simp [mkWord]) fun j h1 h2 => ?_
      have hj : j < nR := by simpa [mkWord] using h1
      simp only [List.getElem_ofFn, hrW, hrW', hrV, hrV', hS.right j hj, hS.drive, hts]
      refine Prod.ext (by simp) ?_
      simp [mkWord, Word.ρR]
  · have hs : 0 < L - t := tsub_pos_of_lt htL
    have := chart_compose (t := t) (s := L - t) (N4_6Gen.generated_of_mem ha) hW hW0
      (N4_6Gen.generated_of_mem hS.gen) hW' hW0' hS.drive hS.pos hs
      (by rw [hts, hL]) (by rw [hL'])
    rwa [hts] at this
  · rw [N62_4.activeCode_eq hW' hW0', N62_4.activeCode_eq hW hW0,
      N62_4.activeCode_eq hW hW0, active_compose hW hW0 hW' hS.drive, hts]

end IGBlueprint.Lib.N8_2Arc
