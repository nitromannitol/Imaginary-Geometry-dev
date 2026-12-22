import IGBlueprint.Lib.N42_1StageChartCode
import IGBlueprint.Lib.N6_3Reg
import InteractingSLE.Spec.Supplement.SB2VrRad
import InteractingSLE.Foundations.Loewner.YuanTrace
import InteractingSLE.Foundations.Loewner.Capacity
import InteractingSLE.Spec.Sec2.MartingaleFinalImage
import IGBlueprint.Lib.N8_1_FireLaw
import InteractingSLE.Spec.Restart.FlowStopIdentLLTerminal
/-! 8.4: a stage whose path stays in a small disc has a zipping chart close to the identity. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N8_4
open IGBlueprint InteractingSLE QuantumZipper
open IGBlueprint.Lib.N42_1ChartRead (K)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- A finite stage in the disc of radius `ε` has a small driver and a small duration. -/
theorem small_drive {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {T : ℝ≥0} (hT0 : 0 < T) (hT : a.life = T) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ‖a.η t‖ < ε) :
    (∀ s ∈ Icc (0 : ℝ) T, |a.toDrive.realDriver s| ≤ 6 * ε) ∧ 2 * (T : ℝ) ≤ ε ^ 2 := by
  set W : ℝ → ℝ := fun s => a.W s.toNNReal with hWdef
  have hWe : a.toDrive.realDriver = W := rfl
  have hc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0 = 0 := by simpa [hWdef] using hW0
  have key : ∀ t : ℝ≥0, t < T → |W t| ≤ 6 * ε ∧ 2 * (t : ℝ) ≤ ε ^ 2 := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
    have hlt : (t : ℝ≥0∞) < a.life := by
      rw [hT]
      exact ENNReal.coe_lt_coe.2 ht
    have hfill := hg.1.2.2 t hlt
    have hhull := isHPHull_fwdHull hc ht0
    have hA : IsClosed (a.η '' Icc 0 t) := by
      refine (isCompact_Icc.image_of_continuousOn (hg.1.2.1.mono fun s hs => ?_)).isClosed
      exact (ENNReal.coe_le_coe.2 hs.2).trans hlt.le
    have hAR : a.η '' Icc 0 t ⊆ closedBall (0 : ℂ) ε := by
      rintro _ ⟨s, hs, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (h s ((ENNReal.coe_le_coe.2 hs.2).trans hlt.le)).le
    have hsub : fwdHull W t ⊆ closedBall (0 : ℂ) ε :=
      InteractingSLE.Theorem14.SB.Vr.subset_closedBall_of_isFilling hhull.1 hA hAR hfill
    refine ⟨InteractingSLE.Theorem14.SB.Vr.abs_le_of_fwdHull_subset hc hz hε ht0 hsub, ?_⟩
    have h1 := HPHull.hcap_le_rad_sq ⟨fwdHull W t, hhull⟩ (x := 0) (r := ε) (by simpa using hsub)
    rwa [hcap_fwdHull hc hz ht0] at h1
  rw [hWe]
  have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
  have key' : ∀ s ∈ Ico (0 : ℝ) T, |W s| ≤ 6 * ε ∧ 2 * s ≤ ε ^ 2 := by
    intro s hs
    have := key s.toNNReal (by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1]
      exact hs.2)
    rwa [Real.coe_toNNReal s hs.1] at this
  have hcl : closure (Ico (0 : ℝ) T) = Icc 0 (T : ℝ) := closure_Ico hT0'.ne
  constructor
  · intro s hs
    rw [← hcl] at hs
    exact le_on_closure (fun x hx => (key' x hx).1) hc.abs.continuousOn continuousOn_const hs
  · have hs : (T : ℝ) ∈ closure (Ico (0 : ℝ) T) := by
      rw [hcl]
      exact ⟨hT0'.le, le_rfl⟩
    exact le_on_closure (f := fun x : ℝ => 2 * x) (g := fun _ => ε ^ 2) (fun x hx => (key' x hx).2)
      (continuous_const.mul continuous_id).continuousOn continuousOn_const hs

/-- The chart code of a small stage is uniformly close to the identity. -/
theorem small_chartCode {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {T : ℝ≥0} (hT0 : 0 < T) (hT : a.life = T) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ‖a.η t‖ < ε) (z : K) :
    dist (N42_1StageChartCode.chartCode a T z) (z : Sph) ≤ 320 * ε := by
  obtain ⟨hM, hTε⟩ := small_drive hg hW hW0 hT0 hT hε h
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hz : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  obtain ⟨h1, -, h3, -⟩ := N42_1ClosedChart.zipChart_closed hg hW hW0 hT0 hT.ge
  rw [N42_1StageChartCode.chartCode_eq hW hW0 T h1 h3 z]
  have hsqrt : Real.sqrt (T : ℝ) ≤ ε := by
    rw [Real.sqrt_le_left hε.le]
    have := T.coe_nonneg
    linarith
  have hH : ∀ x ∈ half, dist (a.zipChart T x) x ≤ 320 * ε := by
    rintro _ ⟨w, hw, rfl⟩
    rw [h3 w hw]
    refine (N6_3.dist_pt_le _ _).trans ?_
    have := norm_fwdMapInv_sub_le hc hz T.coe_nonneg hM hw
    change 2 * ‖fwdMapInv a.toDrive.realDriver T w - w‖ ≤ 320 * ε
    linarith
  exact le_on_closure (f := fun x => dist (a.zipChart T x) x) (g := fun _ => 320 * ε) hH
    (continuous_dist.comp_continuousOn (h1.prodMk continuousOn_id)) continuousOn_const z.2

/-- A boundary point moves little, relative to the driver, when the driver is small. -/
theorem rightImg_close {D : ℝ → ℝ} (hc : Continuous D) (hD0 : D 0 = 0) {x M t : ℝ} (hx : 0 ≤ x)
    (ht : 0 ≤ t) (hM : ∀ u ∈ Icc (0 : ℝ) t, |D u| ≤ M) :
    |MartChar.RealFlow.rightImg D x t - D t - x| ≤ 2 * M + 2 * Real.sqrt t := by
  have hDt := abs_le.1 (hM t ⟨ht, le_rfl⟩)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, ht⟩)
  have hlow : x ≤ MartChar.RealFlow.rightImg D x t := by
    have := MartChar.RealFlow.rightImg_mono_time hc x le_rfl ht
    rwa [MartChar.RealFlow.rightImg_zero hc hD0 hx] at this
  have h0 : MartChar.RealFlow.rightImg D 0 t ≤ M + 2 * Real.sqrt t := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := MartChar.RealFlow.rightImg_le_add hc (x := 0) (s := 0) (t := t) (M := M) le_rfl ht hδ
      (by rw [MartChar.RealFlow.rightImg_zero hc hD0 le_rfl]; exact hM0)
      (fun u hu => (le_abs_self _).trans (hM u hu))
    rw [sub_zero] at this
    linarith
  have hup := Restart.FlowStopIdentLL.rightImg_le_add_index hc ht hx
  rw [sub_zero] at hup
  have hs := Real.sqrt_nonneg t
  rw [abs_le]
  constructor <;> linarith [hDt.1, hDt.2]

/-- The restarted positions of a small stage are close to the old ones. -/
theorem small_word {k : ℝ} {s : Side} {w : Word} {a : Stage}
    (h : N8_1StageAlign.FireOK k s w a) (hw : w.ordered) {T : ℝ≥0} (hT0 : 0 < T) (hT : a.life = T)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ‖a.η t‖ < ε) :
    (∀ i : Fin w.left.length, |a.toDrive.left w i T - a.W T - w.xL i| ≤ 14 * ε) ∧
    (∀ j : Fin w.right.length, |a.toDrive.right w j T - a.W T - w.xR j| ≤ 14 * ε) := by
  obtain ⟨hg, hW, hW0, -, -, -, h7, -⟩ := h
  obtain ⟨-, -, -, hL, hR⟩ := h7 T hT.symm
  obtain ⟨hM, hTε⟩ := small_drive hg hW hW0 hT0 hT hε hsmall
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hz : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hDT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
  have hsqrt : Real.sqrt (T : ℝ) ≤ ε := by
    rw [Real.sqrt_le_left hε.le]
    have := T.coe_nonneg
    linarith
  constructor
  · intro i
    rw [hL i]
    have hx : 0 ≤ -w.xL i := by
      have := hw.2.1 i
      linarith
    have := rightImg_close (D := fun r => -a.toDrive.realDriver r) hc.neg (by rw [hz, neg_zero])
      hx T.coe_nonneg (M := 6 * ε) (fun u hu => by rw [abs_neg]; exact hM u hu)
    rw [← abs_neg]
    refine (le_of_eq (congrArg _ ?_)).trans (this.trans (by linarith))
    rw [hDT]
    ring
  · intro j
    rw [hR j]
    have hx : 0 ≤ w.xR j := hw.2.2.2 j
    have := rightImg_close hc hz hx T.coe_nonneg (M := 6 * ε) hM
    rw [hDT] at this
    exact this.trans (by linarith)

end IGBlueprint.Lib.N8_4
