import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N61_1B
import InteractingSLE.Spec.Supplement.GW2NuConv
import InteractingSLE.Spec.Supplement.GW2SmkMarks
import InteractingSLE.Spec.Sec7.ColCovIncoming
import InteractingSLE.Spec.Sec7.Lemma76EJunction
import InteractingSLE.Spec.Restart.FlowStopIdentLLTerminal
import InteractingSLE.Spec.Supplement.LPProbReflect
import IGBlueprint.Lib.N8_1_EndCoordinates

/-! Card 43 of node 8.1: positive points are alive on a side whose ray the path avoids. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

theorem mem_trace_of_le {a : Stage} (hgen : a.generated) (htop : a.life ≠ ⊤) {r : ℝ≥0}
    (hr : r ≤ a.life.toNNReal) : pt (a.η r) ∈ a.path.trace := by
  have ht_eq : (a.life.toNNReal : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal htop
  have hgood := PathMeasurable.good_of_generated hgen
  rw [PathMeasurable.path_eq_raw hgood, N15_3G1Cut.trace_ofRaw]
  rcases eq_or_lt_of_le hr with rfl | hlt
  · refine ⟨1, ?_⟩
    rw [PathMeasurable.raw_apply, if_pos hgood]
    change a.fromTime 1 = pt (a.η a.life.toNNReal)
    unfold Stage.fromTime Stage.endPoint; rw [if_neg (lt_irrefl (1 : ℝ)), if_neg htop]
  · let vr : unitInterval := ⟨(r : ℝ) / (1 + (r : ℝ)), div_nonneg r.coe_nonneg (by positivity),
      (div_le_one (by positivity)).2 (by linarith)⟩
    refine ⟨vr, ?_⟩
    rw [PathMeasurable.raw_apply, if_pos hgood]; unfold Stage.fromTime
    have h1 : 1 - (vr : ℝ) = 1 / (1 + (r : ℝ)) := by
      dsimp only [vr]; field_simp [show (1 : ℝ) + r ≠ 0 by positivity]; ring
    have hvr_lt1 : (vr : ℝ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have h2 : ((vr : ℝ) / (1 - (vr : ℝ))).toNNReal = r := by
      rw [h1]; dsimp only [vr]
      rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (by positivity), Real.toNNReal_coe]
    rw [if_pos hvr_lt1, h2]

theorem alive_of_disjoint {a : Stage} (hgen : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (ht : a.life ≠ ⊤) (hp : 0 < a.life) (r : Side)
    (hdisj : Disjoint a.path.trace r.physicalRay) {x : ℝ} (hx : 0 < x) :
    MartChar.RealFlow.Alive (sideW a r) x a.life.toNNReal := by
  have hT : (a.life.toNNReal : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal ht
  have hTpos : 0 < a.life.toNNReal := ENNReal.toNNReal_pos hp.ne' ht
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgen.1 hT.le
    (U := a.toDrive.realDriver) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (a.life.toNNReal : ℝ)) :=
    hgen.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hT.le
  have hD : Continuous (sideW a r) := sideW_continuous hW r
  have hD0 : sideW a r 0 = 0 := by simp [sideW, hW0']
  have him : ∀ u ∈ Icc (0 : ℝ) a.life.toNNReal, 0 ≤ (a.η u.toNNReal).im := fun u hu =>
    hgen.2.1 _ ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)).trans hT.le)
  have hnot : (x : ℂ) ∉ closure (QuantumZipper.fwdHull (sideW a r) a.life.toNNReal) := by
    intro hmem
    cases r with
    | right =>
      have hfun : sideW a .right = a.toDrive.realDriver := by funext u; simp [sideW, Side.sign]
      rw [hfun, InteractingSLE.TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hη hWc hW0'
        (NNReal.coe_pos.2 hTpos) hηc] at hmem
      have hZH : (fun r : ℝ => a.η r.toNNReal) '' Icc 0 (a.life.toNNReal : ℝ) ⊆ QuantumZipper.Hbar := by
        rintro _ ⟨u, hu, rfl⟩
        exact him u hu
      obtain ⟨z, ⟨u, hu, rfl⟩, hz0, hzx⟩ :=
        InteractingSLE.Sec7.R6Fd.exists_real_ge_of_mem_closure_fillH
          (isCompact_Icc.image_of_continuousOn hηc) hZH hmem
      refine Set.disjoint_left.1 hdisj
        (mem_trace_of_le hgen ht (Real.toNNReal_le_iff_le_coe.2 hu.2))
        ⟨(a.η u.toNNReal).re, ?_, ?_⟩
      · change 0 < (1 : ℝ) * (a.η u.toNNReal).re
        linarith
      · exact congrArg pt (Complex.ext rfl (by simp [hz0]))
    | left =>
      have hfun : sideW a .left = -a.toDrive.realDriver := by
        funext u; simp [sideW, Side.sign]
      have hη' := InteractingSLE.Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
      have hηc' := InteractingSLE.LP.continuous_reflectC.continuousOn.comp hηc
        fun _ _ => mem_univ _
      rw [hfun, InteractingSLE.TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hη' hWc.neg
        (by simp [hW0']) (NNReal.coe_pos.2 hTpos) hηc'] at hmem
      have hZH : (fun r : ℝ => InteractingSLE.LP.reflectC (a.η r.toNNReal)) ''
          Icc 0 (a.life.toNNReal : ℝ) ⊆ QuantumZipper.Hbar := by
        rintro _ ⟨u, hu, rfl⟩
        change 0 ≤ (InteractingSLE.LP.reflectC (a.η u.toNNReal)).im
        simpa [InteractingSLE.LP.reflectC] using him u hu
      obtain ⟨z, ⟨u, hu, rfl⟩, hz0, hzx⟩ :=
        InteractingSLE.Sec7.R6Fd.exists_real_ge_of_mem_closure_fillH
          (isCompact_Icc.image_of_continuousOn hηc') hZH hmem
      have hz0' : (a.η u.toNNReal).im = 0 := by simpa [InteractingSLE.LP.reflectC] using hz0
      have hzx' : x ≤ -(a.η u.toNNReal).re := by simpa [InteractingSLE.LP.reflectC] using hzx
      refine Set.disjoint_left.1 hdisj
        (mem_trace_of_le hgen ht (Real.toNNReal_le_iff_le_coe.2 hu.2))
        ⟨(a.η u.toNNReal).re, ?_, ?_⟩
      · change 0 < (-1 : ℝ) * (a.η u.toNNReal).re
        linarith
      · exact congrArg pt (Complex.ext rfl (by simp [hz0']))
  obtain ⟨v, hv⟩ := InteractingSLE.Aux10.exists_isForwardSol_of_notMem_closure hD hD0
    a.life.toNNReal.coe_nonneg hx.ne' hnot
  exact ⟨_, InteractingSLE.WangWu.isPosSol_of_isForwardSol hD hD0 hx hv⟩

theorem OppositeAlive {k : ℝ} {s : Side} {w : Word} {a : Stage}
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (hp : 0 < a.life) {x : ℝ} (hx : 0 < x) :
    MartChar.RealFlow.Alive (sideW a s.opp) x a.life.toNNReal :=
  alive_of_disjoint ha.1 ha.2.1 ha.2.2.1 ht hp s.opp ha.2.2.2.2.1 hx

end IGBlueprint.Lib.N8_1StageAlign
