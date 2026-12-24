import IGBlueprint.Chordal
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Spec.Sec7.SideHeightGeom
import InteractingSLE.Spec.Restart.FlowStopIdentLLTerminal
import InteractingSLE.Spec.Supplement.SB2VoCol

/-! A tip in `H` is on no force point (for `thin_trace`, node 78.1): a force point meeting the driver at time `t`
puts the tip of the run on `R`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE QuantumZipper
open InteractingSLE.MartChar.RealFlow (rightImg)
open InteractingSLE.Restart.FlowStopIdentLL (real_tip_of_rightImg_eq)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_1Gap

/-- **A tip in `H` is on no force point.** -/
theorem gap_ne (k : ℝ) (w : Word) (e : Experiment) (X : e.space → Stage) (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → (X ω).η t ∈ H →
      ∀ s : Side, ∀ i < (w.atSide s).length, (X ω).V s i t ≠ (X ω).W t := by
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hae, hE.2.2.2.2] with ω hω hp t ht htH s i hi hcoll
  set a := X ω
  obtain ⟨T, hT, hTL⟩ := InteractingSLE.exists_real_btwn_of_lt ht
  have hwc : ContinuousOn a.W {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} := hp.2.2.2.1
  have hW0 : a.W 0 = 0 := hp.1
  set U := frozenDrive a.W T with hU
  have hUc : Continuous U := continuous_frozenDrive_of_lt hwc hTL
  have hU0 : U 0 = 0 := by
    rw [hU, frozenDrive_eq ⟨le_rfl, t.coe_nonneg.trans hT.le⟩, Real.toNNReal_zero, hW0]
  have hUt : U t = a.W t := by
    rw [hU, frozenDrive_eq ⟨t.coe_nonneg, hT.le⟩, Real.toNNReal_coe]
  have hN0 : (-U) 0 = 0 := by rw [Pi.neg_apply, hU0, neg_zero]
  have hη := hω.2.1.isLoewnerTraceLT hTL
  have him : (a.η t).im ≠ 0 := ne_of_gt htH
  apply him
  cases s
  · have hL := Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hp hTL (t := t) hT.le ⟨i, hi⟩
    have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
    have hB' := hη'.hasBdryLimits hUc.neg hN0 t.coe_nonneg hT
    have htip' : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (-U) t) 0 = LP.reflectC (a.η t) := by
      simpa only [Real.toNNReal_coe] using hη'.extendFrom_zero hUc.neg hN0 t.coe_nonneg hT
    have h : rightImg (-U) (-w.xL ⟨i, hi⟩) t = (-U) t := by
      change rightImg (fun s => -U s) (-w.xL ⟨i, hi⟩) t = -U t
      have h' : a.V .left i t = -rightImg (fun s => -U s) (-w.xL ⟨i, hi⟩) t := hL
      rw [hUt, ← hcoll, h', neg_neg]
    have hh := real_tip_of_rightImg_eq hUc.neg hN0 t.coe_nonneg hB' htip' h
    simpa [LP.reflectC, Complex.neg_im, Complex.conj_im] using hh.1
  · have hR := Sec7.SideHeight.vR_eq_rightImg_frozenDrive hp hTL (t := t) hT.le ⟨i, hi⟩
    have hB := hη.hasBdryLimits hUc hU0 t.coe_nonneg hT
    have htip : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv U t) 0 = a.η t := by
      simpa only [Real.toNNReal_coe] using hη.extendFrom_zero hUc hU0 t.coe_nonneg hT
    have h : rightImg U (w.xR ⟨i, hi⟩) t = U t := by
      have h' : a.V .right i t = rightImg U (w.xR ⟨i, hi⟩) t := hR
      rw [hUt, ← hcoll, h']
    exact (real_tip_of_rightImg_eq hUc hU0 t.coe_nonneg hB htip h).1

end IGBlueprint.Lib.N78_1Gap
