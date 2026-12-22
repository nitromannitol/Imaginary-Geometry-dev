import InteractingSLE.GFF.Markov
import IGBlueprint.Lib.N27_1_TipWindow

/-! Node 27.1, card 86: the slit window is Greenian. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem TipGreen {b : PlaneRay} (hb : tipAccess b) :
    Greenian (tipWindow b) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR, hsub⟩ := hb.1.isBounded.subset_ball_lt 1 0
    refine ⟨(R : ℂ) * Complex.I, ?_⟩
    rw [TipWindow hb]
    have him : ((R : ℂ) * Complex.I + Complex.I).im = R + 1 := by simp
    refine ⟨show (0 : ℝ) < ((R : ℂ) * Complex.I + Complex.I).im by rw [him]; linarith,
      fun h => ?_⟩
    have h1 := mem_ball_zero_iff.1 (hsub h)
    have h2 := (Complex.abs_im_le_norm _).trans_lt h1
    rw [him, abs_of_pos (by linarith)] at h2
    linarith
  · refine InteractingSLE.GFF.zbAdmissible_mono (fun z hz => ?_) (properData_aroundI 0).1.2
    exact (interior_subset (s := points (around hWin Complex.I) \
      b.trace (b.exitTime tipBall)) hz).1

end IGBlueprint.Lib.N27_1
