import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N61_1Impression
import IGBlueprint.Lib.N61_1ForceSet

/-! Reading the force positions of the restarted word using the original
driver up to the deterministic cut. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N61_1
open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N2_9
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

open QuantumZipper (fwdMap fwdMapInv IsForwardSol)
local notation "HH" => QuantumZipper.H

theorem mark_impression {w : Word} {a : Stage} {t : ℝ≥0}
    (hl : (t : ℝ≥0∞) < a.life) (hW : Continuous a.W) (hw0 : a.W 0 = 0)
    (hη : InteractingSLE.IsLoewnerTrace a.toDrive.realDriver (fun s : ℝ => a.η s.toNNReal))
    (htr : a.toDrive.transports w)
    {z : ℝ} (hz : z ∈ (a.reword w t).marks) (hz0 : z ≠ 0) :
    ∃ r : ℝ, extendFrom HH (fwdMapInv a.toDrive.realDriver t) (z : ℂ) = (r : ℂ) ∧
      (r ∈ alive a.toDrive.realDriver t → r ∈ w.marks) := by
  have hw : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have h0 : a.toDrive.realDriver 0 = 0 := by
    change a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero,hw0]
  have hstop : a.toDrive.stopW t t = a.W t := by simp [Drive.stopW]
  rcases hz with h | ⟨j,hj⟩ | ⟨j,hj⟩
  · exact (hz0 h).elim
  · let i : Fin w.left.length := Fin.cast (by simp [Stage.reword]) j
    have hz' : a.toDrive.left w i t - a.W t = z := by
      rw [N15_1M.xL_rw] at hj
      exact hj
    obtain ⟨v,hv,he⟩ := (htr t hl).1 i
    rw [he (right_mem_Icc.mpr (show 0 ≤ t from bot_le)),hv.2.2.2 t,hstop] at hz'
    have hread := force_read_set a t (Iio (w.xL i))
    simp only [mem_Iio] at hread
    rw [hread,add_sub_cancel_left] at hz'
    obtain ⟨r,hr,hm⟩ := impression_left hη hw h0 t.2 (w.xL i) hz0 hz'.symm
    exact ⟨r,hr,fun h => Or.inr (Or.inl ⟨i,(hm h).symm⟩)⟩
  · let i : Fin w.right.length := Fin.cast (by simp [Stage.reword]) j
    have hz' : a.toDrive.right w i t - a.W t = z := by
      rw [N15_1M.xR_rw] at hj
      exact hj
    obtain ⟨v,hv,he⟩ := (htr t hl).2 i
    rw [he (right_mem_Icc.mpr (show 0 ≤ t from bot_le)),hv.2.2.2 t,hstop] at hz'
    have hread := force_read_set a t (Ioi (w.xR i))
    simp only [mem_Ioi] at hread
    rw [hread,add_sub_cancel_left] at hz'
    obtain ⟨r,hr,hm⟩ := impression_right hη hw h0 t.2 (w.xR i) hz0 hz'.symm
    exact ⟨r,hr,fun h => Or.inr (Or.inr ⟨i,(hm h).symm⟩)⟩

end IGBlueprint.Lib.N61_1
