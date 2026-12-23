import IGBlueprint.Lib.N78_KmvMean
import IGBlueprint.Lib.N37_3Kern0
import IGBlueprint.Lib.N2_2Green4

/-!
# Node 78.1, the named mean: its values along one path

For a stage of a legal word: `obsMean` of the whole path is the Borel mean (`flow_free`); of the path stopped at `T` it is
the mean at the time `T` on the part still open (`flow_open`) and the mean of the whole path on the part swallowed up to
`T` (`flow_closed`). A connected set off the path up to `T` lies in one of the two parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmv

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N4_5MeanObserve IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N7_3Fin (Facts)

local notation "QH" => QuantumZipper.H

variable {k : ℝ} {w : Word} {a : Stage} {T : ℝ≥0}

/-- At the time zero the mean is that of the word. -/
theorem stageMean_zero (hF : Facts w a) (hl : 0 < a.life) {z : ℂ} (hz : z ∈ QH) :
    N4_5W.stageMean k w a 0 z = w.mean k z := by
  have hr := regular_of_facts hF hl
  have h1 := N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () 0
  have eL : (fun i => N2_2Integrand.drvL w (fun _ : Unit => a) i 0 () - N2_2Integrand.drvW (fun _ : Unit => a) 0 ()) = w.xL := by
    funext i
    show a.toDrive.left w i 0 - a.W 0 = _
    rw [hr.2.2.2.1 i, hF.zero, sub_zero]
  have eR : (fun i => N2_2Integrand.drvR w (fun _ : Unit => a) i 0 () - N2_2Integrand.drvW (fun _ : Unit => a) 0 ()) = w.xR := by
    funext i
    show a.toDrive.right w i 0 - a.W 0 = _
    rw [hr.2.2.2.2 i, hF.zero, sub_zero]
  rw [eL, eR] at h1
  have h2 := IGBlueprint.Lib.N37_3K0.eqOn_of_isBHE (IGBlueprint.Lib.N37_3K0.forceJumpSet_finite _ _) (IGBlueprint.Lib.N37_3K0.forceJumpSet_finite _ _) h1 (N2_2Integrand.mean_ext w k)
  have h0 : drv a 0 = 0 := by show a.W (Real.toNNReal 0) = 0; rw [Real.toNNReal_zero, hF.zero]
  unfold N4_5W.stageMean InteractingSLE.couplingMean
  rw [NNReal.coe_zero, IGBlueprint.Lib.N2_2Green.fwdMap_zero_eq h0 hz, h2 hz]
  simp [QuantumZipper.logDerivFwd]

theorem hull_zero (hF : Facts w a) : QuantumZipper.fwdHull (drv a) ((0 : ℝ≥0) : ℝ) = ∅ := by
  rw [NNReal.coe_zero]
  exact QuantumZipper.RS.fwdHull_zero_eq_empty (cont_drv hF)

/-- `obsMean` of the whole path. -/
theorem flow_free (hF : Facts w a) (hl : a.life = ⊤) (z : ℂ) : obsMean k w a.path z = meanObs k w (z, a) := by
  have h : stageOf w a.path = a := stageOf_path (regular_of_facts hF (by rw [hl]; exact ENNReal.zero_lt_top)) hF
  unfold obsMean
  rw [h, ite_eq_right (by rw [hl]; exact ENNReal.top_ne_zero)]

theorem flow_stop (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) (z : ℂ) :
    obsMean k w (RootData.stopped a T).path z =
      if T = 0 then w.mean k z else meanObs k w (z, RootData.stopped a T) := by
  unfold obsMean
  rw [stageOf_stop hF hT]
  exact if_congr ENNReal.coe_eq_zero rfl rfl

/-- **On the part still open at `T`** the named mean of the stopped path is the mean at the time `T`. -/
theorem flow_open (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) {z : ℂ} (hz : z ∈ QH)
    (hzK : z ∉ QuantumZipper.fwdHull (drv a) T) :
    obsMean k w (RootData.stopped a T).path z = N4_5W.stageMean k w a T z := by
  rw [flow_stop hF hT]
  rcases eq_or_ne T 0 with rfl | h
  · rw [ite_eq_left rfl, stageMean_zero hF (bot_le.trans_lt hT) hz]
  · rw [ite_eq_right h, obs_open hF hT (pos_iff_ne_zero.2 h) hz hzK]

/-- **On the part swallowed up to `T`** the named mean of the stopped path is that of the whole path. -/
theorem flow_closed (hF : Facts w a) (hl : a.life = ⊤) (hw : w.legal) {z : ℂ} (hz : z ∈ offAt a T)
    (hzK : z ∈ QuantumZipper.fwdHull (drv a) T) :
    obsMean k w (RootData.stopped a T).path z = meanObs k w (z, a) := by
  rw [flow_stop hF (by rw [hl]; exact ENNReal.coe_lt_top), ite_eq_right, obs_closed hF hl hw hz hzK]
  rintro rfl
  rw [hull_zero hF] at hzK
  exact hzK

/-- A connected set off the path up to `T` with a point still open is open. -/
theorem conn_open (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) {K : Set ℂ} (hK : IsPreconnected K) (hKo : K ⊆ offAt a T)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) (h₀ : z₀ ∉ QuantumZipper.fwdHull (drv a) T) {z : ℂ} (hz : z ∈ K) :
    z ∉ QuantumZipper.fwdHull (drv a) T := by
  rw [N4_5ZP.offAt_eq, ENNReal.toNNReal_coe] at hKo
  obtain ⟨⟨x, -, hx⟩, -⟩ := hF.gen.1.2.2 T hT
  have h1 : z₀ ∈ connectedComponentIn (QH \ a.η '' Icc 0 T) x := hx.symm.subset ⟨(hKo hz₀).1, h₀⟩
  have h2 := hK.subset_connectedComponentIn hz₀ hKo
  change K ⊆ connectedComponentIn (QH \ a.η '' Icc 0 T) z₀ at h2
  rw [← connectedComponentIn_eq h1, hx] at h2
  exact (h2 hz).2

/-- A connected set off the path up to `T` with a swallowed point is swallowed. -/
theorem conn_closed (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) {K : Set ℂ} (hK : IsPreconnected K) (hKo : K ⊆ offAt a T)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) (h₀ : z₀ ∈ QuantumZipper.fwdHull (drv a) T) {z : ℂ} (hz : z ∈ K) :
    z ∈ QuantumZipper.fwdHull (drv a) T :=
  by_contra fun h => conn_open hF hT hK hKo hz h hz₀ h₀

end IGBlueprint.Lib.N78_Kmv
