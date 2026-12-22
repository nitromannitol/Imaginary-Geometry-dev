import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N27_4StageLanding
import QuantumZipper.Proofs.Loewner.CaraRZ

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4LandingBank IGBlueprint.N27_4CapBoundary
open QuantumZipper (fwdHull fwdMapInv Hbar)
open QuantumZipper.RS (shiftDrive)
local notation "ZH" => QuantumZipper.H

theorem exterior_window {W : ℝ → ℝ} {η : ℝ → ℂ}
    (hg : IsLoewnerTrace W η) (hc : Continuous W) (hz : W 0 = 0)
    {R T ε a : ℝ} (hr : 0 ≤ R) (ht : R ≤ T) (he : 0 < ε)
    (hT : MapsTo (extendFrom ZH (fwdMapInv W T)) (shoreDisk (4 * ε)) (closedBall (η T) a))
    (hd : ∀ ξ ∈ Hbar, ‖extendFrom ZH (fwdMapInv (shiftDrive W R) (T-R)) ξ - ξ‖ ≤ ε) :
    MapsTo (extendFrom ZH (fwdMapInv W R))
      (closedHalf ε \ closure (fwdHull (shiftDrive W R) (T-R))) (closedBall (η T) a) := by
  have hJ : Continuous (shiftDrive W R) := QuantumZipper.RS.continuous_shiftDrive hc R
  have hJ0 : shiftDrive W R 0 = 0 := QuantumZipper.RS.shiftDrive_zero W R
  have htt : 0 ≤ T - R := sub_nonneg.2 ht
  have hin : ∀ w : ℂ, w ∈ ZH → ‖w‖ < 2*ε → w ∉ fwdHull (shiftDrive W R) (T-R) →
      extendFrom ZH (fwdMapInv W R) w ∈ closedBall (η T) a := by
    intro w hwH hwn hwK
    have hξ : QuantumZipper.fwdMap (shiftDrive W R) (T-R) w ∈ ZH :=
      QuantumZipper.FwdHolo.mapsTo_fwdMap hJ htt ⟨hwH, hwK⟩
    have hback : extendFrom ZH (fwdMapInv (shiftDrive W R) (T-R))
        (QuantumZipper.fwdMap (shiftDrive W R) (T-R) w) = w := by
      rw [WangWu.extendFrom_fwdMapInv_eq hJ hJ0 htt hξ,
        QuantumZipper.RS.fwdMapInv_fwdMap hJ hJ0 htt ⟨hwH, hwK⟩]
    set ξ := QuantumZipper.fwdMap (shiftDrive W R) (T-R) w with hξdef
    have hξH : ξ ∈ Hbar := le_of_lt (show 0 < ξ.im from hξ)
    have hξn : ‖ξ‖ < 4*ε := by
      have h1 := hd ξ hξH
      rw [hback] at h1
      have h2 : ‖ξ‖ ≤ ‖w‖ + ‖w - ξ‖ := by
        have := norm_sub_le w (w - ξ)
        rwa [sub_sub_cancel] at this
      linarith
    have h3 := hT (show ξ ∈ shoreDisk (4*ε) from ⟨hξH, hξn⟩)
    rw [tail_comp hg hc hz hr ht hξH, hback] at h3
    exact h3
  intro w hw
  obtain ⟨hwh, hwK⟩ := hw
  have hw2 : ‖w‖ < 2*ε := lt_of_le_of_lt hwh.2 (by linarith)
  have hne : (𝓝[ZH] w).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have h1 : closure ZH = Hbar := InteractingSLE.closure_H
    rw [h1]; exact hwh.1
  have hev : ∀ᶠ v in 𝓝[ZH] w, extendFrom ZH (fwdMapInv W R) v ∈ closedBall (η T) a := by
    have h1 : ∀ᶠ v in 𝓝 w,
        v ∈ ball (0:ℂ) (2*ε) ∩ (closure (fwdHull (shiftDrive W R) (T-R)))ᶜ :=
      (isOpen_ball.inter isClosed_closure.isOpen_compl).mem_nhds
        ⟨mem_ball_zero_iff.2 hw2, hwK⟩
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with v hv hvH
    exact hin v hvH (mem_ball_zero_iff.1 hv.1) (fun h => hv.2 (subset_closure h))
  have hcont := (hg.hasBdryLimits hc hz hr).continuousOn
  have h2 : Tendsto (extendFrom ZH (fwdMapInv W R)) (𝓝[ZH] w)
      (𝓝 (extendFrom ZH (fwdMapInv W R) w)) :=
    (hcont w hwh.1).mono_left
      (nhdsWithin_mono w (fun v hv => (le_of_lt (show 0 < v.im from hv) : v ∈ Hbar)))
  exact isClosed_closedBall.mem_of_tendsto h2 hev

end IGBlueprint.Lib.N27_4
