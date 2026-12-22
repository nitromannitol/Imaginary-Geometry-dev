import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N27_4StageLanding
import QuantumZipper.Proofs.Loewner.CaraRZ
import IGBlueprint.Lib.N27_4_ShortTail
import IGBlueprint.Lib.N27_4_WindowBound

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

theorem landing_window {Q : Stage} {e : Side}
    (hg : Q.generated) (hc : Continuous Q.W) (hz : Q.W 0 = 0)
    (hl : Q.life = ⊤) (hi : SimpleStage Q)
    (hh : ∀ u : ℝ≥0, 0 < u → (Q.η u).im = 0 → 1 < e.opp.sign * (Q.η u).re)
    {T : ℝ≥0} (ht : 0 < T) {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℝ≥0, L < T ∧
    ∀ R ∈ Ioc L T, (Q.η R).im = 0 →
      (∃ v, v < R ∧ ∀ u ∈ Ioo v R, (Q.η u).im ≠ 0) →
      MapsTo (extendFrom ZH (fwdMapInv Q.toDrive.realDriver R))
        (shoreDisk (2 * ε)) (ball (Q.η T) a) ∧
      (∀ ξ ∈ Hbar, ‖extendFrom ZH (fwdMapInv (shiftDrive Q.toDrive.realDriver R) ((T : ℝ) - R)) ξ - ξ‖ ≤ ε) ∧
      ∀ u ∈ Icc 0 ((T : ℝ) - (R : ℝ)),
        ‖loewnerTip (shiftDrive Q.toDrive.realDriver R) u‖ < q * ε := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = Q.toDrive.realDriver := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ → ℂ, ∀ u, η u = Q.η u.toNNReal := ⟨_, fun _ => rfl⟩
  rw [← hW]
  have hγ : IsGeneratingTrace Q.W ⊤ Q.η := hl ▸ hg.1
  have htr : IsLoewnerTrace W η := by
    rw [hW, funext hη]; exact isLoewnerTrace_of_isGeneratingTrace hγ
  have hWc : Continuous W := by rw [hW]; exact hc.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by
    rw [hW]; change Q.W (0:ℝ).toNNReal = 0; rw [Real.toNNReal_zero, hz]
  have hlt : ∀ r : ℝ≥0, (r : ℝ≥0∞) < Q.life := fun r => by rw [hl]; exact ENNReal.coe_lt_top
  have hinj : InjOn η (Ici 0) := fun x hx y hy hxy => by
    rw [hη, hη] at hxy
    exact (Real.toNNReal_eq_toNNReal_iff hx hy).1 (hi.1 (hlt _) (hlt _) hxy)
  have hηc : ∀ r : ℝ≥0, η (r:ℝ) = Q.η r := fun r => by rw [hη, Real.toNNReal_coe]
  have hT0 : (0:ℝ) < T := NNReal.coe_pos.2 ht
  have htip := WangWu.extendFrom_zero htr hWc hW0 hT0.le
  have hcontT := (htr.hasBdryLimits hWc hW0 hT0.le).continuousOn
  have h0H : (0:ℂ) ∈ Hbar := by show (0:ℝ) ≤ (0:ℂ).im; simp
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (hcontT 0 h0H) (a/2) (by positivity)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = δ/8 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hTmaps : MapsTo (extendFrom ZH (fwdMapInv W T)) (shoreDisk (4 * (2*ε)))
      (closedBall (η T) (a/2)) := by
    intro w hw
    have h1 := hδb (x := w) hw.1 (by rw [dist_zero_right]; have := hw.2; linarith)
    rw [htip] at h1
    exact mem_closedBall.2 h1.le
  obtain ⟨L1, hL1, hst⟩ := short_tail htr hWc hW0 hT0 (d := min ε (q*ε/2))
    (lt_min hε0 (by positivity))
  have hηT : ContinuousAt η (T:ℝ) := (htr.2.1 (T:ℝ) hT0.le).continuousAt (Ici_mem_nhds hT0)
  obtain ⟨ρ, hρ, hρb⟩ := Metric.continuousAt_iff.1 hηT (a/2) (by positivity)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = max L1 ((T:ℝ) - ρ) := ⟨_, rfl⟩
  have hLT : L < T := by rw [hL]; exact max_lt hL1.2 (by linarith)
  have hL1L : L1 ≤ L := hL ▸ le_max_left _ _
  have hρL : (T:ℝ) - ρ ≤ L := hL ▸ le_max_right _ _
  have hL0 : 0 ≤ L := hL1.1.le.trans hL1L
  refine ⟨ε, hε0, L.toNNReal, (Real.toNNReal_lt_iff_lt_coe hL0).2 hLT, fun R hR hreal hgap => ?_⟩
  have hRL : L < (R:ℝ) := (Real.toNNReal_lt_iff_lt_coe hL0).1 hR.1
  have hRT : (R:ℝ) ≤ T := NNReal.coe_le_coe.2 hR.2
  have hR0 : (0:ℝ) < R := lt_of_le_of_lt hL0 hRL
  have hRpos : 0 < R := NNReal.coe_pos.1 hR0
  have hdist : dist (η R) (η T) < a/2 := by
    refine hρb ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hRT)]
    linarith
  have hRmem : (R:ℝ) ∈ Icc L1 (T:ℝ) := ⟨hL1L.trans hRL.le, hRT⟩
  obtain ⟨hk, hd⟩ := hst R hRmem
  have hbanks : Banks W η e.opp.sign R (η R).re := by
    have h1 := N27_4StageLanding.stage_banks hg hc hz hl hi (s := e.opp) hRpos
      (fun r hr _ him => by
        have h2 := hh r hr him
        show 0 < e.opp.sign * (Q.η r).re
        linarith) hreal hgap
    rw [hηc, hW, funext hη]
    exact h1
  have hhR : ∀ u : ℝ, 0 < u → (η u).im = 0 → 0 < e.opp.sign * (η u).re := by
    intro u hu him
    rw [hη] at him ⊢
    have h2 := hh u.toNNReal (Real.toNNReal_pos.2 hu) him
    linarith
  have hdd : min ε (q*ε/2) ≤ ε := min_le_left _ _
  have h0d : (0:ℝ) ≤ (T:ℝ) - R := sub_nonneg.2 hRT
  have hwin := window_bound htr hWc hW0 (R := R) (T := T) (σ := e.opp.sign) (ε := 2*ε)
    (a := a/2) hR0 hRT (by positivity) (N27_4StageLanding.sign_eq _) hinj hhR hbanks
    (by rw [hηc]; exact hreal) (mem_closedBall.2 hdist.le) hTmaps
    (hk.trans (closedBall_subset_closedBall (by linarith)))
    (fun ξ hξ => (hd _ ⟨h0d, le_rfl⟩ ξ hξ).trans (by linarith))
  refine ⟨?_, fun ξ hξ => (hd _ ⟨h0d, le_rfl⟩ ξ hξ).trans hdd, fun u hu => ?_⟩
  · rw [← hηc T]
    exact hwin.mono_right (closedBall_subset_ball (by linarith))
  · have h1 := hd u hu 0 h0H
    rw [sub_zero] at h1
    have h2 : min ε (q*ε/2) < q * ε := by
      have h3 : q*ε/2 < q*ε := by have := mul_pos hq hε0; linarith
      exact lt_of_le_of_lt (min_le_right _ _) h3
    exact lt_of_le_of_lt h1 h2

end IGBlueprint.Lib.N27_4
