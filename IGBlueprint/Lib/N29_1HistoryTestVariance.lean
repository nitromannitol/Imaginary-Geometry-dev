import IGBlueprint.Lib.N29_1HistoryTests
import IGBlueprint.Lib.N29_1ShortBankTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2 N21_3 LQGMetric SupercriticalConformalCovariance

/-- The fixed mass-zero comparison has no more than twice the sum of the
individual full-disk variances. This bound also holds when its support check
fails, because the comparison test is then zero. -/
theorem historyBankDifferenceFixed_variance_le (p : Seed) (s t : ℝ) (T : ℝ≥0) (a b : OpeningCode) (n : ℕ) (h : History) :
    let φ := historyBankDifferenceFixed p s t T a b n h
    let ψ := diskBankTest (historyW h s) (historyV h s) p.ρ a n
    let ψt := diskBankTest (historyW h t) (historyV h t) p.ρ b n
    0 ≤ greenCov (points dWin) φ φ ∧
      greenCov (points dWin) φ φ ≤ 2*greenCov (points dWin) ψ ψ+2*greenCov (points dWin) ψt ψt := by
  intro φ ψ ψt
  have hD : points dWin = D := isOpen_ball.interior_eq
  have hbound : Bornology.IsBounded (points dWin) := by rw [hD]; exact Metric.isBounded_ball
  have hAd : ZBAdmissible dWin := zbAdmissible_of_isBounded hbound
  by_cases hr : historyBankReady p s t T a b n h
  · let G := historyInverse s T h
    let W := historyTransition s T h
    let ψ' := transferredTest dWin G ψ
    let θ := puncturedBankTest (historyW h s) (historyV h s) p.ρ a n
    let θ' := transferredTest punctured G θ
    have hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) :=
      (W.continuous.comp continuous_real_toNNReal).continuousOn
    have he : EqOn G (radialInv W T) (points dWin) := by
      intro z hz
      rw [hD] at hz
      simp [G,historyInverse,hz,W]
    have hd : DifferentiableOn ℂ G (points dWin) := by
      have hh := radialInv_differentiableOn hW
      rw [← hD] at hh
      exact hh.congr he
    have hi : InjOn G (points dWin) := by
      intro u hu v hv hUV
      rw [hD] at hu hv
      exact RadGen.injOn_radialInv hW hu hv ((he (hD.symm ▸ hu)).symm.trans (hUV.trans (he (hD.symm ▸ hv))))
    have hm : MapsTo G (points dWin) (points dWin) := by
      intro w hw
      rw [he hw,hD]
      obtain ⟨y,hy⟩ := (radialInv_spec hW (hD ▸ hw)).1
      rw [← hy.1]
      exact hy.2.1 ⟨le_rfl,T.coe_nonneg⟩
    have hS : tsupport (ψ : ℂ → ℝ) ⊆ G '' points dWin :=
      (diskBankTest_support (historyW h s) (historyV h s) p.ρ a n).trans (hr.2.2.trans
        (image_mono (by rw [PlaneTurn.points_punctured,hD]; exact diff_subset)))
    have hfull := transferredTest_spec hbound hd hi hm ψ hS
    have hpun := historyBankDifferenceFixed_spec hr
    have hEq : (ψ' : ℂ → ℝ) = θ' := by
      funext z
      rw [hfull.1 z,hpun.1 z,PlaneTurn.points_punctured,hD]
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]
        by_cases hz0 : z = 0
        · subst z
          rw [indicator_of_notMem (show (0 : ℂ) ∉ (puncDisc : Set ℂ) from fun h => h.2 rfl)]
          have hg0 : G 0 = 0 := (he (hD.symm ▸ mem_ball_self one_pos)).trans (radialInv_zero hW)
          rw [hg0]
          have h0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h0 => by
            have hP : (0 : ℂ) ∈ points punctured := θ.tsupport_subset h0
            rw [PlaneTurn.points_punctured] at hP
            exact hP.2 (mem_singleton _))
          rw [h0,mul_zero]
        · rw [indicator_of_mem (show z ∈ (puncDisc : Set ℂ) from ⟨hz,hz0⟩)]
          rfl
      · rw [indicator_of_notMem hz,indicator_of_notMem (fun h : z ∈ (puncDisc : Set ℂ) => hz h.1)]
    have hφ : (φ : ℂ → ℝ) = ((ψt-ψ' : Test dWin) : ℂ → ℝ) := by
      funext z
      dsimp [φ,historyBankDifferenceFixed]
      rw [if_pos hr]
      change ψt z-θ' z = ψt z-ψ' z
      rw [← congrFun hEq z]
    have hle := difference_variance_le hAd ψt ψ'
    have hv : greenCov (points dWin) ψ' ψ' ≤ greenCov (points dWin) ψ ψ := hfull.2.2.2.2
    have hle' : greenCov (points dWin) (ψt-ψ' : Test dWin) (ψt-ψ' : Test dWin) ≤
      2*greenCov (points dWin) ψt ψt+2*greenCov (points dWin) ψ' ψ' := hle.2
    rw [hφ]
    exact ⟨hle.1,hle'.trans (by linarith only [hv])⟩
  · have hzero : (φ : ℂ → ℝ) = 0 := by simp [φ,historyBankDifferenceFixed,hr]
    have hcov : greenCov (points dWin) (0 : ℂ → ℝ) 0 = 0 := by
      simp [QuantumZipper.zeroGFFTestCov,QuantumZipper.testMeasPos,QuantumZipper.testMeasNeg,
        QuantumZipper.dualCov,QuantumZipper.dualNormSq]
    rw [hzero,hcov]
    have h0 : 0 ≤ greenCov (points dWin) ψ ψ := zeroGFFTestCov_self_nonneg hAd ψ
    have h1 : 0 ≤ greenCov (points dWin) ψt ψt := zeroGFFTestCov_self_nonneg hAd ψt
    exact ⟨le_rfl,by linarith only [h0,h1]⟩

end IGBlueprint.Lib.N29_1
