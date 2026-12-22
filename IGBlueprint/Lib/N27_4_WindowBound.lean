import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N27_4StageLanding
import QuantumZipper.Proofs.Loewner.CaraRZ
import IGBlueprint.Lib.N27_4_BackFree
import IGBlueprint.Lib.N27_4_ExteriorWindow
import IGBlueprint.Lib.N27_4_FrontInterval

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

theorem window_bound {W : ℝ → ℝ} {η : ℝ → ℂ}
    (hg : IsLoewnerTrace W η) (hc : Continuous W) (hz : W 0 = 0)
    {R T σ ε a : ℝ} (hr : 0 < R) (ht : R ≤ T) (he : 0 < ε)
    (hs : σ = 1 ∨ σ = -1) (hi : InjOn η (Ici 0))
    (hh : ∀ u : ℝ, 0 < u → (η u).im = 0 → 0 < σ * (η u).re)
    (hb : Banks W η σ R (η R).re) (him : (η R).im = 0)
    (hR : η R ∈ closedBall (η T) a)
    (hT : MapsTo (extendFrom ZH (fwdMapInv W T)) (shoreDisk (4 * ε)) (closedBall (η T) a))
    (hk : fwdHull (shiftDrive W R) (T - R) ⊆ closedBall 0 (ε/2))
    (hd : ∀ ξ ∈ Hbar, ‖extendFrom ZH (fwdMapInv (shiftDrive W R) (T-R)) ξ - ξ‖ ≤ ε) :
    MapsTo (extendFrom ZH (fwdMapInv W R)) (shoreDisk ε) (closedBall (η T) a) := by
  have hext := exterior_window hg hc hz hr.le ht he hT hd
  have hKc : closure (fwdHull (shiftDrive W R) (T - R)) ⊆ closedBall 0 (ε/2) :=
    closure_minimal hk isClosed_closedBall
  have hout : ∀ w : ℂ, ‖w‖ = ε → w ∉ closure (fwdHull (shiftDrive W R) (T - R)) := by
    intro w hw h
    have h1 := mem_closedBall_zero_iff.1 (hKc h)
    linarith
  have hσa : |σ| = 1 := by rcases hs with h|h <;> simp [h]
  have hσ2 : σ * σ = 1 := by rcases hs with h|h <;> simp [h]
  have hcorner : extendFrom ZH (fwdMapInv W R) ((σ*ε:ℝ):ℂ) ∈ closedBall (η T) a := by
    have hn : ‖((σ*ε:ℝ):ℂ)‖ = ε := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hσa, one_mul, abs_of_pos he]
    exact hext ⟨⟨by rw [Complex.ofReal_im], hn.le⟩, hout _ hn⟩
  have hcont : ContinuousOn (extendFrom ZH (fwdMapInv W R)) Hbar :=
    (hg.hasBdryLimits hc hz hr.le).continuousOn
  have hreal : ∀ x : ℝ, |x| ≤ ε →
      extendFrom ZH (fwdMapInv W R) (x:ℂ) ∈ closedBall (η T) a := by
    intro x hx
    have hx' : |σ * x| ≤ ε := by rwa [abs_mul, hσa, one_mul]
    rcases lt_trichotomy (σ*x) 0 with h | h | h
    · refine hext ⟨⟨by rw [Complex.ofReal_im], by rwa [Complex.norm_real, Real.norm_eq_abs]⟩, ?_⟩
      exact back_free hg hc hz hr ht hs hi hh hb h
    · have h0 : x = 0 := by
        have h1 := congrArg (fun u => σ * u) h
        simpa [← mul_assoc, hσ2] using h1
      rw [h0, Complex.ofReal_zero, hb.tip]; exact hR
    · exact front_interval hs hb him hcont hR hcorner h (le_of_abs_le hx')
  have hsub : closure (halfDisk ε) ⊆ closedHalf ε := closure_halfDisk_subset ε
  intro w hw
  obtain ⟨hwim, hwn⟩ := hw
  rcases hwim.eq_or_lt with h | h
  · have e : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← h])
    rw [e]
    exact hreal _ ((Complex.abs_re_le_norm w).trans hwn.le)
  · have hwd : w ∈ halfDisk ε := ⟨h, mem_ball_zero_iff.2 hwn⟩
    have hdc : DiffContOnCl ℂ (fun v => extendFrom ZH (fwdMapInv W R) v - η T) (halfDisk ε) := by
      refine ⟨?_, ?_⟩
      · refine DifferentiableOn.sub_const ?_ _
        refine ((QuantumZipper.RS.differentiableOn_fwdMapInv hc hz hr.le).mono
          (fun v hv => hv.1)).congr (fun v hv => ?_)
        exact WangWu.extendFrom_fwdMapInv_eq hc hz hr.le hv.1
      · exact (hcont.mono (hsub.trans (fun v hv => hv.1))).sub continuousOn_const
    have hfr : ∀ v ∈ frontier (halfDisk ε), ‖extendFrom ZH (fwdMapInv W R) v - η T‖ ≤ a := by
      intro v hv
      have hv1 : v ∈ closedHalf ε := hsub hv.1
      have hor : v.im = 0 ∨ ‖v‖ = ε := by
        by_contra hcon
        push Not at hcon
        have h1 : 0 < v.im := lt_of_le_of_ne hv1.1 (Ne.symm hcon.1)
        have h2 : ‖v‖ < ε := lt_of_le_of_ne hv1.2 hcon.2
        have ho : IsOpen (halfDisk ε) := QuantumZipper.isOpen_H.inter isOpen_ball
        exact hv.2 (by rw [ho.interior_eq]; exact ⟨h1, mem_ball_zero_iff.2 h2⟩)
      rw [← dist_eq_norm, ← mem_closedBall]
      rcases hor with h0 | hn
      · have e : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [h0])
        rw [e]
        exact hreal _ ((Complex.abs_re_le_norm v).trans hv1.2)
      · exact hext ⟨hv1, hout v hn⟩
    have hbd : Bornology.IsBounded (halfDisk ε) := isBounded_ball.subset inter_subset_right
    have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hbd hdc hfr (subset_closure hwd)
    rw [← dist_eq_norm] at h1
    exact mem_closedBall.2 h1

end IGBlueprint.Lib.N27_4
