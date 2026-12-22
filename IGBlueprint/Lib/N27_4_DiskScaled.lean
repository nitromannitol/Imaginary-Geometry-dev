import IGBlueprint.Lib.N27_4_CapRatio
import IGBlueprint.Lib.N27_4_CapInverse
import IGBlueprint.Lib.N27_4_ScaledChart
import IGBlueprint.Lib.N27_4_DiskReading

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)
open QuantumZipper.RS (shiftDrive)

theorem disk_scaled {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {Q : Stage}
    {P f : ℂ → ℂ} {S : Set ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ σ : ℝ}
    {h : HeldCut σ Q P f j.D.cball S a b X φ s₀ t₀ t₁} {K' : Set ℂ} {U : ℂ → ℂ} {ε : ℝ}
    (d : DiskReading Ψ j w h K' U ε)
    {J G : ℂ → ℂ} (hi : InjOn J (ball 0 (2*ε)))
    (he : EqOn J (fun z => ConformalImage.mapOut (fillH (localRec_Kpre Ψ j w)) (diskCode j (U z)))
      (halfDisk (2*ε))) (h0 : J 0 = (localRec_xTip Ψ j w : ℂ))
    (hg : CapInverse J G ε j.q_scale) :
    CapChart h K' (localRec_F Ψ j w) G := by
  have hcode := disk_code j
  obtain ⟨hA, hζ, -⟩ := localRec_F_conformal_of_preconnected Ψ j d.pre
  have hg0 : DifferentiableOn ℂ (ConformalImage.mapOut (fillH (localRec_Kpre Ψ j w)))
        (H \ fillH (localRec_Kpre Ψ j w)) ∧
      BijOn (ConformalImage.mapOut (fillH (localRec_Kpre Ψ j w)))
        (H \ fillH (localRec_Kpre Ψ j w)) H := (ConformalImage.isMapOut_mapOut hA).1
  have key : ∀ z ∈ halfDisk 4, localRec_F Ψ j w z = U (G z) ∧ U (G z) ∈ K' ∧
      f (U (G z)) = h.shore (G z) := by
    intro z hz
    have hz4 : z ∈ ball (0:ℂ) 4 := hz.2
    have hGb : G z ∈ ball (0:ℂ) ε := hg.into hz4
    have hGH : G z ∈ H := hg.upper hz
    have hG2 : G z ∈ halfDisk (2*ε) :=
      ⟨hGH, ball_subset_ball (by linarith [d.pos]) hGb⟩
    have hGs : G z ∈ shoreDisk (2*ε) :=
      ⟨le_of_lt (show 0 < _ from hGH), by simpa using hG2.2⟩
    have hlive : diskCode j (U (G z)) ∈ H \ fillH (localRec_Kpre Ψ j w) := d.live hG2
    have hmap : ConformalImage.mapOut (fillH (localRec_Kpre Ψ j w)) (diskCode j (U (G z))) =
        (j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ) := by
      have he' : _ = ConformalImage.mapOut (fillH (localRec_Kpre Ψ j w)) (diskCode j (U (G z))) :=
        he hG2
      rw [← he', hg.eq z hz4, h0]
    have h1 := hζ z hz.1
    have h2 : localRec_ζInv Ψ j w z = diskCode j (U (G z)) :=
      hg0.2.injOn h1.1 hlive (h1.2.trans hmap.symm)
    refine ⟨?_, d.maps hGs, d.eq _ hGs⟩
    change diskBack j (localRec_ζInv Ψ j w z) = U (G z)
    rw [h2]
    exact hcode.2.2.2.2.1 (d.small (d.maps hGs))
  refine scaled_chart d.pos hi hg d.compact (d.small.trans Metric.ball_subset_closedBall)
    (fun z hz => ?_) (fun z hz => ?_)
  · rw [(key z hz).1]; exact (key z hz).2.1
  · rw [(key z hz).1]; exact (key z hz).2.2

end IGBlueprint.Lib.N27_4
