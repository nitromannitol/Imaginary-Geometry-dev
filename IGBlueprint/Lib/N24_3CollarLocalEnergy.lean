import IGBlueprint.Lib.N24_3CollarExtension
import IGBlueprint.Lib.N30_2EnergyHarmonic

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N30_2EnergyTesting N30_2EnergyHarmonic

/-- Local genuine smooth extensions with zero boundary values suffice
for completed zero-boundary Dirichlet energy on a reciprocal collar.
The finite gluing preserves exactly the function on the closed disk. -/
theorem local_disk_collar_energyRep {W : Window} {G : ℂ→ℝ}
    (hLocal : ∀ z∈closedBall (0:ℂ) 1,∃ r>0,∃ g : ℂ→ℝ,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (ball z r) ∧
      EqOn g G (closedBall (0:ℂ) 1∩ball z r))
    (hZero : ∀ z,‖z‖=1→ G z=0)
    (hWD : points W⊆D) (hWne : (points W).Nonempty)
    {K : Set ℂ} (hK : IsCompact K) (hKW : K∩D⊆points W)
    (hSupp : ∀ z∈D,G z≠0→ z∈K) :
    ∃ v : gradClosure W (zeroSpace W),EnergyRep v G := by
  obtain ⟨A,hA,hDA,g,hg,he⟩ := exists_smooth_compact_extension (isCompact_closedBall (0:ℂ) 1) hLocal
  have hgZero (z : ℂ) (hz : ‖z‖=1) : g z=0 := (he (mem_closedBall_zero_iff.2 hz.le)).trans (hZero z hz)
  have hgSupp (z : ℂ) (hz : z∈D) (hn : g z≠0) : z∈K := hSupp z hz
    (by rwa [←he (ball_subset_closedBall hz)])
  obtain ⟨v,hv⟩ := disk_collar_energyRep hA hDA hg hgZero hWD hWne hK hKW hgSupp
  exact ⟨v,EnergyRep.congr hv (fun z hz=>he (ball_subset_closedBall (hWD hz)))⟩

end IGBlueprint.Lib.N24_3
