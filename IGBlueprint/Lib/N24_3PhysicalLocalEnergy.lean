import IGBlueprint.Lib.N24_3PhysicalCollarEnergy

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open N30_2EnergyTesting N30_2MultiplierRiesz

/-- Local smooth zero-circle extensions and compact collar support
give the genuine ambient energy representative on the physical
surviving window. The energy representative is extended by zero
over all pockets, and tested across their boundaries. -/
theorem physical_local_collar_energyRep {D₀ E W : Window} (hED : E≤D₀)
    (hD : ZBAdmissible D₀) (hDne : (points D₀).Nonempty)
    {J : ℂ→ℂ} (hJ : IsConformalBijection J (points E) (points W))
    {G : ℂ→ℝ}
    (hLocal : ∀ z∈closedBall (0:ℂ) 1,∃ r>0,∃ g : ℂ→ℝ,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (ball z r) ∧
      EqOn g G (closedBall (0:ℂ) 1∩ball z r))
    (hZero : ∀ z,‖z‖=1→ G z=0)
    (hWD : points W⊆D) {K : Set ℂ} (hK : IsCompact K)
    (hKW : K∩D⊆points W) (hSupp : ∀ z∈D,G z≠0→ z∈K)
    {δ : ℂ→ℝ} (hδ : ∀ z∈points E,δ z=G (J z))
    (hδzero : ∀ z∈points D₀\points E,δ z=0) :
    ∃ v : gradClosure D₀ (zeroSpace D₀),EnergyRep v δ := by
  obtain ⟨A,hA,hDA,g,hg,he⟩ := exists_smooth_compact_extension (isCompact_closedBall (0:ℂ) 1) hLocal
  have hgZero (z : ℂ) (hz : ‖z‖=1) : g z=0 := (he (mem_closedBall_zero_iff.2 hz.le)).trans (hZero z hz)
  have hgSupp (z : ℂ) (hz : z∈D) (hn : g z≠0) : z∈K := hSupp z hz
    (by rwa [←he (ball_subset_closedBall hz)])
  have hSmooth := smooth_disk_heightCut hA hDA hg hgZero hWD hK hKW hgSupp
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 1).bddAbove_image
    ((hg.continuousOn.mono hDA).abs)
  let M' := max M 0
  have hBound (z : ℂ) (hz : z∈points W) : |g z|≤M' :=
    (hM (mem_image_of_mem _ (ball_subset_closedBall (hWD hz)))).trans (le_max_left _ _)
  exact physical_collar_energyRep hED hD hDne hJ hSmooth (hWD:=hWD) (le_max_right _ _) hBound
    (fun z hz=>(hδ z hz).trans (he (ball_subset_closedBall (hWD (hJ.2.mapsTo hz)))).symm) hδzero

end IGBlueprint.Lib.N24_3
