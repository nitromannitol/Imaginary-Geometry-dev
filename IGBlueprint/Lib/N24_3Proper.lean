import IGBlueprint.Lib.N24_3Chart
import IGBlueprint.Lib.N24_3DiskChart
import IGBlueprint.Lib.Hydro
import Mathlib.Analysis.Complex.Liouville

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint InteractingSLE SupercriticalConformalCovariance

/-- The finite window of a disk uniformization cannot be the whole
plane, by the bounded entire inverse and Liouville's theorem. -/
theorem scDomain_ne_top {U : Window} (hU : scDomain U) : U≠⊤ := by
  obtain ⟨f,hf⟩ := hU
  intro hu
  have hF := disk_uniformization_local hf
  rw [hu] at hF
  have hG := InteractingSLE.isConformalBijection_invFunOn (show IsOpen D from isOpen_ball) hF
  let g := Function.invFunOn (localCoord f) D
  have hg : Differentiable ℂ g := by
    intro z
    apply hG.1.differentiableAt
    simp [points]
  have hbd : Bornology.IsBounded (range g) := by
    apply Metric.isBounded_ball.subset
    rintro _ ⟨z,rfl⟩
    exact hG.2.mapsTo (by simp [points])
  obtain ⟨b,hb⟩ := hg.exists_eq_const_of_bounded hbd
  have h0 : g 0=g 1 := by rw [hb];rfl
  exact zero_ne_one (hG.2.injOn (by simp [points]) (by simp [points]) h0)

/-- The chart transports proper Greenian seed data to the actual target
window. In particular the target seed belongs to the target domain and
the transformed mean is harmonic there. -/
theorem image_properData {c : InteriorChart} (hc : c.good) {m : ℂ → ℝ}
    (hm : properData c.U m) (k : ℝ) : properData c.V (c.imageMean k m) := by
  obtain ⟨hf,hg⟩ := chart_bijections hc
  have h0 : 0∈points c.V := by
    rw [←hc.2.2.1]
    exact hf.2.mapsTo hm.2.2.1
  have hconn : IsConnected (points c.V) := by
    rw [←hf.2.image_eq]
    exact hm.2.1.image _ hf.1.continuousOn
  have hgreen : Greenian c.V :=
    ⟨⟨0,h0⟩,ZBConformal.zbAdmissible_of_conf (U:=c.V) (V:=c.U) hg hm.1.2⟩
  exact ⟨hgreen,hconn,h0,scDomain_ne_top hc.2.1,image_mean_harmonic hc hm.2.2.2.2 k⟩

end IGBlueprint.Lib.N24_3
