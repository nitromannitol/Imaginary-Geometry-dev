import IGBlueprint.Lib.N76_1CenteredCircles
import IGBlueprint.Lib.N76_1LogCov
import LQGMetric.Field.MarkovWeyl2Rad

/-! A difference of concentric smooth probability circles has exactly
the whole-plane logarithmic covariance against every test in a window
containing the enlarged outer disk. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology Metric Complex LQGMetric QuantumZipper
open scoped Laplacian

namespace IGBlueprint.Lib.N76_1CircleCovariance

open N76_1CircleRead N76_1CenteredCircles N76_1LogCov

/-- The literal circle kernel translates with the center. -/
theorem circleKernel_translate (ε r : ℝ) (x w : ℂ) :
    circleKernel ε (x,r) w=circleKernel ε (0,r) (w-x) := by
  change Real.circleAverage (fun v=>scaledBump ε (w-v)) x r =
    Real.circleAverage (fun v=>scaledBump ε (w-x-v)) 0 r
  rw [←Real.circleAverage_map_add_const]
  apply congrArg (fun f : ℂ→ℝ=>Real.circleAverage f 0 r)
  funext v
  congr 1
  ring

/-- The compact Poisson potential from the centered radial construction
translates to the exact disk in the given ambient window. -/
theorem exists_disk_potential {U : Window} {ε r R : ℝ} (hε : 0<ε) (hr : 0<r) (hrR : r≤R)
    (x : ℂ) (hU : closedBall x (R+ε)⊆points U) :
    ∃ f : MarkovZB.zsSub U,∀ z,MarkovHarm.cmTestOn f z=circleKernel ε (x,r) z-circleKernel ε (x,R) z := by
  obtain ⟨v,hv,hvs,hΔ⟩ := exists_centered_potential hε hr hrR
  let f (z : ℂ) := v (z-x)
  have hf : ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) f := hv.comp (contDiff_id.sub contDiff_const)
  have hs : tsupport f⊆closedBall x (R+ε) := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    have he : z-x∈tsupport v := subset_closure hz
    have h := hvs he
    rw [mem_closedBall,dist_zero_right] at h
    exact mem_closedBall.2 (by simpa [dist_eq_norm] using h)
  let F : MarkovZB.zsSub U := ⟨f,hf,(isCompact_closedBall x (R+ε)).of_isClosed_subset (isClosed_tsupport f) hs,hs.trans hU⟩
  refine ⟨F,fun z=>?_⟩
  rw [MarkovHarm.cmTestOn_apply,cmTest_apply]
  change -(2*Real.pi)⁻¹*Δ f z=_
  rw [MarkovWeyl2.laplacian_comp_sub,hΔ,circleKernel_translate ε r x z,circleKernel_translate ε R x z]

/-- No unexplored boundary regularity is needed in the covariance of a
balanced concentric increment with another smooth test. -/
theorem disk_increment_cov {U : Window} (hadm : ZBAdmissible U)
    (hpos : ∃ g∈zeroSpace (U:Set ℂ),0<dirichletEnergyOn U g)
    {ε r R : ℝ} (hε : 0<ε) (hr : 0<r) (hrR : r≤R) (x : ℂ)
    (hU : closedBall x (R+ε)⊆points U) (p q ψ : Test U)
    (hp : ∀ z,p z=circleKernel ε (x,r) z) (hq : ∀ z,q z=circleKernel ε (x,R) z) :
    zeroGFFTestCov U (p-q:Test U) ψ=logCov ψ (p-q:Test U) := by
  obtain ⟨f,hf⟩ := exists_disk_potential hε hr hrR x hU
  have he : (p-q:Test U)=MarkovHarm.cmTestOn f := by
    ext z
    change p z-q z=_
    rw [hp,hq,hf]
  rw [he,potential_cov hadm hpos]
  change (∫ z,f.1 z*ψ z)=logCov ψ (cmTest (MarkovZB.zsTest f.2))
  rw [logCov_cmTest_right]
  congr 1
  funext z
  change f.1 z*ψ z=ψ z*f.1 z
  ring

end IGBlueprint.Lib.N76_1CircleCovariance

#print axioms IGBlueprint.Lib.N76_1CircleCovariance.circleKernel_translate
#print axioms IGBlueprint.Lib.N76_1CircleCovariance.exists_disk_potential
#print axioms IGBlueprint.Lib.N76_1CircleCovariance.disk_increment_cov
