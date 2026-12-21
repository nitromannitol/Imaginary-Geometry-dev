import IGBlueprint.Lib.N5_3CellChart
import IGBlueprint.Lib.N5_2InverseLift
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N1_1Aut

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N3_2
open IGBlueprint IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N4_5J InteractingSLE SupercriticalConformalCovariance
open QuantumZipper.CA (cayleyInv)

/-- The actual composed outgoing gap chart has the opposite of the
sum of the calibrated inward lifts. -/
theorem nested_chart_inverse {c y : Curve} {p q : Pocket}
    (hp : p.ofChord c) (hq : q.ofChord (p.branch y))
    {U : Set ℂ} (hU : IsOpen U) (he : nestedCoord p q '' IGBlueprint.H=U) :
    let g := Function.invFunOn (nestedCoord p q) IGBlueprint.H
    IsConformalBijection (nestedCoord p q) IGBlueprint.H U ∧
    IsConformalBijection g U IGBlueprint.H ∧
    Lift U g (fun z=> -nestedArg p q (g z)) := by
  intro g
  obtain ⟨hd,hm,hi,ha,_⟩ := nested_coord_facts hp hq
  have hL : Lift IGBlueprint.H (nestedCoord p q) (nestedArg p q) := by
    refine ⟨ha,fun z hz=>?_⟩
    have hp' := (pocket_facts hp).1
    have hq' := (pocket_facts hq).1
    have hqz := (pocket_facts hq).2.1 hz
    have hdp := (hp'.differentiableAt (N1_1.isOpen_H.mem_nhds hqz)).hasDerivAt
    have hdq := (hq'.differentiableAt (N1_1.isOpen_H.mem_nhds hz)).hasDerivAt
    have he' := (hdp.comp z hdq).deriv
    change ArgOf (p.arg (localCoord q.chart z)+q.arg z) (deriv (localCoord p.chart ∘ localCoord q.chart) z)
    rw [he']
    exact N4_1.argOf_mul' (hp.2.2.2.2.2.2.2.2.2.1.2 _ hqz) (hq.2.2.2.2.2.2.2.2.2.1.2 _ hz)
  have hb : IsConformalBijection (nestedCoord p q) IGBlueprint.H U :=
    ⟨hd,he ▸ hi.bijOn_image⟩
  have hg := isConformalBijection_invFunOn N1_1.isOpen_H hb
  exact ⟨hb,hg,(N5_2.inverse_lift N1_1.isOpen_H hU hd hL
    hb.2.injOn.leftInvOn_invFunOn hb.2.surjOn.rightInvOn_invFunOn hg.2.mapsTo).2⟩

/-- The disk parameter has just two exceptional boundary points, namely
the preimages of zero and infinity. Every other point approaches a
nonzero finite half-plane base coordinate. -/
theorem cayley_disk_base {z : ℂ} (hz : z∈sphere (0:ℂ) 1)
    (hz1 : z≠1) (hzn : z≠ -1) :
    ∃ x : ℝ,x≠0 ∧ Tendsto cayleyInv (𝓝[ball 0 1] z) (𝓝[IGBlueprint.H] (x:ℂ)) := by
  have him : (cayleyInv z).im=0 := by
    rw [QuantumZipper.CA.im_cayleyInv,mem_sphere_zero_iff_norm.1 hz]
    norm_num
  have he : ((cayleyInv z).re:ℂ)=cayleyInv z := by
    apply Complex.ext <;> simp [him]
  have hne : (cayleyInv z).re≠0 := by
    intro h
    have h0 : cayleyInv z=0 := by rw [←he,h]; simp
    have h' := QuantumZipper.CA.cayley_cayleyInv hz1
    rw [h0] at h'
    exact hzn (by simpa [QuantumZipper.CA.cayley] using h'.symm)
  refine ⟨(cayleyInv z).re,hne,?_⟩
  rw [he]
  exact ((QuantumZipper.CA.differentiableAt_cayleyInv hz1).continuousAt.continuousWithinAt).tendsto_nhdsWithin
    InteractingSLE.isConformalBijection_cayleyInv.2.mapsTo

end IGBlueprint.Lib.N3_2
