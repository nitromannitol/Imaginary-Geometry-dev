import IGBlueprint.Lib.N59_2JoinedComparison
import IGBlueprint.Lib.N59_2ComparisonDomain

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2
open QuantumZipper

/-- The local reflected tip comparison agrees with the actual global
comparison on a sufficiently small half-disk in the chosen injective
physical neighborhood. -/
theorem joined_tip_comparison_in_domain {A B : Curve} {u : ℂ} (hu : u∈H)
    (hA0 : ∃ t : ℝ,A.start=realPt t) (hB0 : ∃ t : ℝ,B.start=realPt t)
    (ha : A.freshChart A.driver) (hb : B.freshChart B.driver)
    {N : Set Sph} (hN : IsOpen N) (hTipN : A.finish∈N)
    {G : ℂ→ℂ} {ε : ℝ} (hε : 0<ε)
    (hGm : MapsTo G (ball (A.driver:ℂ) ε∩H) H)
    (hGE : EqOn (localCoord (coverOut u ∘ A.hydroChart)) (localCoord B.hydroChart ∘ G) (ball (A.driver:ℂ) ε∩H)) :
    ∃ r>0,r≤ε ∧ ball (A.driver:ℂ) r∩H⊆joinedSourceDomain A B u N ∧
      EqOn G (joinedHydroComparison A B u) (ball (A.driver:ℂ) r∩H) := by
  let f := localCoord A.hydroChart
  let S := localCoord (coverOut u)
  let J := joinedHydroComparison A B u
  let x := A.driver
  have hc : ContinuousOn (A.hydroChart ∘ pt) Hbar := ha.2.1.1.2.comp OnePoint.continuous_coe.continuousOn
    (fun z hz => N4_5.pt_mem_closure_half hz)
  have hx : (x:ℂ)∈Hbar := by simp [Hbar]
  have hnear : ∀ᶠ z in 𝓝[Hbar] (x:ℂ),A.hydroChart (pt z)∈N := by
    apply (hc _ hx).tendsto.eventually
    change N∈𝓝 (A.hydroChart (realPt x))
    rw [ha.2.2.1]
    exact hN.mem_nhds hTipN
  obtain ⟨d,hd,hdN⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnear)
  let r := min ε d
  have hr : 0<r := lt_min hε hd
  have hrε : r≤ε := min_le_left _ _
  have hrd : r≤d := min_le_right _ _
  have hf := Hydro.isConformalBijection_localCoord ha.2.1.1.1
  have hg := Hydro.isConformalBijection_localCoord hb.2.1.1.1
  have hJ (z : ℂ) (hz : z∈ball (x:ℂ) r∩H) : z∈joinedSourceDomain A B u N ∧ G z=J z := by
    have hzε : z∈ball (x:ℂ) ε∩H := ⟨ball_subset_ball hrε hz.1,hz.2⟩
    obtain ⟨w,hw,hew⟩ := ha.2.1.1.1.2.2.1.mapsTo (show pt z∈half from ⟨z,hz.2,rfl⟩)
    have hfz : f z=w := Hydro.localCoord_pt hew.symm
    have hFN : pt (f z)∈N := by rw [hfz,hew]; exact hdN (ball_subset_ball hrd hz.1) (show 0<z.im from hz.2).le
    have hS : S (f z)=localCoord B.hydroChart (G z) := by
      change value (coverOut u (pt (f z)))=localCoord B.hydroChart (G z)
      rw [hfz,hew]
      exact hGE hzε
    have hSE := hS.symm ▸ hg.2.mapsTo (hGm hzε)
    refine ⟨⟨hz.2,⟨⟨hf.2.mapsTo hz.2,hFN⟩,hSE⟩⟩,?_⟩
    change G z=B.halfCut.g 1 (S (f z))
    rw [hS,(finite_hydro_inverse hB0 hb.1.1).1 _ (hGm hzε)]
  exact ⟨r,hr,hrε,fun z hz => (hJ z hz).1,fun z hz => (hJ z hz).2⟩

end IGBlueprint.Lib.N59_2
