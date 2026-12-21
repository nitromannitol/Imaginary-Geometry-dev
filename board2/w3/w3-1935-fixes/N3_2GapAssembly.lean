import IGBlueprint.Lib.N3_2GapCandidate
import IGBlueprint.Lib.N3_2GapBoundary
import IGBlueprint.Lib.N3_2GapChart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open IGBlueprint IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N4_5J InteractingSLE
open QuantumZipper.CA (cayleyInv)

/-- At both genuine banks of a common gap, the two original holder
means give the exact boundary input of Proposition 6.1. The two
excluded disk points correspond to the endpoints of the nested gap. -/
theorem actual_gap_boundary_input {k a b : ℝ} {c y : Curve}
    (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hm : SideThin .right c) (hn : SideThin .left y)
    (hcy : Pasted c y .right) (hyc : Pasted y c .left)
    {p q r v : Pocket} (hp : p.ofChord c) (hs : p.side=.right)
    (hq : q.ofChord (p.branch y)) (hg : q.side=p.side.opp)
    (hr : r.ofChord y) (hrs : r.side=.left)
    (hv : v.ofChord (r.branch c)) (hvg : v.side=r.side.opp)
    (he : p.chart '' onSphere q.dom=r.chart '' onSphere v.dom)
    {m₁ m₂ : ℂ → ℝ}
    (hm₁ : PointMean k (Word.adjacent a (b+2)) p m₁)
    (hm₂ : PointMean k (Word.adjacent (a+b+2) 0) r m₂) :
    let f := nestedCoord p q ∘ cayleyInv
    let C := fun ζ=>(gapWord .right b).mean k (cayleyInv ζ)+chi k*nestedArg p q (cayleyInv ζ)
    ∀ z∈sphere (0:ℂ) 1,z∉({1,-1}:Set ℂ) → 
       ∃ w : ℂ,Tendsto f (𝓝[ball 0 1] z) (𝓝 w) ∧
        ((w∈c.finiteTrace ∧ (∃ ε>0,y.finiteTrace∩ball w ε⊆c.finiteTrace) ∧
            Tendsto (fun ζ=>m₁ (f ζ)-C ζ) (𝓝[ball 0 1] z) (𝓝 0)) ∨
          (w∈y.finiteTrace ∧ (∃ ε>0,c.finiteTrace∩ball w ε⊆y.finiteTrace) ∧
            Tendsto (fun ζ=>m₂ (f ζ)+(b+2)*lam k-C ζ) (𝓝[ball 0 1] z) (𝓝 0))) := by
  intro f C z hz hze
  obtain ⟨x,hx,hxt⟩ := cayley_disk_base hz
    (fun h=>hze (by simp [h])) (fun h=>hze (by simp [h]))
  obtain ⟨d,hd,hcoord,hmean⟩ := matched_gap_candidate_mean (k:=k) (b:=b)
    hc hy hm hn hcy hyc hp hs hq hg hr hrs hv hvg he
  obtain ⟨hL,hR⟩ := actual_gap_candidate_side_limits hcy hyc hp hs hq hg hr hrs hv hvg hm₁ hm₂
  obtain ⟨hqs,hq0,hq1,hqt,-⟩ := N6_6Branch.branch_geometry hp hcy.2.1 (hcy.2.2.2.1 p hp hs)
  obtain ⟨hvs,hv0,hv1,hvt,-⟩ := N6_6Branch.branch_geometry hr hyc.2.1 (hyc.2.2.2.1 r hr hrs)
  by_cases hneg : x<0
  · have hxq : x∈q.side.ray := by simpa [hg,hs,Side.opp,Side.ray,Side.sign] using hneg
    obtain ⟨hw,ε,hε,hlocal⟩ := gap_base_local_holder hc hm hcy hp hs hq hg hxq
    exact ⟨nestedCoord p q x,(gap_base_tendsto hc hp ⟨hqs,hq0,hq1,hqt⟩ hq hxq).comp hxt,
      Or.inl ⟨hw,⟨ε,hε,fun w hw=>hlocal ⟨Or.inr hw.1,hw.2⟩⟩,(hL x hxq).comp hxt⟩⟩
  · have hxpos : 0<x := lt_of_le_of_ne (le_of_not_gt hneg) hx.symm
    have hxv : d*x∈v.side.ray := by
      simpa [hvg,hrs,Side.opp,Side.ray,Side.sign] using mul_pos hd hxpos
    have hscale : MapsTo (fun w : ℂ=>(d:ℂ)*w) IGBlueprint.H IGBlueprint.H := by
      intro w hw
      change 0<((d:ℂ)*w).im
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      exact mul_pos hd hw
    have hdt : Tendsto (fun ζ=>(d:ℂ)*cayleyInv ζ) (𝓝[ball 0 1] z) (𝓝[IGBlueprint.H] (↑(d*x):ℂ)) := by
      rw [Complex.ofReal_mul]
      exact (continuous_const.mul continuous_id).continuousAt.continuousWithinAt.tendsto_nhdsWithin hscale |>.comp hxt
    obtain ⟨hw,ε,hε,hlocal⟩ := gap_base_local_holder hy hn hyc hr hrs hv hvg hxv
    refine ⟨nestedCoord r v (↑(d*x):ℂ),?_,Or.inr ⟨hw,
      ⟨ε,hε,fun w hw=>hlocal ⟨Or.inr hw.1,hw.2⟩⟩,?_⟩⟩
    · exact ((gap_base_tendsto hy hr ⟨hvs,hv0,hv1,hvt⟩ hv hxv).comp hdt).congr'
        (eventually_nhdsWithin_of_forall fun ζ hζ=>(hcoord (InteractingSLE.isConformalBijection_cayleyInv.2.mapsTo hζ)).symm)
    · exact ((hR (d*x) hxv).comp hdt).congr'
        (eventually_nhdsWithin_of_forall fun ζ hζ=>by
          have hζ' := InteractingSLE.isConformalBijection_cayleyInv.2.mapsTo hζ
          change m₂ (nestedCoord r v ((d:ℂ)*cayleyInv ζ))+(b+2)*lam k-
              ((gapWord .right b).mean k ((d:ℂ)*cayleyInv ζ)+chi k*nestedArg r v ((d:ℂ)*cayleyInv ζ))=
            m₂ (nestedCoord p q (cayleyInv ζ))+(b+2)*lam k-
              ((gapWord .right b).mean k (cayleyInv ζ)+chi k*nestedArg p q (cayleyInv ζ))
          have hcoord' := hcoord hζ'
          have hmean' := hmean hζ'
          dsimp only at hcoord' hmean'
          rw [←hcoord',←hmean'])

end IGBlueprint.Lib.N3_2
