import IGBlueprint.Lib.N62_4DiskCodeCarrier
import IGBlueprint.Lib.N62_4SymmetricUpper
import IGBlueprint.Lib.N62_4LaunchExtend

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)
open N6_3Nest

/-- In a conjugation-symmetric upper-preserving disk parametrization, a
point of the closed upper half-plane cannot have a lower-half preimage. -/
theorem symmetric_preimage_upper {L : ℂ→ℂ}
    (hs : ∀ z∈ball (0:ℂ) 1,L (conj z)=conj (L z))
    (hm : MapsTo L (ball 0 1∩H) H) {z : ℂ} (hz : z∈ball (0:ℂ) 1)
    (hL : L z∈Hbar) : z∈Hbar := by
  by_contra hn
  have hneg : z.im<0 := lt_of_not_ge hn
  have hbar : conj z∈ball (0:ℂ) 1 := by rwa [mem_ball_zero_iff,norm_conj,←mem_ball_zero_iff]
  have hH : conj z∈H := by change 0<(conj z).im; rw [conj_im]; exact neg_pos.mpr hneg
  have hh := hm ⟨hbar,hH⟩
  rw [hs z hz] at hh
  change 0<(conj (L z)).im at hh
  rw [conj_im] at hh
  exact (neg_pos.mp hh).not_ge hL

/-- A retained point covered by the inner open disk under the actual
auxiliary chart room lies strictly away from the actual spherical
inner edge of the composed launch. -/
theorem room_point_avoids_edge {i : DiskRadii} {A : Launch} (hA : A.valid (diskRadiiNest i))
    {L R : ℂ→ℂ}
    (hLs : ∀ z∈ball (0:ℂ) 1,L (conj z)=conj (L z))
    (hLm : MapsTo L (ball 0 1∩H) H)
    (hRs : ∀ z∈ball (0:ℂ) 1,R (conj z)=conj (R z))
    (hRm : MapsTo R (ball 0 1∩H) H)
    (hRball : MapsTo R (ball 0 1) (ball 0 1))
    (hEq : EqOn A.embed (fun z=>pt (L (R (value z))))
      (closure (onSphere (diskRadiiNest i).outer.inside)))
    {r : ℝ} (hr : r<1)
    (hcover : closedBall (0:ℂ) r⊆R '' ball 0 (i.1.1:ℝ))
    {p : ℂ} (hp : p∈Hbar) (hP : p∈L '' closedBall 0 r) :
    pt p∉A.embed '' (diskRadiiNest i).inner.edge.trace := by
  obtain ⟨u,hu,he⟩ := hP
  have huB : u∈ball (0:ℂ) 1 := closedBall_subset_ball hr hu
  have huH : u∈Hbar := symmetric_preimage_upper hLs hLm huB (he.symm ▸ hp)
  obtain ⟨v,hv,hvu⟩ := hcover hu
  have hi : (i.1.1:ℝ)<1 := by
    exact (show (i.1.1:ℝ)<(i.1.2.1:ℝ) by exact_mod_cast i.2.2.1).trans
      ((show (i.1.2.1:ℝ)<(i.1.2.2:ℝ) by exact_mod_cast i.2.2.2.1).trans
        (by exact_mod_cast i.2.2.2.2))
  have hvB : v∈ball (0:ℂ) 1 := ball_subset_ball hi.le hv
  have hvH : v∈Hbar := symmetric_preimage_upper hRs hRm hvB (hvu.symm ▸ huH)
  have hinner : pt v∈closure (onSphere (diskRadiiNest i).inner.inside) := by
    change pt v∈closure (onSphere (hCap (i.1.1:ℝ)))
    rw [onSphere_hCap,closure_semi (by exact_mod_cast i.2.1)]
    exact ⟨v,⟨hvH,(mem_ball_zero_iff.mp hv).le⟩,rfl⟩
  have hN := diskRadiiNest_valid i
  have houter := N4_1.closure_inner_subset hN hinner
  have hmap : A.embed (pt v)=pt p := by
    rw [hEq houter]
    change pt (L (R (value (pt v))))=pt p
    rw [N4_1.value_pt,hvu,he]
  rintro ⟨w,hw,he'⟩
  have hwK : w∈closure (onSphere (diskRadiiNest i).outer.inside) := by
    apply N4_1.closure_inner_subset hN
    apply frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact Or.inl hw
  have hvw := hA.2.2.2.1 hwK houter (he'.trans hmap.symm)
  rw [hvw] at hw
  change pt v∈(arc (i.1.1:ℝ)).trace at hw
  obtain ⟨u,hu,hue⟩ := mem_arc_trace hw
  have hev := OnePoint.coe_injective hue
  have hvnorm : ‖v‖=(i.1.1:ℝ) := by rw [hev,norm_arcF (by exact_mod_cast i.2.1.le)]
  exact (mem_ball_zero_iff.mp hv).ne hvnorm

end IGBlueprint.Lib.N62_4
