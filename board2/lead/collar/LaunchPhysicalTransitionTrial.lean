import IGBlueprint.Lib.N4_1LaunchCoordinateBuffer
import IGBlueprint.Lib.LiftedFuture

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

/-- The conformal transition between two launch coordinates extends
continuously and injectively to the compact closed outer cap. -/
theorem launch_physical_transition {N : Nest} {A B : Launch} (hN : N.valid) (hA : A.valid N) (hB : B.valid N) :
    let K := closure (points N.outer.inside)
    let f := localCoord A.embed
    let g := localCoord B.embed
    let i := Function.invFunOn f K
    let j := g ∘ i
    let P := f '' points N.outer.inside
    ContinuousOn i (f '' K) ∧ MapsTo i (f '' K) K ∧
      (∀ z∈K, i (f z)=z) ∧ (∀ y∈f '' K, f (i y)=y) ∧
      ContinuousOn j (f '' K) ∧ InjOn j (f '' K) ∧
      IsConformalBijection j P (g '' points N.outer.inside) := by
  intro K f g i j P
  have hK : IsCompact K := isCompact_closure_cap hN.2.2.1
  obtain ⟨hfc,hfi⟩ := launch_closed_outer_coordinate hA
  obtain ⟨hgc,hgi⟩ := launch_closed_outer_coordinate hB
  have hic : ContinuousOn i (f '' K) := by
    refine continuousOn_iff_isClosed.2 fun s hs => ⟨f '' (K ∩ s),
      ((hK.inter_right hs).image_of_continuousOn (hfc.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hys, x, hx, rfl⟩
      have e : i (f x) = x := hfi.leftInvOn_invFunOn hx
      rw [e] at hys
      exact ⟨⟨x, ⟨hx, hys⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, hxs⟩, rfl⟩, -⟩
      have e : i (f x) = x := hfi.leftInvOn_invFunOn hx
      exact ⟨by rw [e]; exact hxs, x, hx, rfl⟩
  have hleft : ∀ z∈K, i (f z)=z := fun z hz => hfi.leftInvOn_invFunOn hz
  have hright : ∀ y∈f '' K, f (i y)=y := by rintro _ ⟨z,hz,rfl⟩; rw [hleft z hz]
  have hiK : MapsTo i (f '' K) K := by rintro _ ⟨z,hz,rfl⟩; rw [hleft z hz]; exact hz
  have hBijA := (launch_coordinate_buffers hN hA).1
  have hBijB := (launch_coordinate_buffers hN hB).1
  have hPo : IsOpen P := (launch_coordinate_buffers hN hA).2.1
  have hi₀ := isConformalBijection_invFunOn N.outer.inside.isOpen hBijA
  have hEq : EqOn i (Function.invFunOn f (points N.outer.inside)) P := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hleft z (subset_closure hz),hBijA.2.injOn.leftInvOn_invFunOn hz]
  have hjEq : EqOn j (g ∘ Function.invFunOn f (points N.outer.inside)) P := fun z hz => congrArg g (hEq hz)
  have hJ := isConformalBijection_comp hBijB hi₀
  refine ⟨hic,hiK,hleft,hright,hgc.comp hic hiK,?_,?_⟩
  · intro z hz y hy he
    have h := hgi (hiK hz) (hiK hy) he
    rw [←hright z hz,←hright y hy,h]
  · refine ⟨hJ.1.congr hjEq,hJ.2.congr hjEq.symm⟩

/-- A point of the closed outer cap off its outer edge is either real
or belongs to its physical upper interior. -/
theorem outer_closed_off_edge {N : Nest} (hN : N.valid) {z : ℂ}
    (hz : z∈closure (points N.outer.inside)) (he : pt z∉N.outer.edge.trace) :
    z.im=0 ∨ z∈points N.outer.inside := by
  have hp : pt z∈closure (onSphere N.outer.inside) :=
    map_mem_closure (f:=pt) OnePoint.continuous_coe hz (mapsTo_image _ _)
  rw [closure_eq_self_union_frontier,frontier_of_valid hN.2.2.1] at hp
  rcases hp with ⟨v,hv,hev⟩|h|⟨r,hr,her⟩
  · exact Or.inr (OnePoint.coe_injective hev ▸ hv)
  · exact (he h).elim
  · exact Or.inl (by rw [←OnePoint.coe_injective her,ofReal_im])

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.launch_physical_transition
#print axioms IGBlueprint.Lib.N4_1.outer_closed_off_edge
