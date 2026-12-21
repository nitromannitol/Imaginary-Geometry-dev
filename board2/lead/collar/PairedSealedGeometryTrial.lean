import IGBlueprint.Lib.N4_1PairedPhysicalFill
import IGBlueprint.Lib.N4_1AmbientSealedGeometry
import IGBlueprint.Lib.N4_1LaunchCoordinateBuffer
import IGBlueprint.Lib.N4_1PassiveFlow

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

theorem closure_inner_upper_subset_middle {N : Nest} (hN : N.valid) {z : ℂ}
    (hz : z∈closure (points N.inner.inside)) (hzH : z∈H) : z∈points N.middle.inside := by
  have hpt : pt z∈closure (onSphere N.inner.inside) :=
    map_mem_closure (f:=pt) OnePoint.continuous_coe hz (mapsTo_image _ _)
  have hm : pt z∈closure (onSphere N.middle.inside) := closure_mono hN.2.2.2.1.2.2.1 hpt
  rw [closure_eq_self_union_frontier,frontier_of_valid hN.2.1] at hm
  rcases hm with ⟨w,hw,hwe⟩|he|⟨r,hr,hre⟩
  · exact OnePoint.coe_injective hwe ▸ hw
  · exact absurd he (Set.disjoint_left.1 hN.2.2.2.1.2.2.2 hpt)
  · have heq : (r:ℂ)=z := OnePoint.coe_injective hre
    have h : 0<z.im := hzH
    rw [←heq,ofReal_im] at h
    exact (lt_irrefl _ h).elim

/-- Both launch coordinates carry the same open physical sealed region,
and the region lies within the observation window. -/
theorem paired_sealed_geometry {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N) {Γ : Set ℂ} (hΓ : IsCompact Γ)
    (hΓC : Γ⊆closure (points N.inner.inside))
    (hfill : ∀ z∈closure (points N.outer.inside),
      localCoord A.embed z∈fillH (localCoord A.embed '' Γ) ↔
      localCoord B.embed z∈fillH (localCoord B.embed '' Γ)) :
    let f := localCoord A.embed
    let g := localCoord B.embed
    let E₁ := fillH (f '' Γ) \ (f '' Γ)
    let E₂ := fillH (g '' Γ) \ (g '' Γ)
    let K := points N.middle.inside ∩ f ⁻¹' E₁
    IsOpen K ∧ K⊆H ∧ K⊆points N.middle.inside ∧
      IsOpen E₁ ∧ IsOpen E₂ ∧ f '' K=E₁ ∧ g '' K=E₂ ∧
      H\(f '' Γ)=(H\fillH (f '' Γ))∪E₁ ∧
      H\(g '' Γ)=(H\fillH (g '' Γ))∪E₂ ∧
      Disjoint (H\fillH (f '' Γ)) E₁ ∧ Disjoint (H\fillH (g '' Γ)) E₂ := by
  intro f g E₁ E₂ K
  let C := closure (points N.inner.inside)
  let M := points N.middle.inside
  let U := closure (points N.outer.inside)
  have hCU : C⊆U := closure_mono (inner_subset_outer hn)
  have hMU : M⊆U := (middle_subset_outer hn).trans subset_closure
  obtain ⟨hfc,hfi⟩ := launch_closed_outer_coordinate ha
  obtain ⟨hgc,hgi⟩ := launch_closed_outer_coordinate hb
  have hΓA := (hΓ.image_of_continuousOn (hfc.mono (hΓC.trans hCU))).isClosed
  have hΓB := (hΓ.image_of_continuousOn (hgc.mono (hΓC.trans hCU))).isClosed
  obtain ⟨hE₁o,hS₁,hdis₁⟩ := ambient_split_trace_complement _ hΓA
  obtain ⟨hE₂o,hS₂,hdis₂⟩ := ambient_split_trace_complement _ hΓB
  have hEA : E₁⊆f '' C∩H := fun z hz =>
    (le_of_eq (launch_inner_fill hn ha)) (fillH_mono (image_mono hΓC) hz.1)
  have hEB : E₂⊆g '' C∩H := fun z hz =>
    (le_of_eq (launch_inner_fill hn hb)) (fillH_mono (image_mono hΓC) hz.1)
  have hCH : C⊆Hbar := closure_minimal
    (fun z hz => QuantumZipper.H_subset_Hbar (inside_le_hWin hn.1 hz)) QuantumZipper.isClosed_Hbar
  have hrealA := (launch_coordinate_buffers hn ha).2.2.2.2.2.2.2.2.2.2.1
  have hrealB := (launch_coordinate_buffers hn hb).2.2.2.2.2.2.2.2.2.2.1
  have hAin : E₁⊆f '' M := by
    intro z hz
    obtain ⟨⟨v,hv,rfl⟩,hH⟩ := hEA hz
    have hvH : v∈H := by
      rcases (show 0≤v.im from hCH hv).eq_or_lt with h|h
      · exact (ne_of_gt (show 0<(f v).im from hH) (hrealA _ (hCU hv) h.symm)).elim
      · exact h
    exact ⟨v,closure_inner_upper_subset_middle hn hv hvH,rfl⟩
  have hBin : E₂⊆g '' M := by
    intro z hz
    obtain ⟨⟨v,hv,rfl⟩,hH⟩ := hEB hz
    have hvH : v∈H := by
      rcases (show 0≤v.im from hCH hv).eq_or_lt with h|h
      · exact (ne_of_gt (show 0<(g v).im from hH) (hrealB _ (hCU hv) h.symm)).elim
      · exact h
    exact ⟨v,closure_inner_upper_subset_middle hn hv hvH,rfl⟩
  have htrace (v : ℂ) (hv : v∈U) : f v∈f '' Γ ↔ g v∈g '' Γ := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨v,hfi (hCU (hΓC hx)) hv he ▸ hx,rfl⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨v,hgi (hCU (hΓC hx)) hv he ▸ hx,rfl⟩
  have he (v : ℂ) (hv : v∈M) : f v∈E₁ ↔ g v∈E₂ :=
    and_congr (hfill v (hMU hv)) (not_congr (htrace v (hMU hv)))
  refine ⟨(hfc.mono hMU).isOpen_inter_preimage N.middle.inside.isOpen hE₁o,
    fun z hz => inside_le_hWin hn.2.1 hz.1,inter_subset_left,hE₁o,hE₂o,?_,?_,hS₁,hS₂,hdis₁,hdis₂⟩
  · ext y
    constructor
    · rintro ⟨v,hv,rfl⟩; exact hv.2
    · intro hy
      obtain ⟨v,hv,rfl⟩ := hAin hy
      exact ⟨v,⟨hv,hy⟩,rfl⟩
  · ext y
    constructor
    · rintro ⟨v,hv,rfl⟩; exact (he v hv.1).1 hv.2
    · intro hy
      obtain ⟨v,hv,rfl⟩ := hBin hy
      exact ⟨v,⟨hv,(he v hv).2 hy⟩,rfl⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.closure_inner_upper_subset_middle
#print axioms IGBlueprint.Lib.N4_1.paired_sealed_geometry
