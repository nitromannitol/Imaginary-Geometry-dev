import IGBlueprint.Lib.N60_1FinCol
import IGBlueprint.Lib.N47_2FinPla
import IGBlueprint.Lib.N47_2FinRad
import IGBlueprint.Lib.N47_2FinCovMap
import IGBlueprint.Lib.N15_4FinTail
import IGBlueprint.Lib.N49_2FinGlu
import IGBlueprint.Lib.N77_3FinChart

/-! # Node 60.1: small facts for the outer collar -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N47_2Fin (Turn turn_frame gaps gap_disk gap_sub disk_closed)

theorem half_im {q : Sph} (hq : q ∈ half) : pt (value q) = q ∧ value q ∈ H := by
  obtain ⟨v, hv, rfl⟩ := hq; exact ⟨rfl, hv⟩

theorem target_hol {e : ℝ} (he : e ≠ 0) : DifferentiableOn ℂ (localCoord (targetMap e)) H := by
  have hne : ∀ z ∈ H, (e : ℂ) + z ≠ 0 := fun z hz h => by
    have h1 := congrArg Complex.im h
    have h2 : 0 < z.im := hz
    simp at h1; linarith
  have h1 : DifferentiableOn ℂ (fun z : ℂ => (e : ℂ) * z / (e + z)) H :=
    ((differentiableOn_const _).mul differentiableOn_id).div ((differentiableOn_const _).add differentiableOn_id) hne
  refine h1.congr fun z hz => ?_
  have h2 : z ≠ -(e : ℂ) := fun h => hne z hz (by rw [h]; ring)
  show value (if z = -(e : ℂ) then pole else pt (e*z/(e+z))) = _
  rw [ite_eq_right h2]; rfl

theorem exchange_hol : DifferentiableOn ℂ (localCoord exchange) H := by
  have hne : ∀ z ∈ H, z ≠ 0 := fun z hz h => by
    have h2 : 0 < z.im := hz
    rw [h] at h2; simp at h2
  refine (differentiableOn_id.inv hne).neg.congr fun z hz => ?_
  show value (exchange (pt z)) = -(id z)⁻¹
  rw [N33_1Fin.exchange_pt (hne z hz)]; rfl

theorem hol_comp {f g : SphereMap} (hf : DifferentiableOn ℂ (localCoord f) H) (hg : DifferentiableOn ℂ (localCoord g) H)
    (hm : MapsTo g half half) : DifferentiableOn ℂ (localCoord (f ∘ g)) H := by
  have h1 : ∀ z ∈ H, pt (localCoord g z) = g (pt z) ∧ localCoord g z ∈ H := fun z hz => half_im (hm ⟨z, hz, rfl⟩)
  refine (hf.comp hg fun z hz => (h1 z hz).2).congr fun z hz => ?_
  show value (f (g (pt z))) = value (f (pt (localCoord g z)))
  rw [(h1 z hz).1]

theorem frame_hol {d : Candidate} (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) : DifferentiableOn ℂ (localCoord d.frame) H := by
  have ht : DifferentiableOn ℂ (localCoord (translate (d.x : ℂ))) H :=
    (differentiableOn_id.add_const (d.x : ℂ)).congr fun z _ => rfl
  have hx := (N47_2Fin.turn_translate d.x)
  have h1 := hol_comp exchange_hol ht hx.maps
  show DifferentiableOn ℂ (localCoord ((if d.e = pole then id else targetMap (value d.e).re) ∘ (exchange ∘ translate d.x))) H
  refine hol_comp ?_ h1 (N47_2Fin.turn_exchange.comp hx).maps
  split_ifs with hp
  · exact differentiableOn_id.congr fun z _ => rfl
  · exact target_hol (N47_2Fin.value_ne_zero he h0 hp)

theorem turn_back {g : SphereMap} (hg : Turn g) {q : Sph} (h : g q ∈ half) : q ∈ half := by
  rw [← hg.image] at h
  obtain ⟨p, hp, e⟩ := h
  rwa [← hg.inj e]

theorem comp_rel {A U : Region} (hA : IsOpen A) (hU : IsComp A U) : closure U ∩ A ⊆ U := by
  rintro p ⟨hp, hpA⟩
  obtain ⟨z, hz, rfl⟩ := hU
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hp _ hA.connectedComponentIn (mem_connectedComponentIn hpA)
  rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
  exact mem_connectedComponentIn hpA

theorem trace_band {Z : BankPair} {Y : Curve} (h : frontierOrder (Z .left) (Z .right) Y) : Y.trace ⊆ band Z := by
  intro w hw
  by_cases hc : w ∈ (Z .left).trace ∩ (Z .right).trace
  · exact Or.inr (Or.inl hc.1)
  obtain ⟨C, ⟨hC, hcl, -⟩, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2 w ⟨hw, hc⟩
  by_cases hU : w ∈ C.U
  · exact Or.inl (mem_biUnion hC hU)
  have hd := gap_disk h hC
  have ho : IsOpen C.U := by obtain ⟨f, hf, -⟩ := hd.2.2.2; exact hf.1.1.1.2.1.1
  have hf : w ∈ frontier C.U := by rw [ho.frontier_eq]; exact ⟨hcl, hU⟩
  rw [hC.2.2.2.2.1] at hf
  exact Or.inr (hf.imp (fun h1 => N15_8Fin.between_sub hC.2.2.1 h1) fun h1 => N15_8Fin.between_sub hC.2.2.2.1 h1)

theorem band_half {Z : BankPair} {Y : Curve} (h : frontierOrder (Z .left) (Z .right) Y) : band Z ⊆ closure half :=
  union_subset (iUnion₂_subset fun _ hC => (gap_sub hC).1.trans subset_closure) (union_subset h.2.2.1.2.2 h.2.2.2.1.2.2)

theorem open_image {ψ : SphereMap} (hi : InjOn ψ half) (hm : MapsTo ψ half half) (hd : DifferentiableOn ℂ (localCoord ψ) H) :
    IsOpen (ψ '' half) := by
  have hfv : ∀ z ∈ H, pt (localCoord ψ z) = ψ (pt z) ∧ localCoord ψ z ∈ H := fun z hz => half_im (hm ⟨z, hz, rfl⟩)
  have hfi : InjOn (localCoord ψ) H := fun z hz w hw e => OnePoint.coe_injective (hi ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (by
    show ψ (pt z) = ψ (pt w); rw [← (hfv z hz).1, ← (hfv w hw).1, e]))
  have h1 : IsOpen (localCoord ψ '' H) := (QuantumZipper.CA.univalentOPH QuantumZipper.isOpen_H hd hfi).open_target
  have e : ψ '' half = pt '' (localCoord ψ '' H) := by
    ext q; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, (hfv z hz).1⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, (hfv z hz).1.symm⟩
  rw [e]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h1

/-- A connected set through a point outside the fill misses the fill. -/
theorem fill_miss {E T : Region} (hE : IsPreconnected E) (hET : Disjoint E T) {a : Sph} (ha : a ∈ E) (hT : a ∉ planarFill T) :
    Disjoint E (planarFill T) := by
  have h1 : a ∈ connectedComponentIn Tᶜ pole := not_not.1 hT
  have h2 : E ⊆ connectedComponentIn Tᶜ pole := by
    rw [connectedComponentIn_eq h1]
    exact hE.subset_connectedComponentIn ha fun x hx h => disjoint_left.1 hET hx h
  exact disjoint_left.2 fun x hx h => h (h2 hx)

/-- The points of the band are sent to the closed band of the images. -/
theorem band_closed_img {Z : BankPair} {Y : Curve} (h : frontierOrder (Z .left) (Z .right) Y) {F : SphereMap}
    (hF : ContinuousOn F (closure half)) (hD : (Z.projected F).disks = (fun C => C.image F) '' Z.disks) {ζ : Sph} (hζ : ζ ∈ band Z) :
    F ζ ∈ (Z.projected F).closed := by
  rcases hζ with hζ | hζ
  · obtain ⟨C, hC, hz⟩ := mem_iUnion₂.1 hζ
    refine Or.inl (mem_biUnion (x := C.image F) ?_ (mem_image_of_mem F hz))
    rw [hD]; exact ⟨C, gap_disk h hC, rfl⟩
  · right
    refine hζ.imp (fun h1 => ?_) fun h1 => ?_
    · show F ζ ∈ ((Z .left).map F).trace
      rw [N19_2.trace_map_eq h.2.2.1.2.2 hF]; exact mem_image_of_mem F h1
    · show F ζ ∈ ((Z .right).map F).trace
      rw [N19_2.trace_map_eq h.2.2.2.1.2.2 hF]; exact mem_image_of_mem F h1

end IGBlueprint.Lib.N60_1Fin
