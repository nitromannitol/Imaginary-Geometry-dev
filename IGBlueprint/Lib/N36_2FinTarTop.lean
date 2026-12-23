import IGBlueprint.S35TargetsData
import IGBlueprint.Fillings
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N15_7FinGap

/-!
# Node 36.2, targets: the component of a target

`Sv C x` is `activeRegion half x C`. For closed `C` and a point `x ∉ C` of the closed half-plane it is one component of `half \ C` and contains
the half-plane near `x` (`Cell`). `Cell.eq_of`: a point in the closure of the component has the same component.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib

/-- The component of the target `x` after the past `C`. -/
abbrev Sv (C : Set Sph) (x : Sph) : Set Sph := activeRegion half x C

theorem sv_empty {C : Set Sph} {x : Sph} (h : x ∈ C) : Sv C x = ∅ := by
  unfold Sv activeRegion; rw [ite_eq_left h]

theorem isOpen_half : IsOpen half := N1_2.isRegion_half.1

/-- **Near each point of the closed half-plane the half-plane is connected.** -/
theorem exists_near {x : Sph} (hx : x ∈ closure half) {O : Set Sph} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ N ⊆ O, IsOpen N ∧ x ∈ N ∧ IsPreconnected (N ∩ half) := by
  have key : ∀ (w : ℂ) (O : Set Sph), IsOpen O → pt w ∈ O → ∃ N ⊆ O, IsOpen N ∧ pt w ∈ N ∧ IsPreconnected (N ∩ half) := by
    intro w O hO hw
    have h1 : IsOpen (pt ⁻¹' O) := hO.preimage OnePoint.continuous_coe
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1 w hw
    refine ⟨pt '' Metric.ball w ε, image_subset_iff.2 h2, OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball,
      ⟨w, Metric.mem_ball_self hε, rfl⟩, ?_⟩
    have e : pt '' Metric.ball w ε ∩ half = pt '' (Metric.ball w ε ∩ H) := (image_inter OnePoint.coe_injective).symm
    rw [e]
    have hc : Convex ℝ H := convex_halfSpace_im_gt 0
    exact ((convex_ball w ε).inter hc).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  induction x using OnePoint.rec with
  | coe w => exact key w O hO hxO
  | infty =>
    have hc := N17_2Rev.continuous_exchange
    have h0 : exchange (pt 0) = pole := by simp [exchange, invert, dilation, atInfinity, pt, pole]
    have h1 : exchange pole = pt 0 := by rw [← h0, N3_2.exchange_exchange]
    obtain ⟨N, hN, h2, h3, h4⟩ := key 0 (exchange ⁻¹' O) (hO.preimage hc) (by
      show exchange (pt 0) ∈ O
      rw [h0]; exact hxO)
    have e : exchange ⁻¹' N ∩ half = exchange '' (N ∩ half) := by
      ext p
      constructor
      · rintro ⟨a, b⟩
        exact ⟨exchange p, ⟨a, N17_2Raw.mapsTo_exchange_half b⟩, N3_2.exchange_exchange p⟩
      · rintro ⟨q, ⟨a, b⟩, rfl⟩
        exact ⟨by show exchange (exchange q) ∈ N; rwa [N3_2.exchange_exchange], N17_2Raw.mapsTo_exchange_half b⟩
    refine ⟨exchange ⁻¹' N, fun p hp => ?_, h2.preimage hc, ?_, ?_⟩
    · have := hN hp
      have h5 : exchange (exchange p) ∈ O := this
      rwa [N3_2.exchange_exchange] at h5
    · show exchange pole ∈ N
      rw [h1]; exact h3
    · rw [e]; exact h4.image _ hc.continuousOn

/-- `V` is the component of `half \ C` at the point `x`. -/
structure Cell (C : Set Sph) (x : Sph) (V : Set Sph) : Prop where
  mem : x ∈ closure half
  off : x ∉ C
  comp : ∃ z ∈ V, V = connectedComponentIn (half \ C) z
  near : ∃ N, IsOpen N ∧ x ∈ N ∧ N ∩ half ⊆ V

variable {C C' : Set Sph} {x y : Sph} {V W : Set Sph}

theorem Cell.sub (h : Cell C x V) : V ⊆ half \ C := by
  obtain ⟨z, -, h1⟩ := h.comp
  rw [h1]; exact connectedComponentIn_subset _ _

theorem Cell.comp_eq (h : Cell C x V) {p : Sph} (hp : p ∈ V) : V = connectedComponentIn (half \ C) p := by
  obtain ⟨z, -, h1⟩ := h.comp
  rw [h1] at hp ⊢
  exact connectedComponentIn_eq hp

theorem Cell.conn (h : Cell C x V) : IsPreconnected V := by
  obtain ⟨z, -, h1⟩ := h.comp
  rw [h1]; exact isPreconnected_connectedComponentIn

theorem Cell.isOpen (h : Cell C x V) (hC : IsClosed C) : IsOpen V := by
  obtain ⟨z, -, h1⟩ := h.comp
  rw [h1]; exact (isOpen_half.sdiff hC).connectedComponentIn

theorem Cell.nonempty (h : Cell C x V) : V.Nonempty := h.comp.imp fun _ h => h.1

theorem Cell.mem_closure (h : Cell C x V) : x ∈ closure V := by
  obtain ⟨N, h1, h2, h3⟩ := h.near
  rw [mem_closure_iff]
  intro O hO hx
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 h.mem _ (hO.inter h1) ⟨hx, h2⟩
  exact ⟨p, hp.1, h3 ⟨hp.2, hp'⟩⟩

/-- **The component of a target.** -/
theorem exists_cell (hC : IsClosed C) (hx : x ∈ closure half) (hxC : x ∉ C) : Cell C x (Sv C x) := by
  obtain ⟨N, h1, h2, h3, h4⟩ := exists_near hx hC.isOpen_compl hxC
  obtain ⟨z, hzN, hz⟩ := mem_closure_iff.1 hx N h2 h3
  have hz' : z ∈ half \ C := ⟨hz, h1 hzN⟩
  have hN : N ∩ half ⊆ connectedComponentIn (half \ C) z :=
    h4.subset_connectedComponentIn ⟨hzN, hz⟩ fun p hp => ⟨hp.2, h1 hp.1⟩
  have hcl : x ∈ closure (connectedComponentIn (half \ C) z) := by
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 hx _ (hO.inter h2) ⟨hxO, h3⟩
    exact ⟨p, hp.1, hN ⟨hp.2, hp'⟩⟩
  have e : Sv C x = connectedComponentIn (half \ C) z := by
    unfold Sv activeRegion
    rw [ite_eq_right hxC]
    ext p
    constructor
    · rintro ⟨hp, hpx⟩
      obtain ⟨r, hrN, hr⟩ := mem_closure_iff.1 hpx N h2 h3
      have hr' : r ∈ connectedComponentIn (half \ C) z := hN ⟨hrN, (connectedComponentIn_subset _ _ hr).1⟩
      rw [connectedComponentIn_eq hr', ← connectedComponentIn_eq hr]
      exact mem_connectedComponentIn hp
    · intro hp
      refine ⟨connectedComponentIn_subset _ _ hp, ?_⟩
      show x ∈ closure (connectedComponentIn (half \ C) p)
      rw [← connectedComponentIn_eq hp]
      exact hcl
  rw [e]
  exact ⟨hx, hxC, ⟨z, mem_connectedComponentIn hz', rfl⟩, N, h2, h3, hN⟩

/-- A point in the closure of the component has the same component. -/
theorem Cell.eq_of (h : Cell C x V) (hC : IsClosed C) (hy : y ∈ closure half) (hyC : y ∉ C) (h1 : y ∈ closure V) : Sv C y = V := by
  have h2 := exists_cell hC hy hyC
  obtain ⟨N, h3, h4, h5⟩ := h2.near
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 h1 N h3 h4
  have hp2 : p ∈ Sv C y := h5 ⟨hp, (h.sub hp').1⟩
  rw [h2.comp_eq hp2, ← h.comp_eq hp']

/-- The component decreases with the past. -/
theorem sv_anti (hC : IsClosed C) (hC' : IsClosed C') (h : C ⊆ C') (hx : x ∈ closure half) : Sv C' x ⊆ Sv C x := by
  by_cases hxC : x ∈ C'
  · rw [sv_empty hxC]; exact empty_subset _
  have h1 := exists_cell hC hx fun h' => hxC (h h')
  have h2 := exists_cell hC' hx hxC
  obtain ⟨N, h3, h4, h5⟩ := h1.near
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 h2.mem_closure N h3 h4
  have hp2 : p ∈ Sv C x := h5 ⟨hp, (h2.sub hp').1⟩
  rw [h1.comp_eq hp2]
  exact h2.conn.subset_connectedComponentIn hp' fun q hq => ⟨(h2.sub hq).1, fun h' => (h2.sub hq).2 (h h')⟩

theorem cell_of_nonempty (hC : IsClosed C) (hx : x ∈ closure half) (h : (Sv C x).Nonempty) : Cell C x (Sv C x) :=
  exists_cell hC hx fun h' => by rw [sv_empty h'] at h; exact not_nonempty_empty h

end IGBlueprint.Lib.N36_2Fin
