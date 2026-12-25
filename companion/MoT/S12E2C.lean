import MoT.S12E2B
import MoT.Anc12Def

/-!
# 12-E2, part C: the pasted map is conformal by removability, hence a dilation
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S12E1

namespace MoT.S12E2

variable {γ : ℝ} {R R' : Measure ℂ → HField} {x y : Weld} {φ : SphereMap} {τ ρ : ℝ → ℝ}
  {ι : Type} {P Q : ι → Piece}

/-- On the arcs, exactly the points of the open half-plane go to points of the open half-plane. -/
theorem arcs_half_iff (hx : Weldable γ R x) (hy : Weldable γ R' y) (hφ : ArcMatch x y φ τ ρ) {z : Sph}
    (hz : z ∈ arcs x) : φ z ∈ half ↔ z ∈ half := by
  constructor
  · intro h
    rcases Lib.N53_1Fin.closure_half_cases (arcs_sub hx hz) with h' | rfl | ⟨a, rfl⟩
    · exact h'
    · rw [hφ.top] at h; exact absurd h pole_not_half
    · rw [hφ.real] at h; exact absurd h (real_not_half _)
  · intro h
    rcases Lib.N53_1Fin.closure_half_cases (arcs_sub hy (hφ.bij.mapsTo hz)) with h' | h' | ⟨b, h'⟩
    · exact h'
    · exact absurd (hφ.bij.injOn hz (Or.inr (Or.inl rfl)) (h'.trans hφ.top.symm) ▸ h) pole_not_half
    · obtain ⟨a, rfl⟩ := hφ.real_onto b
      exact absurd (hφ.bij.injOn hz (Or.inr (Or.inr ⟨a, rfl⟩)) (h'.trans (hφ.real a).symm) ▸ h) (real_not_half a)

variable (hx : Weldable γ R x) (hy : Weldable γ R' y) (hφ : ArcMatch x y φ τ ρ) (hP : Paired γ x y φ P Q)
include hx hy hφ hP

/-- **The pasted map is a bijection of the open half-plane.** -/
theorem paste_half : BijOn (paste x φ P Q) half half := by
  -- a point of the half-plane is on the chord or in a component, and so is its image
  have cases' : ∀ z ∈ half, (z ∈ arcs x ∧ paste x φ P Q z = φ z) ∨
      ∃ i, ∃ w ∈ half, z = (P i).F w ∧ paste x φ P Q z = (Q i).F w ∧ (Q i).F w ∈ (Q i).U := by
    intro z hz
    by_cases h : z ∈ x.c.trace
    · exact Or.inl ⟨Or.inl h, paste_arcs (Or.inl h)⟩
    · obtain ⟨i, hi⟩ := in_piece hP hz h
      obtain ⟨s, hs⟩ := hP.left i
      obtain ⟨t, ht⟩ := hP.right i
      obtain ⟨_, _, c1⟩ := piece_chart hs
      obtain ⟨_, _, c2⟩ := piece_chart ht
      obtain ⟨w, hw, rfl⟩ := c1.1.1.2.2.1.surjOn hi
      exact Or.inr ⟨i, w, hw, rfl, paste_piece hφ hP i (subset_closure hw), c2.1.1.2.2.1.mapsTo hw⟩
  have off : ∀ i, ∀ z ∈ (Q i).U, z ∉ arcs y := fun i z hz => by
    obtain ⟨t, ht⟩ := hP.right i
    exact piece_off ht hz
  refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun v hv => ?_⟩
  · rcases cases' z hz with ⟨h, e⟩ | ⟨i, w, hw, -, e, h⟩
    · rw [e]; exact (arcs_half_iff hx hy hφ h).2 hz
    · obtain ⟨t, ht⟩ := hP.right i
      rw [e]; exact (piece_sub ht h).1
  · rcases cases' z hz with ⟨h, e1⟩ | ⟨i, w, hw, e0, e1, h⟩ <;>
      rcases cases' z' hz' with ⟨h', e1'⟩ | ⟨j, w', hw', e0', e1', h'⟩ <;> rw [e1, e1'] at e
    · exact hφ.bij.injOn h h' e
    · exact absurd (e ▸ hφ.bij.mapsTo h) (off j _ h')
    · exact absurd (e ▸ hφ.bij.mapsTo h') (off i _ h)
    · obtain rfl := disjR hP h (e ▸ h')
      obtain ⟨t, ht⟩ := hP.right i
      obtain ⟨_, _, c2⟩ := piece_chart ht
      rw [e0, e0', c2.1.1.2.2.1.injOn hw hw' e]
  · by_cases h : v ∈ y.c.trace
    · obtain ⟨z, hz, e⟩ := hφ.bij.surjOn (Or.inl h : v ∈ arcs y)
      exact ⟨z, (arcs_half_iff hx hy hφ hz).1 (e ▸ hv), (paste_arcs hz).trans e⟩
    · obtain ⟨i, hi⟩ := in_piece' hP hv h
      obtain ⟨s, hs⟩ := hP.left i
      obtain ⟨t, ht⟩ := hP.right i
      obtain ⟨_, _, c1⟩ := piece_chart hs
      obtain ⟨_, _, c2⟩ := piece_chart ht
      obtain ⟨w, hw, rfl⟩ := c2.1.1.2.2.1.surjOn hi
      exact ⟨(P i).F w, (piece_sub hs (c1.1.1.2.2.1.mapsTo hw)).1, paste_piece hφ hP i (subset_closure hw)⟩

omit hx hy in
/-- The pasted map is holomorphic off the chord. -/
theorem paste_diff : DifferentiableOn ℂ (localCoord (paste x φ P Q)) (H \ x.c.finiteTrace) := by
  rintro z ⟨hz, hn⟩
  obtain ⟨i, hi⟩ := in_piece hP (S13C0.pt_mem.2 hz) hn
  obtain ⟨s, hs⟩ := hP.left i
  obtain ⟨t, ht⟩ := hP.right i
  obtain ⟨_, _, c1⟩ := piece_chart hs
  obtain ⟨_, _, c2⟩ := piece_chart ht
  obtain ⟨l1, d1, b1⟩ := S13C0.chart_fin c1 fun h => pole_not_half (piece_sub hs h).1
  obtain ⟨-, d2, -⟩ := S13C0.chart_fin c2 fun h => pole_not_half (piece_sub ht h).1
  have hop : IsOpen H := QuantumZipper.isOpen_H
  have hinv := Lib.N79_1Ring.differentiableOn_invFunOn hop d1 b1.injOn
  rw [b1.image_eq] at hinv
  have hO : IsOpen (pt ⁻¹' (P i).U) := c1.1.1.2.1.1.preimage OnePoint.continuous_coe
  have hd : DifferentiableOn ℂ (localCoord (Q i).F ∘ Function.invFunOn (localCoord (P i).F) H) (pt ⁻¹' (P i).U) :=
    d2.comp hinv fun w hw => Function.invFunOn_mem (b1.surjOn hw)
  refine (((hd.congr fun w hw => ?_) z hi).differentiableAt (hO.mem_nhds hi)).differentiableWithinAt
  obtain ⟨u, hu, rfl⟩ := b1.surjOn hw
  have e : Function.invFunOn (localCoord (P i).F) H (localCoord (P i).F u) = u :=
    b1.injOn.leftInvOn_invFunOn hu
  rw [Function.comp_apply, e]
  show value (paste x φ P Q (pt (localCoord (P i).F u))) = value ((Q i).F (pt u))
  rw [← l1 u hu, paste_piece hφ hP i (subset_closure (S13C0.pt_mem.2 hu))]

/-- **The pasted map is a conformal map of the half-plane which fixes `0` and `∞`.** -/
theorem paste_chart (hr : LocRemHomeo H x.c.finiteTrace) : ChordChart (paste x φ P Q) half (pt 0) pole := by
  have hb := paste_half hx hy hφ hP
  have hc := paste_continuous hx hy hφ hP
  have hl : ∀ z ∈ H, paste x φ P Q (pt z) = pt (localCoord (paste x φ P Q) z) := fun z hz => by
    obtain ⟨w, -, hw⟩ := hb.mapsTo (S13C0.pt_mem.2 hz)
    simp only [localCoord, Function.comp_apply, ← hw]; rfl
  have hcont : ContinuousOn (localCoord (paste x φ P Q)) H := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    refine ((hc.mono subset_closure).comp (f := pt) OnePoint.continuous_coe.continuousOn
      fun z hz => S13C0.pt_mem.2 hz).congr fun z hz => (hl z hz).symm
  have hinj : InjOn (localCoord (paste x φ P Q)) H := fun z hz w hw e =>
    OnePoint.coe_injective (hb.injOn (S13C0.pt_mem.2 hz) (S13C0.pt_mem.2 hw)
      ((hl z hz).trans ((congrArg pt e).trans (hl w hw).symm)))
  have hd := hr H Subset.rfl QuantumZipper.isOpen_H _ hcont hinj (paste_diff hφ hP)
  refine ⟨⟨⟨Lib.N1_2.isRegion_half, Lib.N1_2.isRegion_half, hb, hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩, ?_, ?_⟩
  · exact (hd z (S13C0.pt_mem.1 hz)).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (S13C0.pt_mem.1 hz))
  · rw [paste_arcs (Or.inr (Or.inr ⟨0, by simp [realPt]⟩)), hφ.zero]
  · rw [paste_arcs (Or.inr (Or.inl rfl)), hφ.top]

/-- **The pasted map is a dilation.** -/
theorem paste_dilation (hr : LocRemHomeo H x.c.finiteTrace) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ closure half, paste x φ P Q z = dilation b z := by
  have hc := paste_chart hx hy hφ hP hr
  have hi : ChordChart (id : SphereMap) half (pt 0) pole :=
    ⟨⟨⟨Lib.N1_2.isRegion_half, Lib.N1_2.isRegion_half, bijOn_id _, continuousOn_id, fun z _ _ => differentiableAt_id⟩,
      continuousOn_id⟩, rfl, rfl⟩
  obtain ⟨a, b, c, d, hdet, h1, h2⟩ := S13C0.exists_mobius hc hi pole_not_half
  have h3 : ∀ t : ℝ, c * t + d ≠ 0 → ρ t = (a * t + b) / (c * t + d) := fun t ht => by
    have := h2 t ht
    rw [paste_arcs (Or.inr (Or.inr ⟨t, rfl⟩)), hφ.real] at this
    exact Lib.N4_5D.realPt_inj this
  have h4 : ∀ t, c * t + d ≠ 0 → (a * t + b) * (c * t + d) = ρ t * (c * t + d) ^ 2 := fun t ht => by
    rw [h3 t ht]; field_simp
  obtain ⟨rfl, rfl, hpos⟩ := S13C0.mobius_dilation hdet
    (fun t ht => by
      by_cases h : c * t + d = 0
      · rw [h, mul_zero]
      · rw [h4 t h]
        exact mul_nonpos_of_nonpos_of_nonneg (hφ.real_zero ▸ hφ.real_mono.monotone ht.le) (sq_nonneg _))
    (fun t ht => by
      by_cases h : c * t + d = 0
      · rw [h, mul_zero]
      · rw [h4 t h]
        exact mul_nonneg (hφ.real_zero ▸ hφ.real_mono.monotone (le_of_lt ht)) (sq_nonneg _))
  refine ⟨a / d, hpos, ?_⟩
  have e : EqOn (paste x φ P Q) (dilation (a / d)) half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h1 z hz]
    show pt _ = pt _
    congr 1
    push_cast
    ring
  exact e.of_subset_closure hc.1.2 (Lib.N17_2Rev.continuous_dilation hpos).continuousOn subset_closure Subset.rfl

end MoT.S12E2
