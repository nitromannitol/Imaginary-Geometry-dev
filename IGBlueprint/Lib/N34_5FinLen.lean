import IGBlueprint.Lib.N34_5FinLifFrm

/-!
# Node 34.5, step `LensStep`: the disk at a mark

`Geo.future`: the open future of a mark is the complement of the past. `add_comp`: a component of a translate. `lensStep`: the
window of the lens at a mark is the component of the target off the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (sideStep past_eq split_left tr_closure disj_sides cover_sides)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour}

/-- **The open future of a mark is the complement of the past.** -/
theorem Geo.future (G : Geo k q L R c) (hS : Sites q u) (i : ℕ) :
    points (c.openSide (q i) .right) = (c.η '' Iic (c.through (q i)))ᶜ := by
  obtain ⟨E, E', W, F, -, -⟩ := G.world
  have hi := mem_range_self (f := q) i
  obtain ⟨d, hd⟩ := W.alt _ hi
  have hK := tr_closure W hi hd
  rw [(sideStep k E E' _ W hS.dy c _ F _ hi d hd).2.1, past_eq W (dense_dy.mono hS.dy) F hi hd,
    (split_left (open_lf W hi d) (open_rt W hi d) (disj_sides W hi hd) (cover_sides W hi hd)
      (hK.trans inter_subset_left) (hK.trans inter_subset_right)).1, compl_compl]

/-- The component of the origin off the past is the translate of the component of the target. -/
theorem srv_iff (c : Contour) (u : ℂ) (t : ℝ) (z : ℂ) :
    z ∈ Srv (cen c u) t ↔ z + u ∈ connectedComponentIn (c.η '' Iic t)ᶜ u := by
  have h1 : (Homeomorph.addRight u) ⁻¹' (c.η '' Iic t)ᶜ = (cen c u '' Iic t)ᶜ := by
    ext p
    refine not_congr ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, ?_⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, ?_⟩⟩
    · exact sub_eq_of_eq_add h
    · exact eq_add_of_sub_eq h
  by_cases h0 : u ∈ (c.η '' Iic t)ᶜ
  · have h2 : (0 : ℂ) ∈ (cen c u '' Iic t)ᶜ := by rw [← h1]; simpa using h0
    have h3 := (Homeomorph.addRight u).image_connectedComponentIn h2
    rw [← h1, Homeomorph.image_preimage, h1] at h3
    have h4 : (Homeomorph.addRight u) 0 = u := zero_add u
    rw [h4] at h3
    rw [← h3]
    exact ((Homeomorph.addRight u).injective.mem_set_image (a := z)).symm
  · have h2 : (0 : ℂ) ∉ (cen c u '' Iic t)ᶜ := by rw [← h1]; simpa using h0
    unfold Srv
    rw [connectedComponentIn_eq_empty h0, connectedComponentIn_eq_empty h2]
    rfl

/-- **The disk at a mark** is the component of the target. -/
theorem lensStep : LensStep := by
  intro k u q L R c _ hS hG i hi
  obtain ⟨h1, h2⟩ := mark_lens hS hG hi
  refine ⟨h1, h2, (mark_block hG h1).2.1, fun z => ?_⟩
  obtain ⟨x, -, hx⟩ := hG.prj_comp i h1
  have h3 : u ∈ connectedComponentIn (points (c.openSide (q i) .right)) x := hx ▸ h2
  rw [srv_iff, ← hG.future hS i, hx, ← connectedComponentIn_eq h3]

end IGBlueprint.Lib.N34_5Fin
