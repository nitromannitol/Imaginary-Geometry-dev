import MoT.S28C1D
import MoT.S12E1A
import MoT.S12GB

/-!
# Piece 28.C3, A: the components outside a simple chord `W` on the side `s` are the pieces between the ray `s` and `W`

`outer_iff_piece`: deterministic, for every simple chord from `0` to `∞` in the closed half-plane (contacts with the rays, also along
intervals, are allowed). Every component is a pocket of the library (`all_pocket`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib

namespace MoT.S28C3

open MoT.For MoT.S28C1 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good shore contacts contact_order height_base left_contacts left_base height_inj shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf)
open MoT.Anc

variable {W : Curve} {s : Side} {U : Region} {q : Pocket} {p : Piece}

/-- Every component is a pocket. -/
theorem comp_pocket (hc : Good W) (hU : IsComp (half \ W.trace) U) : ∃ q : Pocket, q.ofChord W ∧ onSphere q.dom = U := by
  obtain ⟨z, hz, rfl⟩ := hU
  rw [half_sdiff] at hz ⊢
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨q, hq, e⟩ := N4_5H.all_pocket hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    (N6_6Rec.rec_of_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2) ⟨w, hw, rfl⟩
  exact ⟨q, hq, by rw [← pt_comp hw, e]; rfl⟩

/-- A pocket is outside `W` on its own side, and on no other. -/
theorem outer_pocket (hq : q.ofChord W) : Outer W s (onSphere q.dom) ↔ q.side = s := by
  constructor
  · rintro ⟨-, x, y, hxy, h1, h2⟩
    obtain ⟨z, hz⟩ := nonempty_Ioo.2 hxy
    obtain ⟨h3, h4⟩ := h2 (mem_image_of_mem _ hz)
    rcases N6_6Region.closed_cases hq (frontier_subset_closure h3) with h | h | ⟨t, -, h⟩
    · exact absurd (N6_6Region.dom_in hq h).1 (N4_5B.realPt_mem_frontier z).2
    · obtain ⟨b, hb, e⟩ := hq.2.2.2.2.2.1 h
      exact N14_1.side_eq_of_ray (N4_5D.realPt_inj e ▸ hb) (h1 hz)
    · exact absurd (h ▸ N9_8.run_mem_trace W t) h4
  · rintro rfl
    obtain ⟨b, hb⟩ := S12G.base_nonempty q
    obtain ⟨x, hx, rfl⟩ := hq.2.2.2.2.2.1 hb
    obtain ⟨z, hz, e⟩ := pocket_comp hq
    refine outer_iff.2 ⟨z, ⟨hz, x, hx, disjoint_left.1 hq.2.2.2.2.2.2.1 hb, ?_⟩, e⟩
    rw [← e]; exact N6_6Region.base_closure hq hb

/-- The real base of a pocket is run by the ray between the two contacts. -/
theorem base_ray (hc : Good W) (hq : q.ofChord W) : ∃ v v' : ℝ, 0 ≤ v ∧ v < v' ∧ v' ≤ 1 ∧
    (rayCurve q.side).run v = W.run q.first ∧ (rayCurve q.side).run v' = W.run q.last ∧
      q.base = (rayCurve q.side).run '' Ioo v v' := by
  obtain ⟨h1, h2⟩ := left_contacts hq rfl
  obtain ⟨v, hv, e⟩ := ray_time h1.2
  obtain ⟨v', hv', e'⟩ := ray_time h2.2
  have hb := height_base hc hq rfl
  have hlt : heightOf (W.run q.first) < heightOf (W.run q.last) := contact_order hc h1 h2 hq.2.1
  rw [← e, ← e'] at hlt hb
  have hvv : v < v' := ((ray_height q.side).lt_iff_lt hv hv').1 hlt
  refine ⟨v, v', hv.1, hvv, hv'.2, e, e', Subset.antisymm (fun z hz => ?_) ?_⟩
  · obtain ⟨t, ht, rfl⟩ := ray_time (left_base hq rfl hz)
    have h3 : heightOf ((rayCurve q.side).run t) ∈ Ioo _ _ := hb ▸ mem_image_of_mem _ hz
    exact ⟨t, ⟨((ray_height q.side).lt_iff_lt hv ht).1 h3.1, ((ray_height q.side).lt_iff_lt ht hv').1 h3.2⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hv.1.trans ht.1.le, ht.2.le.trans hv'.2⟩
    have h3 : heightOf ((rayCurve q.side).run t) ∈ heightOf '' q.base :=
      hb ▸ ⟨ray_height q.side hv htI ht.1, ray_height q.side htI hv' ht.2⟩
    obtain ⟨z, hz, h4⟩ := h3
    exact height_inj (left_base hq rfl hz) (ray_mem_shore q.side htI) h4 ▸ hz

/-- The piece in a pocket. -/
theorem pocket_piece (hc : Good W) (hq : q.ofChord W) :
    ∃ p, IsPiece half (walls (sideOf q.side) fun _ : Fin 1 => W) p ∧ p.U = onSphere q.dom := by
  have hF := hq.2.2.2.2.1
  have key : ∀ t : Side, ∃ (a b : ℝ) (u : ℝ → ℝ),
      ChordChart q.chart (onSphere q.dom) ((walls (sideOf q.side) (fun _ : Fin 1 => W) t).run a)
        ((walls (sideOf q.side) (fun _ : Fin 1 => W) t).run b) ∧
      RunsAlong q.chart t (walls (sideOf q.side) (fun _ : Fin 1 => W) t) a b u := by
    intro t
    by_cases ht : t = q.side
    · subst ht
      obtain ⟨v, v', h0, h1, h2, e, e', hb⟩ := base_ray hc hq
      obtain ⟨u, hu⟩ := runs_along hF (S13C0.ray_simple q.side) h0 h1 h2 e hb
      rw [wall_out]
      exact ⟨v, v', u, by rw [e, e']; exact hF.1, hu⟩
    · have ht' : t = q.side.opp := by cases t <;> cases h : q.side <;> simp_all [Side.opp]
      rw [ht', wall_in]
      obtain ⟨u, hu⟩ := runs_along hF hc.1 hq.1 hq.2.1 hq.2.2.1 rfl
        (hq.2.2.2.2.2.2.2.1.trans (N15_1.openTrace_part' hc.1 hq.1 hq.2.1 hq.2.2.1))
      exact ⟨_, _, u, hF.1, hu⟩
  choose a b u h using key
  exact ⟨⟨onSphere q.dom, q.chart, a, b, u⟩, ⟨by rw [half_walls]; exact pocket_comp hq, h⟩, rfl⟩

/-- **The components outside `W` on the side `s` are the pieces between the ray `s` and `W`.** -/
theorem outer_iff_piece (hc : Good W) :
    Outer W s U ↔ ∃ p, IsPiece half (walls (sideOf s) fun _ : Fin 1 => W) p ∧ p.U = U := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := comp_pocket hc h.1
    obtain rfl := (outer_pocket hq).1 h
    exact pocket_piece hc hq
  · rintro ⟨p, hp, rfl⟩
    have h0 := hp.1
    rw [half_walls] at h0
    obtain ⟨q, hq, hU⟩ := comp_pocket hc h0
    rw [← hU, outer_pocket hq]
    obtain ⟨b, hb⟩ := S12G.base_nonempty q
    obtain ⟨x, hx, rfl⟩ := hq.2.2.2.2.2.1 hb
    have h1 := piece_real hp (hU ▸ N6_6Region.base_closure hq hb)
    have h2 : realPt x ∉ W.trace := disjoint_left.1 hq.2.2.2.2.2.2.1 hb
    have h3 : realPt x ∈ (rayCurve s).trace := by
      have e1 := wall_out s W
      have e2 := wall_in s W
      cases s
      · rw [e1, show walls (sideOf .left) (fun _ : Fin 1 => W) .right = W from e2] at h1
        exact h1.resolve_right h2
      · rw [e1, show walls (sideOf .right) (fun _ : Fin 1 => W) .left = W from e2] at h1
        exact h1.resolve_left h2
    obtain ⟨v, hv, e⟩ := h3
    rcases shore_cases (ray_mem_shore s hv) with h | ⟨a, ha, h⟩
    · exact absurd (e.symm.trans h) (OnePoint.coe_ne_infty _)
    · obtain rfl := N4_5D.realPt_inj (e.symm.trans h)
      have h4 : 0 < q.side.sign * x := hx
      by_contra hne
      revert h4 ha hne
      cases s <;> cases q.side <;> simp [Side.sign]

end MoT.S28C3
