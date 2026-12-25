import IGBlueprint.Lib.N61_3FinPln
import MoT.S28C3A

/-!
# Piece 28.C3, B: the components of the complement of a curve with the shape `WallShape`

`outer_piece` (clause 1), `kinds` (clause 2), `inner` (clause 3).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib

namespace MoT.S28C3

open MoT.For MoT.S28C1 MoT.S12E1
open IGBlueprint.Lib.N17_3Fin (onSide homeo_comp)
open IGBlueprint.Lib.N5_3Fin (Good)
open MoT.Anc

variable {c : Curve} {s : Side} {U V : Region} {p p' : Piece}

theorem wall_good (h : WallShape c) (s : Side) : Good (wall c s) := ⟨(h.isWall s).2.1, (h.isWall s).1⟩

theorem ext_walls (s : Side) (c : Curve) : (extWalls s fun _ => c) = walls (sideOf s) fun _ : Fin 1 => wall c s := by
  have h1 := wall_out s (wall c s)
  have h2 := wall_in s (wall c s)
  funext t
  cases s <;> cases t <;> simp_all [extWalls, Side.opp]

/-- Clause 1. -/
theorem outer_piece (h : WallShape c) (s : Side) (U : Region) :
    Outer c s U ↔ ∃ p, IsPiece half (extWalls s fun _ => c) p ∧ p.U = U := by
  rw [ext_walls, ← outer_iff_piece (wall_good h s)]
  exact ((h.isWall s).2.2.2 U).symm

theorem walls_sub (h : WallShape c) : (wall c .left).trace ∪ (wall c .right).trace ⊆ c.trace :=
  union_subset (h.inside _) (h.inside _)

/-- Nothing in a piece between the walls is outside. -/
theorem not_outer (h : WallShape c) (hp : IsPiece half (wall c) p) (hV : V ⊆ p.U) : ¬ Outer c s V := by
  rintro ⟨-, x, y, hxy, -, h2⟩
  obtain ⟨z, hz⟩ := nonempty_Ioo.2 hxy
  obtain ⟨h3, h4⟩ := h2 (mem_image_of_mem _ hz)
  exact h4 (walls_sub h (piece_real hp (closure_mono hV (frontier_subset_closure h3))))

theorem comp_sub {A B : Set Sph} {q : Sph} (hBA : B ⊆ A) (hU : IsComp A U) (hq : q ∈ U) (hs : U ⊆ B) :
    U = connectedComponentIn B q := by
  obtain ⟨z, -, rfl⟩ := hU
  refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hq hs) ?_
  rw [connectedComponentIn_eq hq]
  exact connectedComponentIn_mono _ hBA

theorem comp_meet {A : Set Sph} {q : Sph} (hU : IsComp A U) (hV : IsComp A V) (h1 : q ∈ U) (h2 : q ∈ V) : U = V := by
  obtain ⟨z, -, rfl⟩ := hU
  obtain ⟨w, -, rfl⟩ := hV
  rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]

/-- Clause 2. -/
theorem kinds (h : WallShape c) (hU : IsComp (half \ c.trace) U) :
    (Outer c .left U ∨ Outer c .right U ∨ ∃ p, IsPiece half (wall c) p ∧ U ⊆ p.U) ∧ ¬ (Outer c .left U ∧ Outer c .right U) ∧
      ∀ p, IsPiece half (wall c) p → U ⊆ p.U → (∀ s, ¬ Outer c s U) ∧ ∀ p', IsPiece half (wall c) p' → U ⊆ p'.U → p'.U = p.U := by
  obtain ⟨z, hz, e⟩ := id hU
  have hzU : z ∈ U := e ▸ mem_connectedComponentIn hz
  refine ⟨?_, ?_, fun p hp hUp => ⟨fun s => not_outer h hp hUp, fun p' hp' hUp' => comp_meet hp'.1 hp.1 (hUp' hzU) (hUp hzU)⟩⟩
  · have hz' : z ∈ half \ ((wall c .left).trace ∪ (wall c .right).trace) := ⟨hz.1, fun hn => hz.2 (walls_sub h hn)⟩
    have hsub : U ⊆ connectedComponentIn (half \ ((wall c .left).trace ∪ (wall c .right).trace)) z :=
      e ▸ connectedComponentIn_mono _ (sdiff_subset_sdiff_right (walls_sub h))
    rcases h.comps _ ⟨z, hz', rfl⟩ with ⟨s, hs⟩ | ⟨p, hp, hpU⟩
    · rw [← comp_meet hU hs.1 hzU (mem_connectedComponentIn hz')] at hs
      cases s
      · exact Or.inl hs
      · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr ⟨p, hp, hpU ▸ hsub⟩)
  · rintro ⟨h1, h2⟩
    have hW := wall_good h .left
    have h1' := ((h.isWall .left).2.2.2 U).2 h1
    obtain ⟨q, hq, rfl⟩ := comp_pocket hW h1'.1
    have h2' : Outer (wall c .left) .right (onSphere q.dom) := by
      obtain ⟨-, x, y, hxy, h3, h4⟩ := h2
      exact ⟨h1'.1, x, y, hxy, h3, fun r hr => ⟨(h4 hr).1, fun hn => (h4 hr).2 (h.inside _ hn)⟩⟩
    have := ((outer_pocket hq).1 h1').symm.trans ((outer_pocket hq).1 h2')
    exact Side.noConfusion this

/-- The chart of a piece is injective, banks included. -/
theorem piece_inj (h : WallShape c) (hp : IsPiece half (wall c) p) : InjOn p.F (closure half) := by
  obtain ⟨⟨z, hz, hU⟩, -⟩ := id hp
  have key : ∀ s, z ∉ onSide s.ray (wall c s).trace := fun s hn => by
    have h1 : Outer (wall c s) s (connectedComponentIn (half \ (wall c s).trace) z) := outer_iff.2 ⟨z, hn, rfl⟩
    refine not_outer h hp (V := connectedComponentIn (half \ (wall c s).trace) z) ?_ (((h.isWall s).2.2.2 _).1 h1)
    rw [hU]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hn.1) fun r hr => ?_
    exact ⟨(connectedComponentIn_subset _ _ hr).1, fun hw => disjoint_left.1 (h.outside s _ h1) hr (walls_sub h hw)⟩
  have eL : (changeEnds (wall c .right)).trace = exH '' (wall c .right).trace := N6_6Pocket.trace_changeEnds _
  have eR : (changeEnds (wall c .left)).trace = exH '' (wall c .left).trace := N6_6Pocket.trace_changeEnds _
  have hq : exH z ∈ half \ ((changeEnds (wall c .left)).trace ∪ (changeEnds (wall c .right)).trace) := by
    rw [eL, eR, ← image_union, ← exH_diff]; exact mem_image_of_mem _ hz
  have hr : exH z ∉ onSide (Ioi 0) (changeEnds (wall c .left)).trace := fun hn => by
    rw [eR, ← ray_right, side_ex_iff] at hn
    exact key .left (exH.injective.mem_set_image.1 hn)
  have hl : exH z ∉ onSide (Iio 0) (changeEnds (wall c .right)).trace := fun hn => by
    rw [eL, ← ray_left, side_ex_iff] at hn
    exact key .right (exH.injective.mem_set_image.1 hn)
  obtain ⟨C, hC, hCU⟩ := gap_of_mid h.order hq hr hl
  obtain ⟨G, hG, -⟩ := gap_chart h.order hC
  have hpU : p.U = exH '' C.U := by
    rw [hCU, homeo_comp exH hq, exH_exH, eL, eR, ← image_union, ← exH_diff, exH_image_image, ← hU]
  refine chart_inj (hp.2 .left).1.1 (hpU ▸ hG) ?_
  rw [hU]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

/-- Components under a map which has a continuous inverse. -/
theorem comp_move {A B : Set Sph} {f g : SphereMap} (hf : ContinuousOn f A) (hg : ContinuousOn g B) (hfm : MapsTo f A B)
    (hgm : MapsTo g B A) (hgf : ∀ x ∈ A, g (f x) = x) (hfg : ∀ y ∈ B, f (g y) = y) {z : Sph} (hz : z ∈ A) :
    f '' connectedComponentIn A z = connectedComponentIn B (f z) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · exact (isPreconnected_connectedComponentIn.image _ (hf.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) ((image_mono (connectedComponentIn_subset _ _)).trans hfm.image_subset)
  · have h1 : g '' connectedComponentIn B (f z) ⊆ connectedComponentIn A z :=
      (isPreconnected_connectedComponentIn.image _ (hg.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
        ⟨f z, mem_connectedComponentIn (hfm hz), hgf z hz⟩ ((image_mono (connectedComponentIn_subset _ _)).trans hgm.image_subset)
    exact ⟨g y, h1 (mem_image_of_mem _ hy), hfg y (connectedComponentIn_subset _ _ hy)⟩

theorem read_trace (h : WallShape c) (hp : IsPiece half (wall c) p) {z : Sph} (hz : z ∈ half) :
    z ∈ (pieceRead p c).trace ↔ p.F z ∈ c.trace := by
  have hi := piece_inj h hp
  have hS : StripChart p.F p.U _ _ := ⟨(hp.2 .left).1, hi⟩
  have hcl := (N38_1Fin.frontier_strip hS).2.1
  obtain ⟨hlt, -, -, hsub⟩ := h.through p hp
  have hbd : BddBelow (c.inRegion p.U) ∧ BddAbove (c.inRegion p.U) :=
    ⟨⟨0, fun r hr => hr.1.1⟩, ⟨1, fun r hr => hr.1.2⟩⟩
  have hne : (c.inRegion p.U).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    simp only [Curve.firstIn, Curve.lastIn, hn, Real.sInf_empty, Real.sSup_empty, lt_irrefl] at hlt
  have h0 : 0 ≤ c.firstIn p.U := le_csInf hne fun r hr => hr.1.1
  have h1 : c.lastIn p.U ≤ 1 := csSup_le hne fun r hr => hr.1.2
  have ht : (c.inBlock p.U).trace = c.run '' Icc (c.firstIn p.U) (c.lastIn p.U) := N15_1.trace_part c h0 hlt.le h1
  have hinv : ContinuousOn (InverseOn p.F (closure half)) (closure p.U) := by
    rw [hcl]; exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hS.1.1.2 hi
  have hX : (pieceRead p c).trace = InverseOn p.F (closure half) '' (c.inBlock p.U).trace :=
    N61_3Fin.map_trace (hinv.mono hsub)
  have hspec : ∀ {y : Sph}, y ∈ closure p.U → InverseOn p.F (closure half) y ∈ closure half ∧
      p.F (InverseOn p.F (closure half) y) = y := fun hy => N14_1.inverseOn_spec (by rw [← hcl]; exact hy)
  rw [hX]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [(hspec (hsub hy)).2]
    rw [ht] at hy
    obtain ⟨r, -, rfl⟩ := hy
    exact N9_8.run_mem_trace c r
  · rintro ⟨r, hr, e⟩
    have hU : p.F z ∈ p.U := hS.1.1.1.2.2.1.mapsTo hz
    have hr' : r ∈ c.inRegion p.U := ⟨hr, by rw [e]; exact hU⟩
    refine ⟨p.F z, by rw [ht]; exact ⟨r, ⟨csInf_le hbd.1 hr', le_csSup hbd.2 hr'⟩, e⟩, ?_⟩
    obtain ⟨k1, k2⟩ := hspec (subset_closure hU)
    exact hi k1 (subset_closure hz) k2

/-- Clause 3. -/
theorem inner (h : WallShape c) (hp : IsPiece half (wall c) p) (hU : U ⊆ p.U) :
    IsComp (half \ c.trace) U ↔ IsComp (half \ (pieceRead p c).trace) (half ∩ p.F ⁻¹' U) := by
  have hi := piece_inj h hp
  have hS : StripChart p.F p.U _ _ := ⟨(hp.2 .left).1, hi⟩
  have hb : BijOn p.F half p.U := hS.1.1.1.2.2.1
  have hcl := (N38_1Fin.frontier_strip hS).2.1
  let g : SphereMap := InverseOn p.F (closure half)
  have hgF : ∀ x ∈ half, g (p.F x) = x := fun x hx => by
    obtain ⟨k1, k2⟩ := N14_1.inverseOn_spec (f := p.F) (K := closure half) ⟨x, subset_closure hx, rfl⟩
    exact hi k1 (subset_closure hx) k2
  have hFg : ∀ y ∈ p.U, g y ∈ half ∧ p.F (g y) = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
    rw [hgF x hx]; exact ⟨hx, rfl⟩
  have hinv : ContinuousOn g p.U := by
    refine ContinuousOn.mono ?_ (subset_closure (s := p.U))
    rw [hcl]; exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hS.1.1.2 hi
  have hF : ContinuousOn p.F (half \ (pieceRead p c).trace) := hS.1.1.1.2.2.2.1.mono sdiff_subset
  have m1 : MapsTo p.F (half \ (pieceRead p c).trace) (p.U \ c.trace) := fun x hx =>
    ⟨hb.mapsTo hx.1, fun hn => hx.2 ((read_trace h hp hx.1).2 hn)⟩
  have m2 : MapsTo g (p.U \ c.trace) (half \ (pieceRead p c).trace) := fun y hy =>
    ⟨(hFg y hy.1).1, fun hn => hy.2 ((hFg y hy.1).2 ▸ (read_trace h hp (hFg y hy.1).1).1 hn)⟩
  have hsub : p.U \ c.trace ⊆ half \ c.trace := by
    refine sdiff_subset_sdiff_left ?_
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  -- components inside the piece
  have hin : ∀ q ∈ p.U \ c.trace, connectedComponentIn (half \ c.trace) q = connectedComponentIn (p.U \ c.trace) q := fun q hq => by
    refine comp_sub hsub ⟨q, hsub hq, rfl⟩ (mem_connectedComponentIn (hsub hq)) fun r hr => ⟨?_, (connectedComponentIn_subset _ _ hr).2⟩
    obtain ⟨z, -, e⟩ := hp.1
    have h2 := hq.1
    rw [e] at h2 ⊢
    rw [connectedComponentIn_eq h2]
    exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right (walls_sub h)) hr
  have himg : p.F '' (half ∩ p.F ⁻¹' U) = U := by
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) fun y hy => ?_
    obtain ⟨k1, k2⟩ := hFg y (hU hy)
    exact ⟨g y, ⟨k1, by show p.F (g y) ∈ U; rw [k2]; exact hy⟩, k2⟩
  have himg' : g '' U = half ∩ p.F ⁻¹' U := by
    refine Subset.antisymm ?_ fun x hx => ⟨p.F x, hx.2, hgF x hx.1⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k1, k2⟩ := hFg y (hU hy)
    exact ⟨k1, by show p.F (g y) ∈ U; rw [k2]; exact hy⟩
  constructor
  · rintro ⟨q, hq, e⟩
    have hq' : q ∈ p.U \ c.trace := ⟨hU (e ▸ mem_connectedComponentIn hq), hq.2⟩
    refine ⟨g q, m2 hq', ?_⟩
    rw [← himg', e, hin q hq']
    exact comp_move (hinv.mono sdiff_subset) hF m2 m1 (fun y hy => (hFg y hy.1).2) (fun x hx => hgF x hx.1) hq'
  · rintro ⟨x, hx, e⟩
    refine ⟨p.F x, hsub (m1 hx), ?_⟩
    rw [hin _ (m1 hx), ← himg, e]
    exact comp_move hF (hinv.mono sdiff_subset) m1 m2 (fun x hx => hgF x hx.1) (fun y hy => (hFg y hy.1).2) hx

end MoT.S28C3
