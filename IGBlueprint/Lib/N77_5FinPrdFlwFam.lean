import IGBlueprint.Lib.N77_5FinPrdFlwGlu
import IGBlueprint.Lib.N77_5FinPrdFlwSht
import IGBlueprint.Lib.N77_1FinPairGeo

/-!
# 77.5, the law given the first path: the pocket lenses on the second path

`Inn a α`, `Out a β`: the scaled lenses with both walls before `α`, after `β`. Their pieces of the lift of the second path fill the
part before the big lens, and the part after it (`fam_inner`, `fam_outer`), in the order of the walls on the first path (`ord_iff`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N77_1Fin.Lin (idx)
open IGBlueprint.Lib.N77_5Second (Span exists_span between_span triple_of arc_mid mem_span line_translate openTrace_closure span_disjoint
  wall_disjoint precedes_span exists_param inner_interval packed_openEmbedding)

local notation "𝕀" => unitInterval

variable {a b : Passage} {A D X Y : Curve} {L i j k : Lens} {α β s t s' t' p q u v u' v' x y : ℝ}

theorem crosses_of (h : orderedLifts a b (X, Y)) (hk : k.incident a (a.translate 1)) : k.crosses b.packedLine :=
  (triple_of h).2.2.2.2.2.2.2.1 k hk

theorem wall_room (hk : k.incident a (a.translate 1)) : (a.packedLine.between k.entry k.exit).openTrace ⊆ closure k.room := by
  rw [hk.2.2.2.2.1]; exact openTrace_closure hk.1 _

theorem dom_iff (h : orderedLifts a b (X, Y)) (hi : i.incident a (a.translate 1)) (si : i.scaled) (hj : j.incident a (a.translate 1))
    (sj : j.scaled) : idx i = idx j ↔ i.dom = j.dom := by
  refine ⟨fun e => (N77_1Fin.idx_dom (N77_2Fin.core_of_ordered h) hi si hj sj e).1, fun e => ?_⟩
  unfold idx Lens.physical; rw [e]

/-- **The order of two lenses is the same on both paths.** -/
theorem ord_iff (h : orderedLifts a b (X, Y)) (hi : i.incident a (a.translate 1)) (hj : j.incident a (a.translate 1)) (hne : i.dom ≠ j.dom)
    (Si : Span i a s t) (Sj : Span j a s' t') (Ti : Span i b u v) (Tj : Span j b u' v') : t ≤ s' ↔ v ≤ u' := by
  obtain ⟨T, hab, hp⟩ := triple_of h
  have ord := hp.2.2.2.2.2.2
  constructor
  · intro h1
    exact (precedes_span h.2.1.1 Ti Tj).1 (ord i j hi hj ((precedes_span h.1.1 Si Sj).2 h1)).2
  · intro h1
    rcases wall_disjoint T hab hi hj (fun e => hne (TopologicalSpace.Opens.ext e)) a (.inl rfl) Si Sj (wall_room hi) (wall_room hj)
      (crosses_of h hi) (crosses_of h hj) with h2 | h2
    · exact h2
    · have h3 := (precedes_span h.2.1.1 Tj Ti).1 (ord j i hj hi ((precedes_span h.1.1 Sj Si).2 h2)).2
      linarith [Ti.lt, Tj.lt]

/-- **Every parameter interval of the second path meets the inside of a lens.** -/
theorem spot (h : orderedLifts a b (X, Y)) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ z ∈ Ioo x y, ∃ k₀ : Lens, (k₀.incident a (a.translate 1) ∧ k₀.scaled) ∧
      ∀ k : Lens, k.incident a (a.translate 1) → k.dom = k₀.dom → ∀ u v, Span k b u v → z ∈ Ioo u v := by
  obtain ⟨T, hab, hp⟩ := triple_of h
  obtain ⟨r, r', hr, hrr, hr', h1, h2⟩ := inner_interval hx hxy hy
  obtain ⟨z, hz, hg⟩ := exists_param T hr hrr hr'
  have hzI : z ∈ Ioo (0 : ℝ) 1 := ⟨hr.trans_le hz.1, hz.2.trans_lt hr'⟩
  have hg' : b.pos (lt z) ∈ a.gapRegion (a.translate 1) := hg
  obtain ⟨k₀, hk₀, hd⟩ := (N77_1Fin.clauses h).1 _ ⟨_, hg', rfl⟩
  refine ⟨z, ⟨h1.trans_le hz.1, hz.2.trans_lt h2⟩, k₀, hk₀, fun k hk e u v S => ?_⟩
  have hroom : pt (lineArc b.pos z) ∈ k.room := by
    rw [arc_mid hzI]
    refine mem_image_of_mem _ ?_
    rw [e, hd]
    exact mem_connectedComponentIn hg'
  have ho : IsOpen k.room := packed_openEmbedding.isOpenMap _ k.dom.isOpen
  have hc : ContinuousWithinAt (fun w => pt (lineArc b.pos w)) (Icc 0 1) z :=
    (OnePoint.continuous_coe.comp_continuousOn (N29_5Fin.lineArc_continuousOn (pl' h.2.1.1))) z (Ioo_subset_Icc_self hzI)
  have h3 : ∀ᶠ w in 𝓝 z, w ∈ Icc u v := by
    filter_upwards [hc.continuousAt (Icc_mem_nhds hzI.1 hzI.2) (ho.mem_nhds hroom), Icc_mem_nhds hzI.1 hzI.2] with w hw hwI
    exact mem_span h.2.1.1 S (crosses_of h hk) hwI (subset_closure hw)
  have h5 : z ∈ interior (Icc u v) := mem_interior_iff_mem_nhds.2 h3
  rwa [interior_Icc] at h5

/-- The scaled lenses with both walls before `α`. -/
def Inn (a : Passage) (α : ℝ) : Set Lens :=
  {k | (k.incident a (a.translate 1) ∧ k.scaled) ∧ ∃ s t s' t', Walls a k s t s' t' ∧ t < α ∧ t' < α}

/-- The scaled lenses with both walls after `β`. -/
def Out (a : Passage) (β : ℝ) : Set Lens :=
  {k | (k.incident a (a.translate 1) ∧ k.scaled) ∧ ∃ s t s' t', Walls a k s t s' t' ∧ β < s ∧ β < s'}

/-- The pair of lifts with the big lens and its places on the two paths. -/
structure Cfg (A D X Y : Curve) (a b : Passage) (L : Lens) (α β s t s' t' p q : ℝ) : Prop where
  ord : orderedLifts a b (X, Y)
  win : Win A D X a α β
  inc : L.incident a (a.translate 1)
  tip : A.finish ∈ closure (pt '' L.physical)
  walls : Walls a L s t s' t'
  span : Span L b p q

theorem Cfg.big (c : Cfg A D X Y a b L α β s t s' t' p q) : (s < α ∧ β < t) ∧ s' < α ∧ β < t' := big_spans c.win c.ord c.inc c.tip c.walls

theorem Cfg.inn (c : Cfg A D X Y a b L α β s t s' t' p q) (hk : k ∈ Inn a α) (S : Span k b u v) : k.dom ≠ L.dom ∧ v ≤ p := by
  obtain ⟨⟨hi, -⟩, u₁, v₁, u₂, v₂, w, h1, -⟩ := hk
  have hne : k.dom ≠ L.dom := fun e => by
    have h2 : A.finish ∈ closure (pt '' k.physical) := by unfold Lens.physical; rw [e]; exact c.tip
    exact lt_irrefl _ (h1.trans (c.win.lt.trans (big_spans c.win c.ord hi h2 w).1.2))
  refine ⟨hne, (ord_iff c.ord hi c.inc hne w.one c.walls.one S c.span).1 ?_⟩
  rcases rest_spans c.win c.ord c.inc hi hne c.walls c.big w with ⟨h2, -⟩ | ⟨-, h2, -⟩
  · exact h2
  · exact absurd (w.one.lt.trans (h1.trans c.win.lt)) (not_lt.2 h2.le)

theorem Cfg.out (c : Cfg A D X Y a b L α β s t s' t' p q) (hk : k ∈ Out a β) (S : Span k b u v) : k.dom ≠ L.dom ∧ q ≤ u := by
  obtain ⟨⟨hi, -⟩, u₁, v₁, u₂, v₂, w, h1, -⟩ := hk
  have hne : k.dom ≠ L.dom := fun e => by
    have h2 : A.finish ∈ closure (pt '' k.physical) := by unfold Lens.physical; rw [e]; exact c.tip
    exact lt_irrefl _ (h1.trans ((big_spans c.win c.ord hi h2 w).1.1.trans c.win.lt))
  refine ⟨hne, (ord_iff c.ord c.inc hi (Ne.symm hne) c.walls.one w.one c.span S).1 ?_⟩
  rcases rest_spans c.win c.ord c.inc hi hne c.walls c.big w with ⟨-, h2, -⟩ | ⟨h2, -⟩
  · exact absurd (h1.trans w.one.lt) (not_lt.2 (h2.trans c.win.lt).le)
  · exact h2

/-- Two lenses with different indices are apart on the second path. -/
theorem apart (h : orderedLifts a b (X, Y)) (hi : i.incident a (a.translate 1)) (si : i.scaled) (hj : j.incident a (a.translate 1))
    (sj : j.scaled) (hij : idx i ≠ idx j) (Ti : Span i b u v) (Tj : Span j b u' v') : v ≤ u' ∨ v' ≤ u := by
  have hne : i.dom ≠ j.dom := fun e => hij ((dom_iff h hi si hj sj).2 e)
  obtain ⟨T, hab, -⟩ := triple_of h
  obtain ⟨m, n, Si⟩ := exists_span hi.1 h.1.1 hi.2.2.1
  obtain ⟨m', n', Sj⟩ := exists_span hj.1 h.1.1 hj.2.2.1
  exact (wall_disjoint T hab hi hj (fun e => hne (TopologicalSpace.Opens.ext e)) a (.inl rfl) Si Sj (wall_room hi) (wall_room hj)
    (crosses_of h hi) (crosses_of h hj)).imp (ord_iff h hi hj hne Si Sj Ti Tj).1 (ord_iff h hj hi hne.symm Sj Si Tj Ti).1

theorem fam_inner (c : Cfg A D X Y a b L α β s t s' t' p q) {f g : Lens → ℝ} (hS : ∀ k ∈ Inn a α, Span k b (f k) (g k)) :
    Fam (Inn a α) f g 0 p where
  low k hk := (hS k hk).s0.1
  lt k hk := (hS k hk).lt
  high k hk := (c.inn hk (hS k hk)).2
  disj i hi j hj hij := apart c.ord hi.1.1 hi.1.2 hj.1.1 hj.1.2 hij (hS i hi) (hS j hj)
  dense x y hx hxy hy := by
    obtain ⟨z, hz, k₀, hk₀, hk⟩ := spot c.ord hx hxy (hy.trans c.span.s0.2)
    refine ⟨z, hz, k₀, ?_, fun k hk' e => hk k hk'.1.1 ((dom_iff c.ord hk'.1.1 hk'.1.2 hk₀.1 hk₀.2).1 e) _ _ (hS k hk')⟩
    have hzp : z < p := hz.2.trans_le hy
    have hne : k₀.dom ≠ L.dom := fun e => not_lt.2 (hk L c.inc e.symm _ _ c.span).1.le hzp
    obtain ⟨u₁, v₁, u₂, v₂, w⟩ := walls_exist c.ord.1.1 hk₀.1
    refine ⟨hk₀, u₁, v₁, u₂, v₂, w, ?_⟩
    rcases rest_spans c.win c.ord c.inc hk₀.1 hne c.walls c.big w with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact h2
    · exfalso
      obtain ⟨u, v, S⟩ := exists_span hk₀.1.1 c.ord.2.1.1 (crosses_of c.ord hk₀.1).1
      have h3 := (ord_iff c.ord c.inc hk₀.1 hne.symm c.walls.one w.one c.span S).1 h2
      have h4 := hk k₀ hk₀.1 rfl _ _ S
      linarith [h4.1, c.span.lt]

theorem fam_outer (c : Cfg A D X Y a b L α β s t s' t' p q) {f g : Lens → ℝ} (hS : ∀ k ∈ Out a β, Span k b (f k) (g k)) :
    Fam (Out a β) f g q 1 where
  low k hk := (c.out hk (hS k hk)).2
  lt k hk := (hS k hk).lt
  high k hk := (hS k hk).t1.2
  disj i hi j hj hij := apart c.ord hi.1.1 hi.1.2 hj.1.1 hj.1.2 hij (hS i hi) (hS j hj)
  dense x y hx hxy hy := by
    obtain ⟨z, hz, k₀, hk₀, hk⟩ := spot c.ord (c.span.t1.1.trans hx) hxy hy
    refine ⟨z, hz, k₀, ?_, fun k hk' e => hk k hk'.1.1 ((dom_iff c.ord hk'.1.1 hk'.1.2 hk₀.1 hk₀.2).1 e) _ _ (hS k hk')⟩
    have hzq : q < z := hx.trans_lt hz.1
    have hne : k₀.dom ≠ L.dom := fun e => not_lt.2 (hk L c.inc e.symm _ _ c.span).2.le hzq
    obtain ⟨u₁, v₁, u₂, v₂, w⟩ := walls_exist c.ord.1.1 hk₀.1
    refine ⟨hk₀, u₁, v₁, u₂, v₂, w, ?_⟩
    rcases rest_spans c.win c.ord c.inc hk₀.1 hne c.walls c.big w with ⟨h2, -⟩ | ⟨-, h2⟩
    · exfalso
      obtain ⟨u, v, S⟩ := exists_span hk₀.1.1 c.ord.2.1.1 (crosses_of c.ord hk₀.1).1
      have h3 := (ord_iff c.ord hk₀.1 c.inc hne w.one c.walls.one S c.span).1 h2
      have h4 := hk k₀ hk₀.1 rfl _ _ S
      linarith [h4.2, c.span.lt]
    · exact h2

end IGBlueprint.Lib.N77_5FinPrd.Flw
