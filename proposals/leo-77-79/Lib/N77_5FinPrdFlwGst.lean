import IGBlueprint.Lib.N77_5FinPrdFlwFam
import IGBlueprint.Lib.N77_5FinPrdFlwMvl
import IGBlueprint.Lib.N77_5FinPrdFlwCut

/-!
# 77.5, the law given the first path: `GlueStep`

`pocket_facts`: a lens of `X` which is not the big one is a pocket, its projection is a component for `X'` too, and it carries the piece
of the second path with its index. `side_glue`: when the two second paths have the same pieces in these lenses, their parts before (after)
the big lens are the same curve. `glueStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N77_1Fin.Lin (idx)
open IGBlueprint.Lib.N77_5Second (Span exists_span)

local notation "𝕀" => unitInterval

variable {a b a' b' : Passage} {A D X Y X' Y' : Curve} {l l' k : Lens} {u₀ u₁ v₀ v₁ c₀ c₁ d₀ d₁ : ℝ} {κ : ℝ → ℝ}

theorem shift_back (a : Passage) (n : ℤ) : (a.translate n).translate (-n) = a := by
  have h : deck (-n) ∘ deck n ∘ a.pos = a.pos := by rw [N77_2Fin.deck_comp, neg_add_cancel, deck_zero_comp]
  show { a with pos := deck (-n) ∘ deck n ∘ a.pos } = a
  rw [h]

/-- The pieces do not depend on the sheet. -/
theorem piece_deck (b : Passage) (n : ℤ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) : piece (b.translate n) u v = piece b u v :=
  N1_2.ofFun_congr fun _ hs => gg_deck n (aff_mem hu huv hv hs)

theorem slit_same (h : a.lifts X) (h' : a'.lifts X) : Slit a.pos = Slit a'.pos := by
  ext z; rw [slit_iff h, slit_iff h']

/-- Another lens than the big one is a pocket, and its projection is a component for the other path. -/
theorem phys_other (hd : Disjoint (innerFill A) (outerFill D)) (hh : Held A D X) (hh' : Held A D X') (hl : BigLens A X l) (hk : Inc X k)
    (hne : k.dom ≠ l.dom) : Pocket A D k ∧ IsComp (Slit (heldLift X').pos) k.physical := by
  have hp := (restStep A D X l hd hh hl).2 k hk hne
  obtain ⟨m, ⟨hm, -⟩, e⟩ := moveStep A D X X' k hd hh hh' hk hp
  obtain ⟨-, j, Y, hY⟩ := hh'
  exact ⟨hp, e ▸ phys_comp hY.2.2.2.2.2.2.2 hm⟩

/-- **What is known of a pocket lens on a shifted sheet.** -/
theorem pocket_facts (hd : Disjoint (innerFill A) (outerFill D)) (hh : Held A D X) (hh' : Held A D X') (hl : BigLens A X l)
    (h : orderedLifts (heldLift X) (relativeLift (heldLift X) Y) (X, Y)) (n : ℤ)
    (hk : k.incident ((heldLift X).translate n) (((heldLift X).translate n).translate 1)) (hs : k.scaled)
    (hne : k.dom ≠ (N36_2Fin.dl l n).dom) :
    IsComp (Slit (heldLift X').pos) k.physical ∧ ∃ k₀, N77_1Fin.Has X (idx k) k₀ ∧ Pocket A D k₀ ∧
      N77_1Fin.trav (idx k) (X, Y) = k.traversal ((relativeLift (heldLift X) Y).translate n).packedLine := by
  have h1 := shift_ordered h n
  obtain ⟨hL, hi⟩ := shift_inc h1.1.1 hk (-n)
  rw [shift_back] at hi
  have hph : (N36_2Fin.dl k (-n)).physical = k.physical := N36_2Fin.physical_dl k (-n)
  have hne' : (N36_2Fin.dl k (-n)).dom ≠ l.dom := by
    intro e
    refine hne (TopologicalSpace.Opens.ext ?_)
    show points k.dom = deck n '' points l.dom
    have e' : deck (-n) '' points k.dom = points l.dom := congrArg points e
    rw [← e', image_image]
    have : ∀ z : ℂ, deck n (deck (-n) z) = z := fun z => by simp [deck]
    simp only [this, image_id']
  obtain ⟨p1, p2⟩ := phys_other hd hh hh' hl hi hne'
  have hid : idx (N36_2Fin.dl k (-n)) = idx k := by unfold idx; rw [hph]
  have hhas : N77_1Fin.Has X (idx k) (N36_2Fin.dl k (-n)) := ⟨⟨hi, N36_2Fin.scaled_dl.2 hs⟩, hid⟩
  refine ⟨hph ▸ p2, _, hhas, p1, ?_⟩
  refine (N77_1Fin.trav_lens ((N77_1Fin.ordered_iff _).2 ⟨_, _, h⟩) hhas).trans ?_
  have := N77_2Fin.trav_dl hk.1 hL (pl' h1.2.1.1) (crosses_of h1 hk) (-n)
  rwa [shift_back] at this

/-- **Two second paths with the same pieces in the lenses of a side have the same part there.** -/
theorem side_glue (h : orderedLifts a b (X, Y)) (h' : orderedLifts a' b' (X', Y')) (S : Same a a' κ u₀ u₁ v₀ v₁) {K : Set Lens}
    (hK : ∀ k ∈ K, (k.incident a (a.translate 1) ∧ k.scaled) ∧ k.incident a' (a'.translate 1) ∧
      ∃ s t s' t', Walls a k s t s' t' ∧ (s ∈ Icc u₀ u₁ ∧ t ∈ Icc u₀ u₁) ∧ Walls a' k (κ s) (κ t) (κ s') (κ t'))
    (hT : ∀ k ∈ K, k.traversal b.packedLine = k.traversal b'.packedLine)
    (F : ∀ f g : Lens → ℝ, (∀ k ∈ K, Span k b (f k) (g k)) → Fam K f g c₀ c₁)
    (F' : ∀ f g : Lens → ℝ, (∀ k ∈ K, Span k b' (f k) (g k)) → Fam K f g d₀ d₁)
    (h0 : 0 ≤ c₀) (h01 : c₀ ≤ c₁) (h1 : c₁ ≤ 1) (k0 : 0 ≤ d₀) (k01 : d₀ ≤ d₁) (k1 : d₁ ≤ 1) (hz : c₀ = c₁ ↔ d₀ = d₁)
    (he : gg b c₀ = gg b' d₀) : piece b c₀ c₁ = piece b' d₀ d₁ := by
  rcases h01.eq_or_lt with e | h01
  · have e' := hz.1 e
    subst e; subst e'
    refine N1_2.ofFun_congr fun s _ => ?_
    rw [sub_self, zero_mul, add_zero, sub_self, zero_mul, add_zero]; exact he
  have k01 : d₀ < d₁ := k01.lt_of_ne fun e => h01.ne (hz.2 e)
  have hs1 : ∀ k, ∃ u v, k ∈ K → Span k b u v := fun k => by
    by_cases hk : k ∈ K
    · obtain ⟨u, v, H⟩ := exists_span (hK k hk).1.1.1 h.2.1.1 (crosses_of h (hK k hk).1.1).1
      exact ⟨u, v, fun _ => H⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  have hs2 : ∀ k, ∃ u v, k ∈ K → Span k b' u v := fun k => by
    by_cases hk : k ∈ K
    · obtain ⟨u, v, H⟩ := exists_span (hK k hk).2.1.1 h'.2.1.1 (crosses_of h' (hK k hk).2.1).1
      exact ⟨u, v, fun _ => H⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose f g hfg using hs1
  choose f' g' hfg' using hs2
  refine glue_pieces h.2.1 h'.2.1 h0 h01 h1 k0 k01 k1 (F f g hfg) (F' f' g' hfg') (fun i hi j hj hij => ?_) fun k hk => ?_
  · obtain ⟨⟨i1, i2⟩, i3, s, t, s', t', w, ⟨m1, m2⟩, w'⟩ := hK i hi
    obtain ⟨⟨j1, j2⟩, j3, u, v, u', v', x, ⟨n1, n2⟩, x'⟩ := hK j hj
    have hne : i.dom ≠ j.dom := fun e => hij ((dom_iff h i1 i2 j1 j2).2 e)
    rw [← ord_iff h i1 j1 hne w.one x.one (hfg i hi) (hfg j hj), ← ord_iff h' i3 j3 hne w'.one x'.one (hfg' i hi) (hfg' j hj),
      S.mono.le_iff_le m2 n1]
  · obtain ⟨⟨i1, i2⟩, i3, -⟩ := hK k hk
    exact (piece_map h.2.1.1 i1.1 (crosses_of h i1) (hfg k hk)).symm.trans
      ((congrArg (fun c : Curve => c.map (lensMap k)) (hT k hk)).trans (piece_map h'.2.1.1 i3.1 (crosses_of h' i3) (hfg' k hk)))

end IGBlueprint.Lib.N77_5FinPrd.Flw
