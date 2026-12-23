import IGBlueprint.Lib.N77_5FinPrdFlwGst
import IGBlueprint.Lib.N77_5FinPrdFlwAsm

/-!
# 77.5, the law given the first path: end

`inn_eq`, `out_eq`: after the shift the lenses before (after) the tips are the same for the two first paths. `glueStep`, and the end
result `firstLaw : FirstLaw`.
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

variable {a b a' b' : Passage} {A D X Y X' Y' : Curve} {k : Lens} {α β α' β' : ℝ} {κ : ℝ → ℝ}

theorem side_inn (W : Win A D X a α β) : ∀ x ∈ 𝕀, ∀ y ∈ 𝕀, lineArc a.pos x = lineArc (a.translate 1).pos y → (x ∈ Icc 0 α ↔ y ∈ Icc 0 α) := by
  intro x hx y hy e
  rcases W.side hx hy (congrArg pt e) with h | h
  · exact ⟨fun _ => ⟨hy.1, h.2.le⟩, fun _ => ⟨hx.1, h.1.le⟩⟩
  · exact ⟨fun h1 => absurd (W.lt.trans h.1) (not_lt.2 h1.2), fun h1 => absurd (W.lt.trans h.2) (not_lt.2 h1.2)⟩

theorem side_out (W : Win A D X a α β) : ∀ x ∈ 𝕀, ∀ y ∈ 𝕀, lineArc a.pos x = lineArc (a.translate 1).pos y → (x ∈ Icc β 1 ↔ y ∈ Icc β 1) := by
  intro x hx y hy e
  rcases W.side hx hy (congrArg pt e) with h | h
  · exact ⟨fun h1 => absurd (h.1.trans W.lt) (not_lt.2 h1.1), fun h1 => absurd (h.2.trans W.lt) (not_lt.2 h1.1)⟩
  · exact ⟨fun _ => ⟨h.2.le, hy.2⟩, fun _ => ⟨h.1.le, hx.2⟩⟩

/-- A lens before the tip moves to the other path. -/
theorem inn_move (h : orderedLifts a b (X, Y)) (h' : orderedLifts a' b' (X', Y')) (W : Win A D X a α β) (W' : Win A D X' a' α' β')
    (S : Same a a' κ 0 α 0 α') (hk : k ∈ Inn a α) (hp : IsComp (Slit a'.pos) k.physical) :
    k ∈ Inn a' α' ∧ ∃ s t s' t', Walls a k s t s' t' ∧ (s ∈ Icc 0 α ∧ t ∈ Icc 0 α) ∧ Walls a' k (κ s) (κ t) (κ s') (κ t') := by
  obtain ⟨⟨hi, hs⟩, s, t, s', t', w, h1, h2⟩ := hk
  have ms : s ∈ Icc 0 α := ⟨w.one.s0.1, (w.one.lt.trans h1).le⟩
  have mt : t ∈ Icc 0 α := ⟨w.one.t1.1, h1.le⟩
  have ms' : s' ∈ Icc 0 α := ⟨w.two.s0.1, (w.two.lt.trans h2).le⟩
  have mt' : t' ∈ Icc 0 α := ⟨w.two.t1.1, h2.le⟩
  have mα : α ∈ Icc 0 α := ⟨W.hα.1.le, le_rfl⟩
  obtain ⟨i, x⟩ := move_lens h h' S le_rfl W.hα.2.le le_rfl W'.hα.2.le (side_inn W') hi w ms mt ms' mt' hp
  exact ⟨⟨⟨i, hs⟩, _, _, _, _, x, S.last ▸ S.mono mt mα h1, S.last ▸ S.mono mt' mα h2⟩, s, t, s', t', w, ⟨ms, mt⟩, x⟩

/-- A lens after the tip moves to the other path. -/
theorem out_move (h : orderedLifts a b (X, Y)) (h' : orderedLifts a' b' (X', Y')) (W : Win A D X a α β) (W' : Win A D X' a' α' β')
    (S : Same a a' κ β 1 β' 1) (hk : k ∈ Out a β) (hp : IsComp (Slit a'.pos) k.physical) :
    k ∈ Out a' β' ∧ ∃ s t s' t', Walls a k s t s' t' ∧ (s ∈ Icc β 1 ∧ t ∈ Icc β 1) ∧ Walls a' k (κ s) (κ t) (κ s') (κ t') := by
  obtain ⟨⟨hi, hs⟩, s, t, s', t', w, h1, h2⟩ := hk
  have ms : s ∈ Icc β 1 := ⟨h1.le, w.one.s0.2⟩
  have mt : t ∈ Icc β 1 := ⟨(h1.trans w.one.lt).le, w.one.t1.2⟩
  have ms' : s' ∈ Icc β 1 := ⟨h2.le, w.two.s0.2⟩
  have mt' : t' ∈ Icc β 1 := ⟨(h2.trans w.two.lt).le, w.two.t1.2⟩
  have mβ : β ∈ Icc β 1 := ⟨le_rfl, W.hβ.2.le⟩
  obtain ⟨i, x⟩ := move_lens h h' S W.hβ.1.le le_rfl W'.hβ.1.le le_rfl (side_out W') hi w ms mt ms' mt' hp
  exact ⟨⟨⟨i, hs⟩, _, _, _, _, x, S.first ▸ S.mono mβ ms h1, S.first ▸ S.mono mβ ms' h2⟩, s, t, s', t', w, ⟨ms, mt⟩, x⟩

/-- **5. Glue.** -/
theorem glueStep : GlueStep := by
  intro A D X X' Y Y' l l' hd hh hh' hl hl' hn hn' hT
  obtain ⟨e0, e1⟩ := endStep A D X X' l l' hd hh hh' hl hl'
  obtain ⟨p, q, T, tp, tq, r1, r2⟩ := big_cut hd hh hl hn
  obtain ⟨p', q', T', tp', tq', r1', r2'⟩ := big_cut hd hh' hl' hn'
  have h := hn.1
  have h' := hn'.1
  obtain ⟨-, j₁, Y₁, hk₁⟩ := id hh
  obtain ⟨-, j₂, Y₂, hk₂⟩ := id hh'
  obtain ⟨α, β, W⟩ := win_exists hd hh h.1
  obtain ⟨α', β', W'⟩ := win_exists hd hh' h'.1
  rw [(cut_curve h.2.1 T.s0 T.t1 T.lt.le tp tq r1 r2).2, (cut_curve h'.2.1 T'.s0 T'.t1 T'.lt.le tp' tq' r1' r2').2]
  obtain ⟨s, t, s', t', w⟩ := walls_exist h.1.1 hl.1
  obtain ⟨u, v, u', v', w'⟩ := walls_exist h'.1.1 hl'.1
  have c' : Cfg A D X' Y' _ _ l' α' β' u v u' v' p' q' := ⟨h', W', hl'.1, hl'.2, w', T'⟩
  have cn : ∀ n : ℤ, Cfg A D X Y ((heldLift X).translate n) ((relativeLift (heldLift X) Y).translate n) (N36_2Fin.dl l n) α β s t s' t' p q := fun n =>
    ⟨shift_ordered h n, W.deck n, (shift_inc h.1.1 hl.1 n).2, by rw [N36_2Fin.physical_dl]; exact hl.2, w.shift n, span_shift rfl T⟩
  have back : ∀ n : ℤ, ∀ k : Lens, k.incident (heldLift X') ((heldLift X').translate 1) → k.dom ≠ l'.dom →
      IsComp (Slit ((heldLift X).translate n).pos) k.physical := fun n k hk hne => by
    rw [slit_same (cn n).ord.1 h.1]; exact (phys_other hd hh' hh hl' hk hne).2
  have trav : ∀ n : ℤ, ∀ k : Lens, k.incident ((heldLift X).translate n) (((heldLift X).translate n).translate 1) → k.scaled →
      k.dom ≠ (N36_2Fin.dl l n).dom → k.incident (heldLift X') ((heldLift X').translate 1) →
      k.traversal ((relativeLift (heldLift X) Y).translate n).packedLine = k.traversal (relativeLift (heldLift X') Y').packedLine :=
    fun n k hk hs hne hk' => by
      obtain ⟨-, k₀, hh0, hp, e⟩ := pocket_facts hd hh hh' hl h n hk hs hne
      rw [← e, hT _ ⟨k₀, hh0, hp⟩]
      exact N77_1Fin.trav_lens ((N77_1Fin.ordered_iff _).2 ⟨_, _, h'⟩) (⟨⟨hk', hs⟩, rfl⟩ : N77_1Fin.Has X' (idx k) k)
  refine Prod.ext ?_ ?_
  · -- before the big lens
    obtain ⟨n, κ, S⟩ := inner_same W W' hk₁.1 hk₂.1
    have c := cn n
    have ne1 : ∀ k ∈ Inn ((heldLift X).translate n) α, k.dom ≠ (N36_2Fin.dl l n).dom := fun k hk => by
      obtain ⟨x, y, H⟩ := exists_span hk.1.1.1 c.ord.2.1.1 (crosses_of c.ord hk.1.1).1
      exact (c.inn hk H).1
    have ne2 : ∀ k ∈ Inn (heldLift X') α', k.dom ≠ l'.dom := fun k hk => by
      obtain ⟨x, y, H⟩ := exists_span hk.1.1.1 h'.2.1.1 (crosses_of h' hk.1.1).1
      exact (c'.inn hk H).1
    have mv : ∀ k ∈ Inn ((heldLift X).translate n) α, _ := fun k hk =>
      inn_move c.ord h' c.win W' S hk (pocket_facts hd hh hh' hl h n hk.1.1 hk.1.2 (ne1 k hk)).1
    obtain ⟨κ', S'⟩ := S.symm
    have hK : Inn (heldLift X') α' = Inn ((heldLift X).translate n) α := Subset.antisymm
      (fun k hk => (inn_move h' c.ord W' c.win S' hk (back n k hk.1.1 (ne2 k hk))).1) fun k hk => (mv k hk).1
    have hg : gg (relativeLift (heldLift X) Y) p = gg (relativeLift (heldLift X') Y') p' := tp.trans (e0.trans tp'.symm)
    refine (piece_deck _ n le_rfl T.s0.1 T.s0.2).symm.trans
      (side_glue c.ord h' S (K := Inn ((heldLift X).translate n) α) (fun k hk => ⟨hk.1, (mv k hk).1.1.1, (mv k hk).2⟩)
        (fun k hk => trav n k hk.1.1 hk.1.2 (ne1 k hk) (mv k hk).1.1.1) (fun f g hf => fam_inner c hf)
        (fun f g hf => by rw [← hK] at hf ⊢; exact fam_inner c' hf) le_rfl T.s0.1 T.s0.2 le_rfl T'.s0.1 T'.s0.2 ?_ (by rw [gg_zero, gg_zero]))
    rcases gg_type T'.s0 T.s0 hg with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
    · rw [x, y]
    · rw [x, y]
    · exact ⟨fun e => absurd y.1 (by rw [← e]; exact lt_irrefl _), fun e => absurd x.1 (by rw [← e]; exact lt_irrefl _)⟩
  · -- after the big lens
    obtain ⟨n, κ, S⟩ := outer_same W W' hk₁.2.1 hk₂.2.1
    have c := cn n
    have ne1 : ∀ k ∈ Out ((heldLift X).translate n) β, k.dom ≠ (N36_2Fin.dl l n).dom := fun k hk => by
      obtain ⟨x, y, H⟩ := exists_span hk.1.1.1 c.ord.2.1.1 (crosses_of c.ord hk.1.1).1
      exact (c.out hk H).1
    have ne2 : ∀ k ∈ Out (heldLift X') β', k.dom ≠ l'.dom := fun k hk => by
      obtain ⟨x, y, H⟩ := exists_span hk.1.1.1 h'.2.1.1 (crosses_of h' hk.1.1).1
      exact (c'.out hk H).1
    have mv : ∀ k ∈ Out ((heldLift X).translate n) β, _ := fun k hk =>
      out_move c.ord h' c.win W' S hk (pocket_facts hd hh hh' hl h n hk.1.1 hk.1.2 (ne1 k hk)).1
    obtain ⟨κ', S'⟩ := S.symm
    have hK : Out (heldLift X') β' = Out ((heldLift X).translate n) β := Subset.antisymm
      (fun k hk => (out_move h' c.ord W' c.win S' hk (back n k hk.1.1 (ne2 k hk))).1) fun k hk => (mv k hk).1
    have hg : gg (relativeLift (heldLift X) Y) q = gg (relativeLift (heldLift X') Y') q' := tq.trans (e1.trans tq'.symm)
    refine (piece_deck _ n T.t1.1 T.t1.2 le_rfl).symm.trans
      (side_glue c.ord h' S (K := Out ((heldLift X).translate n) β) (fun k hk => ⟨hk.1, (mv k hk).1.1.1, (mv k hk).2⟩)
        (fun k hk => trav n k hk.1.1 hk.1.2 (ne1 k hk) (mv k hk).1.1.1) (fun f g hf => fam_outer c hf)
        (fun f g hf => by rw [← hK] at hf ⊢; exact fam_outer c' hf) T.t1.1 T.t1.2 le_rfl T'.t1.1 T'.t1.2 le_rfl ?_
        (by rw [gg_deck n T.t1]; exact hg))
    rcases gg_type T'.t1 T.t1 hg with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
    · rw [x, y]
    · rw [x, y]
    · exact ⟨fun e => absurd y.2 (by rw [e]; exact lt_irrefl _), fun e => absurd x.2 (by rw [e]; exact lt_irrefl _)⟩

/-- **The law of the second path given the first one.** -/
theorem firstLaw : FirstLaw := firstLaw_of endStep restStep moveStep cutStep glueStep

end IGBlueprint.Lib.N77_5FinPrd.Flw
