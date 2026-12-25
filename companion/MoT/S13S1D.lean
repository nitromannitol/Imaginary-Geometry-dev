import MoT.S13C0D
import MoT.Sk13Def

/-!
# 13.S1, part D: from one bead to the chain

`Nested K A A'` collects what one bead must give: every piece between the walls `A` lies in one piece `P` between the walls `K`; read in the chart of
`P` it is a piece between the walls `A' P`; every such piece occurs; and the order is "first `P`, then the inner wall".
`nested_chain`: then the list `d` of the walls `A` is the cut of `inner e r j'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped Classical

namespace MoT.S13S1

open MoT.Anc MoT.Sk13 MoT.S13C0

structure Nested (K A : Side → Curve) (A' : Piece → Side → Curve) : Prop where
  inside : ∀ p, IsPiece half A p → ∃ P, IsPiece half K P ∧ p.U ⊆ P.U
  inj : ∀ P, IsPiece half K P → InjOn P.F (closure half)
  up : ∀ P p', IsPiece half K P → IsPiece half (A' P) p' → ∃ p, IsPiece half A p ∧ p.U = P.F '' p'.U
  down : ∀ P, IsPiece half K P → ∃ D : Piece → Piece,
    (∀ p, IsPiece half A p → p.U ⊆ P.U → IsPiece half (A' P) (D p) ∧ P.F '' (D p).U = p.U ∧ EqOn p.F (P.F ∘ (D p).F) (closure half)) ∧
    ∀ p p', IsPiece half A p → IsPiece half A p' → p.U ⊆ P.U → p'.U ⊆ P.U → ((D p).a .left < (D p').a .left ↔ p.a .left < p'.a .left)
  order : ∀ P Q p r, IsPiece half K P → IsPiece half K Q → IsPiece half A p → IsPiece half A r → p.U ⊆ P.U → r.U ⊆ Q.U → P.U ≠ Q.U →
    (p.a .left < r.a .left ↔ P.a .left < Q.a .left)

theorem sub_half {A : Side → Curve} {p : Piece} (hp : IsPiece half A p) : p.U ⊆ half := by
  obtain ⟨z, -, e⟩ := hp.1; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

/-- Two pieces of one sector which contain a common part have the same domain. -/
theorem dom_unique {A : Side → Curve} {P Q : Piece} {U : Region} (hP : IsPiece half A P) (hQ : IsPiece half A Q) (hU : U.Nonempty)
    (h1 : U ⊆ P.U) (h2 : U ⊆ Q.U) : P.U = Q.U := by
  obtain ⟨z, hz⟩ := hU
  obtain ⟨a, -, ea⟩ := hP.1
  obtain ⟨b, -, eb⟩ := hQ.1
  rw [ea, eb]
  exact (connectedComponentIn_eq (ea ▸ h1 hz)).trans (connectedComponentIn_eq (eb ▸ h2 hz)).symm

theorem piece_nonempty {A : Side → Curve} {P : Piece} (hP : IsPiece half A P) : P.U.Nonempty :=
  (hP.2 .left).1.1.1.2.1.2.nonempty

theorem pole_half : pole ∉ half := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e

theorem conf_piece {A : Side → Curve} {P : Piece} (hP : IsPiece half A P) : Conf (localCoord P.F) hWin hWin := by
  obtain ⟨-, d, b⟩ := chart_fin (hP.2 .left).1 fun h => pole_half (sub_half hP h)
  exact ⟨d, b.injOn, fun z hz => pt_mem.1 (sub_half hP (b.mapsTo hz))⟩

/-- Charts which are composed give fields which are read one after the other. -/
theorem chg_nested (γ : ℝ) {A B C : Side → Curve} {P p q : Piece} (hP : IsPiece half A P) (hq : IsPiece half B q) (_ : IsPiece half C p)
    (h : EqOn p.F (P.F ∘ q.F) (closure half)) (φ : HField) :
    chg γ hWin (localCoord p.F) φ = chg γ hWin (localCoord q.F) (chg γ hWin (localCoord P.F) φ) := by
  rw [chg_comp γ (conf_piece hP) (conf_piece hq)]
  refine chg_congr φ fun z hz => ?_
  obtain ⟨l, -⟩ := chart_fin (hq.2 .left).1 fun h => pole_half (sub_half hq h)
  show value (p.F (pt z)) = value (P.F (pt (localCoord q.F z)))
  rw [← l z hz, h (subset_closure (pt_mem.2 hz))]; rfl

theorem keep_some {n : ℕ} {j : Fin n} {r : RawChain (Dec hWin n)} {i : ℕ} {l : ℝ} {h : HField} {c : Fin 1 → Curve}
    (e : keep j r i = some (l, h, c)) : ∃ cs, r i = some (l, h, cs) ∧ c = fun _ => cs j := by
  rcases hr : r i with _ | ⟨l', h', cs⟩
  · simp [keep, RawChain.map, hr] at e
  · simp only [keep, RawChain.map, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨cs, rfl, rfl⟩

theorem lab_keep {n : ℕ} (j : Fin n) (r : RawChain (Dec hWin n)) (i : ℕ) : lab (keep j r) i = lab r i := by
  rcases hr : r i with _ | ⟨l', h', cs⟩ <;> simp [keep, RawChain.map, lab, hr]

theorem lab_inner {n : ℕ} (e : CutData) (r : RawChain (Dec hWin n)) (j : Fin n) (i : ℕ) : lab (Sk13.inner e r j) i = lab e.out i := by
  rcases hr : e.out i with _ | ⟨l', h'⟩ <;> simp [Sk13.inner, lab, hr]

variable {γ : ℝ} {r : RawChain (Dec hWin 2)} {j j' : Fin 2} {s t : Side} {i : Fin 3} {d e : CutData}

theorem nested_chain
    (hN : ∀ n l h cs, r n = some (l, h, cs) → Nested (walls (sideOf s) fun _ : Fin 1 => cs j) (walls i cs)
      fun P => walls (sideOf t) fun _ : Fin 1 => Piece.branch P (cs j'))
    (hd : d.Of γ half (walls i) r) (he : e.Of γ half (walls (sideOf s)) (keep j r)) :
    ∃ f : CutData, f.Of γ half (walls (sideOf t)) (Sk13.inner e r j') ∧ f.out = d.out ∧
      (∀ m, (d.out m).isSome → e.idx (f.idx m) = d.idx m) ∧
      ∀ m, (d.out m).isSome → EqOn (d.piece m).F ((e.piece (f.idx m)).F ∘ (f.piece m).F) (closure half) := by
  obtain ⟨d1, d2, d3, d4⟩ := hd
  obtain ⟨e1, e2, e3, e4⟩ := he
  -- entries of the two lists
  have od : ∀ m, (d.out m).isSome → ∃ l h cs l', r (d.idx m) = some (l, h, cs) ∧ IsPiece half (walls i cs) (d.piece m) ∧
      d.out m = some (l', chg γ hWin (localCoord (d.piece m).F) h) := fun m hm => by
    obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l, h, cs, h1, h2, rfl⟩ := d1 _ _ _ hg
    exact ⟨l, h, cs, l', h1, h2, hg⟩
  have oe : ∀ n l h cs, (e.out n).isSome → r (e.idx n) = some (l, h, cs) →
      IsPiece half (walls (sideOf s) fun _ : Fin 1 => cs j) (e.piece n) ∧
      Sk13.inner e r j' n = some (lab e.out n, chg γ hWin (localCoord (e.piece n).F) h, fun _ => Piece.branch (e.piece n) (cs j')) := by
    intro n l h cs hn hr
    obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨l2, h2, c, h3, h4, rfl⟩ := e1 _ _ _ hg
    obtain ⟨cs', h5, rfl⟩ := keep_some h3
    rw [hr] at h5
    simp only [Option.some.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl, rfl⟩ := h5
    exact ⟨h4, by simp [Sk13.inner, hg, lab, curveAt, hr]⟩
  have oe' : ∀ n, (e.out n).isSome → ∃ l h cs, r (e.idx n) = some (l, h, cs) := fun n hn => by
    obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨l2, h2, c, h3, -⟩ := e1 _ _ _ hg
    obtain ⟨cs', h5, -⟩ := keep_some h3
    exact ⟨_, _, _, h5⟩
  -- the piece of `e` which contains the piece `m`
  have hex : ∀ m, ∃ n, (d.out m).isSome → (e.out n).isSome ∧ e.idx n = d.idx m ∧ (d.piece m).U ⊆ (e.piece n).U := fun m => by
    by_cases hm : (d.out m).isSome
    · obtain ⟨l, h, cs, l', h1, h2, -⟩ := od m hm
      obtain ⟨P, hP, hU⟩ := (hN _ _ _ _ h1).inside _ h2
      have h3 : keep j r (d.idx m) = some (l, h, fun _ => cs j) := by simp [keep, RawChain.map, h1]
      obtain ⟨n, hn, h4, h5⟩ := e3 _ _ _ _ h3 P hP
      exact ⟨n, fun _ => ⟨hn, h4, h5 ▸ hU⟩⟩
    · exact ⟨0, fun h => (hm h).elim⟩
  choose N hN' using hex
  -- the change of charts in the piece `n` of `e`
  have hD : ∀ n, ∃ D : Piece → Piece, ∀ l h cs, (e.out n).isSome → r (e.idx n) = some (l, h, cs) →
      (∀ p, IsPiece half (walls i cs) p → p.U ⊆ (e.piece n).U →
        IsPiece half (walls (sideOf t) fun _ : Fin 1 => Piece.branch (e.piece n) (cs j')) (D p) ∧ (e.piece n).F '' (D p).U = p.U ∧
          EqOn p.F ((e.piece n).F ∘ (D p).F) (closure half)) ∧
      ∀ p p', IsPiece half (walls i cs) p → IsPiece half (walls i cs) p' → p.U ⊆ (e.piece n).U → p'.U ⊆ (e.piece n).U →
        ((D p).a .left < (D p').a .left ↔ p.a .left < p'.a .left) := fun n => by
    by_cases hn : (e.out n).isSome
    · obtain ⟨l, h, cs, h1⟩ := oe' n hn
      obtain ⟨D, hD⟩ := (hN _ _ _ _ h1).down _ (oe n l h cs hn h1).1
      refine ⟨D, fun l' h' cs' _ h2 => ?_⟩
      rw [h1] at h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact hD
    · exact ⟨id, fun _ _ _ h => (hn h).elim⟩
  choose D hD using hD
  -- everything about one entry
  have all : ∀ m, (d.out m).isSome → ∃ l h cs l', r (d.idx m) = some (l, h, cs) ∧ (e.out (N m)).isSome ∧ e.idx (N m) = d.idx m ∧
      IsPiece half (walls i cs) (d.piece m) ∧ (d.piece m).U ⊆ (e.piece (N m)).U ∧ d.out m = some (l', chg γ hWin (localCoord (d.piece m).F) h) ∧
      IsPiece half (walls (sideOf s) fun _ : Fin 1 => cs j) (e.piece (N m)) ∧
      Sk13.inner e r j' (N m) = some (lab e.out (N m), chg γ hWin (localCoord (e.piece (N m)).F) h, fun _ => Piece.branch (e.piece (N m)) (cs j')) ∧
      IsPiece half (walls (sideOf t) fun _ : Fin 1 => Piece.branch (e.piece (N m)) (cs j')) (D (N m) (d.piece m)) ∧
      (e.piece (N m)).F '' (D (N m) (d.piece m)).U = (d.piece m).U ∧
      EqOn (d.piece m).F ((e.piece (N m)).F ∘ (D (N m) (d.piece m)).F) (closure half) := fun m hm => by
    obtain ⟨l, h, cs, l', h1, h2, h3⟩ := od m hm
    obtain ⟨h4, h5, h6⟩ := hN' m hm
    obtain ⟨h7, h8⟩ := oe (N m) l h cs h4 (h5 ▸ h1)
    obtain ⟨h9, h10, h11⟩ := (hD (N m) l h cs h4 (h5 ▸ h1)).1 _ h2 h6
    exact ⟨l, h, cs, l', h1, h4, h5, h2, h6, h3, h7, h8, h9, h10, h11⟩
  refine ⟨⟨N, fun m => D (N m) (d.piece m), d.out⟩, ⟨?_, ?_, ?_, ?_⟩, rfl, fun m hm => (hN' m hm).2.1, fun m hm => ?_⟩
  · intro m l1 g hg
    obtain ⟨l, h, cs, l', -, -, -, h2, -, h3, h7, h8, h9, -, h11⟩ := all m (by rw [show d.out m = some (l1, g) from hg]; rfl)
    refine ⟨_, _, _, h8, h9, ?_⟩
    rw [show d.out m = some (l1, g) from hg] at h3
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    rw [h3.2]
    exact chg_nested γ h7 h9 h2 h11 h
  · intro m m' hm hm' (hi : N m = N m') (hU : (D (N m) (d.piece m)).U = (D (N m') (d.piece m')).U)
    obtain ⟨-, -, -, -, -, -, a1, -, -, -, -, -, -, a2, -⟩ := all m hm
    obtain ⟨-, -, -, -, -, -, b1, -, -, -, -, -, -, b2, -⟩ := all m' hm'
    refine d2 m m' hm hm' (by rw [← a1, ← b1, hi]) ?_
    rw [← a2, ← b2, hU, hi]
  · intro n l1 h1 c hn p hp
    have hn' : (e.out n).isSome := by
      rcases h : e.out n with _ | x
      · simp [Sk13.inner, h] at hn
      · rfl
    obtain ⟨l, h, cs, hr⟩ := oe' n hn'
    obtain ⟨hP, hq⟩ := oe n l h cs hn' hr
    rw [hq] at hn
    simp only [Option.some.injEq, Prod.mk.injEq] at hn
    obtain ⟨-, -, rfl⟩ := hn
    have hNb := hN _ _ _ _ hr
    obtain ⟨p1, hp1, hU1⟩ := hNb.up _ _ hP hp
    obtain ⟨m, hm, hi, hU⟩ := d3 _ _ _ _ hr p1 hp1
    obtain ⟨l2, h2, cs2, l', a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := all m hm
    rw [hi, hr] at a0
    simp only [Option.some.injEq, Prod.mk.injEq] at a0
    obtain ⟨rfl, rfl, rfl⟩ := a0
    have hin : p1.U ⊆ (e.piece n).U := by
      rw [hU1]; exact (image_mono (sub_half hp)).trans (hP.2 .left).1.1.1.2.2.1.mapsTo.image_subset
    have hnn : N m = n := e2 _ _ a1 hn' (a2.trans hi) (dom_unique a6 hP (piece_nonempty hp1) (hU ▸ a4) hin)
    refine ⟨m, hm, hnn, ?_⟩
    show (D (N m) (d.piece m)).U = p.U
    have hj := (hNb.inj _ hP)
    rw [hU, hU1, hnn] at a9
    rw [hnn] at a8 ⊢
    exact hj.image_eq_image_iff ((sub_half a8).trans subset_closure) ((sub_half hp).trans subset_closure) |>.1 a9
  · intro m m' hm hm'
    show lab d.out m < lab d.out m' ↔ lab (Sk13.inner e r j') (N m) < lab (Sk13.inner e r j') (N m') ∨
      (N m = N m' ∧ (D (N m) (d.piece m)).a .left < (D (N m') (d.piece m')).a .left)
    obtain ⟨l, h, cs, -, a0, a1, a2, a3, a4, -, a6, -⟩ := all m hm
    obtain ⟨l2, h2, cs2, -, b0, b1, b2, b3, b4, -, b6, -⟩ := all m' hm'
    rw [d4 m m' hm hm', lab_inner, lab_inner, e4 _ _ a1 b1, lab_keep, lab_keep, a2, b2]
    by_cases hi : d.idx m = d.idx m'
    · rw [← hi, a0] at b0
      simp only [Option.some.injEq, Prod.mk.injEq] at b0
      obtain ⟨rfl, rfl, rfl⟩ := b0
      by_cases hn : N m = N m'
      · have := (hD (N m) l h cs a1 (a2 ▸ a0)).2 _ _ a3 b3 a4 (hn ▸ b4)
        simp only [hi, lt_self_iff_false, true_and, false_or, hn]
        rw [hn] at this
        exact this.symm
      · have hne : (e.piece (N m)).U ≠ (e.piece (N m')).U := fun hU => hn (e2 _ _ a1 b1 (by rw [a2, b2, hi]) hU)
        simp only [hi, lt_self_iff_false, true_and, false_or, hn, false_and, or_false]
        exact (hN _ _ _ _ a0).order _ _ _ _ a6 b6 a3 b3 a4 b4 hne
    · have hn : N m ≠ N m' := fun hn => hi (by rw [← a2, ← b2, hn])
      simp only [hi, hn, false_and, or_false]
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h11⟩ := all m hm
    exact h11

end MoT.S13S1
