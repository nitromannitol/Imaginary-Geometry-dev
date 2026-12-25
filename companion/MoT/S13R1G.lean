import MoT.S16RBB

/-!
# 13.R1, part G: the cuts of two presentations of one ordered chain (deterministic)

`Lk γ r r'`: a bijection of the beads which keeps their order, and a dilation for each bead (`exists_lk`: this is `beads γ r = beads γ r'`).
`moveCut K i d`: the list `d` of the pieces of the sector `i` of `r`, read in `r'`: the same fields and labels, the charts multiplied by the dilation of the
bead, the times read on the clocks of the dilated walls (`tm`). `moveCut_of`: this is a list for `r'`. `sector_congr`: so the sectors are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S16RB
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R1

variable {γ : ℝ} {n : ℕ}

/-! ## The clocks of dilated walls -/

theorem inv_ne {a : ℝ} (ha : 0 < a) : (a : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 ha.ne')

/-- The change of the clock of the curve `c` under `z ↦ a⁻¹ z`. -/
def tm (a : ℝ) (c : Curve) : ℝ ≃o ℝ := if h : (a : ℂ)⁻¹ ≠ 0 then (exists_time h c).choose else OrderIso.refl ℝ

theorem tm_moved {a : ℝ} (ha : 0 < a) (c : Curve) : Moved (a : ℂ)⁻¹ (tm a c) c (c.map (mul (a : ℂ)⁻¹)) := by
  unfold tm; rw [dite_eq_left (inv_ne ha)]; exact (exists_time (inv_ne ha) c).choose_spec

theorem ray_map {b : ℝ} (hb : 0 < b) (s : Side) : (rayCurve s).map (mul (b : ℂ)) = rayCurve s := by
  rw [S13C0.rayCurve_ofFun]; exact Lib.N7_4Fin.ray_dil s hb

/-- The walls of the dilated curves are the dilated walls. -/
theorem walls_map {a : ℝ} (ha : 0 < a) (i : Fin (n + 1)) (c : Fin n → Curve) (s : Side) :
    walls i (fun j => (c j).map (mul (a : ℂ)⁻¹)) s = (walls i c s).map (mul (a : ℂ)⁻¹) := by
  have hr : ∀ s, (rayCurve s).map (mul (a : ℂ)⁻¹) = rayCurve s := fun s => by rw [← Complex.ofReal_inv]; exact ray_map (inv_pos.2 ha) s
  cases s
  · show (if h : 0 < i.1 then _ else rayCurve .left) = Curve.map (if h : 0 < i.1 then _ else rayCurve .left) _
    split_ifs
    exacts [rfl, (hr _).symm]
  · show (if h : i.1 < n then _ else rayCurve .right) = Curve.map (if h : i.1 < n then _ else rayCurve .right) _
    split_ifs
    exacts [rfl, (hr _).symm]

/-- The piece in the dilated chart. -/
def movePc (a : ℝ) (A : Side → Curve) (p : Piece) : Piece :=
  ⟨mul (a : ℂ)⁻¹ '' p.U, mul (a : ℂ)⁻¹ ∘ p.F, fun s => tm a (A s) (p.a s), fun s => tm a (A s) (p.b s), fun s x => tm a (A s) (p.u s x)⟩

theorem half_inv {a : ℝ} (ha : 0 < a) : mul (a : ℂ)⁻¹ '' half = half := by rw [← Complex.ofReal_inv]; exact half_mul (inv_pos.2 ha)

theorem isPiece_move {a : ℝ} (ha : 0 < a) {A A' : Side → Curve} (hA : ∀ s, A' s = (A s).map (mul (a : ℂ)⁻¹)) {p : Piece} (hp : IsPiece half A p) :
    IsPiece half A' (movePc a A p) := by
  have h := fun s => tm_moved ha (A s)
  refine ⟨?_, fun s => ?_⟩
  · have h1 := isComp_mul (inv_ne ha) hp.1
    rw [mul_sdiff (inv_ne ha), half_inv ha, image_union, ← (h .left).trace, ← (h .right).trace, ← hA, ← hA] at h1
    exact h1
  · have h2 := runs_move (h s) (hp.2 s).2
    rw [← hA s] at h2
    refine ⟨⟨extended_mul (inv_ne ha) (hp.2 s).1.1, ?_, ?_⟩, h2⟩
    · show mul (a : ℂ)⁻¹ (p.F (pt 0)) = (A' s).run (tm a (A s) (p.a s))
      rw [hA, (h s).run, (hp.2 s).1.2.1]
    · show mul (a : ℂ)⁻¹ (p.F pole) = (A' s).run (tm a (A s) (p.b s))
      rw [hA, (h s).run, (hp.2 s).1.2.2]

/-! ## Two presentations -/

abbrev Oc {X : Type} (r : RawChain X) : Type := {n // (r n).isSome}

/-- `r` and `r'` present the same ordered chain of decorated surfaces: bijection of the beads and a dilation for each. -/
structure Lk (γ : ℝ) (r r' : RawChain (Dec hWin n)) where
  e : Oc r ≃ Oc r'
  a : Oc r → ℝ
  pos : ∀ m, 0 < a m
  obj : ∀ m l x, r m.1 = some (l, x) → ∃ l', r' (e m).1 = some (l', mulDec γ (a m : ℂ) x)
  ord : ∀ m k, lab r m.1 < lab r k.1 ↔ lab r' (e m).1 < lab r' (e k).1

variable {r r' : RawChain (Dec hWin n)}

theorem exists_lk (h : beads γ r = beads γ r') : Nonempty (Lk γ r r') := by
  obtain ⟨e, h1, h2⟩ := Quotient.exact h
  have hs : ∀ (u : RawChain (Dec hWin n)) (m : ℕ), (u.map (DBead.mk γ) m).isSome ↔ (u m).isSome := fun u m => by simp [RawChain.map]
  have hv : ∀ (u : RawChain (Dec hWin n)) (m : ℕ) (hm : (u.map (DBead.mk γ) m).isSome), ∃ l x, u m = some (l, x) ∧
      (u.map (DBead.mk γ) m).get hm = (l, DBead.mk γ x) ∧ lab u m = l := fun u m hm => by
    obtain ⟨⟨l, x⟩, hx⟩ := Option.isSome_iff_exists.1 ((hs u m).1 hm)
    exact ⟨l, x, hx, by simp [RawChain.map, hx], by simp [lab, hx]⟩
  let f : Oc r ≃ Oc r' := (Equiv.subtypeEquivRight (hs r)).symm.trans (e.trans (Equiv.subtypeEquivRight (hs r')))
  have key : ∀ m : Oc r, ∃ a : ℝ, 0 < a ∧ ∀ l x, r m.1 = some (l, x) → ∃ l', r' (f m).1 = some (l', mulDec γ (a : ℂ) x) := fun m => by
    have hm := (hs r m.1).2 m.2
    obtain ⟨l, x, hx, e1, -⟩ := hv r m.1 hm
    obtain ⟨l', x', hx', e2, -⟩ := hv r' (e ⟨m.1, hm⟩).1 (e ⟨m.1, hm⟩).2
    have h3 := h1 ⟨m.1, hm⟩
    rw [e1, e2] at h3
    obtain ⟨a, ha, h4⟩ := (DBead.mk_eq_iff γ _ _).1 h3
    refine ⟨a, ha, fun l₁ x₁ hx₁ => ⟨l', ?_⟩⟩
    rw [hx] at hx₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx₁)
    exact hx'.trans (by rw [h4])
  choose a ha hobj using key
  refine ⟨⟨f, a, ha, hobj, fun m k => ?_⟩⟩
  have hm := (hs r m.1).2 m.2
  have hk := (hs r k.1).2 k.2
  obtain ⟨_, _, -, e1, i1⟩ := hv r m.1 hm
  obtain ⟨_, _, -, e2, i2⟩ := hv r k.1 hk
  obtain ⟨_, _, -, e3, i3⟩ := hv r' (e ⟨m.1, hm⟩).1 (e ⟨m.1, hm⟩).2
  obtain ⟨_, _, -, e4, i4⟩ := hv r' (e ⟨k.1, hk⟩).1 (e ⟨k.1, hk⟩).2
  have h3 := h2 ⟨m.1, hm⟩ ⟨k.1, hk⟩
  rw [e1, e2, e3, e4] at h3
  show _ ↔ lab r' (e ⟨m.1, hm⟩).1 < lab r' (e ⟨k.1, hk⟩).1
  rw [i1, i2, i3, i4]; exact h3

/-- The curves of the bead `j`. -/
def cvs (r : RawChain (Dec hWin n)) (j : ℕ) : Fin n → Curve := (r j).elim (fun _ => default) fun p => p.2.2

theorem cvs_eq {j : ℕ} {l : ℝ} {h : HField} {c : Fin n → Curve} (e : r j = some (l, h, c)) : cvs r j = c := by unfold cvs; rw [e]; rfl

/-- **The list `d` read in the other presentation.** -/
def moveCut (K : Lk γ r r') (i : Fin (n + 1)) (d : CutData) : CutData where
  idx m := if h : (r (d.idx m)).isSome then (K.e ⟨_, h⟩).1 else 0
  piece m := if h : (r (d.idx m)).isSome then movePc (K.a ⟨_, h⟩) (walls i (cvs r (d.idx m))) (d.piece m) else d.piece m
  out := d.out

section

variable (K : Lk γ r r') {i : Fin (n + 1)} {d : CutData}

theorem moveCut_idx {m : ℕ} (h : (r (d.idx m)).isSome) : (moveCut K i d).idx m = (K.e ⟨_, h⟩).1 := dite_eq_left h

theorem moveCut_piece {m : ℕ} (h : (r (d.idx m)).isSome) :
    (moveCut K i d).piece m = movePc (K.a ⟨_, h⟩) (walls i (cvs r (d.idx m))) (d.piece m) := dite_eq_left h

theorem occ_of (hd : d.Of γ half (walls i) r) {m : ℕ} (hm : (d.out m).isSome) : (r (d.idx m)).isSome := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h, c, e, -⟩ := hd.1 m l' g hg
  rw [e]; rfl

theorem mul_undo {a : ℝ} (ha : 0 < a) (x : Dec hWin n) : (fun j => ((mulDec γ (a : ℂ) x).2 j).map (mul ((a⁻¹ : ℝ) : ℂ)⁻¹)) = x.2 := by
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have h1 := mulDec_mul γ h0 (Complex.ofReal_ne_zero.2 (inv_pos.2 ha).ne') (conf_mul_half ha) (conf_mul_half (inv_pos.2 ha)) x
  rw [Complex.ofReal_inv, mul_inv_cancel₀ h0, mulDec_one] at h1
  have h2 := congrArg Prod.snd h1
  rw [Complex.ofReal_inv]
  exact h2

/-- **A list of the pieces goes to a list of the pieces.** -/
theorem moveCut_of (hd : d.Of γ half (walls i) r) : (moveCut K i d).Of γ half (walls i) r' := by
  have hocc := fun {m : ℕ} => occ_of (m := m) hd
  obtain ⟨h1, h2, h3, h4⟩ := hd
  have hidx : ∀ {m m'} (hm : (d.out m).isSome) (hm' : (d.out m').isSome), (moveCut K i d).idx m = (moveCut K i d).idx m' ↔ d.idx m = d.idx m' :=
    fun {m m'} hm hm' => by
      rw [moveCut_idx K (hocc hm), moveCut_idx K (hocc hm')]
      exact ⟨fun e => congrArg Subtype.val (K.e.injective (Subtype.ext e)), fun e => by simp only [e]⟩
  refine ⟨fun m l' g hm => ?_, fun m m' hm hm' hi hU => ?_, fun j l h' c' hj p hp => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨l, h, c, e, hp, rfl⟩ := h1 m l' g hm
    have ho : (r (d.idx m)).isSome := by rw [e]; rfl
    have ha := K.pos ⟨_, ho⟩
    obtain ⟨l'', e'⟩ := K.obj ⟨_, ho⟩ l _ e
    refine ⟨l'', (mulDec γ (K.a ⟨_, ho⟩ : ℂ) (h, c)).1, (mulDec γ (K.a ⟨_, ho⟩ : ℂ) (h, c)).2, by rw [moveCut_idx K ho]; exact e', ?_, ?_⟩
    · rw [moveCut_piece K ho, cvs_eq e]
      exact isPiece_move ha (fun s => walls_map ha i c s) hp
    · rw [moveCut_piece K ho]
      have hsub : mul (K.a ⟨_, ho⟩ : ℂ)⁻¹ '' (d.piece m).U ⊆ onSphere hWin := by
        have h5 : (d.piece m).U ⊆ half := by
          obtain ⟨z, -, e⟩ := hp.1
          rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
        exact (image_mono h5).trans (half_inv ha).subset
      exact (chg_mul γ (Complex.ofReal_ne_zero.2 ha.ne') (conf_mul_half ha) (hp.2 .left).1.1 hsub h).symm
  · have hi' := (hidx hm hm').1 hi
    refine h2 m m' hm hm' hi' ?_
    rw [moveCut_piece K (hocc hm), moveCut_piece K (hocc hm')] at hU
    simp only [hi'] at hU
    exact (mul_inj (inv_ne (K.pos _))).image_injective hU
  · obtain ⟨k, hk⟩ := K.e.surjective ⟨j, by rw [hj]; rfl⟩
    obtain ⟨⟨l₀, x⟩, ex⟩ := Option.isSome_iff_exists.1 k.2
    obtain ⟨l₁, e1⟩ := K.obj k l₀ x ex
    have hk' : (K.e k).1 = j := congrArg Subtype.val hk
    rw [hk', hj] at e1
    have e2 : (h', c') = mulDec γ (K.a k : ℂ) x := (Prod.mk.inj (Option.some.inj e1)).2
    have ha := K.pos k
    have hc : (fun t => (c' t).map (mul (((K.a k)⁻¹ : ℝ) : ℂ)⁻¹)) = x.2 := by
      rw [show c' = (mulDec γ (K.a k : ℂ) x).2 from congrArg Prod.snd e2]; exact mul_undo ha x
    have hq : IsPiece half (walls i x.2) (movePc (K.a k)⁻¹ (walls i c') p) :=
      isPiece_move (inv_pos.2 ha) (fun s => by rw [← hc]; exact walls_map (inv_pos.2 ha) i c' s) hp
    obtain ⟨m, hm, hi, hU⟩ := h3 k.1 l₀ x.1 x.2 ex _ hq
    refine ⟨m, hm, ?_, ?_⟩
    · rw [moveCut_idx K (hocc hm), ← hk']
      congr 2; exact Subtype.ext hi
    · rw [moveCut_piece K (hocc hm)]
      show mul (K.a ⟨d.idx m, _⟩ : ℂ)⁻¹ '' (d.piece m).U = p.U
      have hk2 : (⟨d.idx m, hocc hm⟩ : Oc r) = k := Subtype.ext hi
      rw [hk2, hU]
      show mul (K.a k : ℂ)⁻¹ '' (mul (((K.a k)⁻¹ : ℝ) : ℂ)⁻¹ '' p.U) = p.U
      rw [image_image, Complex.ofReal_inv]
      simp only [mul_inv_right (inv_ne ha), image_id']
  · have hl : ∀ {m m'} (hm : (d.out m).isSome) (hm' : (d.out m').isSome),
        lab r' ((moveCut K i d).idx m) < lab r' ((moveCut K i d).idx m') ↔ lab r (d.idx m) < lab r (d.idx m') := fun hm hm' => by
      rw [moveCut_idx K (hocc hm), moveCut_idx K (hocc hm')]; exact (K.ord ⟨_, _⟩ ⟨_, _⟩).symm
    rw [show lab (moveCut K i d).out m < lab (moveCut K i d).out m' ↔ lab d.out m < lab d.out m' from Iff.rfl, h4 m m' hm hm', hl hm hm', hidx hm hm']
    refine or_congr Iff.rfl (and_congr_right fun hi => ?_)
    rw [moveCut_piece K (hocc hm), moveCut_piece K (hocc hm')]
    simp only [hi]
    exact (OrderIso.lt_iff_lt (tm _ _)).symm

end

/-- **The sectors do not depend on the presentation**, if the labels are different and the walls are good. -/
theorem sector_congr (h : beads γ r = beads γ r') (hl : S13C0.Labelled r) (hl' : S13C0.Labelled r') (i : Fin (n + 1))
    (hA : ∀ j l h c, r j = some (l, h, c) → S13C0.GoodWalls (walls i c)) (hA' : ∀ j l h c, r' j = some (l, h, c) → S13C0.GoodWalls (walls i c)) :
    sector γ i r = sector γ i r' := by
  obtain ⟨K⟩ := exists_lk h
  obtain ⟨⟨d, hd⟩, h1⟩ := S13C0.sector_chain (γ := γ) hl i hA
  rw [h1 d hd, (S13C0.sector_chain (γ := γ) hl' i hA').2 _ (moveCut_of K hd)]
  rfl

end MoT.S13R1
