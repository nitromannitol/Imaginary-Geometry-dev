import MoT.S13VF

/-!
# 13.V, part H: two chains with the same sides have the same intervals of the beads, and the pieces correspond bead by bead

`Twin`: the correspondence of two lists with the same fields in the same order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0 MoT.S12E1
open scoped ENNReal Classical

namespace MoT.S13V

variable {γ : ℝ} {r r' : RawChain (Dec hWin 1)} {d d' : Side → CutData} {s : Side} {i j : ℕ}

/-- The entries of a chain. -/
abbrev Occ {X : Type} (r : RawChain X) : Type := {n // (r n).isSome}

/-- Two chains with the same fields in the same order. -/
structure Twin (q q' : RawChain HField) (φ : Occ q ≃ Occ q') : Prop where
  field : ∀ m, fieldAt q m.1 = fieldAt q' (φ m).1
  ord : ∀ m m', lab q m.1 < lab q m'.1 ↔ lab q' (φ m).1 < lab q' (φ m').1

/-- Two lists with the same chain of surfaces: after a change of the charts of the first the fields are the same. -/
theorem exists_twin {e e' : CutData} (h : plainBeads γ e.out = plainBeads γ e'.out) :
    ∃ α : ℕ → ℝ, (∀ m, 0 < α m) ∧ ∃ φ, Twin (redo γ e α).out e'.out φ := by
  obtain ⟨g, h1, h2⟩ := Quotient.exact h
  have hs : ∀ (u : RawChain HField) (m : ℕ), (u.map (Bead.of γ) m).isSome ↔ (u m).isSome := fun u m => by simp [RawChain.map]
  have hv : ∀ (u : RawChain HField) (m : ℕ) (hm : (u.map (Bead.of γ) m).isSome),
      (u.map (Bead.of γ) m).get hm = (lab u m, Bead.of γ (fieldAt u m)) := fun u m hm => by
    obtain ⟨⟨l, f⟩, e⟩ := Option.isSome_iff_exists.1 ((hs u m).1 hm)
    simp [RawChain.map, e, lab, fieldAt]
  have key : ∀ m : {m // (e.out.map (Bead.of γ) m).isSome}, ∃ a : ℝ, 0 < a ∧ fieldAt e'.out (g m).1 = chg γ hWin (mulChart a) (fieldAt e.out m.1) := fun m => by
    have h3 := h1 m
    rw [hv, hv] at h3
    obtain ⟨a, ha, h4⟩ := (DBead.mk_eq_iff γ _ _).1 h3
    exact ⟨a, ha, congrArg Prod.fst h4⟩
  choose a ha hf using key
  refine ⟨fun m => if hm : (e.out.map (Bead.of γ) m).isSome then a ⟨m, hm⟩ else 1, fun m => by dsimp only; split_ifs; exacts [ha _, one_pos],
    (Equiv.subtypeEquivRight fun m => by rw [redo_isSome, hs]).trans (g.trans (Equiv.subtypeEquivRight (hs e'.out))), ?_, ?_⟩
  · rintro ⟨m, hm⟩
    have hm' : (e.out m).isSome := by rwa [redo_isSome] at hm
    rw [redo_field _ _ hm', dite_eq_left ((hs _ _).2 hm')]
    exact (hf ⟨m, (hs _ _).2 hm'⟩).symm
  · rintro ⟨m, hm⟩ ⟨m', hm'⟩
    have hm1 : (e.out m).isSome := by rwa [redo_isSome] at hm
    have hm1' : (e.out m').isSome := by rwa [redo_isSome] at hm'
    have h3 := h2 ⟨m, (hs _ _).2 hm1⟩ ⟨m', (hs _ _).2 hm1'⟩
    rw [hv, hv, hv, hv] at h3
    rw [redo_lab, redo_lab]
    exact h3

theorem tsum_occ {X : Type} (q : RawChain X) (P : ℕ → Prop) (f : ℕ → ℝ≥0∞) :
    (∑' j, if (q j).isSome ∧ P j then f j else 0) = ∑' x : Occ q, if P x.1 then f x.1 else 0 := by
  rw [show (∑' x : Occ q, if P x.1 then f x.1 else 0) = ∑' x : {j | (q j).isSome}, (fun j => if P j then f j else 0) x.1 from rfl,
    tsum_subtype {j | (q j).isSome} fun j => if P j then f j else 0]
  refine tsum_congr fun j => ?_
  by_cases h : (q j).isSome <;> simp [indicator, h]

theorem Twin.first {e e' : CutData} {φ : Occ e.out ≃ Occ e'.out} (h : Twin e.out e'.out φ) (m : Occ e.out) :
    first γ e s m.1 = first γ e' s (φ m).1 := by
  unfold S13V.first
  rw [tsum_occ, tsum_occ, ← φ.tsum_eq]
  exact tsum_congr fun j => by simp only [h.ord j m, h.field j]

theorem Twin.openSeam {e e' : CutData} {φ : Occ e.out ≃ Occ e'.out} (h : Twin e.out e'.out φ) : openSeam γ e.out s = openSeam γ e'.out s := by
  have key : ∀ (e : CutData), Anc.openSeam γ e.out s = ⋃ m : Occ e.out, lenIoo (S13V.first γ e s m.1) (bankTotal γ (fieldAt e.out m.1) s.opp) := fun e => by
    ext x; simp only [Anc.openSeam, mem_iUnion, mem_ofPred_eq, exists_prop, Subtype.exists]; rfl
  rw [key, key, ← φ.surjective.iUnion_comp]
  exact iUnion_congr fun m => by rw [h.first, h.field]

/-! ## The beads -/

theorem lab_iff (hS : Seamed γ r d) (hi : (r i).isSome) (hj : (r j).isSome) :
    lab r i < lab r j ↔ ∀ x ∈ beadInterval γ r d i, ∀ y ∈ beadInterval γ r d j, x < y := by
  have key : ∀ {i j}, (r i).isSome → lab r i < lab r j → ∀ x ∈ beadInterval γ r d i, ∀ y ∈ beadInterval γ r d j, x < y := fun hi h x hx y hy => by
    rw [beadInterval_eq hS] at hx hy
    by_contra! h'
    exact (hx.2.trans_le ((start_le hS hi h).trans hy.1.le)).not_ge (ENNReal.ofReal_le_ofReal h')
  refine ⟨key hi, fun h => ?_⟩
  obtain ⟨x, hx⟩ := nonempty_bead hS hi
  obtain ⟨y, hy⟩ := nonempty_bead hS hj
  rcases lt_trichotomy (lab r i) (lab r j) with h1 | h1 | h1
  · exact h1
  · obtain rfl := labelled hS i j hi hj h1
    exact absurd (h x hx x hx) (lt_irrefl _)
  · exact absurd (h x hx y hy) (key hj h1 y hy x hx).not_gt

theorem piece_nonempty (hS : Seamed γ r d) (s : Side) {m : ℕ} (hm : ((d s).out m).isSome) :
    (lenIoo (first γ (d s) s m) (bankTotal γ (fieldAt (d s).out m) s.opp)).Nonempty := by
  obtain ⟨hi, hp⟩ := (hS.list s).piece m hm
  refine nonempty_lenIoo ?_ (((hS.diff s m hm).2 (Ioi 0) Subset.rfl isOpen_Ioi ⟨1, mem_Ioi.2 one_pos⟩).trans_le (measure_mono (subset_univ _)))
  rw [first_time (hS.list s) hm]
  exact pos_fin hS hi s ((times hp _).2.1.trans_le (times hp _).2.2)

/-- **The beads correspond**, in the same order, and the pieces of corresponding beads correspond. -/
theorem beads_match (hS : Seamed γ r d) (hS' : Seamed γ r' d') {φ : ∀ s, Occ (d s).out ≃ Occ (d' s).out} (h : ∀ s, Twin (d s).out (d' s).out (φ s)) :
    ∃ E : Occ r ≃ Occ r', (∀ i j, lab r i.1 < lab r j.1 ↔ lab r' (E i).1 < lab r' (E j).1) ∧
      ∀ s m (i : Occ r), (d s).idx m.1 = i.1 ↔ (d' s).idx (φ s m).1 = (E i).1 := by
  obtain ⟨a1, a2⟩ := comps hS
  obtain ⟨b1, b2⟩ := comps hS'
  rw [(h .left).openSeam, (h .right).openSeam, ← b2] at a2
  have hf : ∀ i : Occ r, ∃ i' : Occ r', beadInterval γ r d i.1 = beadInterval γ r' d' i'.1 := fun i => by
    obtain ⟨i', hi', e⟩ := (a2 ▸ (⟨i.1, i.2, rfl⟩ : beadInterval γ r d i.1 ∈ {I | ∃ i, (r i).isSome ∧ I = beadInterval γ r d i}) :
      beadInterval γ r d i.1 ∈ {I | ∃ i, (r' i).isSome ∧ I = beadInterval γ r' d' i})
    exact ⟨⟨i', hi'⟩, e⟩
  choose f hf using hf
  have hbij : Function.Bijective f := by
    refine ⟨fun i j e => Subtype.ext (a1 _ _ i.2 j.2 (by rw [hf, hf, e])), fun i' => ?_⟩
    obtain ⟨i, hi, e⟩ := (a2.symm ▸ (⟨i'.1, i'.2, rfl⟩ : beadInterval γ r' d' i'.1 ∈ {I | ∃ i, (r' i).isSome ∧ I = beadInterval γ r' d' i}) :
      beadInterval γ r' d' i'.1 ∈ {I | ∃ i, (r i).isSome ∧ I = beadInterval γ r d i})
    exact ⟨⟨i, hi⟩, Subtype.ext (b1 _ _ (f _).2 i'.2 ((hf ⟨i, hi⟩).symm.trans e.symm))⟩
  refine ⟨Equiv.ofBijective f hbij, fun i j => ?_, fun s m i => ?_⟩
  · show _ ↔ lab r' (f i).1 < lab r' (f j).1
    rw [lab_iff hS i.2 j.2, lab_iff hS' (f i).2 (f j).2, hf, hf]
  · show _ ↔ _ = (f i).1
    obtain ⟨x, hx⟩ := piece_nonempty hS s m.2
    have h1 := piece_sub hS s m.2 hx
    rw [(h s).first, (h s).field] at hx
    have h2 := piece_sub hS' s (φ s m).2 hx
    have hi := ((hS.list s).piece _ m.2).1
    have hi' := ((hS'.list s).piece _ (φ s m).2).1
    constructor
    · intro e
      rw [e, hf] at h1
      by_contra hne
      exact disjoint_left.1 (disjoint_beads hS' hi' (f i).2 hne) h2 h1
    · intro e
      rw [e, ← hf] at h2
      by_contra hne
      exact disjoint_left.1 (disjoint_beads hS hi i.2 hne) h1 h2

/-! ## The list of one bead -/

/-- The part of the list `e` in the bead `i`. -/
def sub (e : CutData) (i : ℕ) : CutData where
  idx _ := 0
  piece := e.piece
  out m := if e.idx m = i then e.out m else none

theorem sub_isSome (e : CutData) (i m : ℕ) : ((sub e i).out m).isSome ↔ (e.out m).isSome ∧ e.idx m = i := by
  unfold sub; dsimp only; split_ifs with h <;> simp [h]

theorem sub_out {e : CutData} {i m : ℕ} (h : e.idx m = i) : (sub e i).out m = e.out m := ite_eq_left h

theorem sub_of {e : CutData} (h : e.Of γ half (walls (sideOf s)) r) (hi : (r i).isSome) :
    (sub e i).Of γ half (walls (sideOf s)) (RawChain.single (fld r i, fun _ : Fin 1 => crv r i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨l, el⟩ := bead_eq hi
  have hlab : ∀ {m}, ((sub e i).out m).isSome → lab (sub e i).out m = lab e.out m := fun hm => by
    unfold lab; rw [sub_out ((sub_isSome _ _ _).1 hm).2]
  refine ⟨fun m l' g hg => ?_, fun m m' hm hm' _ => ?_, fun j l0 h0 c e1 p hp => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨hm, rfl⟩ := (sub_isSome _ _ _).1 (by rw [hg]; rfl)
    rw [sub_out rfl] at hg
    obtain ⟨l1, h0, c, e1, hp, e2⟩ := h1 m l' g hg
    rw [el] at e1
    obtain ⟨-, e3⟩ := Prod.mk.inj (Option.some.inj e1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3
    exact ⟨0, _, _, rfl, hp, e2⟩
  · obtain ⟨a1, a2⟩ := (sub_isSome _ _ _).1 hm
    obtain ⟨b1, b2⟩ := (sub_isSome _ _ _).1 hm'
    exact h2 m m' a1 b1 (a2.trans b2.symm)
  · obtain ⟨rfl, e2⟩ := single_eq e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    obtain ⟨m, hm, h5, h6⟩ := h3 i l _ _ el p hp
    exact ⟨m, (sub_isSome _ _ _).2 ⟨hm, h5⟩, rfl, h6⟩
  · obtain ⟨a1, a2⟩ := (sub_isSome _ _ _).1 hm
    obtain ⟨b1, b2⟩ := (sub_isSome _ _ _).1 hm'
    rw [hlab hm, hlab hm', h4 m m' a1 b1, a2, b2]
    simp [sub]

theorem sub_twin {e e' : CutData} {φ : Occ e.out ≃ Occ e'.out} (h : Twin e.out e'.out φ) {i i' : ℕ}
    (hidx : ∀ m, e.idx m.1 = i ↔ e'.idx (φ m).1 = i') : plainBeads γ (sub e i).out = plainBeads γ (sub e' i').out := by
  let g : Occ (sub e i).out ≃ Occ (sub e' i').out :=
    { toFun := fun m => ⟨(φ ⟨m.1, ((sub_isSome _ _ _).1 m.2).1⟩).1, (sub_isSome _ _ _).2 ⟨(φ _).2, (hidx _).1 ((sub_isSome _ _ _).1 m.2).2⟩⟩
      invFun := fun m => ⟨(φ.symm ⟨m.1, ((sub_isSome _ _ _).1 m.2).1⟩).1, (sub_isSome _ _ _).2 ⟨(φ.symm _).2, (hidx _).2 (by
        rw [φ.apply_symm_apply]; exact ((sub_isSome _ _ _).1 m.2).2)⟩⟩
      left_inv := fun m => Subtype.ext (by simp)
      right_inv := fun m => Subtype.ext (by simp) }
  have hl : ∀ (e : CutData) (i : ℕ) (m : Occ (sub e i).out), lab (sub e i).out m.1 = lab e.out m.1 := fun e i m => by
    unfold lab; rw [sub_out ((sub_isSome _ _ _).1 m.2).2]
  refine plainBeads_eq g (fun m l f l' f' e1 e2 => ?_) fun m m' => ?_
  · rw [sub_out ((sub_isSome _ _ _).1 m.2).2] at e1
    rw [sub_out ((sub_isSome _ _ _).1 (g m).2).2] at e2
    rw [← fieldAt_eq e1, ← fieldAt_eq e2]
    exact congrArg _ (h.field ⟨m.1, ((sub_isSome _ _ _).1 m.2).1⟩)
  · rw [hl, hl, hl, hl]
    exact h.ord ⟨m.1, ((sub_isSome _ _ _).1 m.2).1⟩ ⟨m'.1, ((sub_isSome _ _ _).1 m'.2).1⟩

end MoT.S13V
