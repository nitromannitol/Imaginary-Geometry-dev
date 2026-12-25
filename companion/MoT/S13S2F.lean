import MoT.S13S2C
import MoT.S13C1
import MoT.Sk13Def

/-!
# 13.S2, part F: the list of the pieces of one side as a Borel function of the chain

`listOut γ s q r` is the list of the fields of the pieces on the side `s` of the ray in all beads of `r`. The place `m` belongs to the bead `(unpair m).1` and to the
entry `(unpair m).2` of the list `q` of pockets. The label is `place`, a sum of powers of `1/2` over the earlier pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S13S2

open MoT.S13C0 MoT.S12E1 MoT.S28C1 MoT.S28C3 MoT.Sk13
open IGBlueprint.Lib.N5_3Fin (Good contact_order left_contacts)

variable {γ : ℝ} {s : Side} {W : Curve}

/-! ## Labels for a countable order -/

/-- The sum of the powers of `1/2` over the earlier entries. -/
def place (B : ℕ → ℕ → Prop) (m : ℕ) : ℝ := (∑' i, if B i m then (2⁻¹ : ℝ≥0∞) ^ i else 0).toReal

theorem place_ne (B : ℕ → ℕ → Prop) (m : ℕ) : (∑' i, if B i m then (2⁻¹ : ℝ≥0∞) ^ i else 0) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun i => ?_ : _ ≤ ∑' i, (2⁻¹ : ℝ≥0∞) ^ i)
  · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.ofNat_ne_top
  · split_ifs
    exacts [le_rfl, zero_le]

/-- The labels have the given order, if this is total on the occupied places `O`. -/
theorem place_lt {B : ℕ → ℕ → Prop} {O : ℕ → Prop} (ht : ∀ i j m, B i j → B j m → B i m) (hi : ∀ m, ¬ B m m)
    (hc : ∀ i m, O i → O m → i = m ∨ B i m ∨ B m i) {i m : ℕ} (h1 : O i) (h2 : O m) : place B i < place B m ↔ B i m := by
  have key : ∀ i m, B i m → place B i < place B m := by
    intro i m h
    refine (ENNReal.toReal_lt_toReal (place_ne B i) (place_ne B m)).2 ?_
    refine ENNReal.tsum_lt_tsum (i := i) (place_ne B i) (fun j => ?_) ?_
    · by_cases hj : B j i
      · simp [hj, ht _ _ _ hj h]
      · simp [hj]
    · simp [h, hi i, ENNReal.pow_pos]
  refine ⟨fun h => ?_, key i m⟩
  rcases hc i m h1 h2 with h3 | h3 | h3
  · exact absurd (h3 ▸ h) (lt_irrefl _)
  · exact h3
  · exact absurd (key _ _ h3) h.not_gt

/-! ## The pieces of one chord -/

/-- The piece in a pocket, with the same chart. -/
theorem piece_of (hc : Good W) {q : Pocket} (hq : q.ofChord W) (hs : q.side = s) :
    ∃ p, IsPiece half (walls (sideOf s) fun _ : Fin 1 => W) p ∧ p.U = onSphere q.dom ∧ p.F = q.chart ∧ p.a s.opp = q.first := by
  subst hs
  have hF := hq.2.2.2.2.1
  have key : ∀ t : Side, ∃ (a b : ℝ) (u : ℝ → ℝ),
      (ChordChart q.chart (onSphere q.dom) ((walls (sideOf q.side) (fun _ : Fin 1 => W) t).run a)
        ((walls (sideOf q.side) (fun _ : Fin 1 => W) t).run b) ∧
      RunsAlong q.chart t (walls (sideOf q.side) (fun _ : Fin 1 => W) t) a b u) ∧ (t = q.side.opp → a = q.first) := by
    intro t
    by_cases ht : t = q.side.opp
    · rw [ht, wall_in]
      obtain ⟨u, hu⟩ := runs_along hF hc.1 hq.1 hq.2.1 hq.2.2.1 rfl
        (hq.2.2.2.2.2.2.2.1.trans (N15_1.openTrace_part' hc.1 hq.1 hq.2.1 hq.2.2.1))
      exact ⟨_, _, u, ⟨hF.1, hu⟩, fun _ => rfl⟩
    · have ht' : t = q.side := by cases t <;> cases h : q.side <;> simp_all [Side.opp]
      subst ht'
      obtain ⟨v, v', h0, h1, h2, e, e', hb⟩ := base_ray hc hq
      obtain ⟨u, hu⟩ := runs_along hF (ray_simple q.side) h0 h1 h2 e hb
      rw [wall_out]
      exact ⟨v, v', u, ⟨by rw [e, e']; exact hF.1, hu⟩, fun h => (ht h).elim⟩
  choose a b u h h' using key
  exact ⟨⟨onSphere q.dom, q.chart, a, b, u⟩, ⟨by rw [half_walls]; exact pocket_comp hq, h⟩, rfl, rfl, h' _ rfl⟩

/-- The order on the ray and on the chord is the same. -/
theorem piece_order (hc : Good W) {q q' : Pocket} (hq : q.ofChord W) (hq' : q'.ofChord W) (hs : q.side = s) (hs' : q'.side = s) {p p' : Piece}
    (hp : IsPiece half (walls (sideOf s) fun _ : Fin 1 => W) p) (hp' : IsPiece half (walls (sideOf s) fun _ : Fin 1 => W) p')
    (h : p.a s.opp = q.first) (h' : p'.a s.opp = q'.first) : p.a .left < p'.a .left ↔ q.first < q'.first := by
  have key : ∀ {p : Piece} {q : Pocket}, q.ofChord W → q.side = s → IsPiece half (walls (sideOf s) fun _ : Fin 1 => W) p → p.a s.opp = q.first →
      p.a s ∈ Icc (0 : ℝ) 1 ∧ (rayCurve s).run (p.a s) = W.run q.first := by
    intro p q hq hs hp h
    have h1 := hp.2 s
    have h2 := (hp.2 s.opp).1.2.1
    rw [wall_out] at h1
    rw [wall_in, h] at h2
    exact ⟨⟨h1.2.1, h1.2.2.1.le.trans h1.2.2.2.1⟩, h1.1.2.1.symm.trans h2⟩
  have h1 := key hq hs hp h
  have h2 := key hq' hs' hp' h'
  have h3 : p.a s < p'.a s ↔ q.first < q'.first := by
    rw [← (ray_height s).lt_iff_lt h1.1 h2.1, ← (contact_order (σ := s) hc).lt_iff_lt (left_contacts hq hs).1 (left_contacts hq' hs').1]
    simp only [Function.comp_apply, h1.2, h2.2]
  cases s
  · exact h3
  · rw [← h, ← h']; exact Iff.rfl

/-- The chart of a pocket is conformal. -/
theorem conf_pocket {q : Pocket} (hq : q.ofChord W) : Conf (localCoord q.chart) hWin hWin := by
  have hsub : onSphere q.dom ⊆ half := by
    refine image_mono ?_
    obtain ⟨z, -, e⟩ := hq.2.2.2.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨-, d1, b1⟩ := chart_fin hq.2.2.2.2.1.1 (by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e)
  refine ⟨d1, b1.injOn, fun z hz => ?_⟩
  obtain ⟨w, hw, e⟩ := hsub (b1.mapsTo hz)
  exact OnePoint.coe_injective e ▸ hw

/-! ## The list -/

/-- The place `m` is occupied. -/
def occ (s : Side) (q : ℕ → Curve → Pocket) (r : RawChain (Dec hWin 1)) (m : ℕ) : Prop :=
  (r m.unpair.1).isSome ∧ curveAt r m.unpair.1 0 ∈ slot s q m.unpair.2

/-- The piece `m'` is before the piece `m`: first the bead, then the time on the ray. -/
def before (s : Side) (q : ℕ → Curve → Pocket) (r : RawChain (Dec hWin 1)) (m' m : ℕ) : Prop :=
  (occ s q r m' ∧ occ s q r m) ∧ (lab r m'.unpair.1 < lab r m.unpair.1 ∨ m'.unpair.1 = m.unpair.1 ∧
    (q m'.unpair.2 (curveAt r m'.unpair.1 0)).first < (q m.unpair.2 (curveAt r m.unpair.1 0)).first)

/-- The chart of the entry `k`; the identity, if the entry does not count. -/
def chartOf (s : Side) (q : ℕ → Curve → Pocket) (k : ℕ) (c : Curve) : ℂ → ℂ := if c ∈ slot s q k then localCoord (q k c).chart else id

/-- The fields of the pieces on the side `s`. -/
def listOut (γ : ℝ) (s : Side) (q : ℕ → Curve → Pocket) (r : RawChain (Dec hWin 1)) : RawChain HField := fun m =>
  if occ s q r m then some (place (before s q r) m,
    chg γ hWin (chartOf s q m.unpair.2 (curveAt r m.unpair.1 0)) (fieldAt (forget r) m.unpair.1)) else none

/-- What a bead must satisfy: every component on the side `s` is listed. -/
def Listed (s : Side) (q : ℕ → Curve → Pocket) (c : Curve) : Prop :=
  Good c ∧ (∀ p p' : Pocket, p.ofChord c → p'.ofChord c → p.side = s → p'.side = s → p.dom ≠ p'.dom → p.first ≠ p'.first) ∧
    ∀ p : Pocket, p.ofChord c → p.side = s → ∃ i, c ∈ slot s q i ∧ (q i c).dom = p.dom

theorem occ_iff {q : ℕ → Curve → Pocket} {r : RawChain (Dec hWin 1)} {m : ℕ} : (listOut γ s q r m).isSome ↔ occ s q r m := by
  unfold listOut; split_ifs with h <;> simp [h]

/-- **The list of the pieces**, with the charts of the list `q`. -/
theorem list_of {q : ℕ → Curve → Pocket} {r : RawChain (Dec hWin 1)} (hr : Labelled r) (hc : ∀ i l h c, r i = some (l, h, c) → Listed s q (c 0)) :
    Labelled (listOut γ s q r) ∧ ∃ d : CutData, d.Of γ half (walls (sideOf s)) r ∧ d.out = listOut γ s q r ∧ (d.idx = fun m => m.unpair.1) ∧
      ∀ m, (d.out m).isSome → (d.piece m).F = (q m.unpair.2 (curveAt r m.unpair.1 0)).chart := by
  have hbead : ∀ m, occ s q r m → ∃ l h c, r m.unpair.1 = some (l, h, c) ∧ curveAt r m.unpair.1 0 = c 0 ∧ fieldAt (forget r) m.unpair.1 = h := by
    intro m hm
    obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 hm.1
    exact ⟨l, h, c, e, by simp [curveAt, e], by simp [fieldAt, forget, RawChain.map, e]⟩
  have hL : ∀ m, occ s q r m → Listed s q (curveAt r m.unpair.1 0) := fun m hm => by
    obtain ⟨l, h, c, e, e1, -⟩ := hbead m hm
    rw [e1]; exact hc _ l h c e
  have hP : ∀ m, ∃ p : Piece, occ s q r m → IsPiece half (walls (sideOf s) fun _ : Fin 1 => curveAt r m.unpair.1 0) p ∧
      p.U = onSphere (q m.unpair.2 (curveAt r m.unpair.1 0)).dom ∧ p.F = (q m.unpair.2 (curveAt r m.unpair.1 0)).chart ∧
      p.a s.opp = (q m.unpair.2 (curveAt r m.unpair.1 0)).first := fun m => by
    by_cases hm : occ s q r m
    · obtain ⟨p, hp⟩ := piece_of (hL m hm).1 hm.2.1 hm.2.2.1
      exact ⟨p, fun _ => hp⟩
    · exact ⟨default, fun h => (hm h).elim⟩
  choose P hP using hP
  have hinj : ∀ i m, occ s q r i → occ s q r m → i.unpair.1 = m.unpair.1 →
      (q i.unpair.2 (curveAt r i.unpair.1 0)).dom = (q m.unpair.2 (curveAt r m.unpair.1 0)).dom → i = m := by
    intro i m hi hm h1 h2
    have h3 := hm.2
    rw [← h1] at h3 h2
    have h4 := slot_inj hi.2 h3 h2
    rw [← Nat.pair_unpair i, ← Nat.pair_unpair m, h1, h4]
  have htr : ∀ i j m, before s q r i j → before s q r j m → before s q r i m := by
    intro i j m h1 h2
    refine ⟨⟨h1.1.1, h2.1.2⟩, ?_⟩
    rcases h1.2 with h3 | ⟨h3, h4⟩ <;> rcases h2.2 with h5 | ⟨h5, h6⟩
    · exact .inl (h3.trans h5)
    · exact .inl (h5 ▸ h3)
    · exact .inl (h3 ▸ h5)
    · exact .inr ⟨h3.trans h5, h4.trans h6⟩
  have hir : ∀ m, ¬ before s q r m m := by
    intro m h
    rcases h.2 with h | h
    exacts [lt_irrefl _ h, lt_irrefl _ h.2]
  have htot : ∀ i m, occ s q r i → occ s q r m → i = m ∨ before s q r i m ∨ before s q r m i := by
    intro i m hi hm
    by_cases him : i = m
    · exact .inl him
    refine .inr ?_
    by_cases h1 : i.unpair.1 = m.unpair.1
    · have hm2 := hm.2
      have hdm := fun h => him (hinj i m hi hm h1 h)
      rw [← h1] at hm2 hdm
      have h2 := (hL i hi).2.1 _ _ hi.2.1 hm2.1 hi.2.2.1 hm2.2.1 hdm
      rcases lt_or_gt_of_ne h2 with h3 | h3
      · exact .inl ⟨⟨hi, hm⟩, .inr ⟨h1, by rw [← h1]; exact h3⟩⟩
      · exact .inr ⟨⟨hm, hi⟩, .inr ⟨h1.symm, by rw [← h1]; exact h3⟩⟩
    · rcases lt_or_gt_of_ne (fun h => h1 (hr _ _ hi.1 hm.1 h)) with h3 | h3
      exacts [.inl ⟨⟨hi, hm⟩, .inl h3⟩, .inr ⟨⟨hm, hi⟩, .inl h3⟩]
  have hlt : ∀ i m, occ s q r i → occ s q r m → (place (before s q r) i < place (before s q r) m ↔ before s q r i m) := fun i m hi hm =>
    place_lt (O := occ s q r) htr hir htot hi hm
  have hlab : ∀ m, occ s q r m → lab (listOut γ s q r) m = place (before s q r) m := fun m hm => by simp [lab, listOut, hm]
  refine ⟨fun i m hi hm h => ?_, ⟨fun m => m.unpair.1, P, listOut γ s q r⟩, ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, fun m hm => (hP m (occ_iff.1 hm)).2.2.1⟩
  · have hi := occ_iff.1 hi
    have hm := occ_iff.1 hm
    rw [hlab i hi, hlab m hm] at h
    rcases htot i m hi hm with h1 | h1 | h1
    · exact h1
    · exact absurd h ((hlt i m hi hm).2 h1).ne
    · exact absurd h ((hlt m i hm hi).2 h1).ne'
  · intro m l' g hm
    have ho : occ s q r m := occ_iff.1 (by rw [show listOut γ s q r m = _ from hm]; rfl)
    obtain ⟨l, h, c, e, e1, e2⟩ := hbead m ho
    refine ⟨l, h, c, e, ?_, ?_⟩
    · have := (hP m ho).1
      rw [e1] at this
      rwa [show c = fun _ => c 0 from funext fun i => congrArg c (Subsingleton.elim _ _)]
    · have h1 : listOut γ s q r m = some (l', g) := hm
      simp only [listOut, ho, ite_true, Option.some.injEq, Prod.mk.injEq] at h1
      rw [← h1.2, e2, chartOf, ite_eq_left ho.2, (hP m ho).2.2.1]
  · intro m m' hm hm' h1 h2
    have hm := occ_iff.1 hm
    have hm' := occ_iff.1 hm'
    refine hinj m m' hm hm' h1 (SetLike.coe_injective (OnePoint.coe_injective.image_injective ?_))
    exact (hP m hm).2.1.symm.trans (h2.trans (hP m' hm').2.1)
  · intro i l h c e p hp
    have hcL := hc i l h c e
    rw [show c = fun _ => c 0 from funext fun i => congrArg c (Subsingleton.elim _ _)] at hp
    obtain ⟨p', hp', hs, hU, -⟩ := S13C1.piece_pocket_times hcL.1 hp
    obtain ⟨k, hk, hd⟩ := hcL.2.2 p' hp' hs
    have hcv : curveAt r i 0 = c 0 := by simp [curveAt, e]
    have ho : occ s q r (Nat.pair i k) := by
      unfold occ
      simp only [Nat.unpair_pair]
      exact ⟨by simp [e], hcv ▸ hk⟩
    refine ⟨Nat.pair i k, occ_iff.2 ho, by simp, ?_⟩
    have h1 := (hP _ ho).2.1
    simp only [Nat.unpair_pair, hcv] at h1
    exact h1.trans (by rw [hd, hU])
  · intro m m' hm hm'
    have hm := occ_iff.1 hm
    have hm' := occ_iff.1 hm'
    show lab (listOut γ s q r) m < lab (listOut γ s q r) m' ↔ _
    rw [hlab m hm, hlab m' hm', hlt m m' hm hm']
    have key : m.unpair.1 = m'.unpair.1 → ((P m).a .left < (P m').a .left ↔
        (q m.unpair.2 (curveAt r m.unpair.1 0)).first < (q m'.unpair.2 (curveAt r m'.unpair.1 0)).first) := fun h4 => by
      have h2 := hP m' hm'
      have h3 := hm'.2
      rw [← h4] at h2 h3 ⊢
      exact piece_order (hL m hm).1 hm.2.1 h3.1 hm.2.2.1 h3.2.1 (hP m hm).1 h2.1 (hP m hm).2.2.2 h2.2.2.2
    exact ⟨fun h => h.2.imp id fun h1 => ⟨h1.1, (key h1.1).2 h1.2⟩, fun h => ⟨⟨hm, hm'⟩, h.imp id fun h1 => ⟨h1.1, (key h1.1).1 h1.2⟩⟩⟩

end MoT.S13S2
