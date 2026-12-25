import MoT.S15B2D
import MoT.S12E1E
import MoT.Sk15DefA

/-!
# 15.B2, part E: the inner length of an output bead does not depend on the chart (deterministic)

If the pieces of the left side are taken in the charts `F (a z)`, the result is again a list of the pieces (`dil_of`). All lists match the right side,
so the clocks agree (`clock_eq`), and with them the inner lengths of each piece (`inner_dil`). Hence the length of the bead, `Sk15.beadLen`, is the inner
length in the given chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S15B2

open MoT.Anc MoT.S12E1

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {e e' : CutData} {s : Side}

/-- The list of the same pieces in the charts `F (a z)`. -/
def dilList (γ a : ℝ) (e : CutData) : CutData where
  idx := e.idx
  piece m := dil a (e.piece m)
  out m := (e.out m).map fun p => (p.1, chg γ hWin (mulChart a) p.2)

theorem dil_some {a : ℝ} {m : ℕ} : ((dilList γ a e).out m).isSome ↔ (e.out m).isSome := by simp [dilList]

theorem dil_lab {a : ℝ} (m : ℕ) : lab (dilList γ a e).out m = lab e.out m := by
  show (((e.out m).map _).map _).getD 0 = ((e.out m).map _).getD 0
  cases e.out m <;> rfl

theorem dil_field {a : ℝ} {m : ℕ} (hm : (e.out m).isSome) :
    fieldAt (dilList γ a e).out m = chg γ hWin (mulChart a) (fieldAt e.out m) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hm
  simp [fieldAt, dilList, hp]

/-- **The pieces in dilated charts are again a list of the pieces.** -/
theorem dil_of {a : ℝ} (ha : 0 < a) (he : e.Of γ half (walls (sideOf s)) r) : (dilList γ a e).Of γ half (walls (sideOf s)) r := by
  obtain ⟨h1, h2, h3, h4⟩ := he
  refine ⟨fun m l' g hg => ?_, fun m m' hm hm' hi hU => h2 m m' (dil_some.1 hm) (dil_some.1 hm') hi hU, fun i l h c hi p hp => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨⟨l₀, g₀⟩, hg₀, hl⟩ := Option.map_eq_some_iff.1 hg
    cases hl
    obtain ⟨l, h, c, hr, hp, rfl⟩ := h1 m _ g₀ hg₀
    have ec : (fun _ : Fin 1 => c 0) = c := funext fun j => by rw [Subsingleton.elim j 0]
    have hp' : PieceOf ⟨h, c 0, 0, 0⟩ s (e.piece m) := by
      show IsPiece half (walls (sideOf s) fun _ : Fin 1 => c 0) (e.piece m)
      rwa [ec]
    have hq := piece_dil ha hp'
    have hq' : IsPiece half (walls (sideOf s) fun _ : Fin 1 => c 0) (dil a (e.piece m)) := hq
    rw [ec] at hq'
    exact ⟨l, h, c, hr, hq', (field_dil ha hp' h).symm⟩
  · obtain ⟨m, hm, hmi, hU⟩ := h3 i l h c hi p hp
    exact ⟨m, dil_some.2 hm, hmi, hU⟩
  · rw [dil_lab, dil_lab]
    exact h4 m m' (dil_some.1 hm) (dil_some.1 hm')

/-- The length of the clock on an interval of times. -/
theorem clock_add (γ : ℝ) (r : RawChain (Dec hWin 1)) (e : CutData) (s : Side) (H : SideOK γ r e s) (i : ℕ) {a b : ℝ} (hab : a < b) :
    clockOf γ r e s i b = clockOf γ r e s i a + timeMass γ e s i (Ioo a b) := by
  have hd : Disjoint (Iio a) (Ioo a b) := disjoint_left.2 fun x h h' => lt_asymm (show x < a from h) h'.1
  have h1 : timeMass γ e s i (Iio b) = timeMass γ e s i (Iio a) + timeMass γ e s i (Ioo a b) := by
    refine le_antisymm ?_ ?_
    · have h2 : Iio b ⊆ (Iio a ∪ Ioo a b) ∪ {a} := fun x hx => by
        rcases lt_trichotomy x a with h | h | h
        exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr ⟨h, hx⟩)]
      refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
      rw [mass_atom H, add_zero]
      exact measure_union_le _ _
    · rw [← measure_union hd measurableSet_Ioo]
      exact measure_mono (union_subset (Iio_subset_Iio hab.le) fun x h => h.2)
  rw [clockOf, clockOf, h1, add_assoc]

/-- The inner length of a piece is the length of the clock on its interval of times. -/
theorem piece_mass (H : SideOK γ r e s) {m : ℕ} (hm : (e.out m).isSome) :
    timeMass γ e s (e.idx m) (Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp)) = bankTotal γ (fieldAt e.out m) s.opp := by
  rw [mass_apply H _ measurableSet_Ioo, tsum_eq_single m]
  · have h2 : Ioi (0 : ℝ) ⊆ tm e s m ⁻¹' Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp) := fun x hx => (tm_mem H hm hx).1
    rw [ite_eq_left ⟨hm, rfl⟩, inter_eq_right.2 h2, bankTotal, bankLen_inter γ _ _ univ, univ_inter]
  · intro j hjm
    split_ifs with hj
    · have h1 : tm e s j ⁻¹' Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp) ∩ Ioi 0 = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun x ⟨h, hx⟩ => ?_
        have h2 := (tm_mem H hj.1 hx).1
        rcases entry_apart H hj.1 hm hj.2 hjm with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact lt_asymm h.1 (h2.2.trans_le h3)
        · exact lt_asymm h.2 (h3.trans_lt h2.1)
      rw [h1, measure_empty]
    · rfl

/-- **The inner length of an output bead is the same in all dilated charts**, if all lists of the pieces match the other side. -/
theorem inner_dil {d : Side → CutData} (hd : IsCut γ r d) (H : ∀ d', IsCut γ r d' → ∀ s, SideOK γ r (d' s) s)
    (hM : ∀ d', IsCut γ r d' → Matched γ (d' .left) .right (d' .right) .left) {m : ℕ} (hm : ((d .left).out m).isSome) {a : ℝ} (ha : 0 < a) :
    bankTotal γ (chg γ hWin (mulChart a) (fieldAt (d .left).out m)) .right = bankTotal γ (fieldAt (d .left).out m) .right := by
  let d' : Side → CutData := fun t => t.select (dilList γ a (d .left)) (d .right)
  have hd' : IsCut γ r d' := fun t => by
    cases t
    exacts [dil_of ha (hd .left), hd .right]
  have HL := H d hd .left
  have HR := H d hd .right
  have HL' : SideOK γ r (dilList γ a (d .left)) .left := H d' hd' .left
  have hm' : ((dilList γ a (d .left)).out m).isSome := dil_some.2 hm
  have hi := idx_some HL hm
  have h1 := clock_eq HL HR (fun m m' x y hm hm' hx hy hi ht => ((hM d hd).2.2 m m' x y hm hm' hx hy).1 ⟨hi, ht⟩) hi
  have h2 := clock_eq HL' HR (fun m m' x y hm hm' hx hy hi ht => ((hM d' hd').2.2 m m' x y hm hm' hx hy).1 ⟨hi, ht⟩) hi
  obtain ⟨_, _, _, _, hp⟩ := entry_on HL hm
  obtain ⟨p0, p1, p2, -⟩ := on_runs hp Side.left.opp
  have e1 := piece_mass HL hm
  have e2 := piece_mass HL' hm'
  rw [dil_field hm] at e2
  refine e2.symm.trans (Eq.trans ?_ e1)
  have c1 := clock_add γ r _ _ HL ((d .left).idx m) p1
  have c2 := clock_add γ r _ _ HL' ((d .left).idx m) p1
  have ma : ((d .left).piece m).a Side.left.opp ∈ unitInterval := ⟨p0, p1.le.trans p2⟩
  have mb : ((d .left).piece m).b Side.left.opp ∈ unitInterval := ⟨p0.trans p1.le, p2⟩
  rw [h1 mb, h1 ma] at c1
  rw [h2 mb, h2 ma] at c2
  have hfin : clockOf γ r (d .right) .right ((d .left).idx m) (((d .left).piece m).a Side.left.opp) ≠ ⊤ := by
    have := clock_fin HR hi (p1.trans_le p2)
    exact (ENNReal.add_lt_top.2 this).ne
  exact (ENNReal.add_right_inj hfin).1 (c2.symm.trans c1)

/-- The length of an output bead, as a bead, is its inner length in the given chart. -/
theorem inner_beadLen {d : Side → CutData} (hd : IsCut γ r d) (H : ∀ d', IsCut γ r d' → ∀ s, SideOK γ r (d' s) s)
    (hM : ∀ d', IsCut γ r d' → Matched γ (d' .left) .right (d' .right) .left) {m : ℕ} (hm : ((d .left).out m).isSome) :
    Sk15.beadLen γ .right (Bead.of γ (fieldAt (d .left).out m)) = bankTotal γ (fieldAt (d .left).out m) .right :=
  Sk15.beadLen_eq fun _ ha => inner_dil hd H hM hm ha

end MoT.S15B2
