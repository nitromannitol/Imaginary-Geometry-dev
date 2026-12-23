import IGBlueprint.Lib.N79_1RulOrdAbv
import IGBlueprint.Lib.N79_1PosLanLin
import IGBlueprint.Lib.N27_5TravelRuns

/-!
# Step 1b of 79.1, `OrderStep`: common translates of an ordered pair

`Pair.shift`: the two conclusions of `Pair` for the translates by the same number of turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulOrd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k M : ℝ} {x y X Y : Passage} {a b : ℂ}

theorem deck_eq (j : ℤ) (z : ℂ) : deck j z = z + ((fullTurn * j : ℝ) : ℂ) * Complex.I := by unfold deck; push_cast; ring

theorem deck_deck (i j : ℤ) (z : ℂ) : deck i (deck j z) = deck (j + i) z := by unfold deck; push_cast; ring

theorem deck_zero (z : ℂ) : deck 0 z = z := by unfold deck; simp

/-- A piece of a translate is the translate of the piece. -/
theorem piece_shift (hx : Continuous x.pos) {j : ℤ} (hX : X.pos = deck j ∘ x.pos) (s u : ℝ) :
    X.piece s u = (x.piece s u).map (Homeomorph.onePointCongr (Homeomorph.addRight ((fullTurn * j : ℝ) * Complex.I))) := by
  have hc : Continuous fun r : ℝ => pt (x.pos (s + (u - s) * r)) :=
    OnePoint.continuous_coe.comp (hx.comp (continuous_const.add (continuous_const.mul continuous_id)))
  unfold Passage.piece
  rw [N27_5.map_ofFun_on hc.continuousOn isCompact_univ (Homeomorph.continuous _).continuousOn (mapsTo_univ _ _)]
  congr 1
  funext r
  rw [hX]
  exact congrArg pt (deck_eq j _)

theorem piece_unshift (hx : Continuous x.pos) (hy : Continuous y.pos) {j : ℤ} (hX : X.pos = deck j ∘ x.pos) (hY : Y.pos = deck j ∘ y.pos)
    {s u t v : ℝ} (e : X.piece s u = Y.piece t v) : x.piece s u = y.piece t v := by
  have hdc : Continuous (deck j) := by
    have : deck j = fun z => z + ((fullTurn * j : ℝ) : ℂ) * Complex.I := funext (deck_eq j)
    rw [this]; exact continuous_id.add continuous_const
  have h1 : x.pos = deck (-j) ∘ X.pos := by
    funext r; rw [hX]; show _ = deck (-j) (deck j _); rw [deck_deck, add_neg_cancel, deck_zero]
  have h2 : y.pos = deck (-j) ∘ Y.pos := by
    funext r; rw [hY]; show _ = deck (-j) (deck j _); rw [deck_deck, add_neg_cancel, deck_zero]
  rw [piece_shift (by rw [hX]; exact hdc.comp hx) h1, piece_shift (by rw [hY]; exact hdc.comp hy) h2, e]

theorem deck_proper (hx : ProperLine x.pos) {j : ℤ} (hX : X.pos = deck j ∘ x.pos) : ProperLine X.pos := by
  rw [hX]; exact N79_1PosLan.translate_proper hx j

theorem Pair.shift (h : Pair k M x y a b) {j : ℤ} (hX : X.pos = deck j ∘ x.pos) (hY : Y.pos = deck j ∘ y.pos) :
    X.lower Y ∧ ¬ X.sharedAny Y := by
  have hx := deck_proper h.fst.line hX
  have hy := deck_proper h.snd.line hY
  constructor
  · have h0 : N29_1.Above x.pos y.pos := h.lower.2.2.2
    have h1 : range Y.pos ⊆ closure (upSet X.pos) := by
      have h2 := N29_1.above_translate (fullTurn * j) h0
      have eX : X.pos = fun t => x.pos t + ((fullTurn * j : ℝ) : ℂ) * Complex.I := by rw [hX]; funext t; exact deck_eq j _
      have eY : Y.pos = fun t => y.pos t + ((fullTurn * j : ℝ) : ℂ) * Complex.I := by rw [hY]; funext t; exact deck_eq j _
      rw [eX, eY]; exact h2
    have h2 := N29_5Fin.below_of_up hx hy h1
    refine ⟨h2.1, h2.2, ?_, h1⟩
    rintro _ ⟨t, rfl⟩
    exact (N29_5Fin.mem_closure_downSet hy).2 (h2.down hx t)
  · rintro ⟨s, -, u, -, t, -, v, -, hsu, htv, e⟩
    exact h.not_shared ⟨s, by rw [h.fst.I]; trivial, u, by rw [h.fst.I]; trivial, t, by rw [h.snd.I]; trivial, v, by rw [h.snd.I]; trivial,
      hsu, htv, piece_unshift h.fst.line.cont h.snd.line.cont hX hY e⟩

end IGBlueprint.Lib.N79_1RulOrd
