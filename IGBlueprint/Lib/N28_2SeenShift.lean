import IGBlueprint.Lib.N28_2Defs
import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N25_2Pin

/-! Node 28.2: a chosen reading is unchanged when a constant height is
moved between the field and the angle or the branch index. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5

theorem restrictField_shift_le {U V : Window} (hVU : V ≤ U) (h : Fld U) (c : ℝ) :
    restrictField V (shift h c) = shift (restrictField V h) c := by
  unfold shift
  rw [N4_1.restrictField_add hVU, N4_1.restrictField_regular hVU]
  exact MeasureTheory.locallyIntegrableOn_const c

theorem sheet_field_shift {U D : Window} (hD : D ≤ U) (p : Seed) (l : Sheet)
    (h : Fld U) (d : ℝ) : l.field D p (shift h d) = shift (l.field D p h) d := by
  unfold Sheet.field
  rw [restrictField_shift_le hD]
  unfold shift
  abel

theorem deck_deck (i j : ℤ) (w : ℂ) : deck i (deck j w) = deck (i+j) w := by
  unfold deck
  push_cast
  ring

theorem visible_congr {R : N27_5.Test} {D : Window} {H H' : Fld D} {a a' : Passage}
    {s : ℝ} (hI : a.I = a'.I) (hp : a.pos = a'.pos)
    (hH : shift H (-a.offset) = shift H' (-a'.offset))
    (h : Visible R H a s) : Visible R H' a' s := by
  unfold Visible Passage.piece at h ⊢
  rw [← hI, ← hp, ← hH]
  exact h

/-- Moving `n` periods into the field moves the branch index by `-n`;
the angle is read as the constant `θσ` in the field. -/
theorem seen_shift {R : N27_5.Test} {p : Seed} {U : Window} (h : Fld U) (γ : Ray)
    (θ s : ℝ) (n : ℤ)
    (hs : Seen R p (shift h (θ * p.σ + n * p.r)) (γ.addIndex n) 0 s) :
    Seen R p h γ θ s := by
  intro j ε hε
  obtain ⟨D, l, hL, hD, hpt, hsub, hz, hov, hmk, hvis⟩ := hs (j - n) ε hε
  have hDU : D ≤ U := fun x hx => hD.2 (subset_closure hx)
  have hlog : ∀ (V : Window) (t : ℝ),
      Ray.logPath V (γ.addIndex n) t = deck n (Ray.logPath V γ t) := fun V t =>
    N29_1.tipLog_addIndex (e := Ray.atClock V γ t) n t
  refine ⟨D, l, hL, hD, hpt, hsub, hz, hov, ?_, ?_⟩
  · unfold Sheet.marked at hmk ⊢
    have h1 : l.log (Ray.atPoint U l.z γ s) =
        deck (j - n) (Ray.logPath (around U l.z) (γ.addIndex n) s) := hmk
    rw [h1, hlog, deck_deck, sub_add_cancel]
  · have hv : deck (j - n) ∘ Ray.logPath (around U 0) (γ.addIndex n) =
        deck j ∘ Ray.logPath (around U 0) γ := by
      funext t
      simp only [Function.comp_apply, hlog, deck_deck, sub_add_cancel]
    have hline : Passage.fromRay U 0 (γ.addIndex n) p 0 (j - n) =
        { Passage.fromRay U 0 γ p θ j with offset := -0 * p.σ - ((j - n : ℤ) : ℝ) * p.r } := by
      unfold Passage.fromRay Passage.logLine
      simp only
      rw [hv]
      rfl
    rw [sheet_field_shift hDU, hline] at hvis
    refine visible_congr (a := { Passage.fromRay U 0 γ p θ j with
      offset := -0 * p.σ - ((j - n : ℤ) : ℝ) * p.r }) rfl rfl ?_ hvis
    have ho : (Passage.fromRay U 0 γ p θ j).offset = -θ * p.σ - (j : ℝ) * p.r := rfl
    rw [ho, N25_2Pin.shift_shift]
    congr 1
    push_cast
    ring

end IGBlueprint.Lib.N28_2
