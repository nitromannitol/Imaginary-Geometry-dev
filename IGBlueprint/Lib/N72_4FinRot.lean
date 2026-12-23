import IGBlueprint.Lib.N61_3FinKer
import IGBlueprint.Lib.N28_2P3Opn
import IGBlueprint.Lib.N28_1FinSide
import IGBlueprint.Lib.N34_5FinDskLaw
import IGBlueprint.Lib.N35_2FinFused

/-!
# Node 72.4: the disk law with the mark at the driver, from every start

`one_rot`: the law of the word with driver and mark at `w'` is the image of the law of the word whose mark is one turn below its driver `w`: the path is
turned, the mark is counted in the next turn, the field is turned and moved by a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin.Rad (Turns kernel_image rot)
open IGBlueprint.Lib.N40_2Rep (tw turnA measurable_turnA radial_tw innovation_turnA)

variable {q β C C' ρ w w' : ℝ}

/-- The path of the turned word. -/
def pth (θ : ℝ) (r : Radial) : Radial := N20_1R.Sh (2 * π) (turnA 1 θ r)

theorem pth_W (θ : ℝ) (r : Radial) : (pth θ r).W = fun t => r.W t + θ := rfl
theorem pth_life (θ : ℝ) (r : Radial) : (pth θ r).life = r.life := rfl

theorem rec_legal (hρ : -2 < ρ) (w : ℝ) : (CircleWord.reciprocal w (w - 2 * π) ρ).legal := N28_2P3.one_legal hρ (by
  rw [sub_add_cancel, sub_self]; exact ⟨le_rfl, by positivity⟩)

theorem one_legal' (hρ : -2 < ρ) (w : ℝ) : (CircleWord.one w w ρ).legal := by
  have := N35_2Fin.one_legal (w := w) (x := 0) ⟨le_rfl, by positivity⟩ hρ
  rwa [add_zero] at this

theorem turns_pth (hq : 0 < q) (hρ : -2 < ρ) :
    Turns q β (w' - w) (.reciprocal w (w - 2 * π) ρ) (.one w' w' ρ) (pth (w' - w)) := by
  have ht := N61_3Fin.turns_turnA (β := β) hq (rec_legal hρ w).1 (w' - w)
  have hb : tw (w' - w) (CircleWord.reciprocal w (w - 2 * π) ρ) = CircleWord.reciprocal w' (w' - 2 * π) ρ := by
    show (⟨w + (w' - w), [(w - 2 * π + (w' - w), ρ, 1)]⟩ : CircleWord) = ⟨w', [(w' - 2 * π, ρ, 1)]⟩
    rw [show w + (w' - w) = w' by ring, show w - 2 * π + (w' - w) = w' - 2 * π by ring]
  rw [hb] at ht
  have hS := N20_1R.measurable_Sh (2 * π)
  refine ⟨hS.comp ht.meas, ?_, fun r hr t => ?_, fun r hr t z => ?_, fun r hr => ht.life r hr⟩
  · have h1 := N28_1Fin.radial_reciprocal_map (q := q) (μ := β / Real.sqrt q) (w := w') (v := w' - 2 * π) hρ (by
      rw [sub_add_cancel, sub_self]; exact ⟨le_rfl, by positivity⟩)
    rw [sub_add_cancel, sub_self] at h1
    have h2 : OneRadial q ρ (β / Real.sqrt q) w' 0 = radial q (β / Real.sqrt q) (.one w' w' ρ) := by unfold OneRadial; rw [add_zero]
    rw [← h2, ← h1, ht.law, Measure.map_map hS ht.meas]; rfl
  · rw [← ht.inn r hr t]
    show (((turnA 1 (w' - w) r).W t - w' + (∑ i : Fin 1, _) / 2) / Real.sqrt q - β * t) = ((turnA 1 (w' - w) r).W t - w' + (∑ i : Fin 1, _) / 2) / Real.sqrt q - β * t
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    have e : (N20_1R.Sh (2 * π) (turnA 1 (w' - w) r)).gap (CircleWord.one w' w' ρ) (0 : Fin 1) =
        (turnA 1 (w' - w) r).gap (CircleWord.reciprocal w' (w' - 2 * π) ρ) (0 : Fin 1) := by
      funext u
      show (turnA 1 (w' - w) r).V 0 u + 2 * π + 2 * π * ((0 : ℤ) : ℝ) - (turnA 1 (w' - w) r).W u =
        (turnA 1 (w' - w) r).V 0 u + 2 * π * ((1 : ℤ) : ℝ) - (turnA 1 (w' - w) r).W u
      push_cast; ring
    show ((turnA 1 (w' - w) r).W t - w' + (ρ * cotInt ((N20_1R.Sh (2 * π) (turnA 1 (w' - w) r)).gap (CircleWord.one w' w' ρ) (0 : Fin 1)) t) / 2) / Real.sqrt q - β * t = _
    rw [e]; rfl
  · exact ht.poi r hr t z

/-- **The disk law from every start.** -/
theorem one_rot (hq : 0 < q) (hρ : -2 < ρ) (β C C' w w' : ℝ) : ∃ d : ℝ, diskK q β C' (.one w' w' ρ) =
    (diskK q β C (.reciprocal w (w - 2 * π) ρ)).map fun x => (pth (w' - w) x.1, rot (-(w' - w)) d x.2) := by
  have ha := rec_legal hρ w
  have hb := one_legal' hρ w'
  refine ⟨C' - (w' + ρ * w' / 2) / Real.sqrt q - (C - (w + ρ * (w - 2 * π) / 2) / Real.sqrt q), ?_⟩
  refine kernel_image hq ha.1 (N24_2Fin.not_killed_of_legal ha) hb.1 (N24_2Fin.not_killed_of_legal hb) (turns_pth hq hρ) fun z _ => ?_
  have h1 : (CircleWord.one w' w' ρ).harmonic q C' z =
      C' - (w' + ρ * w' / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w')).arg - ρ / Real.sqrt q * (1 - z * cis (-w')).arg :=
    N34_5FinDsk.harm_rec q C' w' w' ρ z
  have e1 : ∀ x y : ℝ, cis (x + y) = cis x * cis y := fun x y => by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cis (2 * π) = 1 := by unfold cis; push_cast; exact Complex.exp_two_pi_mul_I
  have e3 : cis (-(w' - w)) * z * cis (-w) = z * cis (-w') := by
    rw [mul_comm (cis _) z, mul_assoc, ← e1]; congr 2; ring
  have e4 : cis (-(w - 2 * π)) = cis (-w) := by rw [neg_sub, sub_eq_add_neg, e1, e2, one_mul]
  rw [h1, N34_5FinDsk.harm_rec, e4, e3]
  ring

end IGBlueprint.Lib.N72_4Fin
