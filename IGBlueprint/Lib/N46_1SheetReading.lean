import IGBlueprint.S29Off
import IGBlueprint.S29Cones
import IGBlueprint.S27Common
import IGBlueprint.Lib.N46_1RunsOn
import IGBlueprint.Lib.N21_1ParamWord
import IGBlueprint.Lib.N21_2

/-! Node 46.1: the sheet which the first arm joins is a measurable function of its mark,
given that one bank reading of the arm sits a known number of periods below a value read
off its curves. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- From a bank reading `V - n r` of the mark, the integer `n`. -/
theorem sheet_reading_of (p : Seed) (hr : 0 < p.r) (u : ℂ)
    (I : (ℚ → Option Curve) → ℚ × ℚ × ℚ × ℚ) (V : (ℚ → Option Curve) → ℝ)
    (hI : Measurable I) (hV : Measurable V)
    (h : ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
      RunsOn p (sectorWalls p x.rep) (regularArms p x.rep u).1 n →
      (regularPair p x.rep u).1.2 (I (regularPair p x.rep u).1.1).1
          (I (regularPair p x.rep u).1.1).2.1 (I (regularPair p x.rep u).1.1).2.2.1
          (I (regularPair p x.rep u).1.1).2.2.2 =
        some (V (regularPair p x.rep u).1.1 - n * p.r)) :
    ∃ R : RegularMark → ℤ, Measurable R ∧ ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
      RunsOn p (sectorWalls p x.rep) (regularArms p x.rep u).1 n →
      R (regularPair p x.rep u).1 = n := by
  let G : RegularMark × (ℚ × ℚ × ℚ × ℚ) → ℝ := fun z =>
    (z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).getD 0
  have hG : Measurable G := measurable_from_prod_countable_left fun i =>
    (N21_1Pair.measurable_option_getD (0 : ℝ)).comp
      ((measurable_pi_apply i.2.2.2).comp ((measurable_pi_apply i.2.2.1).comp
        ((measurable_pi_apply i.2.1).comp ((measurable_pi_apply i.1).comp measurable_snd))))
  refine ⟨fun m => ⌊(V m.1 - G (m, I m.1)) / p.r⌋, ?_, ?_⟩
  · exact Int.measurable_floor.comp (((hV.comp measurable_fst).sub
      (hG.comp (measurable_id.prodMk (hI.comp measurable_fst)))).div_const _)
  · filter_upwards [h] with x hx n hn
    have e : G ((regularPair p x.rep u).1, I (regularPair p x.rep u).1.1) =
        V (regularPair p x.rep u).1.1 - n * p.r := by
      dsimp only [G]
      rw [hx n hn]
      rfl
    rw [e, sub_sub_cancel, mul_div_cancel_right₀ _ hr.ne', Int.floor_intCast]

end IGBlueprint.Lib.N46_1
