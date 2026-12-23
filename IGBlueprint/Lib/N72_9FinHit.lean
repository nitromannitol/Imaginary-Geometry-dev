import IGBlueprint.Lib.N72_9FinHitAsm
import IGBlueprint.Lib.N72_9FinHitLoc
import IGBlueprint.Lib.N72_8FinTopHel

/-!
# Node 72.9: the second step, `HitStep`

`RidStep`: the banks of the example ride at all their inner times. `nextStep_of`: so the left bank and the right bank on the next sheet go on together over the half-plane.
`hitStep_of_rid`: **`HitStep`** from 72.7 and `RidStep`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9FinHit
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin
open IGBlueprint.Lib.N72_8Fin (Rig Rid)

/-- **The banks of the example ride at all their inner times.** -/
def RidStep : Prop := ∃ C, Rig (dual boundaryConeExample.K) C ∧ ∀ᵐ x ∂boundaryConeExample.markedLaw, ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1,
  Rid C boundaryConeExample x s (boundaryConeExample.banks x s) t

/-- The next sheet is a half turn of the angle: `r = P/2`. -/
theorem ex_jump : jump boundaryConeExample = π * chi (dual boundaryConeExample.K) := by
  have hc : boundaryConeExample.c = 0 := N72_9FinCov.ex_c
  have ht : boundaryConeExample.circular.total = 0 := by
    have b : ∀ s, Word.total .bare s = 0 := fun s => by
      have : IsEmpty (Fin ((Word.bare).atSide s).length) := by cases s <;> exact Fin.isEmpty
      exact Finset.sum_of_isEmpty _
    have e : boundaryConeExample.circular = ⟨0, [(π, 0, 0)]⟩ := by
      show (⟨0, [] ++ [(π, boundaryConeExample.c - Word.total .bare .left - Word.total .bare .right, 0)] ++ []⟩ : CircleWord) = _
      rw [hc, b, b]; simp
    rw [e]; simp [CircleWord.total, CircleWord.ρ]
  have h2 : dual boundaryConeExample.K = 2 := by show (16 : ℝ) / 8 = 2; norm_num
  have h8 : √(8 : ℝ) = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  unfold jump CircleWord.strength
  rw [ht, h2]
  show 2 * π * ((2 / √2 - √2 / 2) + ((2 / √8 - √8 / 2) + (2 + 0) / (2 * √8))) = π * (2 / √2 - √2 / 2)
  rw [h8]
  field_simp
  nlinarith

/-- **The banks go on together over the half-plane.** -/
theorem nextStep_of (h : RidStep) : NextStep := by
  obtain ⟨C, hC, h⟩ := h
  have hK : 4 < boundaryConeExample.K := by show (4 : ℝ) < 8; norm_num
  have hk : chi (dual boundaryConeExample.K) ≠ 0 := (N28_4Fin.chi_pos' (N72_9Fin.Src.dual_pos (K := 8) (by norm_num))).ne'
  filter_upwards [h] with x h hs κ hκ hκs hr t ht w hw hcom hh
  obtain ⟨-, -, hocc⟩ := hs
  have hord := hocc.1.1
  have hR := (hord.1 .right).1
  have h1 : (boundaryConeExample.banks x .left).run t = coverShift 1 ((boundaryConeExample.banks x .right).run w) := by
    have h := congrArg Curve.finish hcom
    rwa [N60_4Fin.part_finish, N60_4Fin.part_finish, hr w (Ioo_subset_Icc_self hw)] at h
  obtain ⟨P, hP, hRP⟩ := shift_half.1 (h1 ▸ hh)
  exact go_next (N47_2Fin.dual_flowing hK) hC hk ex_jump (hord.1 .left).1 (next_simple hR hκ hr) hκ.cont hκs hκ.maps hr ht hw hcom hP hRP.symm (h .left t ht) (h .right w hw)

/-- **`HitStep`** from 72.7 and the rides of the banks. -/
theorem hitStep_of_rid (h7 : type_of% @IGBlueprint.n72_7) (h : RidStep) : HitStep := hitStep_of h7 (nextStep_of h)

end IGBlueprint.Lib.N72_9FinHit
