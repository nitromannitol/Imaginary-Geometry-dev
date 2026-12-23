import IGBlueprint.Lib.N59_2FinBase

/-!
# The deck of the cover

`coverDisk_shift`: the cover of the disk is invariant under the deck translations.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.CoverDeck

open IGBlueprint IGBlueprint.Lib.N59_2Fin

theorem coverDisk_shift (u : ℂ) (n : ℤ) (x : Sph) :
    coverDisk u (coverShift n x) = coverDisk u x := by
  by_cases h : x = pt 0
  · rw [h, coverShift_zero]
  obtain ⟨w, hw⟩ : ∃ w, exchange x = pt w := by
    induction x using OnePoint.rec with
    | infty => exact ⟨0, exchange_pole⟩
    | coe z => exact ⟨_, exchange_of_ne fun e => h (by rw [e]; rfl)⟩
  have hx : x = exchange (pt w) := by
    rw [← hw]
    exact (N3_2.exchange_exchange x).symm
  show coverDisk u (exchange (translate (fullTurn*n) (exchange x))) = _
  rw [hw, translate_pt, coverDisk_exchange, hx, coverDisk_exchange]
  congr 2
  rw [mul_add, Complex.exp_add]
  have : Complex.exp (Complex.I * ((fullTurn : ℂ) * n)) = 1 := by
    rw [show Complex.I * ((fullTurn : ℂ) * n) = n * (2 * π * Complex.I) by
      unfold fullTurn; push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [this, mul_one]

end IGBlueprint.Lib.CoverDeck
