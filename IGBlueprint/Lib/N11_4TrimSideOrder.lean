import IGBlueprint.Lib.N11_4TrimChoiceConn
import IGBlueprint.Lib.N11_4TrimFarSideStmt

/-!
# Node 11.4, redrawing: the angle order of the two closing rays

`SideOrder .redraw` from `FarTailOwnSide`: the closing point of the labelled side whose ray is the negative half
line has a larger argument than the point `η 0` of the barrier, the closing point of the other labelled side a
smaller one; a wall side has the closing angle `π` or `0`, and `0 < arg (η 0) < π`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval ComplexConjugate

namespace IGBlueprint.Lib.N11_4.Choice

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4

/-- The two sides have different physical rays. -/
theorem sideOrder_ray_ne (e : End) {t : Side} (h : e.turn '' t.physicalRay = realPt '' Iio 0) :
    e.turn '' t.opp.physicalRay ≠ realPt '' Iio 0 := by
  intro h'
  have hinj : Function.Injective e.turn := Function.LeftInverse.injective (g := e.turn) (tw_turn_turn e)
  have he : t.opp.physicalRay = t.physicalRay := (Set.image_injective.2 hinj) (h'.trans h.symm)
  have hreal : Function.Injective realPt := fun a b hab =>
    Complex.ofReal_injective (OnePoint.coe_injective hab)
  have hr : t.opp.ray = t.ray := (Set.image_injective.2 hreal) he
  have h1 : t.sign ∈ t.ray := by
    show 0 < t.sign * t.sign
    cases t <;> norm_num [Side.sign]
  rw [← hr] at h1
  have h2 : 0 < t.opp.sign * t.sign := h1
  cases t <;> norm_num [Side.sign, Side.opp] at h2

/-- The argument of a closing point does not depend on the reference height. -/
theorem sideOrder_dir {J₀ : Junction} {κ : Shape} {x₀ : MidChord} {D : ℝ} {t : Side} {P : Piece} {q : ℂ}
    (hP : J₀.flank κ t = some P) (hq : J₀.e.turn (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish = pt q) :
    dirOf J₀ κ x₀ D t = Complex.arg q := by
  unfold dirOf
  rw [hP]
  show Complex.arg (value (J₀.e.turn (dilation (Real.exp (J₀.e.sign * (D - x₀.D₀)))
    (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish))) = _
  rw [tw_turn_move J₀.e _ hq]
  show Complex.arg ((Real.exp (-(D - x₀.D₀)) : ℂ) * q) = _
  exact Complex.arg_real_mul q (Real.exp_pos _)

/-- **The order of the two closing rays.** -/
theorem sideOrder_of_farTailOwnSide (hfar : FarTailOwnSide) : SideOrder .redraw := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ hS _ _ _ D t ht
  obtain ⟨η, -, -, him, -, -, -, htail⟩ := hfar J₀ J₁ x₀ r₀ r₁ ρ N₀ B₀ hS.ends.ok₀ hS.ends.other hS.base
    hS.simple hS.room₀.1 _ rfl
  have h0 : 0 < (η 0).im := him 0 le_rfl
  have hπ : Complex.arg (η 0) < π :=
    lt_of_le_of_ne (Complex.arg_le_pi _) fun h => h0.ne' (Complex.arg_eq_pi_iff.1 h).2
  have hz : 0 < Complex.arg (η 0) :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h0.le) fun h => h0.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  have hopp := sideOrder_ray_ne J₀.e ht
  -- the closing angle of the side of the negative half line is beyond the barrier
  have hbig : Complex.arg (η 0) < dirOf J₀ .redraw x₀ D t := by
    cases hP : J₀.flank .redraw t with
    | none =>
      have e : dirOf J₀ .redraw x₀ D t = π := by
        unfold dirOf
        rw [hP]
        exact ite_eq_left ht
      rw [e]
      exact hπ
    | some P =>
      obtain ⟨q, hq, -, -, hneg, -⟩ := htail t P hP
      rw [sideOrder_dir hP hq]
      exact hneg ht
  -- the closing angle of the other side is before it
  have hsmall : dirOf J₀ .redraw x₀ D t.opp < Complex.arg (η 0) := by
    cases hP : J₀.flank .redraw t.opp with
    | none =>
      have e : dirOf J₀ .redraw x₀ D t.opp = 0 := by
        unfold dirOf
        rw [hP]
        exact ite_eq_right hopp
      rw [e]
      exact hz
    | some P =>
      obtain ⟨q, hq, -, -, -, hpos⟩ := htail t.opp P hP
      rw [sideOrder_dir hP hq]
      exact hpos hopp
  exact hsmall.trans hbig

end IGBlueprint.Lib.N11_4.Choice
