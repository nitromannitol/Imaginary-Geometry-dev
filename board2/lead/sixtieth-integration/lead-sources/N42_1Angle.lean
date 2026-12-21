import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N5_2Y

/-! The cumulative readings of the angle change in `SwitchState.turn`.
A later angle of diameter at most π keeps both ordinary banks protected.
On a traversed original interval the rear reading is `-2 - v`. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real

namespace IGBlueprint.Lib.N42_1Angle

/-- The change of cumulative weight at the extreme permitted angle. -/
theorem chi_lam_ratio {k : ℝ} (hk : 0 < k) : π * (chi k / lam k) = -avoid k := by
  unfold chi lam QuantumZipper.chiC InteractingSLE.sleLambda avoid
  have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hp : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp
  nlinarith [Real.sq_sqrt hk.le]

/-- All angle changes allowed by a boundary plan have magnitude at most the
ordinary boundary avoidance weight. -/
theorem turn_delta_bound {k θ φ : ℝ} (hk : flowing k) (h : |φ - θ| ≤ π) :
    |(φ - θ) * chi k / lam k| ≤ -avoid k := by
  have hn : 0 ≤ chi k / lam k := by
    have hp := chi_lam_ratio hk.1
    have ha : 0 < -avoid k := by unfold avoid; linarith [hk.2]
    exact nonneg_of_mul_nonneg_right (hp.symm ▸ ha.le) Real.pi_pos
  rw [mul_div_assoc, abs_mul, abs_of_nonneg hn, ← chi_lam_ratio hk.1]
  exact mul_le_mul_of_nonneg_right h hn

/-- Adding the zero-position increments in `SwitchState.turn` changes each
cumulative by the signed angle increment, even through coincident marks. -/
theorem turn_cum (w : Word) (s : Side) (δ r : ℝ) (hr : 0 ≤ r) :
    (⟨(0,-δ)::w.left,(0,δ)::w.right⟩ : Word).cum s r = w.cum s r + s.sign * δ := by
  rw [N61_1.cum_eq, N61_1.cum_eq]
  cases s <;> simp [Word.atSide, Side.select, Side.sign, hr] <;> ring

/-- Old exposed banks of nonnegative cumulative at their creation angle
stay protected at every subsequent letter of the plan. -/
theorem protected_after_turn {k θ φ : ℝ} (hk : flowing k) (h : |φ - θ| ≤ π)
    (w : Word) (s : Side) {r : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w.cum s r) :
    avoid k ≤ (⟨(0,-((φ-θ)*chi k/lam k))::w.left,
        (0,(φ-θ)*chi k/lam k)::w.right⟩ : Word).cum s r := by
  rw [turn_cum w s _ r hr]
  have hδ := abs_le.1 (turn_delta_bound hk h)
  cases s <;> simp only [Side.sign] <;> linarith

/-- A traversed forward interval with reading at most -2 gives a
nonnegative rear reading. The permitted original-ray strict bound also
ensures the rear reading is below the opposite avoidance cutoff. -/
theorem rear_reading {k v : ℝ} (hl : avoid k - 2 < v) (hv : v ≤ -2) :
    0 ≤ -2 - v ∧ -2 - v < -avoid k := by constructor <;> linarith

/-- Zero-position angle increments preserve the force-point ordering. -/
theorem turn_ordered {w : Word} (hw : w.ordered) (δ : ℝ) :
    (⟨(0,-δ)::w.left,(0,δ)::w.right⟩ : Word).ordered := by
  let u : Word := ⟨(0,-δ)::w.left,(0,δ)::w.right⟩
  have hl : u.xL = Fin.cons 0 w.xL := by
    funext i
    cases i using Fin.cases <;> rfl
  have hr : u.xR = Fin.cons 0 w.xR := by
    funext i
    cases i using Fin.cases <;> rfl
  change InteractingSLE.IsOrderedForceWord u.xL u.xR
  rw [hl,hr]
  exact ⟨(N5_2.antitone_cons_zero hw.1 hw.2.1).1,
    (N5_2.antitone_cons_zero hw.1 hw.2.1).2,
    (N5_2.monotone_cons_zero hw.2.2.1 hw.2.2.2).1,
    (N5_2.monotone_cons_zero hw.2.2.1 hw.2.2.2).2⟩

end IGBlueprint.Lib.N42_1Angle

#print axioms IGBlueprint.Lib.N42_1Angle.chi_lam_ratio
#print axioms IGBlueprint.Lib.N42_1Angle.turn_delta_bound
#print axioms IGBlueprint.Lib.N42_1Angle.turn_cum
#print axioms IGBlueprint.Lib.N42_1Angle.protected_after_turn
#print axioms IGBlueprint.Lib.N42_1Angle.rear_reading

#print axioms IGBlueprint.Lib.N42_1Angle.turn_ordered
