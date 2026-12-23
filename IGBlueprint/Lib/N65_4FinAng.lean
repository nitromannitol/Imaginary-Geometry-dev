import IGBlueprint.Lib.N65_4FinDefs
import IGBlueprint.Lib.N65_1FinDefs

/-!
# Node 65.4: the angle of the walk in the witness of 65.1

In `N65_1Fin.body` the walk behind the cut has the angle `σ.θ - σ.sign*b/χ`, with `σ` the side of the fusion and `b` the forward gap. `gap_angle`: this
is the angle of the physical colour of the bank with `m ≥ 1` whole turns to the side `σ.opp`, on which the visit lies.
-/

set_option autoImplicit false
noncomputable section

open scoped Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Fusion (forwardGap)

theorem witness_angle (σ e : Side) (χ w : ℝ) (hχ : χ ≠ 0) (hw : 0 < w) (P : ℝ) (hP : P = 2 * π * χ) :
    ∃ m : ℕ, m ≠ 0 ∧ σ.θ - σ.sign * (((1 : ℝ) + ⌊w⌋ - e.select (1/2) 0) * P) / χ = turnAngle (σ.orient e) σ.opp m := by
  have h0 : 0 ≤ ⌊w⌋ := Int.floor_nonneg.2 hw.le
  refine ⟨1 + ⌊w⌋.toNat, by omega, ?_⟩
  have h1 : ((⌊w⌋.toNat : ℕ) : ℝ) = (⌊w⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  unfold turnAngle
  rw [hP]; push_cast; rw [h1]
  cases σ <;> cases e <;> simp [Side.θ, Side.orient, Side.opp, Side.sign, Side.select] <;> field_simp <;> ring

/-- **The angle of the witness.** -/
theorem gap_angle (d : Fusion) (e : Side) {w : ℝ} (hw : 0 < w) (hχ : chi (dual d.K) ≠ 0) : ∃ m : ℕ, m ≠ 0 ∧
    (Fusion.side d).θ - (Fusion.side d).sign * forwardGap d e w / chi (dual d.K) = turnAngle ((Fusion.side d).orient e) (Fusion.side d).opp m :=
  witness_angle (Fusion.side d) e _ w hχ hw _ rfl

end IGBlueprint.Lib.N65_4Fin
