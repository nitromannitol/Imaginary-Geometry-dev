import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_BankIncrement

/-! 27.1: the increment with real starting values and interior end values. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem BankChange {e : Side} {u v : unitInterval → ℂ} {B : unitInterval → ℝ}
    (cu : Continuous u) (cv : Continuous v) (cb : Continuous B)
    (nu : ∀ t, u t ≠ 0) (nv : ∀ t, v t ≠ 0)
    (hu : ∀ t, (u t).im ≤ 0) (hv : ∀ t, 0 ≤ e.sign * (v t).im)
    (hb : ∀ t, ArgOf (B t) (v t / u t))
    {r l : ℝ} (hr : 0 < e.sign * r) (hl : l < 0)
    (hu0 : u 0 = r) (hv0 : v 0 = l)
    (hu1 : (u 1).im < 0) (hv1 : 0 < e.sign * (v 1).im) :
    B 1 - B 0 = Flattening.halfArg e (v 1) - (u 1).arg - e.select 0 π := by

  have h := BankIncrement cu cv cb nu nv hu hv hb
  have hu1' : 0 < Side.sign .left * (u 1).im := by
    simp only [Side.sign]
    linarith
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  have hb0 : bankAngle e (v 0) - bankAngle .left (u 0) = e.select 0 π := by
    rw [hu0, hv0, BankReal e hl.ne, BankReal .left hr0, if_pos hl]
    cases e
    · have : r < 0 := by
        simp only [Side.sign] at hr
        linarith
      rw [if_pos this]
      simp [Side.sign, Side.select]
    · have : 0 < r := by
        simp only [Side.sign] at hr
        linarith
      rw [if_neg (not_lt.2 this.le)]
      simp [Side.sign, Side.select]
  rw [h, hb0, (BankPrincipal hv1).1.trans (BankPrincipal hv1).2.symm, (BankPrincipal hu1').1]

end IGBlueprint.Lib.N27_1
