import MoT.S05M4E
import MoT.S05M4A
import MoT.S09D2A

/-!
# Piece 9d1, part B: the area-one chart is a Borel function of the field

`one γ : HField → HField` is Borel on all fields, and it is `unitChart γ .area` on each field in which the half-disks have area one at exactly one radius.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D1

open Anc S09D2 S05M4

variable {γ : ℝ}

/-- The supremum of the radii with area less than one. -/
def rad (γ : ℝ) (h : HField) : ℝ≥0∞ :=
  ⨆ q : ℚ, if 0 < (q : ℝ) ∧ Gauge.area.size γ univ h q < 1 then ENNReal.ofReal q else 0

theorem measurable_rad (γ : ℝ) : Measurable (rad γ) :=
  Measurable.iSup fun q => Measurable.ite ((MeasurableSet.const _).inter (measurableSet_lt (measurable_size γ .area q) measurable_const))
    measurable_const measurable_const

theorem rad_eq {h : HField} {x : ℝ} (hx : IsRoot (Gauge.area.size γ univ h) 1 x) : rad γ h = ENNReal.ofReal x := by
  refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun c hc => ?_)
  · split_ifs with h1
    · exact ENNReal.ofReal_le_ofReal (le_of_not_gt fun h2 => ((hx.lt q h1.1).1 h2).not_gt h1.2)
    · exact zero_le
  · have hc' : c ≠ ⊤ := (hc.trans_le le_top).ne
    rw [ENNReal.lt_ofReal_iff_toReal_lt hc'] at hc
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hc
    have h0 : 0 < (q : ℝ) := ENNReal.toReal_nonneg.trans_lt h1
    refine lt_of_lt_of_le ((ENNReal.lt_ofReal_iff_toReal_lt hc').2 h1) (le_iSup_of_le q ?_)
    rw [ite_eq_left ⟨h0, lt_of_le_of_ne (not_lt.1 fun h3 => ((hx.lt q h0).2 h3).not_gt h2) fun h3 => h2.ne (hx.only q h0 h3)⟩]

/-- The area-one chart, a Borel function of every field. -/
def one (γ : ℝ) (h : HField) : HField := if 0 < (rad γ h).toReal then dl γ (rad γ h).toReal h else 0

theorem one_eq {h : HField} {x : ℝ} (hx : IsRoot (Gauge.area.size γ univ h) 1 x) : one γ h = unitChart γ .area h := by
  unfold one unitChart
  rw [rad_eq hx, ENNReal.toReal_ofReal hx.pos.le, ite_eq_left hx.pos, scaleOf_eq hx, rescale_eq]; rfl

attribute [local irreducible] rad dl

theorem measurable_one' (γ : ℝ) : Measurable (one γ) := by
  have h1 := (measurable_rad γ).ennreal_toReal
  have e : one γ = fun h => if 0 < (rad γ h).toReal then dl γ (Real.exp (Real.log (rad γ h).toReal)) h else 0 := by
    funext h
    unfold one
    split_ifs with h0
    · rw [Real.exp_log h0]
    · rfl
  have h2 : Measurable fun h : HField => (h, Real.log (rad γ h).toReal) := measurable_id.prodMk (Real.measurable_log.comp h1)
  have h3 : Measurable fun h : HField => dl γ (Real.exp (Real.log (rad γ h).toReal)) h :=
    Measurable.comp (g := fun q : HField × ℝ => dl γ (Real.exp q.2) q.1) (measurable_dl γ) h2
  have h4 : MeasurableSet {h : HField | 0 < (rad γ h).toReal} := measurableSet_lt measurable_const h1
  have h5 : Measurable fun _ : HField => (0 : HField) := measurable_const
  rw [e]
  exact Measurable.ite h4 h3 h5

end MoT.S09D1
