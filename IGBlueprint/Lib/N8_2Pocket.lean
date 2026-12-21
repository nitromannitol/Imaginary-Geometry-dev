import IGBlueprint.Lib.N6_6PocketSpec
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N5_2RayGeometry
import IGBlueprint.Lib.N8_2PocketTop

/-!
# Node 8.2: the incident pocket of the middle arc (C1 board draft, not compiled)

Needs the S08-free extraction `N6_6PocketSpec` (see EXTRACTION-REQUEST.md): the declarations
`N6_6Pocket.{sign_ne_zero, sign_mul_self, ispec_of_chart, exists_base, exists_ispec}` moved, with
unchanged names, into a module without `N15_6Q`, since `N6_6Pocket`'s closure contains S08
(N15_6Q → N15_6P → Arms … S10Last → S08).

* `realPt_sign_notMem_trace`: the real point `±1` is off a middle arc.
* `incident_side_left`: the incident pocket at `-1` is a left pocket.
* `continuousOn_incident`: the incident pocket chart of a middle arc on either side is continuous on
  `closure half`. This is the hypothesis `hch` of `N8_2Shield.shieldLimit_of_walks`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N8_2Pocket
open IGBlueprint IGBlueprint.Lib

theorem realPt_sign_notMem_trace {M : Curve} (hm : Middle M) (s : Side) :
    realPt s.sign ∉ M.trace := by
  intro hx
  rcases N5_2.trace_open_or_endpoint M hx with ho | he
  · exact N8_2PocketTop.realPt_notMem_half _ (hm.2.2 ho)
  · rcases he with h0 | h1
    · -- `M.start = pt 0`
      have h := h0.trans hm.1.1
      have e : ((s.sign : ℝ) : ℂ) = 0 := OnePoint.coe_injective h
      have : s.sign = 0 := by exact_mod_cast e
      cases s <;> norm_num [Side.sign] at this
    · -- `M.finish = pole`
      exact OnePoint.coe_ne_infty _ ((show realPt s.sign = M.finish from h1).trans hm.1.2.1)

/-- **The incident pocket chart of a middle arc is continuous on the closed upper half.** -/
theorem continuousOn_incident {M : Curve} (hm : Middle M) (s : Side) :
    ContinuousOn (incident M s.sign).chart (closure half) :=
  (N9_8.incident_spec (N6_6Pocket.exists_ispec hm.2.1 hm.1.1 hm.1.2.1 hm.1.2.2
    (realPt_sign_notMem_trace hm s))).1.2.2.2.2.1.1.1.2

/-- The incident pocket at `-1` of a middle arc is a witness of `ispec M (-1)`. -/
theorem incident_ispec {M : Curve} (hm : Middle M) :
    N9_8.ispec M (-1) (incident M Side.left.sign) :=
  N9_8.incident_spec (N6_6Pocket.exists_ispec hm.2.1 hm.1.1 hm.1.2.1 hm.1.2.2
    (realPt_sign_notMem_trace hm .left))

/-- The incident pocket at `-1` of a middle arc lies on the left. -/
theorem incident_side_left {M : Curve} (hm : Middle M) :
    (incident M Side.left.sign).side = .left :=
  N9_8.side_left (incident_ispec hm)

end IGBlueprint.Lib.N8_2Pocket
