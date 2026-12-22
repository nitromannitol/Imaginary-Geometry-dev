import IGBlueprint.Lib.N10_7Defs
import IGBlueprint.Lib.N10_7Girs

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # The objects of the sub-root of `outward107` (node 10.7). -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint IGBlueprint.Lib

abbrev Rec107 := Curve × Word × Bool × SphereMap

abbrev Past107 :=
  (Option (ℕ → Rec107) × (ℕ → Rec107)) × Curve × SphereMap × (ℝ × ℝ)

def word107 (i : Leg) (p : Past107) : Word := (p.1.2 i.2).2.1

def Exits107 (R : ℝ) (c : Curve) : Prop := ∃ t ∈ unitInterval, c.run t ∈ farSet107 R

/-- After leaving radius `R` the image curve meets `N` again. -/
def Returns107 (R : ℝ) (f : SphereMap) (N : Set Sph) (c : Curve) : Prop :=
  ∃ s ∈ unitInterval, ∃ t ∈ unitInterval, s ≤ t ∧
    c.run s ∈ farSet107 R ∧ f (c.run t) ∈ N

/-- The side of the reference domain which carries the wall marks. -/
def side107 (s : Side) (e : End) : Side := if e = .top then s.opp else s

/-- Away from the wall side `t` the word `w` has only the marks of `w0`. -/
def Clean107 (t : Side) (w0 w : Word) : Prop :=
  t.opp.select w.left w.right = t.opp.select w0.left w0.right

/-- The conditions on a chart used by the return estimates. -/
def Chart107 (f : SphereMap) (e : End) (d : ℝ) : Prop :=
  (∃ U ⊆ half, ChordChart f U (f (pt 0)) (f pole)) ∧
  f (pt 0) ∈ e.near (d/2) ∧ f pole ∉ e.near (d/2) ∧
  f (pt Complex.I) ∉ e.near (d/4)

/-- The least `N` such that the word dilated by `N+1` has all its new marks far away. -/
def idx107 (n : ℕ) (W : ℝ) (w0 w : Word) : ℕ :=
  sInf {N : ℕ | (N61_1.wdil ((N : ℝ)+1) w).ready ∧ FarExt n W w0 (N61_1.wdil ((N : ℝ)+1) w)}

/-- A good past of the far leg.  The word is dilated by `a = idx107 + 1` and the chart
is read in the coordinate `z / a`; `a = 1` when the new marks are already far. -/
def Good107 (r : SideRun) (e : End) (i : Leg) (d : ℝ) (n : ℕ) (W : ℝ)
    (p : Past107) : Prop :=
  (word107 i p).ready ∧
  FarExt n W (base107 r.k r.s e r.u)
    (N61_1.wdil ((idx107 n W (base107 r.k r.s e r.u) (word107 i p) : ℝ)+1) (word107 i p)) ∧
  Chart107 (p.2.2.1 ∘ dilation
    ((idx107 n W (base107 r.k r.s e r.u) (word107 i p) : ℝ)+1)⁻¹) e d ∧
  p.2.2.1 '' closure (r.outside i).physicalRay ∩ e.near (d/2) =
    closure r.s.physicalRay ∩ e.near (d/2) ∧
  p.2.2.1 '' closure (r.outside i).opp.physicalRay ∩ e.near (d/2) =
    r.M.trace ∩ e.near (d/2) ∧
  Clean107 (r.outside i) (base107 r.k r.s e r.u) (word107 i p)

end IGBlueprint.Lib.N10_7
