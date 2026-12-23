import IGBlueprint.Lib.N79_1RulRayPts
import IGBlueprint.Lib.N79_1PosStaLaw

/-!
# `LaunchStep`: the parts

* `HeightsStep` (**open**): for each line of the edge with rational data, or from the start, there is a mean off this line, and on both sides, also at
  contacts with the inner edge, it has the heights of a flow line with the true turn.
* `pick` (`N79_1RulLauPck`, proved): near a contact, and at the start, the held line runs along a line of the edge.
* `carry_strip` (`N79_1RulLauRng`, proved): two means have the same values at a common wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1PosSta (edgeWord)

/-- The data of a line of the edge in the clause `follows`: center, radius, and a rational height or the start. -/
abbrev Seat := ℚ × ℚ × Option ℚ

namespace Seat

def c (D : Seat) : ℝ := (D.1 : ℝ)
def ε (D : Seat) : ℝ := (D.2.1 : ℝ)

/-- The height at which the line begins. -/
def y (I : AnnularCut) (s : Bool) (D : Seat) : ℝ :=
  match D.2.2 with
  | none => if s then I.force else I.driver
  | some x => (x : ℝ)

/-- The conditions of the clause `follows`. -/
def ok (p : PairParameters) (I : AnnularCut) (s : Bool) (D : Seat) : Prop :=
  0 < D.ε ∧ 2 * D.ε < min π I.modulus ∧ |D.y I s - D.c| < D.ε ∧ (edgeWord p I s D.c D.ε (D.y I s)).ready

def line (p : PairParameters) (I : AnnularCut) (s : Bool) (D : Seat) (h : Fld I.window) : Curve :=
  I.edgeLine p s D.c D.ε (D.y I s) h

end Seat

/-- **The two sides of a line of the edge.** `S` is the turn of the secants of the simple curve `L`, with the true value: the secants from its
beginning on the inner edge point into the strip. With this turn `g` has the heights of a flow line, on both sides, also at contacts. -/
def Heights (p : PairParameters) (I : AnnularCut) (s : Bool) (L : Curve) (g : ℂ → ℝ) : Prop :=
  ∃ S : ℝ → ℝ → ℝ, liftedSecants (Ico 0 1) (fun t => value (L.run t)) S ∧ (∀ t ∈ Ioo (0 : ℝ) 1, |S 0 t| ≤ π / 2) ∧
    ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (α : ℂ → ℝ), Rim I L e 0 1 r f → Turns L e 0 1 r f S T α →
      Tendsto (fun w => turned p I g (f w) - chi p.q * α w) (𝓝[H] (0 : ℂ)) (𝓝 (Rai.level p s e))

/-- **Open.** The mean off a line of the edge, given the line and more, has the heights of a flow line. One line of the edge at a time, no held
line. -/
def HeightsStep : Prop := InAll fun p I second => ∀ D : Seat, D.ok p I (!second) → ∃ N : Fld I.window → Fld I.window,
  Splits (bg p I) (I.gaussian p) (fun h => h) (fun h => off I (D.line p I (!second) h)) N ∧
    ∀ᵐ h ∂I.gaussian p, Heights p I (!second) (D.line p I (!second) h) (hvalue (N h))

/-- A simple curve of the closed strip next to the inner edge, in a box of height less than `π`. -/
structure Hug (I : AnnularCut) (L : Curve) (c ε : ℝ) : Prop where
  simple : L.Simple
  small : 2 * ε < π
  near : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, L.run t = pt w ∧ 0 ≤ w.re ∧ w.re < I.modulus ∧ |w.im - c| ≤ ε

/-- Over the times in `(u,v)` the curve `A` runs along `L`, over the times in `(a,b)`, in the clock `τ`. -/
structure Run (A L : Curve) (u v a b : ℝ) (τ : ℝ → ℝ) : Prop where
  u0 : 0 ≤ u
  uv : u < v
  v1 : v ≤ 1
  a0 : 0 ≤ a
  b1 : b ≤ 1
  mono : StrictMonoOn τ (Ioo u v)
  cont : ContinuousOn τ (Ioo u v)
  maps : ∀ s ∈ Ioo u v, τ s ∈ Ioo a b
  run : ∀ s ∈ Ioo u v, A.run s = L.run (τ s)
  surj : ∀ r ∈ Ioo a b, ∃ s ∈ Ioo u v, τ s = r

end IGBlueprint.Lib.N79_1Rul.Lau
