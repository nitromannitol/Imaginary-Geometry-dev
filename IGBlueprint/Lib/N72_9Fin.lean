import IGBlueprint.S72ThresholdData
import IGBlueprint.S72Collision
import IGBlueprint.Lib.N72_9FinOne

/-!
# Node 72.9, "Proper-domain counterexamples at eight": the assembly

The first half is proved (`Cut.firstHalf`, from 72.1 alone). The second half is split into three steps, for the profile `boundaryConeExample`:
* `CoverStep`: in the logarithmic coordinate the band meets the imaginary axis exactly in one interval `[e - 2π, e]`, with `0 < e < 2π`.
* `HitStep`: the projections of the two banks are the same path up to its first point on the circle.
* `ArcStep`: with these `e`, `t`, `v` the left bank is at `e` at the time `t`, and the two banks then run along the two arcs.
`n72_9_of_steps`: they give 72.9.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Real

namespace IGBlueprint.Lib.N72_9Fin
open IGBlueprint IGBlueprint.Lib.N72_9Fin.Cut

/-- The points of the circle in the band, on the cover: one turn, which ends at `e` and contains the opening. -/
def Covered (Z : BankPair) (e : ℝ) : Prop :=
  e ∈ Ioo (0 : ℝ) fullTurn ∧ ∀ y : ℝ, kp ((y : ℂ) * Complex.I) ∈ Z.closed ↔ y ∈ Icc (e - fullTurn) e

/-- The two banks project to one path up to the first point of the circle. -/
def Joint (Z : BankPair) (t v : ℝ) : Prop :=
  t ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo (0 : ℝ) 1 ∧
    ((Z .left).part 0 t).map coneProjection = ((Z .right).part 0 v).map coneProjection ∧
    coneProjection ((Z .left).run t) ∉ disc ∧ ∀ s ∈ Ico (0 : ℝ) t, coneProjection ((Z .left).run s) ∈ disc

/-- **Open step 1.** The circle is covered before the source is separated from it (`K = 8`). -/
def CoverStep : Prop := type_of% @IGBlueprint.n72_1 → type_of% @IGBlueprint.n72_8 →
  ∀ᵐ x ∂boundaryConeExample.markedLaw, ∃ e, Covered (boundaryConeExample.banks x) e

/-- **Open step 2.** The common start of the banks, up to the circle (`r = P/2`). -/
def HitStep : Prop := type_of% @IGBlueprint.n72_1 → type_of% @IGBlueprint.n72_8 →
  ∀ᵐ x ∂boundaryConeExample.markedLaw, ∃ t v, Joint (boundaryConeExample.banks x) t v

/-- **Open step 3.** After the circle the banks run along the two arcs to the opening. -/
def ArcStep : Prop := type_of% @IGBlueprint.n72_1 → type_of% @IGBlueprint.n72_8 →
  ∀ᵐ x ∂boundaryConeExample.markedLaw, let Z := boundaryConeExample.banks x
    ∀ e t v, Covered Z e → Joint Z t v →
      coneProjection ((Z .left).run t) = cpt e ∧
        coneProjection '' ((Z .left).part t 1).trace = cpt '' Icc 0 e ∧
        coneProjection '' ((Z .right).part v 1).trace = cpt '' Icc e fullTurn

/-- The text of 72.9. -/
def Stm72_9 : Prop :=
    (∀ᵐ x ∂upperConeExample.markedLaw,
      let p := upperConeExample
      let L := p.sourceLine (-(π/2)) x
      ∀ ε > 0, ∃ t ∈ L.I, ‖Complex.exp (L.pos t)‖ < ε ∧
        pt (Complex.exp (L.pos t)) ∉ coneProjection '' (p.banks x).closed) ∧
    ∀ᵐ x ∂boundaryConeExample.markedLaw,
      let Z := boundaryConeExample.banks x
      let F := coneProjection
      ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1, ∃ e ∈ Ioo (0 : ℝ) fullTurn,
        ((Z .left).part 0 t).map F = ((Z .right).part 0 v).map F ∧
        F ((Z .left).run t) = cpt e ∧ (∀ s ∈ Ico (0 : ℝ) t, F ((Z .left).run s) ∈ disc) ∧
        F '' ((Z .left).part t 1).trace = cpt '' Icc 0 e ∧
        F '' ((Z .right).part v 1).trace = cpt '' Icc e fullTurn

/-- **72.9 from the three steps.** -/
theorem n72_9_of_steps (s1 : CoverStep) (s2 : HitStep) (s3 : ArcStep) :
    type_of% @IGBlueprint.n72_1 → type_of% @IGBlueprint.n72_8 → Stm72_9 := by
  intro h1 h8
  refine ⟨firstHalf h1, ?_⟩
  filter_upwards [s1 h1 h8, s2 h1 h8, s3 h1 h8] with x ⟨e, he⟩ ⟨t, v, hj⟩ h3
  obtain ⟨a1, a2, a3⟩ := h3 e t v he hj
  exact ⟨t, hj.1, v, hj.2.1, e, he.1, hj.2.2.1, a1, hj.2.2.2.2, a2, a3⟩

end IGBlueprint.Lib.N72_9Fin
