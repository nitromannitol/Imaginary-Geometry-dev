import IGBlueprint.Lib.PrintedP18Line
import IGBlueprint.Lib.PrintedP18RayAway
import IGBlueprint.Lib.PrintedP18Double
import IGBlueprint.Lib.PrintedP18Orders
import IGBlueprint.Lib.PrintedP18GapPi
import IGBlueprint.Lib.PrintedP4Commutation

/-!
# IG IV, Theorem 1.8 over the half plane, proper domains and the plane, as one theorem

"Suppose that `h` is a GFF on a domain `D ⊆ ℂ`, where `h` is defined up to a global multiple of `2πχ` if
`D = ℂ`. … Then the conditional law of `h` given `F` is that of a GFF on `D_N = D ∖ ∪ⱼ η_{ξⱼ}([0,τⱼ])` with
flow line boundary conditions with angle `θ_{ξⱼ}` on each of `η_{ξⱼ}([0,τⱼ])` and the same boundary
conditions as `h` on `∂D`. … the continuation of `ηᵢ` stopped upon hitting `∂D_N ∖ ηᵢ([0,tᵢ))` is almost
surely equal to the flow line of the conditional GFF `h` given `F` starting at `ηᵢ(tᵢ)` with angle `θᵢ`
stopped upon hitting `∂D_N ∖ ηᵢ([0,tᵢ])`."

`Theorem18For Gap` is the law and the last sentence, over the half plane, every domain with a chart from
it, the plane, and, for lines from inside, every proper domain with a Green function.
`theorem18_of_pieces` shows which pieces are enough; every piece is a hypothesis.
`PrintedP18NarrowB` proves the theorem for gaps below `π` between lines from the boundary, without a hypothesis.

At a tip on another line at a point of the line's own past, the form says, as the print, that the continuation is
the flow line from the tip (`RayDoubleFlow`, `InteriorDoubleFlow`), in the sense of the third point below.

What the form does not contain:
* lines from the boundary of a domain which is not simply connected;
* boundary data which are not piecewise constant, in the half plane or in the chart, when a line starts on
  the boundary; for lines from inside a proper domain the mean of the data is any harmonic function;
* full uniqueness at a tip which lies on another line at a point of the own past of the line. `RayDoubleOnly` and
  `InteriorDoubleOnly` follow the line from every tip and past later points of that kind, up to the first point
  of another line which is not in its past. They say that the line is a flow line from the tip, in the sense of
  helper lines, and that every such flow line is the line, if it is linked to the line by one helper line
  arbitrarily close to the tip, if it turns to the side of the line at the tip and at every later time up to
  which the two agree (`side`), and if in every time interval it has a point off the drawn
  pieces (`dense`). These three are conditions on the second flow line, not conclusions. That every flow line with
  the heights of the line is linked to it and turns to its side is not stated, and no heights are read from the
  conditional field at such points. So uniqueness there is largely put into the condition, and the form says less
  than the print;
* that the continuation from such a tip is a function of the pieces and the field in the rest: the first halves
  of `RayDouble` and `InteriorDouble`;
* in the half plane and in charts from it, a line from inside is compared with rays only which never return to
  their starting point (`RayLastAway`, `RayDoubleOnly`); the line itself is such a ray, almost surely; for the
  second ray the print does not have this clause;
* the starting point `zᵢ` itself as a tip: if nothing of a line from inside is drawn, the last sentence is
  said from every rational time before the first contact.

The stops of lines from inside in proper domains and in the last sentence for the plane come in an adapted
order.

The print conditions on the curves and has one GFF law. For lines from inside the form has two laws, in the half
plane (`PartsH`, `TurnsH`), in charts from it (`PartsD`, `TurnsD`), in general proper domains and in the plane
(`SurveyRun.mixture`). Given the lifted record, that is the positions and the number of turns of each line from
inside, it is one Gaussian law with the flow line heights. Given the positions alone it is a mixture over integers;
in the half plane and in charts the heights of each mean with positive weight are those of the pieces up to
`2πχ nᵢ` on the line `i` from inside. The positions need not show these integers. In the plane only the relative
integers of different lines count, as the field is given up to a multiple of `2πχ`.

The print puts no condition on the angles between lines from the boundary. The form proved in
`PrintedP18NarrowB` is for gaps below `π`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

/-- The law: the half plane, domains with a chart from it, the plane, and, for lines from inside, every
domain (`CommutationInterior`), which need not be simply connected. -/
def Law18 (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop) : Prop :=
  InHalfPlane Gap LawIntegersH ∧ CommutationDomainAnyOrderFor Gap ∧ WindingPlane ∧ CommutationInterior

/-- Off the other lines the continuation is run by helper lines, also after a tip on another line at a point of
the line's own past, and through later points of that kind. -/
def RayDoubleGoes {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ (i : Fin q) (s : ℝ), S.rayStop i ω s → ∀ t, s < t →
    (∀ v ∈ Icc s t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.stopSet i ω s) →
    (S.ray i ω).pos t ∉ S.others (.inr i) ω →
      Goes (S.helper (.inr i) ω) (S.rest ω) (S.ray i ω) (S.others (.inr i) ω) s t

/-- The continuation is run by helper lines, and it is the flow line of the conditional field from the tip. -/
def RayDoubleFlow {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  RayDoubleGoes P S ∧ RayDoubleOnly P S

/-- `RayDoubleGoes` in every background, the plane included. -/
def InteriorDoubleGoes : Prop :=
  ∀ (n m : ℕ) (Ω : Type) [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω)
    (r : SurveyRun d m Ω), r.legal P → d.ordinary →
    ∀ᵐ x ∂P, ∀ (i : Fin n) (s : ℝ), r.current x i s → ∀ t, s < t →
      (∀ v ∈ Icc s t, Ray.live (around d.b.U (d.z i)) (r.γ x i) v ∧
        r.position x i v ∉ pastOff r x i s) →
      r.position x i t ∉ r.others x i → followsNear r x i s t

/-- `RayDoubleFlow` in every background, the plane included. -/
def InteriorDoubleFlow : Prop := InteriorDoubleGoes ∧ InteriorDoubleOnly

/-- The last sentence, all of it that is typed: lines from the boundary, lines from inside, and lines from
inside through points of their own past. -/
def Last18 {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  LineLast P S ∧ RayLastAway P S ∧ RayDoubleFlow P S

/-- The line is such a flow line from a tip on another line: part (a) is contained in part (b). -/
theorem rayDoubleFrom_of_only {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Lines p q N Ω}
    (h : RayDoubleOnly P S) : RayDoubleFrom P S := by
  filter_upwards [h] with ω hω i s hs hI _ t ht hfree
  exact ((hω i s hs hI).1 t ht hfree).toFromDoubleRay

/-- The same in every background. -/
theorem interiorDoubleFrom_of_only (h : InteriorDoubleOnly) : InteriorDoubleFrom := by
  intro n m Ω _ d P r hl ho
  filter_upwards [h n m Ω d P r hl ho] with x hx i s hs _ t ht hfree
  exact ((hx i s hs).1 t ht hfree).toFlowFromDouble

/-- **Theorem 1.8.** `Gap` is the condition on the angles of the lines from the boundary. -/
def Theorem18For (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop) : Prop :=
  Law18 Gap ∧ InHalfPlane Gap Last18 ∧ InDomain Gap Last18 ∧ LastSentenceInteriorWhole ∧
    InteriorDoubleFlow

/-- Gaps below `π`: the form to prove first. -/
def Theorem18Narrow : Prop := Theorem18For fun _ x φ => BoundaryNarrow x φ

/-- Gaps up to `π`. -/
def Theorem18UpToPi : Prop := Theorem18For fun _ x φ => BoundaryUpToPi x φ

/-- **The pieces are enough.** -/
theorem theorem18_of_pieces {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    -- the law, in the half plane, in the plane and in proper domains
    (hlaw : CommutationHalfPlaneAnyOrderFor Gap) (hplane : WindingPlane) (hinside : CommutationInterior)
    -- the last sentence, lines from the real line: existence, uniqueness, the contact
    (h1 : InHalfPlane Gap LineGoesOn) (h2 : InHalfPlane Gap LineOnly) (h3 : LineToContact)
    -- the last sentence, lines from inside
    (h4 : InHalfPlane Gap RayLastAway) (h5 : InHalfPlane Gap RayDoubleFlow)
    -- the same in every background without lines from the boundary, the plane included
    (h6 : LastSentenceInteriorWhole) (h7 : InteriorDoubleFlow) : Theorem18For Gap := by
  have hL : InHalfPlane Gap LawIntegersH := lawIntegersH_of_anyOrder hlaw
  have hl : LastSentenceLineFor Gap := lastSentenceLineFor_of_pieces h1 h2 h3
  have hS : InHalfPlane Gap Last18 := fun p q N Ω _ P _ S hS =>
    ⟨hl p q N Ω P S hS, h4 p q N Ω P S hS, h5 p q N Ω P S hS⟩
  exact ⟨⟨hL, domainAnyOrder_of_halfPlane hL, hplane, hinside⟩, hS, inDomain_of_halfPlane hS, h6, h7⟩

theorem inDomain_mono {Gap Gap' : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (hg : ∀ p x φ, Gap p x φ → Gap' p x φ)
    {T : ∀ {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω], Measure Ω → Lines p q N Ω → Prop}
    (h : InDomain Gap' T) : InDomain Gap T :=
  fun c hc p q N Ω _ P _ S h₀ hm hl he hS => h c hc p q N Ω P S h₀ hm hl he (hS.mono hg)

/-- A wider range of angles gives the smaller one. -/
theorem theorem18_mono {Gap Gap' : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (hg : ∀ p x φ, Gap p x φ → Gap' p x φ) (h : Theorem18For Gap') : Theorem18For Gap := by
  obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6, a7⟩ := h
  exact ⟨⟨a1.mono hg, fun c hc p q N Ω _ P _ S h₀ hm hl he hS =>
    a2 c hc p q N Ω P S h₀ hm hl he (hS.mono hg), a3⟩, a4.mono hg, inDomain_mono hg a5, a6, a7⟩

end IGBlueprint.PrintedIV.P18
