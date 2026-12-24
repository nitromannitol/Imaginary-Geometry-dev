import IGBlueprint.Lib.N29_11FinTrans

/-!
# IG IV 1.7-1.9, piece K5 (a): the rule and the matching at every common point of two rays

For two interior rays of one field of a proper connected domain, the half plane among them: at
every common point, also at repeated visits and at limits of contacts, either the two incoming
stretches agree, and then both pairs of traversals are matched, or they do not, and then the
signed rule of `Passage.rule` holds. This is the form of `LocalRule` (27.5), there at fresh common
points only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- The rule and the matching at the common point `a.pos s = b.pos t`, with `a` the receiver:
if `b` has come along `a`, the two arrive and leave together; if not, `Passage.rule` holds; and
`a` never leaves along the stretch on which `b` has come. -/
def MeetRule (k : ℝ) (a b : Passage) (s t : ℝ) : Prop :=
  (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
  (¬ a.sameIn b s t → a.rule b k s t) ∧
  ¬ ∃ u ∈ a.I, ∃ v ∈ b.I, s < u ∧ v < t ∧ a.piece s u = b.piece t v

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {U : Window} {m : ℂ → ℝ}

/-- **The rule and the matching at all common points of two rays of one proper field.**
`pairedAt` says that both times are interior times of local arcs and that the two points agree.
The angles are arbitrary and the two starts may coincide. -/
theorem two_ray_rule (hk : flowing k) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (hU : Greenian U)
    (hUt : U ≠ ⊤) (hc : IsConnected (points U)) (hm : Harmonic (points U) m)
    {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray} (hh : HasLawOn P h (gffLaw U m))
    (hs : ∀ i, RaySample (.proper U m) (.flow k 0 0) P (z i) (θ i) h fun x => γ x i) :
    ∀ᵐ x ∂P, ∀ s t,
      let A := Passage.ray U (z 0) (γ x 0) k (θ 0)
      let B := Passage.ray U (z 1) (γ x 1) k (θ 1)
      A.pairedAt B s t → MeetRule k A B s t ∧ MeetRule k B A t s := by
  sorry

end IGBlueprint.PrintedIV
