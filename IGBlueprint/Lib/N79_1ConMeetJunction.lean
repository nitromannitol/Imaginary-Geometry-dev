import IGBlueprint.Lib.N79_1SndJExtends

/-! ## Contacts of line 2 at a point where line 1 touches the old edge: the statement -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Lib IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1
  IGBlueprint.Root79Tail
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open QuantumZipper InteractingSLE
open scoped NNReal ENNReal Real Classical

/-- **The junction case.** `J` is grown from `I` (premises of `AtGrown`). `H` is the stopped rest of line 2 of `I`, seen in `J`,
and `E` is an edge line of line 2 of `J`. The two run along the same arc, `H '' [s0,s] = E '' [q0,q]`, and end it at a point of the
inner edge of `J`; a line `K` of `J` equals `H` up to that point and follows `E` around it. The point stands for a point of the
old edge of `I` (`re (Φc (value (H s))) = 0`), but `Φc` does not take a whole neighbourhood of it on the inner edge of `J` to the
old edge of `I`: it is a point where line 1 of `I` touches the old edge. Then `H` and `E` still run together a little further.

The intended argument (pocket argument): for given `J` the landing ends and the starts of the excursions of line 1 on the edge
are countably many fixed points, which the lines of `J` miss; so the contact is a limit of small pockets of line 1, and lines of
angle 1 and 2 started under one pocket give a meeting point past the contact. Not checked in Lean. -/
def MeetOn2Junction (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ i, EdgeOk p J true i → ∀ s0 s q0 q : ℝ, 0 ≤ s0 → s0 < s → s < 1 →
      0 ≤ q0 → q0 < q → q < 1 →
      H.run '' Icc s0 s = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q0 q →
      H.run s0 = (lineOf p J (restrictField J.window h) true (.inr i)).run q0 →
      H.run s = (lineOf p J (restrictField J.window h) true (.inr i)).run q → H.run s ∈ J.base →
      ∀ K, J.lineBefore p (restrictField J.window h) true K → ∀ a t b : ℝ, 0 < a → a < t → t < b → b < 1 →
      H.run '' Icc 0 s = K.run '' Icc 0 t → H.run s = K.run t →
      (K.part a b).subarc (lineOf p J (restrictField J.window h) true (.inr i)) →
      ¬ (∀ᶠ y : ℝ in 𝓝 (value (H.run s)).im, (Φc ((y:ℂ)*Complex.I)).re = 0) →
      (Φc (value (H.run s))).re = 0 →
        ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc q 1,
          H.run '' Icc s u = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q v

/-- What is to be proved. The premise on `linesGiven` is at hand where the statement is used. -/
def MeetOn2JunctionGoal : Prop :=
  ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) → MeetOn2Junction p

end IGBlueprint.Root79Line2
