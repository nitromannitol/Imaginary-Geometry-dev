import IGBlueprint.Lib.N78_1FinSlw
import IGBlueprint.Lib.StrongMarkovLive
import IGBlueprint.Lib.StrongMarkovWord

/-!
# Node 78.1, `LawStep`, part (c): the Markov property in the lens which holds the tip of the stub

The second path `F` is held. The first path `B` has the law `M`: independent chords of the word `p.swap.word` in the lenses of `F` (`pairComponents p.swap`).
`B` is stopped at the capacity time `s`. `TipStep`: on the event that the tip of the stub is in the lens `m₀` of `F`, given the stub,

* the rest of the chord in the lens `m₀` after the tip is a chord of the slit half-plane, with the marks of the word carried by the chart of the slit
  (`segChart`, `segWord`: the words of the proved `N11_4Gate.prefix_markov`);
* the chords in the later lenses are fresh, and independent of this rest.

All curves of a lens are read in the chart of the lens, in the closed half-plane, since in the plane the two banks of a lens may be the same points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3

attribute [-instance] IGBlueprint.curveTopology

/-- The tip of the stub `S` is in the lens `n` of `A`. -/
def TipIn (A : Curve) (n : ℕ) (S : Curve) : Prop := S.finish ∈ pt '' (lensAt A n).physical

/-- The tip in the chart of the lens. -/
def tipAt (A : Curve) (n : ℕ) (S : Curve) : Sph := InverseOn (atInfinity (lensAt A n).project) half S.finish

/-- The chord of `B` in the lens `n`, up to the tip of `S`. -/
def headT (A : Curve) (n : ℕ) (S B : Curve) : Curve := (lensPart A (lensAt A n) B).through {tipAt A n S}

/-- The chord of `B` in the lens `n`, after the tip of `S`. -/
def restT (A : Curve) (n : ℕ) (S B : Curve) : Curve := (lensPart A (lensAt A n) B).after (headT A n S B)

/-- The lens `n` of `A` comes after the lens `m₀`. -/
def Later (A : Curve) (m₀ n : ℕ) : Prop := n ∈ lensIdx A ∧ (heldLift A).packedLine.precedes (lensAt A m₀).exit (lensAt A n).entry

/-- The chords in the later lenses, `default` at the other numbers. -/
def laterT (A : Curve) (m₀ : ℕ) (B : Curve) (n : ℕ) : Curve := if Later A m₀ n then lensPart A (lensAt A n) B else default

/-- The law of the chord in the lens of the tip after the tip, given the stub `S`. -/
def tipLaw (p : PairParameters) (A : Curve) (n : ℕ) (S B : Curve) : Measure Curve :=
  chordIn (StrongMarkov.segChart (headT A n S B)) p.q (StrongMarkov.segWord p.swap.word (headT A n S B))

/-- **Open, part (c).** The Markov property of the moving first path at the capacity time `s`, in the lens `m₀` of the held second path `F`. -/
def TipStep : Prop := ∀ p : PairParameters, p.good → ∀ (s : ℝ) (F : Curve) (M : Measure Curve) [IsProbabilityMeasure M], F ∈ properCurves →
  pairComponents p.swap F M → (∀ᵐ B ∂M, B ∈ properCurves ∧ stubGeometry B ∧ singleTip B s) → AEMeasurable (fun B => orderedPrefix B s) M →
  ∀ m₀ ∈ lensIdx F, ∃ L : Kernel Curve Curve, IsMarkovKernel L ∧
    NullMeasurableSet {B | TipIn F m₀ (orderedPrefix B s)} M ∧
    AEMeasurable (fun B => restT F m₀ (orderedPrefix B s) B) (M.restrict {B | TipIn F m₀ (orderedPrefix B s)}) ∧
    (∀ᵐ B ∂M, TipIn F m₀ (orderedPrefix B s) → L (orderedPrefix B s) = tipLaw p F m₀ (orderedPrefix B s) B) ∧
    ∀ Φ : Curve × (ℕ → Curve) × Curve → ℝ≥0∞, Measurable Φ →
      ∫⁻ B in {B | TipIn F m₀ (orderedPrefix B s)}, Φ (orderedPrefix B s, laterT F m₀ B, restT F m₀ (orderedPrefix B s) B) ∂M =
        ∫⁻ B in {B | TipIn F m₀ (orderedPrefix B s)}, ∫⁻ l, ∫⁻ c, Φ (orderedPrefix B s, l, c) ∂L (orderedPrefix B s)
          ∂(Measure.infinitePi fun n : ℕ => if Later F m₀ n then chordal p.q p.swap.word else Measure.dirac default) ∂M

end IGBlueprint.Lib.N78_Muf
