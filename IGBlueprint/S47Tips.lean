import IGBlueprint.HitPrograms
import IGBlueprint.S47Radial

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace HitProgram

def origin (p : HitProgram) (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  let k := dual K
  (halfPath k (p.first-π) (w.outerSteps K) (-u⁻¹) (centeredOut k g)).map (roundOut u)

/-- The first test is still pending on both initial pieces.
Consequently the common directed suffix has exactly the same
switches, with the same incoming angle, down to the last test. -/
def agrees (p : HitProgram) (D : HitBook) (V : Region) (X Y : Curve) :=
  ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
    (X.part 0 s).trace ∪ (Y.part 0 t).trace ⊆ V \ p.aim D 0 ∧
      X.part s 1 = Y.part t 1

def limitAlong (p : HitProgram) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (g : HField) (B : Set Candidate) (X : Curve) :=
  X.start = pt 0 ∧ X.Simple ∧ X.trace ⊆ closure disc ∧
    (p.last.isSome → X.finish = cpt (2*u.arg)) ∧
    X.initialAgreement (p.origin K w u g) ∧
    ∀ V ∈ 𝓝 (pt 0), ∃ N ∈ 𝓝 (pt 0),
      ∀ d ∈ B, d.available K w g → d.tip K w u g ∈ N →
        p.agrees D V X (p.path D K w u g d)

/-- The original centered heights survive at every old interval
ahead of the walk. SwitchState.turn retains the arriving flanks
and changes only the requested angle, including at a landing. -/
def retains (p : HitProgram) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (g : HField) (d : Candidate) :=
  let k := dual K
  let F := d.chart K w u g
  let c := d.slit K w g
  let Z := p.path D K w u g d
  let e := p.result D F k c
  p.ended e ∧ Z.Simple ∧ pt 0 ∉ Z.trace ∧
    ((c.state.past.map (d.place u)).join Z).Simple ∧
    (∀ s, p = extreme s → Z = d.banks K w u g s) ∧
    (p.last.isSome → Z.finish = cpt (2*u.arg)) ∧
    ∀ n, let a := p.atStep D F k c n
         let b := w.outerSteps K
         let G := F ∘ a.state.chart
         a.state.done = false →
           ∀ x ∉ (a.stepMean k).changes, ∀ y ∉ b.changes,
             toOut u (G (realPt x)) = realPt y →
             G (realPt x) ∉ (a.state.past.map F).trace ∪ (c.state.past.map (d.place u)).trace →
               (a.stepMean k).value x = b.value y

def earlierTips (p : HitProgram) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (g : HField) (d : Candidate) :=
  let F := d.chart K w u g
  let X := d.cut K w u g
  let r := (radialTarget K w u g).path
  X.Prefix r →
    ∀ n, let b := p.atStep D F (dual K) (d.slit K w g) n
         let y := F b.state.past.finish
         b.insideTip → (∃ e, b.log.getLast? = some e ∧ e.used = true) →
           b.firstAt K F X ∧ y ∈ r.trace ∧ (r.through {y}).StrictPrefix X ∧
             r.through {y} = (b.tipChord K).map (F ∘ b.state.chart ∘ exchange)

end HitProgram

def radialComparisons (K : ℝ) (w : Word) (u : ℂ) :=
  Classical.epsilon (comparisons K w u)

def fromCenter (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (p : HitProgram) (g : HField) :=
  Classical.epsilon (p.limitAlong D K w u g (radialComparisons K w u))

def tippedWords (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (E : Set Candidate)
    (A : Set HitProgram) :=
  let B := radialComparisons K w u ∪ E
  (∀ p ∈ A, AEMeasurable (fromCenter D K w u p) (w.field K)) ∧
  (∀ᵐ g ∂w.field K, ∀ p ∈ A,
    let X := fromCenter D K w u p g
    p.limitAlong D K w u g B X ∧
    (∀ Y, p.limitAlong D K w u g B Y → X = Y) ∧
    ∀ d ∈ B, d.available K w g →
      p.retains D K w u g d ∧ (p.strict → p.earlierTips D K w u g d))

/-- 47.3. E is arbitrary in addition to the countable family
supplying radial comparisons. No radial prefix is required for
agreement of the continuations. -/
theorem n47_3 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (E : Set Candidate)
    (A : Set HitProgram) (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H)
    (hd : D.forProfile w u) (hc : E.Countable) (he : ∀ d ∈ E, d.valid K w)
    (ha : A.Countable) (hp : ∀ p ∈ A, p.offered D) :
    comparisons K w u (radialComparisons K w u) ∧ tippedWords D K w u E A := by
  sorry

end IGBlueprint
