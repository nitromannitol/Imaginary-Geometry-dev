import IGBlueprint.RadialCover
import IGBlueprint.HydroCuts
import IGBlueprint.S04Path

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Real readings of distributions, IG.tex 10639–10660.
Test against every bounded family on a compact rectangle after
rescaling height by 2^n. The same definition applies on compact
subintervals of a genuine side or a just-unzipped flank. -/

def thinTest (Φ : PlaneTest) (n : ℕ) (z : ℂ) :=
  let a := (2 : ℝ)^n
  a * Φ (z.re + ↑(a*z.im)*Complex.I)

def boundaryValue {U : Window} (h : Fld U) (I : Set ℝ) (b : ℝ) :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ H → Complex.re '' K ⊆ I →
    ∀ Φ : ℕ → PlaneTest, (∀ n, tsupport (Φ n) ⊆ K) →
      (∃ c, ∀ n, sobolevSq 3 (Φ n) ≤ c) →
      (∀ᶠ n in atTop, tsupport (thinTest (Φ n) n) ⊆ points U) ∧
      Tendsto (fun n =>
        h (asTest U (thinTest (Φ n) n)) - b * ∫ z : ℂ, (Φ n) z) atTop (𝓝 0)

def flankHeights (k φ : ℝ) := fun s : Side => s.sign*lam k - φ*chi k

namespace Curve

def exposedTip (A : Curve) :=
  A.trace ⊆ closure half \ {pole} ∧ A.finish ∈ half ∧
    A.times A.finish = {1} ∧ ∃ t ∈ Ioo (0 : ℝ) 1, (A.part t 1).Simple ∧
      (A.part t 1).trace ⊆ half ∧ Disjoint (A.run '' Ioc t 1) (A.run '' Icc 0 t)

def freshChart (A : Curve) (x : ℝ) :=
  A.exposedTip ∧ A.halfCut.hydro 1 (A.halfCut.cap 1) A.hydroChart ∧
    A.hydroChart (realPt x) = A.finish ∧
    ∀ y, A.hydroChart (realPt y) = A.finish → y = x

def driver (A : Curve) := Classical.epsilon A.freshChart

def hydroArg (A : Curve) (z : ℂ) :=
  -A.halfCut.argDeriv 1 (localCoord A.hydroChart z)

/-- Pull back only a small half-disk at the fresh driver.
The ambient field is sampled in the physical half-plane. -/
def readsAtTip (A : Curve) (k : ℝ) (P : SphereMap) (α : ℂ → ℝ)
    (h : HField) (b : Side → ℝ) :=
  let x := A.driver
  let F := localCoord (P ∘ A.hydroChart)
  let L := fun z => α (localCoord A.hydroChart z) + A.hydroArg z
  A.freshChart x ∧ ∃ ε > 0,
    let U := win (Metric.ball (x : ℂ) ε ∩ H)
    let g := coordField U F L (chi k) h
    InjOn F (points U) ∧ MapsTo F (points U) H ∧ Lift (points U) F L ∧
      ∀ s : Side, boundaryValue g {y | s.sign*(y-x) ∈ Ioo 0 ε} (b s)

def coverRead (A : Curve) (k : ℝ) (u : ℂ) :=
  A.readsAtTip k (coverOut u) coverArgument

def trueRead (A : Curve) (k : ℝ) := A.readsAtTip k id 0

def calibratedAt (A : Curve) (k φ : ℝ) (u : ℂ) (h : HField) :=
  A.coverRead k u h (flankHeights k φ)

def liftedStem (A : Curve) (u : ℂ) :=
  A.Simple ∧ A.start = pt 0 ∧ A.exposedTip ∧ ContinuousOn (coverOut u) A.trace

end Curve

end IGBlueprint
