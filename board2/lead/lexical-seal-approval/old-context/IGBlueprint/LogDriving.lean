import IGBlueprint.Inward
import IGBlueprint.Traversals

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A proper traversal parameterized on ℝ, supplied with its continuous
logarithm. Physical time t and radial capacity time s are separate. -/

structure InwardLift where
  X : ℝ → ℂ
  L : ℝ → ℂ

namespace InwardLift

def dom (d : InwardLift) (t : ℝ) :=
  connectedComponentIn (d.X '' Iic t)ᶜ 0

def nearFuture (d : InwardLift) (t : ℝ) :=
  ∀ u > t, ∀ ε : ℝ, 0 < ε → ∃ v : ℝ → ℂ, ContinuousOn v (Icc t u) ∧
    MapsTo v (Icc t u) (d.dom t) ∧ ∀ r ∈ Icc t u, dist (v r) (d.X r) < ε

def valid (d : InwardLift) :=
  Continuous d.X ∧ Tendsto (pt ∘ d.X) atBot (𝓝 pole) ∧ Tendsto d.X atTop (𝓝 0) ∧
    Continuous d.L ∧ (∀ t, Complex.exp (d.L t) = d.X t ∧ d.X t ≠ 0) ∧
    (∀ s t, s < t → d.dom t ⊂ d.dom s) ∧ Dense {t | d.nearFuture t}

def time (d : InwardLift) (t : ℝ) :=
  Classical.epsilon fun s => ∃ F, normalizedDisk (win (d.dom t)) s F

def phys (d : InwardLift) (s : ℝ) := Function.invFun d.time s
def regionAt (d : InwardLift) (s : ℝ) := d.dom (d.phys s)
def liftAt (d : InwardLift) (s : ℝ) := d.L (d.phys s)

def f (d : InwardLift) (s : ℝ) :=
  Classical.epsilon fun F => normalizedDisk (win (d.regionAt s)) s F ∧
    ContinuousOn F (closure disc)

/-- Φ⁻¹ on the imaginary axis, by the logarithm real at zero.
Only finite nonzero impressions are used here. -/
def impression (d : InwardLift) (s x : ℝ) :=
  let g := logRatio D (localCoord (d.f s)) (-s)
  x*Complex.I + limUnder (𝓝[D] (cis x)) g

def prefixCopy (d : InwardLift) (s : ℝ) (j : ℤ) :=
  deck j '' (d.L '' Iic (d.phys s))

def clock (d : InwardLift) :=
  StrictMono d.time ∧ Continuous d.time ∧ Function.Surjective d.time ∧
    ∀ s, normalizedDisk (win (d.regionAt s)) s (d.f s) ∧ ContinuousOn (d.f s) (closure disc)

def drives (d : InwardLift) (w : ℝ → ℝ) :=
  d.clock ∧ Continuous w ∧
    ∀ s, d.f s (cpt (w s)) = pt (d.X (d.phys s)) ∧
      d.impression s (w s) = d.liftAt s ∧
      (∀ x, cis x = cis (w s) → d.impression s x = d.liftAt s → x = w s) ∧
      ∀ t : ℝ≥0,
        let W := fun r : ℝ≥0 => w (s+r)
        diskGenerated W t ∧
          (∀ z ∈ closure D, d.f (s+t) (pt z) = d.f s (pt (radialInv W t z))) ∧
          ContinuousOn (radialTip W) (Icc 0 t)

def test (d : InwardLift) (s w v : ℝ) :=
  w-v ∈ Icc 0 fullTurn ∧
    ∀ j : ℤ,
      let I := Icc (v+fullTurn*j) (v+fullTurn*(j+1))
      MapsTo (d.impression s) I (d.prefixCopy s j) ∧
      I ⊆ closure {x ∈ I | ∀ i : ℤ, i ≠ j → d.impression s x ∉ d.prefixCopy s i}

def openEnd (d : InwardLift) :=
  ∀ s, ¬ Bornology.IsBounded (d.regionAt s)

def boundedCase (d : InwardLift) (w : ℝ → ℝ) :=
  (∀ s, Bornology.IsBounded (d.regionAt s)) ∧ Dense {s | ∃ v, d.test s (w s) v}

def separator (d : InwardLift) (w v : ℝ → ℝ) :=
  separatorODE univ w v ∧ LocallyBoundedVariationOn v univ ∧
  ((d.openEnd ∧ ∀ s, accesses (d.f s) pole = {cpt (v s)} ∧
      w s-v s ∈ Ioo 0 fullTurn) ∨
    (d.boundedCase w ∧ ∀ s x, d.test s (w s) x → v s = x))

def readFromPast (d : InwardLift) (w : ℝ → ℝ) :=
  ∀ (b : InwardLift) (u : ℝ → ℝ), b.valid → b.drives u →
  ∀ s, EqOn d.liftAt b.liftAt (Iic s) →
    EqOn w u (Iic s) ∧ ∀ v t, d.separator w v → b.separator u t → EqOn v t (Iic s)

end InwardLift

end IGBlueprint
