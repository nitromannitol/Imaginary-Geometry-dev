import IGBlueprint.S36Jordan

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Sheffield's branching tree at β = 1, μ = 0, on any fixed
dense probes. Realize all branches on one signed field. The old
pole has balancing weight zero, so it is inert in these graphs.
An individual full turn can contribute a strict initial arc. -/

def cleWord (K : ℝ) := Word.one .left 0 (K-6)

structure Excursion where
  index : ℕ
  s : ℝ≥0
  t : ℝ≥0

namespace Excursion

/-- In the circular list the order is right zero, old closing,
left force, left zero. Its raw driver-minus-force difference starts
at −2π, hence the addition of a full turn. -/
def gap (r : Radial) (s : ℝ≥0) := r.W s + fullTurn - r.V 2 s

def spans (r : Radial) (s t : ℝ≥0) :=
  s < t ∧ ((gap r s = 0 ∧ gap r t = fullTurn) ∨
    (gap r s = fullTurn ∧ gap r t = 0)) ∧
    ∀ u ∈ Ioo s t, gap r u ∈ Ioo 0 fullTurn

variable (K : ℝ) (z : SeedList) (h : HField)

def occurs (a : Excursion) :=
  spans (radialTarget K (cleWord K) (z a.index) h) a.s a.t

def piece (a : Excursion) (s t : ℝ≥0) :=
  let u := z a.index
  let r := radialTarget K (cleWord K) u h
  Curve.ofFun fun x => diskToHalf u (pt (r.tip (s+(t-s)*x.toNNReal)))

def stem (a : Excursion) := a.piece K z h 0 a.s
def arc (a : Excursion) := a.piece K z h a.s a.t

def sameBirth (a b : Excursion) :=
  a.stem K z h = b.stem K z h ∧
    ∃ p : Curve, p.Nontrivial ∧ p.Prefix (a.arc K z h) ∧ p.Prefix (b.arc K z h)

/-- Take the union in the prefix order and close it. This records
the continuation into the far component even when the recording
probe is separated from the closing access. -/
def completes (a : Excursion) (l : Curve) :=
  l.start = l.finish ∧ l.Nontrivial ∧
  (∀ b : Excursion, b.occurs K z h → a.sameBirth K z h b → (b.arc K z h).Prefix l) ∧
  ∀ p, Curve.StrictPrefix p l →
    ∃ b : Excursion, b.occurs K z h ∧ a.sameBirth K z h b ∧ p.Prefix (b.arc K z h)

end Excursion

def fullCLE (K : ℝ) (z : SeedList) (f : SphereMap) (h : HField) :=
  {c : Curve | ∃ a : Excursion, a.occurs K z h ∧ ∃ l, a.completes K z h l ∧ c = l.map f}

/-- 36.3. Count each complete loop once, even when many probes
record it. The full-probability event works for every diameter. -/
theorem n36_3 (K : ℝ) (hK : narrow K) (U : Window) (x y : Sph)
    (f : SphereMap) (hf : StripChart f (onSphere U) x y)
    (hb : Bornology.IsBounded (points U)) (z : SeedList) (hz : inHalf z) :
    ∀ᵐ h ∂(cleWord K).field K,
      (∀ a : Excursion, a.occurs K z h → ∃! l, a.completes K z h l) ∧
      ∀ ε : ℝ, 0 < ε →
        {c ∈ fullCLE K z f h | ε ≤ Metric.diam c.finiteTrace}.Finite := by
  sorry

end IGBlueprint
