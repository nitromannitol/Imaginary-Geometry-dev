import IGBlueprint.S23
import IGBlueprint.Lib.N28_1_Assembly

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace PlaneRay

def closes (a : PlaneRay) (u t : ℝ) :=
  u < t ∧ a.η u = a.η t ∧ InjOn a.η (Ico u t) ∧
  let C := a.η '' Icc u t
  0 ∉ C ∧ pt 0 ∉ unboundedComp C ∧ a.domain t = unboundedComp C

def clean (a : PlaneRay) (t : ℝ) :=
  ∃ s u, s < u ∧ a.closes u t ∧ Disjoint (a.η '' Icc u t) (a.trace s) ∧
    InjOn a.η (Icc s u) ∧ Disjoint (a.η '' Ioo u t) (a.trace u)

def repeats (a : PlaneRay) (s t : ℝ) :=
  ∃ u ∈ Ico s t, a.η u = a.η t

def nextLoop (a : PlaneRay) (s t : ℝ) :=
  InjOn a.η (Ico s t) ∧ ∃ u ∈ Ioo s t, a.closes u t

/-- Measure distance around the original circle starting on the
forced side. A retained interval on the other side stays in the
target closure. Taking a pole there gives chordal record order. -/
def retained (a : PlaneRay) (s t : ℝ) :=
  let r := a.inward s
  let d := (t-s).toNNReal
  let e : Side := if a.X s = 0 then .left else .right
  let C := {u ∈ Ioc 0 d | r.tip u ∈ circle}
  ∃ ε ∈ Ioo (0 : ℝ) fullTurn,
    (∀ x ∈ Ioo 0 ε, let z := cis (a.w s - e.sign*x);
      z ∈ closure (r.dom d) ∧ z ∉ r.trace d) ∧
    ∃ x : ℝ≥0 → ℝ, StrictMonoOn x C ∧
      ∀ u ∈ C, x u ∈ Ioo 0 (fullTurn-ε) ∧ r.tip u = cis (a.w s + e.sign*x u)

def intervalRule (a : PlaneRay) (s : ℝ) :=
  (a.X s = 0 ∨ a.X s = fullTurn) ∧
  (∀ t > s, ¬a.repeats s t → InjOn a.η (Icc s t) → a.retained s t) ∧
  ((∃ t, a.repeats s t) → ∃ t, a.nextLoop s t)

/-- A finite chain of successive closures suffices to cover any
given future time. This permits an infinite last interval. -/
def coversFuture (a : PlaneRay) (s : ℝ) :=
  ∀ T > s, ∃ (n : ℕ) (c : ℕ → ℝ), c 0 = s ∧ c n ≤ T ∧
    (∀ i < n, a.nextLoop (c i) (c (i+1))) ∧
    (∀ i ≤ n, a.intervalRule (c i)) ∧ InjOn a.η (Icc (c n) T)

end PlaneRay

/-- 28.1. Clean loop closures arbitrarily far back, with stopping
times. Later closures need only have Jordan outer boundary. -/
theorem n28_1 (p : Seed) (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
    (∃ Z : ℕ → PlaneRay → ℝ, (∀ n, RecordStop p.rayLaw PlaneRay.past (Z n)) ∧
      ∀ᵐ a ∂p.rayLaw, (∀ n, a.clean (Z n a)) ∧
        Tendsto (fun n => Z n a) atTop atBot) ∧
    ∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
      (∀ᵐ a ∂p.rayLaw, (∃ u, a.closes u (τ a)) → a.coversFuture (τ a)) ∧
      ∀ t, Known p.rayLaw (observed (fun a : PlaneRay => a.past t))
        {a | τ a ≤ t ∧ ¬ InjOn a.η (Icc (τ a) t)} := by
  exact Lib.N28_1Assembly.n28_1_strict p hp hk hc

end IGBlueprint
