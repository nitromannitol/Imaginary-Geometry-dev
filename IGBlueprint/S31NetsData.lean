import IGBlueprint.S30Observation

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def dyadicSeeds (U : Window) :=
  {z ∈ points U | ∃ (j : ℕ) (a b : ℤ), z = ((a : ℂ) + b*Complex.I)/2^j}

def properMean (U : Window) (m : ℂ → ℝ) :=
  Greenian U ∧ U ≠ ⊤ ∧ IsConnected (points U) ∧ Harmonic (points U) m

def planeBranch (z : ℂ) (γ : Ray) := Ray.limitPath ⊤ z γ

def branchDistance (c d : Curve) := Metric.diam (c.joinPath d).finiteTrace

def compactSquare (z : ℂ) (s θ : ℝ) :=
  {x | |((x-z)*cis θ).re| ≤ s ∧ |((x-z)*cis θ).im| ≤ s}

def joiningNets (z : ℕ → ℂ) (γ : ℕ → Ray) :=
  let a := fun i => planeBranch (z i) (γ i)
  ∀ o s θ, 0 < s → ∀ ε : ℝ, 0 < ε →
    let I := z ⁻¹' compactSquare o s θ
    ∃ J ⊆ I, J.Finite ∧ ∀ i ∈ I, ∃ j ∈ J, branchDistance (a i) (a j) < ε

def exitsAt (U : Window) (z : ℂ) (γ : Ray) (o : ℂ) (r : ℝ) (x : ℂ) :=
  let V := around U z
  ∃ t, Ray.live V γ t ∧ Ray.atPoint U z γ t = x ∧ dist x o = r ∧
    ∀ s < t, Ray.atPoint U z γ s ∈ Metric.ball o r

def finiteExits (U : Window) (z : ℕ → ℂ) (γ : ℕ → Ray) (o : ℂ) (s : ℝ) :=
  let I := z ⁻¹' Metric.ball o (2*s)
  (∀ i ∈ I, ∃ x, exitsAt U (z i) (γ i) o (4*s) x) ∧
  {x | ∃ i ∈ I, exitsAt U (z i) (γ i) o (4*s) x}.Finite

end IGBlueprint
