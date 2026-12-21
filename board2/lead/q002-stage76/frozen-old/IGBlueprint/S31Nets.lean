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

/-- 31.1. The net concerns Euclidean joining diameter. The finite
first-exit conclusion concerns the exit points, including in a
proper domain with any prescribed harmonic mean. -/
theorem n31_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Background) (k θ : ℝ) (z : ℕ → ℂ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (hs : SameField b k P z (fun _ => θ) h γ) (hz : range z = dyadicSeeds b.U) :
    (b.U = ⊤ → ∀ᵐ x ∂P, joiningNets z (γ x)) ∧
    ∀ o s, 0 < s → insideCompactly (ballWin o (6*s)) b.U →
      ∀ᵐ x ∂P, finiteExits b.U z (γ x) o s := by
  sorry

/-- 31.2. Discharges the proper-domain escape hypothesis for
ordinary rays throughout the terminal observation theorem. -/
theorem n31_2 :
    (∀ (U : Window) m k, properMean U m → flowing k →
      ∀ z ∈ points U, ∀ θ : ℝ,
        ∀ᵐ x ∂maximal (.flow k 0 0) (around U z) (fun w => m (w+z) + θ*chi k),
          Ray.escapes U z x.1) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {n l : ℕ} {d : Survey n} (P : Measure Ω)
      (r : SurveyRun d l Ω), d.b.U ≠ ⊤ → d.ordinary → r.legal P → r.terminal P := by
  sorry

end IGBlueprint
