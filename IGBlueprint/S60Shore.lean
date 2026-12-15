import IGBlueprint.S59Side

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Work in the parent half-plane. The opening is 0 and the
fused disk is parametrized by d.chart with root at infinity. -/

def Curve.subarc (A B : Curve) :=
  ∃ p ∈ unitInterval, ∃ q ∈ Icc p 1, B.part p q = A

def Curve.suffixOf (A B : Curve) :=
  ∃ p ∈ unitInterval, B.part p 1 = A

def Candidate.originalArm (c : Candidate) (K : ℝ) (w : Word) (g : HField) (s : Side) :=
  (c.front K w g s).map exchange

namespace Fusion

def before (d : Fusion) (c : Candidate) :=
  ∃ t < d.time, c.represents d.K d.w d.u d.g t

def outerCollar (d : Fusion) (c : Candidate) (s : Side) (x : ℝ) :=
  let A := c.originalArm d.K d.w d.g s
  let F := planarFill (c.cut d.K d.w d.u d.g).trace
  ∃ ε > 0, let J := Metric.ball (x : ℂ) ε
            let a := linePiece (x+s.sign*ε) (x-s.sign*ε)
            InjOn d.chart (pt '' (closure H ∩ J)) ∧
              (a.map d.chart).subarc A ∧
              Disjoint ((roundIn d.u ∘ d.chart ∘ pt) '' (H ∩ J)) F

def exposedShore (d : Fusion) (B : Set Candidate) :=
  let E := frontier d.cell ∩ frontier half
  d.marked ∧ frontier d.cell ⊆ d.past.trace ∧
    volume {x : ℝ | realPt x ∈ E} = 0 ∧
    volume {x : ℝ | d.chart (realPt x) ∈ E} = 0 ∧
    ∀ x : ℝ, d.chart (realPt x) ∈ half \ {d.past.finish} →
      ∃ c ∈ B, d.before c ∧ ∃ s, d.outerCollar c s x

def birthTimes (d : Fusion) :=
  {t ∈ Ico (0 : ℝ) 1 | coverIn d.u (d.old.run t) = d.past.finish}

def rPlus (d : Fusion) := d.old.finish
def rMinus (d : Fusion) := d.old.run (sSup d.birthTimes)

def oneTurn (d : Fusion) :=
  d.old.liftsFrom d.u (d.r.arc d.time) ∧ d.old.map (coverIn d.u) = d.past ∧
  IsGreatest d.birthTimes (sSup d.birthTimes) ∧ sSup d.birthTimes < 1 ∧
  d.old.run '' d.birthTimes = {d.rMinus} ∧ d.old.times d.rPlus = {1} ∧ d.rMinus ≠ d.rPlus ∧
    (coverShift 1 d.rMinus = d.rPlus ∨ coverShift (-1) d.rMinus = d.rPlus)

end Fusion

/-- 60.1. The null tests use boundary measure class in the
respective prime-end coordinates. The targets may repeat. -/
theorem n60_1 (K : ℝ) (w : Word) (z : SeedList) (hK : narrow K)
    (hw : w.branching K) (hz : range z ⊆ H) :
    ∀ᵐ g ∂w.field K, ∀ i,
      (fusedAt K w g (z i)).exposedShore (radialComparisons K w (z i)) := by
  sorry

/-- 60.2. Both possible rotations are retained. -/
theorem n60_2 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).oneTurn := by
  sorry

end IGBlueprint
