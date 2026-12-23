import IGBlueprint.S77Ordered
import IGBlueprint.S78Annulus

/-!
# Node 78.1: the wording of `StoppedMean` and `flowMean` (statements)

`flowMean q w c` is a function of the word and of the curve alone: the stopped curve, or the whole curve when `S = ∅`
(`S` does not enter). It is read off a run `a` of the word which traces `c`: driving function `a.W`, force points that solve
the Loewner equation. At `z` it is the `couplingMean` of the library along the times before `z` is swallowed, in the limit.
So the values on the real line are the heights of the word, on the two sides of the path `∓λ' + χ·winding`, and in a
swallowed component the limit at the swallowing time.

Second reading (paper): the words are right, and the run of `(w, c)` is unique for every `c`. One gap in the plan of proof,
not in the words: `IsOptionalHullCoupling` speaks only of tests off the filled hull. If the line hits the real line it cuts
off a bubble, and a test there meets the hull ever after. Convergence of the martingale gives the law in the bubble given
the line up to the cut time, not given the later line. So one needs that the field in the bubble is independent of the later
line given the past (the coupling determines the line, or the line is local).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The conditional field given the curve stopped on reaching `S`: `M` of the stopped curve. `S = ∅` is the
whole curve. -/
def StoppedMean (k : ℝ) (w : Word) (S : Set Sph) (M : Curve → ℂ → ℝ) : Prop :=
  Measurable (fun B => regular hWin (M B)) ∧
  (∀ᵐ x ∂paired k w, LocallyIntegrableOn (M (x.1.through S)) (points hWin) ∧
    Harmonic (points hWin \ pt ⁻¹' (x.1.through S).trace) (M (x.1.through S))) ∧
  ∀ (φ : Test hWin) (F : Set Curve), MeasurableSet F →
    ∫ x in (fun x => x.1.through S) ⁻¹' F, cis (x.2 φ) ∂paired k w =
      ∫ x in (fun x => x.1.through S) ⁻¹' F, charGaussian (regular hWin (M (x.1.through S)) φ)
        (greenCov (points hWin \ pt ⁻¹' (x.1.through S).trace) φ φ) ∂paired k w

/-- The force points of `a` solve the Loewner equation of `a.W` started from the marks of `w`. The clauses are
those of `InteractingSLE.IsIntegratedSLEPath`, without the equation of `W` and without the threshold clauses
(a stopped run satisfies this). -/
def ForceFlow (w : Word) (a : Stage) : Prop :=
  a.W 0 = 0 ∧
  (∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.toDrive.left w i t ≤ a.W t ∧
    IntervalIntegrable (fun s : ℝ => (a.W s.toNNReal - a.toDrive.left w i s.toNNReal)⁻¹) volume 0 t ∧
    a.toDrive.left w i t = w.xL i + ∫ s in (0 : ℝ)..t, 2 / (a.toDrive.left w i s.toNNReal - a.W s.toNNReal)) ∧
  (∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.W t ≤ a.toDrive.right w i t ∧
    IntervalIntegrable (fun s : ℝ => (a.W s.toNNReal - a.toDrive.right w i s.toNNReal)⁻¹) volume 0 t ∧
    a.toDrive.right w i t = w.xR i + ∫ s in (0 : ℝ)..t, 2 / (a.toDrive.right w i s.toNNReal - a.W s.toNNReal)) ∧
  (∀ i, a.toDrive.left w i 0 = w.xL i) ∧ (∀ i, a.toDrive.right w i 0 = w.xR i) ∧
  (∀ i, volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < a.life ∧ a.W s.toNNReal = a.toDrive.left w i s.toNNReal} = 0) ∧
  ∀ i, volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < a.life ∧ a.W s.toNNReal = a.toDrive.right w i s.toNNReal} = 0

/-- `a` is a run of `w` which traces the curve `c`. -/
def IsRunOf (w : Word) (c : Curve) (a : Stage) : Prop :=
  a.toDrive.frozen w ∧ a.generated ∧ ForceFlow w a ∧ a.path = c

/-- The mean at the capacity time `t` of the run. -/
def runMeanAt (q : ℝ) (w : Word) (a : Stage) (t : ℝ≥0) : ℂ → ℝ :=
  InteractingSLE.couplingMean q (fun s : ℝ => a.W s.toNNReal) t
    (Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData q w.ρL w.ρR (fun i => a.toDrive.left w i t - a.W t)
        (fun i => a.toDrive.right w i t - a.W t))
      (InteractingSLE.forceJumpSet (fun i => a.toDrive.left w i t - a.W t)
        (fun i => a.toDrive.right w i t - a.W t))))

/-- The times of the run before `z` is swallowed (the time `0` always). -/
def aliveTimes (a : Stage) (z : ℂ) : Set ℝ≥0 :=
  {t | t = 0 ∨ ((t : ℝ≥0∞) < a.life ∧ z ∉ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) t)}

/-- The mean at `z`: the limit along the times before `z` is swallowed or the run ends. -/
def runMean (q : ℝ) (w : Word) (a : Stage) (z : ℂ) : ℝ :=
  limUnder (atTop : Filter (aliveTimes a z)) fun t => runMeanAt q w a t z

/-- The mean of the field given that the flow line of `w` is `c`. -/
def flowMean (q : ℝ) (w : Word) (c : Curve) (z : ℂ) : ℝ :=
  if z ∈ QuantumZipper.H then
    if h : ∃ a, IsRunOf w c a then runMean q w h.choose z else w.mean q z
  else 0

/-- The value does not depend on the run chosen. -/
theorem flowMean_eq_runMean (q : ℝ) (w : Word) (c : Curve) (a : Stage) (ha : IsRunOf w c a) (z : ℂ)
    (hz : z ∈ QuantumZipper.H) : flowMean q w c z = runMean q w a z := by
  sorry

theorem measurable_flowMean (q : ℝ) (hq : 0 < q) (hq4 : q < 4) :
    Measurable fun x : Word × Curve × ℂ => flowMean q x.1 x.2.1 x.2.2 := by
  sorry

/-- The explicit mean is a stopped mean, for every closed `S`; `S = ∅` is the whole curve. -/
theorem flowMean_stopped (q : ℝ) (hq : 0 < q) (hq4 : q < 4) (w : Word) (hw : w.ready) (S : Set Sph)
    (hS : IsClosed S) : StoppedMean q w S (flowMean q w) := by
  sorry

end IGBlueprint.E3
