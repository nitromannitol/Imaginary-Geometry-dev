import IGBlueprint.S62TerminalData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! In a window away from marked vertices the half-plane stage
has one forward wall. F maps the whole closed half-cap,
including contacts, to the larger physical coordinate. -/

structure Receiver where
  center : ℝ
  radius : ℝ
  s : Side
  F : SphereMap
  arg : ℂ → ℝ

namespace Receiver

def cap (d : Receiver) := win (H ∩ Metric.ball (d.center : ℂ) d.radius)
def base (d : Receiver) := Ioo (d.center-d.radius) (d.center+d.radius)
def rim (d : Receiver) := closure (onSphere d.cap)
def bankArc (d : Receiver) :=
  (linePiece (d.center-d.s.sign*d.radius)
    (d.center+d.s.sign*d.radius)).map d.F

def meets (d : Receiver) (a : Passage) (w : Word) (q : ℝ) :=
  0 < d.radius ∧ OpenReading w d.s d.base q ∧
  ContinuousOn d.F d.rim ∧ InjOn d.F d.rim ∧
  DifferentiableOn ℂ (localCoord d.F) (points d.cap) ∧
  Lift (points d.cap) (localCoord d.F) d.arg ∧
  ∃ u ∈ a.I, ∃ v ∈ a.I, u < v ∧ Icc u v ⊆ a.I ∧
    InjOn a.pos (Icc u v) ∧ d.bankArc = a.piece u v

def transports {U : Window} (d : Receiver) (k θ : ℝ) (h : Fld U) (Y : HeldStage) :=
  MapsTo d.F d.rim (onSphere U) ∧
    restrictField d.cap Y.h =
      coordField d.cap (localCoord d.F) d.arg (chi k) (shift h (θ*chi k))

def continues (d : Receiver) (X : Curve) (b : Passage) (t u : ℝ) :=
  ∀ s ∈ Ico (0 : ℝ) t, ∀ v ∈ b.I, v < u →
    (X.part s t).trace ⊆ d.rim →
    (X.part s t).map d.F = b.piece v u →
    ∃ r ∈ Ioo t 1, ∃ y ∈ b.I, u < y ∧ (X.part t r).trace ⊆ d.rim ∧
      (X.part t r).map d.F = b.piece u y

end Receiver

end IGBlueprint
