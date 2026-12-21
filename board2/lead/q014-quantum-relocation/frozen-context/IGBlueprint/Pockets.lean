import IGBlueprint.Couplings

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! Excursion disks of a simple half-plane chord. The time labels always refer
to the canonical representative of the holder. The other chord has its *own*
labels, located by the two physical endpoints. -/

def Curve.precedes (c : Curve) (x y : Sph) : Prop :=
  x ∈ c.trace ∧ y ∈ c.trace ∧ c.firstTime {x} ≤ c.firstTime {y}

def Curve.between (c : Curve) (x y : Sph) : Curve :=
  c.part (c.firstTime {x}) (c.firstTime {y})

def Curve.initialAgreement (c d : Curve) : Prop :=
  ∃ b, Curve.Nontrivial b ∧ b.Prefix c ∧ b.Prefix d

def Curve.comparable (c d : Curve) : Prop := c.Prefix d ∨ d.Prefix c

def Curve.hasInitial (c : Curve) (x y : Sph) (a : Curve) : Prop :=
  c.precedes x y ∧ c.between x y = a

def halfChord (c : Curve) : Prop := IsChord half (pt 0) pole c

def noRealInterval (c : Curve) (s : Side) : Prop :=
  interior (c.realTrace ∩ s.ray) = ∅

structure Pocket where
  side : Side
  first : ℝ
  last : ℝ
  dom : Window
  chart : SphereMap
  arg : ℂ → ℝ

namespace Pocket

instance : MeasurableSpace Pocket :=
  observed fun p : Pocket =>
    (p.side,p.first,p.last,p.dom,p.chart,p.arg,
      decide (ContinuousOn p.chart (closure half) ∧ ContinuousOn p.arg H))

def base (p : Pocket) := bank p.chart p.side
def entry (p : Pocket) := p.chart (pt 0)
def exit (p : Pocket) := p.chart pole
def arc (p : Pocket) (c : Curve) := c.part p.first p.last

/-- Positive orientation on the real base fixes the *real* argument. -/
def calibrated (p : Pocket) : Prop :=
  Lift H (localCoord p.chart) p.arg ∧
  ∀ x ∈ p.side.ray, Tendsto p.arg (𝓝[H] (x : ℂ)) (𝓝 0)

def ofChord (p : Pocket) (c : Curve) : Prop :=
  0 ≤ p.first ∧ p.first < p.last ∧ p.last ≤ 1 ∧
  IsComp (H \ c.finiteTrace) (points p.dom) ∧
  StripChart p.chart (onSphere p.dom) (c.run p.first) (c.run p.last) ∧
  p.base ⊆ p.side.physicalRay ∧ Disjoint p.base c.trace ∧
  bank p.chart p.side.opp = (p.arc c).openTrace ∧ (p.arc c).Simple ∧ p.calibrated

def eligible (w : Word) (p : Pocket) (c : Curve) : Prop :=
  p.ofChord c ∧ (p.last < 1 ∨ w.legal ∨
    (p.exit ≠ pole ∧ (value p.exit).re ∉ w.marks ∧
      ∀ t ∈ Ico 0 1, (c.run t) ≠ p.exit ∧
        ∀ x ∈ p.side.ray, c.run t = realPt x → |x| < |(value p.exit).re|))

def inPocket (p : Pocket) (k : ℝ) (h : HField) : HField :=
  coordField hWin (localCoord p.chart) p.arg (chi k) h

def atReal (p : Pocket) (x : ℝ) := (value (p.chart (realPt x))).re

def pocketHeights (p : Pocket) (w : Word) (k x : ℝ) :=
  if x ∈ p.side.ray then w.heights k (p.atReal x) else p.side.sign * lam k

def changes (p : Pocket) (w : Word) : Set ℝ :=
  insert 0 {x ∈ p.side.ray | p.atReal x ∈ w.marks}

def branch (p : Pocket) (c : Curve) : Curve :=
  (c.between p.entry p.exit).map (InverseOn p.chart (closure half))

def follows (p : Pocket) (c : Curve) : Prop :=
  c.precedes p.entry p.exit ∧ (c.between p.entry p.exit).trace ⊆ closure (onSphere p.dom)

def read (p : Pocket) (w : Word) (x : ℝ) : ℝ := w.cum p.side |p.atReal x|

/-- Characterize a component word up to passive marks or splitting a jump.
The holder has constant cumulative b. -/
def readsWord (p : Pocket) (w v : Word) (b : ℝ) : Prop :=
  v.ordered ∧ (∀ r, 0 ≤ r → v.cum p.side.opp r = b) ∧
  ∀ x ∈ p.side.ray, v.cum p.side |x| = p.read w x

end Pocket

/-- "Independent across pockets" tests every finite choice, without choosing
a preferred ordering of the charts of distinct disks. -/
def Across {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω)
    (select : Pocket → Prop) (observe : Pocket → Ω → Y) : Prop :=
  ∀ (n : ℕ) (p : Fin n → Pocket), (∀ i, select (p i)) → Function.Injective (Pocket.dom ∘ p) →
    iIndepFun (fun i => observe (p i)) P

def PocketFields (k : ℝ) (w : Word) (c : Curve) (P : Measure HField) : Prop :=
  (∀ p : Pocket, p.eligible w c →
    InteractingSLE.IsGFFWithBoundaryData P (p.inPocket k) (p.pocketHeights w k) (p.changes w)) ∧
  Across P (fun p => p.eligible w c) (fun p => p.inPocket k)

def Pasted (c y : Curve) (s : Side) : Prop :=
  halfChord y ∧ y.Simple ∧
  (∀ x ∈ c.trace ∩ s.physicalRay, x ∈ y.trace) ∧
  (∀ p : Pocket, p.ofChord c → p.side = s → p.follows y) ∧
  (∀ p q : Pocket, p.ofChord c → p.side = s → q.ofChord c → q.side = s →
    p.last ≤ q.first → y.precedes p.exit q.entry) ∧
  y.trace ⊆ closure (⋃ p : Pocket, ⋃ (_ : p.ofChord c ∧ p.side = s), (y.between p.entry p.exit).trace)

/-- Component resampling law on the designated side. -/
def HolderLaw (k : ℝ) (w : Word) (s : Side) (b : ℝ) (c : Curve) (P : Measure Curve) : Prop :=
  IsProbabilityMeasure P ∧ (∀ᵐ y ∂P, Pasted c y s) ∧
  (∀ p : Pocket, p.ofChord c → p.side = s →
    ∃ v, p.readsWord w v b ∧ HasLawOn P p.branch (chordal k v)) ∧
  Across P (fun p => p.ofChord c ∧ p.side = s) Pocket.branch

def holderDraw (k : ℝ) (w : Word) (s : Side) (b : ℝ) (c : Curve) : Measure Curve :=
  Classical.epsilon (HolderLaw k w s b c)

end IGBlueprint
