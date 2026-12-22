import IGBlueprint.RadialCover

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A RoundCell now takes values in the covering half-plane.
The same conversion from boundary heights to a finite word is
used in both variance regimes. Take the derivative lift in two
steps. Only the composition on an open cell is used on fields. -/

def startingSecants (X : Curve) (a : ℝ → ℝ → ℝ) :=
  liftedSecants (Ico 0 1) (value ∘ X.run) a ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, a 0 t = (value (X.run t)).arg

namespace RoundCell

def grounded (d : RoundCell) (Z : BankPair) :=
  PairLift (closure H) (localCoord d.f) d.turn ∧
  Lift H (localCoord d.f) d.arg ∧
  ∀ s : Side, ∃ a, startingSecants (Z s) a ∧
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ Ioo t 1, ∀ x ∈ s.ray, ∀ y ∈ s.ray,
      (Z s).run t = d.f (realPt x) → (Z s).run v = d.f (realPt y) →
        a t v = d.turn x y + s.select π 0

def projected (d : RoundCell) (u : ℂ) : RoundCell :=
  ⟨coverDisk u ∘ d.f,fun z w => d.turn z w + coverArgument (localCoord d.f z),d.b⟩

def coverValid (d : RoundCell) (K : ℝ) (w : Word) (u : ℂ) (Z : BankPair) (C : Chamber) :=
  let j := sInf {i | pt (planeList i) ∈ C.U}
  let q := d.projected u
  Z.fits C d.f ∧ (∃ z ∈ H, ‖z‖ = 1 ∧ d.f (pt z) = pt (planeList j)) ∧
  d.grounded Z ∧ q.inherits K w u ∧ Lift H (localCoord (q.chart u)) q.arg

def coverField (d : RoundCell) (K : ℝ) (u : ℂ) := (d.projected u).field K u

def inGap (d : RoundCell) (K : ℝ) (u : ℂ) (C : Chamber) (X : Curve) (g : HField) :=
  ((C.piece X).map (exchange ∘ InverseOn d.f (closure half)),d.coverField K u g)

def tracesGap (d : RoundCell) (K : ℝ) (u : ℂ) (C : Chamber) (X : Curve) (g : HField) :=
  let v := d.b.innerWord K
  C.piece X = (jointGraph ((K,v),d.coverField K u g)).map (d.f ∘ exchange)

end RoundCell

def coverFields (K : ℝ) (w : Word) (u : ℂ) (Z : BankPair)
    (d : Chamber → RoundCell) (J : Measure HField) :=
  (∀ C ∈ Z.disks, (d C).coverValid K w u Z C ∧
    HasLawOn J ((d C).coverField K u) (((d C).b.innerWord K).field K)) ∧
  iIndepFun (fun C : Z.disks => (d C.val).coverField K u) J

def coverGraphs (K : ℝ) (w : Word) (u : ℂ) (Z : BankPair)
    (d : Chamber → RoundCell) (J : Measure HField) :=
  let X := fullLift K w u
  coverFields K w u Z d J ∧
  (∀ C ∈ Z.disks, HasLawOn J (fun g => (d C).inGap K u C (X g) g)
    (paired K ((d C).b.innerWord K))) ∧
  (∀ᵐ g ∂J, ∀ C ∈ Z.disks, (d C).tracesGap K u C (X g) g) ∧
    iIndepFun (fun C : Z.disks => fun g => (d C.val).inGap K u C.val (X g) g) J

def criticalDisk (K : ℝ) (d : RoundCell) :=
  let v := d.b.innerWord K
  (∀ s r, 0 ≤ r → v.cum s r = crit K) ∧
  paired K v = paired K (criticalPair K)

def properProduct (K : ℝ) (w : Word) (u : ℂ) :=
  Conditional (w.field K) (geometricBanks K w u) id
    (fun Z J => ∃ d, coverGraphs K w u Z d J)

/-- 66.1. Each conditional field includes the actual harmonic
boundary values. Pure gaps and traced intervals are distinguished
inside RoundCell.inherits, even on the joining disk. -/
theorem n66_1 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    Conditional (w.field K) (geometricBanks K w u) id
      (fun Z J => ∃ d, coverFields K w u Z d J) := by
  sorry

end IGBlueprint
