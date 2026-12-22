import IGBlueprint.RoundBands
import IGBlueprint.LensFields

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! The physical component law is read in the outward frame
with the original opening at infinity. Scale by a physical label,
fix the derivative lift by one ordinary pair, retain the profile
on open genuine connectors. This is equation (walkword) of §15. -/

def escapingSecants (X : Curve) (a : ℝ → ℝ → ℝ) :=
  liftedSecants (Ico 0 1) (value ∘ X.run) a ∧
    ∀ s ∈ Ico (0 : ℝ) 1, ∀ᶠ t in 𝓝[<] (1 : ℝ), a s t ∈ Ioo (-(π/2)) (3*π/2)

structure RoundCell where
  f : SphereMap
  turn : ℂ → ℂ → ℝ
  b : Steps

namespace RoundCell

def chart (d : RoundCell) (u : ℂ) := toOut u ∘ d.f
def arg (d : RoundCell) (z : ℂ) := limUnder (𝓝[≠] z) (d.turn z)

def pins (d : RoundCell) (u : ℂ) (Z : BankPair) :=
  PairLift (closure H) (localCoord (d.chart u)) d.turn ∧
  Lift H (localCoord (d.chart u)) d.arg ∧
  ∃ s : Side, ∃ t ∈ Ico (0 : ℝ) 1, ∃ v ∈ Ioo t 1,
    ∃ x ∈ s.ray, ∃ y ∈ s.ray,
      let W := (Z s).map (toOut u)
      (W.part t v).trace ⊆ half ∧ W.run t = d.chart u (realPt x) ∧
      W.run v = d.chart u (realPt y) ∧
      ∃ a, escapingSecants W a ∧ a t v = d.turn x y + s.select π 0

def genuine (d : RoundCell) (u : ℂ) :=
  interior {x : ℝ | d.chart u (realPt x) ∈ frontier half}

def inherits (d : RoundCell) (K : ℝ) (w : Word) (u : ℂ) :=
  let b := w.outerSteps K
  let v := d.b.innerWord K
  let j := d.genuine u
  d.b.valid ∧ v.legal ∧
  (∀ s r, 0 ≤ r → v.cum s r ≤ crit K) ∧
  (frontier j ⊆ (d.b.changes : Set ℝ)) ∧
  (∀ x ∈ j, ∀ y, d.chart u (realPt x) = realPt y →
     (y ∈ b.changes → x ∈ d.b.changes) ∧
     (x ∉ d.b.changes → d.b.value x = b.value y)) ∧
  (∀ s : Side, ∀ x ∈ s.ray, x ∉ d.b.changes → x ∉ j →
    d.b.value x = -s.sign * lam K ∧ v.cum s.opp |x⁻¹| = crit K) ∧
  (j = ∅ → chordal K v = adjLaw K (crit K) (crit K))

def valid (d : RoundCell) (K : ℝ) (w : Word) (u : ℂ) (Z : BankPair) (C : Chamber) :=
  let j := sInf {i | pt (planeList i) ∈ C.U}
  Z.fits C d.f ∧ (∃ z ∈ H, ‖z‖ = 1 ∧ d.f (pt z) = pt (planeList j)) ∧
    d.pins u Z ∧ d.inherits K w u

def field (d : RoundCell) (K : ℝ) (u : ℂ) (g : HField) :=
  let k := dual K
  signedIn k (coordField hWin (localCoord (d.chart u)) d.arg (chi k) (centeredOut k g))

def actual (d : RoundCell) (K : ℝ) (u : ℂ) (C : Chamber) (X : Curve) (g : HField) :=
  ((C.piece X).map (exchange ∘ InverseOn d.f (closure half)),d.field K u g)

def drawn (d : RoundCell) (K : ℝ) (u : ℂ) (C : Chamber) (X : Curve) (g : HField) :=
  let v := d.b.innerWord K
  C.piece X = (jointGraph ((K,v),d.field K u g)).map (d.f ∘ exchange) ∧
    (8 ≤ K → (C.piece X).trace = closure C.U)

end RoundCell

def componentGraphs (K : ℝ) (w : Word) (u : ℂ) (Z : BankPair)
    (X : HField → Curve) (P : Measure HField) :=
  ∃ d : Chamber → RoundCell,
    (∀ C ∈ Z.disks, (d C).valid K w u Z C ∧
      HasLawOn P (fun g => (d C).actual K u C (X g) g) (paired K ((d C).b.innerWord K))) ∧
    (∀ᵐ g ∂P, ∀ C ∈ Z.disks, (d C).drawn K u C (X g) g) ∧
    iIndepFun (fun C : Z.disks => fun g => (d C.val).actual K u C.val (X g) g) P

end IGBlueprint
