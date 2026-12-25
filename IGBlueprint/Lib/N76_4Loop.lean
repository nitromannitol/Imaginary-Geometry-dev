import IGBlueprint.Lib.N76_4LChart

/-!
# Node 76.4: the loop through a common bead

Two welded wedges, one read from each end, have a bead in common whose two shore intervals overlap.
A clock value `u0` in both intervals is one point of the seam, `α v0`; a half circle in the half
plane of the bead joins its two preimages. The image is a loop. These are the common definitions:
the loop and its two sides, the neighbourhood on which the two wedges are compared, the data of the
comparison map and of the sphere sewn from the two start sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint.Lib.N76_4Rigid

/-- The clock values which lie inside both shore intervals of the bead `n`. -/
def span (γ : ℝ) (D : BeadSequence) (n : ℕ) : Set ℝ :=
  {u | ∀ s, (sideMass γ D s (Ioo 0 (D n).1)).toReal < u ∧
    u < (sideMass γ D s (Ioo 0 (D n).1)).toReal + ((D n).2.length γ s univ).toReal}

/-- The half circle in the upper half plane over the interval from `a` to `b`. -/
def semi (a b : ℝ) : Set ℂ := {q | 0 < q.im ∧ ‖q - (((a+b)/2 : ℝ) : ℂ)‖ = (b-a)/2}

def innerHalf (a b : ℝ) : Set ℂ := {q | 0 < q.im ∧ ‖q - (((a+b)/2 : ℝ) : ℂ)‖ < (b-a)/2}

def outerHalf (a b : ℝ) : Set ℂ := {q | 0 < q.im ∧ (b-a)/2 < ‖q - (((a+b)/2 : ℝ) : ℂ)‖}

/-- The loop: the image of the half circle together with the seam point `α v0`. -/
def loopSet (α : unitInterval → Sph) (G : ℕ → Sph → Sph) (n : ℕ) (v0 : unitInterval) (a b : ℝ) :
    Set Sph :=
  insert (α v0) (G n '' (pt '' semi a b))

/-- The side of the loop which holds the start of the seam. -/
def startSide (D : BeadSequence) (α : unitInterval → Sph) (G : ℕ → Sph → Sph) (n : ℕ)
    (v0 : unitInterval) (a b : ℝ) : Set Sph :=
  (⋃ k ∈ {k | 0 < (D k).1 ∧ (D k).1 < (D n).1}, G k '' half) ∪ α '' {v | v < v0} ∪
    G n '' (pt '' innerHalf a b)

/-- The side of the loop which holds the end of the seam. -/
def endSide (D : BeadSequence) (α : unitInterval → Sph) (G : ℕ → Sph → Sph) (n : ℕ)
    (v0 : unitInterval) (a b : ℝ) : Set Sph :=
  (⋃ k ∈ {k | (D n).1 < (D k).1}, G k '' half) ∪ α '' {v | v0 < v} ∪
    G n '' (pt '' outerHalf a b)

/-- The bead `n` together with the open arc of the seam which carries the clock values `J`. -/
def overlapNbhd (J : Set ℝ) (c : ℝ → ℝ) (α : unitInterval → Sph) (G : ℕ → Sph → Sph) (n : ℕ) :
    Set Sph :=
  G n '' half ∪ α '' {v | v < 1 ∧ c v ∈ J}

/-- The two sides of a loop on the sphere, the first around `0` and the second around `∞`. -/
structure LoopSides (L B0 B1 : Set Sph) : Prop where
  compact : IsCompact L
  connected : IsConnected L
  open0 : IsOpen B0
  open1 : IsOpen B1
  disj : Disjoint B0 B1
  union : B0 ∪ B1 = Lᶜ
  conn0 : IsConnected B0
  conn1 : IsConnected B1
  closure0 : closure B0 = B0 ∪ L
  closure1 : closure B1 = B1 ∪ L
  start : pt 0 ∈ B0
  finish : pole ∈ B1

/-- The comparison of the two wedges on the overlap: the bead of the one goes to the bead of the
other turned end over end, and the clock value `u` goes to `ℓ - u`. -/
structure Transition (ℓ : ℝ) (J : Set ℝ) (c1 : ℝ → ℝ) (α1 : unitInterval → Sph)
    (G1 : ℕ → Sph → Sph) (n1 : ℕ) (J2 : Set ℝ) (c2 : ℝ → ℝ) (α2 : unitInterval → Sph)
    (G2 : ℕ → Sph → Sph) (n2 : ℕ) (T : Sph → Sph) : Prop where
  open1 : IsOpen (overlapNbhd J c1 α1 G1 n1)
  open2 : IsOpen (overlapNbhd J2 c2 α2 G2 n2)
  bij : BijOn T (overlapNbhd J c1 α1 G1 n1) (overlapNbhd J2 c2 α2 G2 n2)
  cont : ContinuousOn T (overlapNbhd J c1 α1 G1 n1)
  bead : ∀ q ∈ half, T (G1 n1 q) = G2 n2 (exchange q)
  seam : ∀ v w : unitInterval, v < 1 → w < 1 → c1 v ∈ J → c2 w = ℓ - c1 v → T (α1 v) = α2 w
  holo : ∀ z : ℂ, pt z ∈ overlapNbhd J c1 α1 G1 n1 →
    T (pt z) ≠ pole ∧ DifferentiableAt ℂ (fun z => value (T (pt z))) z

/-- The sphere sewn from the two sides around `0`: `Φ` and `Φ'` are conformal maps of the two
pieces, which cover the sphere and agree exactly through `T` on the collar `W`. -/
structure Sewn (L B0 B0' : Set Sph) (O : Set Sph) (T : Sph → Sph) (W : Set Sph)
    (Φ Φ' : Sph → Sph) : Prop where
  openW : IsOpen W
  loop : L ⊆ W
  sub : W ⊆ O
  cont : ContinuousOn Φ (B0 ∪ W)
  inj : InjOn Φ (B0 ∪ W)
  cont' : ContinuousOn Φ' (B0' ∪ T '' W)
  inj' : InjOn Φ' (B0' ∪ T '' W)
  cover : Φ '' (B0 ∪ W) ∪ Φ' '' (B0' ∪ T '' W) = univ
  agree : ∀ z ∈ B0 ∪ W, ∀ z' ∈ B0' ∪ T '' W, Φ z = Φ' z' ↔ z ∈ W ∧ z' = T z
  opn : ∀ V ⊆ B0 ∪ W, IsOpen V → IsOpen (Φ '' V)
  opn' : ∀ V ⊆ B0' ∪ T '' W, IsOpen V → IsOpen (Φ' '' V)
  zero : Φ (pt 0) = pt 0
  zero' : Φ' (pt 0) = pole
  holo : ∀ z : ℂ, pt z ∈ B0 ∪ W → Φ (pt z) ≠ pole →
    DifferentiableAt ℂ (fun z => value (Φ (pt z))) z
  holo' : ∀ z : ℂ, pt z ∈ B0' ∪ T '' W → Φ' (pt z) ≠ pole →
    DifferentiableAt ℂ (fun z => value (Φ' (pt z))) z

end IGBlueprint.Lib.N76_4
