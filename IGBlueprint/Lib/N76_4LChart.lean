import IGBlueprint.Lib.N76_4Rigid
import IGBlueprint.Lib.LocRem

/-!
# Node 76.4: charts of a welding, written with the bead fields

A welding is described by the seam `α`, a clock `c` giving the shore length at each time, and one
conformal map `G n` of the closed upper half plane onto each bead. The point of the real line with
logarithmic place `x` on the side `s` goes to the seam at the length `massOn`, so that no
parametrisation of the shores other than by length occurs.

`WedgeChart` is such a description of a welded wedge (infinite length); `LWeld` of the welded sphere
of the beads with time in `(0,T)`. Both use the `Pearls` of the rigidity proof.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint.Lib.N76_4Rigid

/-- The mass of the shore `s` of the beads with time in `J`, up to the point at the logarithmic
place `x` of the bead `n`. For `J = Ioo 0 T` this is `mass`. -/
def massOn (γ : ℝ) (D : BeadSequence) (J : Set ℝ) (n : ℕ) (s : Side) (x : ℝ) : ℝ≥0∞ :=
  ∑' k, if (D k).1 ∈ J then (D k).2.length γ s
    (if k = n then {y | sgn s y ≤ x} else if (D k).1 < (D n).1 then univ else ∅) else 0

/-- The beads of a welded wedge as node 76.3 gives them. -/
structure WedgeData (γ : ℝ) (D : BeadSequence) : Prop where
  times : Function.Injective fun n => (D n).1
  pos : ∀ n, 0 < (D n).1
  marks : ∀ n, (D n).2.goodMark γ
  finite : ∀ T > 0, ∀ s, sideMass γ D s (Ioo 0 T) < ⊤

/-- A welded wedge: the seam from `0` to `∞`, its clock on `[0,1)`, and the beads. The last clause
says that the logarithm of the seam is a simple curve, and that the two times of every pinch differ
by one turn in it, the right one above the left one. -/
structure WedgeChart (γ : ℝ) (D : BeadSequence) (α : unitInterval → Sph) (c : ℝ → ℝ)
    (G : ℕ → Sph → Sph) : Prop where
  pearls : Pearls α {n | 0 < (D n).1} G
  holo : ∀ n, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g QuantumZipper.H ∧
    ∀ w ∈ QuantumZipper.H, G n (pt w) = pt (g w)
  start : α 0 = pt 0
  finish : ∀ t : unitInterval, α t = pole ↔ t = 1
  clock_cont : ContinuousOn c (Ico 0 1)
  clock_mono : StrictMonoOn c (Ico 0 1)
  clock_zero : c 0 = 0
  clock_top : Tendsto c (𝓝[<] 1) atTop
  quot : ∀ s t : unitInterval, s < 1 → t < 1 →
    (α s = α t ↔ Relation.EqvGen (seamRelation γ D (Ioi 0)) (c s) (c t))
  bdry : ∀ n s x, ∃ v : unitInterval, v < 1 ∧ G n (pt (edge s x)) = α v ∧
    c v = (massOn γ D (Ioi 0) n s x).toReal
  lift : ∃ p : ℝ → ℂ, ContinuousOn p (Ioo 0 1) ∧ InjOn p (Ioo 0 1) ∧
    (∀ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 → α t = pt (Complex.exp (p t))) ∧
    ∀ n, ∀ K ∈ ({Ioo 0 (D n).1, Ioc 0 (D n).1} : Set (Set ℝ)),
      ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, c u = (beadTotals γ D K).1 →
        c v = (beadTotals γ D K).2 → p v = p u + 2*π*Complex.I

/-- The welded sphere of the beads with time in `(0,T)`, with the seam run at constant speed in
length: at time `t` the clock is `ℓ*t`. -/
structure LWeld (γ : ℝ) (D : BeadSequence) (T ℓ : ℝ) (α : unitInterval → Sph)
    (G : ℕ → Sph → Sph) : Prop where
  pearls : Pearls α {n | (D n).1 ∈ Ioo 0 T} G
  holo : ∀ n ∈ {n | (D n).1 ∈ Ioo 0 T}, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g QuantumZipper.H ∧
    ∀ w ∈ QuantumZipper.H, G n (pt w) = pt (g w)
  start : α 0 = pt 0
  finish : α 1 = pole
  quot : ∀ s t : unitInterval,
    (α s = α t ↔ Relation.EqvGen (seamRelation γ D (Ioo 0 T)) (ℓ*s) (ℓ*t))
  bdry : ∀ n ∈ {n | (D n).1 ∈ Ioo 0 T}, ∀ s x, ∃ v : unitInterval,
    G n (pt (edge s x)) = α v ∧ ℓ*v = (massOn γ D (Ioo 0 T) n s x).toReal
  lift : ∃ p : ℝ → ℂ, ContinuousOn p (Ioo 0 1) ∧ InjOn p (Ioo 0 1) ∧
    (∀ t : unitInterval, (t:ℝ) ∈ Ioo (0:ℝ) 1 → α t = pt (Complex.exp (p t))) ∧
    ∀ n ∈ {n | (D n).1 ∈ Ioo 0 T}, ∀ K ∈ ({Ioo 0 (D n).1, Ioc 0 (D n).1} : Set (Set ℝ)),
      ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, ℓ*u = (beadTotals γ D K).1 →
        ℓ*v = (beadTotals γ D K).2 → p v = p u + 2*π*Complex.I

end IGBlueprint.Lib.N76_4
