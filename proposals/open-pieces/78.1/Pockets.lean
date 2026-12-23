import IGBlueprint.S78AnnulusData

/-! # Node 78.1: the two statements about the pockets beside a crossing

Both are deterministic. `pocket_reach`: a point of the second crossing which lies in the gap of the first one, inside
the strip, lies in one of the pockets `I.disks A s`. `pocket_before`: a pocket whose closure misses the inner edge is
left before the entry of any pocket that reaches that edge, and the piece of the crossing in it stays in its closure. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Real Topology
open Filter

namespace IGBlueprint.E3

open AnnularCut

theorem pocket_reach (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) (B : Curve)
    (hB : I.ordered (if s then (A, B) else (B, A))) :
    ∀ z ∈ I.gap A s, z.re ∈ Ioo 0 I.modulus →
      (∃ b ∈ B.trace, ∃ k : ℤ, z = value b + (k : ℂ) * (2 * Real.pi * Complex.I)) →
      ∃ D ∈ I.disks A s, pt z ∈ D.U := by
  sorry

theorem pocket_before (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) (B : Curve)
    (hB : I.ordered (if s then (A, B) else (B, A))) :
    ∀ D ∈ I.disks A s, Disjoint (closure D.U) I.oneEdge → ∀ D0 ∈ I.disks A s,
      (closure D0.U ∩ I.oneEdge).Nonempty →
      D.piece (B.through {D0.enter}) = D.piece B ∧ (D.piece B).trace ⊆ closure D.U := by
  sorry

end IGBlueprint.E3
