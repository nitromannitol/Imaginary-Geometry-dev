import IGBlueprint.Lib.N79_1RulPts
import IGBlueprint.Lib.N79_1PosIds

/-!
# Step 1b of 79.1, `MoveStep`: the parts

`chordIn`: the chord of the field read in the disk `D`, sent to `D`. For a line `L` of the moving colour which stops in the open strip
(`lineBefore`), `onward D L` is `L` from its first visit of the entrance of `D` on.

One disk, given the held line (frame `InDisks`), with `L' = onward D L` and the chord `G`:
* `EnterStep`: `L'` and `G` begin together.
* `InnerStep`, `WallStep`, `BankStep`: after a common initial piece they go on together. The common end is in the open disk (`InnerStep`), in the
  open strip on the boundary of the disk, that is on the held line or its translate (`WallStep`), or on the inner edge (`BankStep`).

All disks:
* `StayStep`: `L` stays in the closed gap between the held line and its translate.
* `PassStep`: plane topology of the held line alone. A simple curve in the closed gap which comes near the outer edge visits the disks one after the
  other, and before the last disk it is determined by its pieces in the complete disks.

The assembly is `moveStep_of` in `N79_1RulMovAsm`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulMov

open IGBlueprint N79_1Rul
open IGBlueprint.Lib.N79_1Pos (Common Further)

/-- The chord of the field read in the disk `D`. -/
def chordIn (p : PairParameters) (I : AnnularCut) (second : Bool) (D : Chamber) (a : ℂ → ℝ) (w : Word) (h : Fld I.window) : Curve :=
  (graphPath p.q w (readDisk p I second D a h)).map D.chart

/-- `L` from its first visit of the entrance of `D` on. -/
def onward (D : Chamber) (L : Curve) : Curve := L.part (D.first L) 1

/-- `Q` holds, given the held line, in each complete or last disk `D` which `L` enters and where `L` does not stop at the entrance. Its arguments
are the disk, the rest `onward D L` of the line, and the chord of the field in `D`. -/
def InDisks (Q : AnnularCut → Chamber → Curve → Curve → Prop) : Prop := InAll fun p I second => ∀ K, Version p I second K →
  ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
    ∀ D, D ∈ complete I A second ∨ IsLast I A second D → ∀ (a : ℂ → ℝ) (w : Word),
      Lift H (localCoord D.chart) a → rightWord p I A second D w → HasLawOn (K A) (readDisk p I second D a) (w.field p.q) →
        ∀ᵐ h ∂K A, ∀ L, I.lineBefore p h second L → D.enter ∈ L.trace → L.finish ≠ D.enter →
          Q I D (onward D L) (chordIn p I second D a w h)

/-- The line and the chord begin together at the entrance of the disk. -/
def EnterStep : Prop := InDisks fun _ _ L G => Further L G 0 0

/-- They go on together from a point of the open disk. -/
def InnerStep : Prop := InDisks fun _ D L G => ∀ t u, 0 < t → 0 < u → Common L G t u → L.run t ∈ D.U → Further L G t u

/-- They go on together from a contact with the held line or its translate in the open strip. -/
def WallStep : Prop := InDisks fun I D L G => ∀ t u, 0 < t → 0 < u → Common L G t u → L.run t ∈ I.strip → L.run t ∉ D.U → Further L G t u

/-- They go on together from a later contact with the inner edge. -/
def BankStep : Prop := InDisks fun I _ L G => ∀ t u, 0 < t → 0 < u → Common L G t u → L.run t ∈ I.base → Further L G t u

/-- The closed gap of the held line `A`, in the strip and on its inner edge. -/
def lane (I : AnnularCut) (A : Curve) (second : Bool) : Set Sph := closure (pt '' I.gap A second) ∩ (I.strip ∪ I.base)

/-- The moving line stays in the closed gap, as long as it is in the strip. -/
def StayStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second, ∀ L, I.lineBefore p h second L →
  L.trace ⊆ lane I (held second (I.experiment p h)) second

/-- A simple curve in the closed gap from the start of the moving line. -/
def Walk (I : AnnularCut) (A : Curve) (second : Bool) (L : Curve) : Prop :=
  L.Simple ∧ L.start = I.start second ∧ L.trace ⊆ lane I A second

/-- Plane topology for one held line. A last disk is bounded and does not start on the outer edge. A walk which comes near the outer edge
has visited the complete disks, one after the other, and then the entrance of the last disk. Two walks to that entrance with the same pieces in all
complete disks are equal. -/
def PassStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second, let A := held second (I.experiment p h)
  ∀ D₀, IsLast I A second D₀ → pole ∉ closure D₀.U ∧ D₀.enter ∉ I.oneEdge ∧
    (∃ ρ < I.modulus, ∀ L, Walk I A second L → (∃ z : ℂ, L.finish = pt z ∧ ρ < z.re) →
      D₀.enter ∈ L.trace ∧
      (∀ D ∈ complete I A second, D.enter ∈ L.trace ∧ D.leave ∈ L.trace ∧ D.first L < D.last L ∧ D.last L ≤ D₀.first L) ∧
      ∀ D ∈ complete I A second, ∀ C ∈ complete I A second, D ≠ C → D.prior C L ∨ C.prior D L) ∧
    ∀ L M, Walk I A second L → Walk I A second M → L.finish = D₀.enter → M.finish = D₀.enter →
      (∀ D ∈ complete I A second, D.piece L = D.piece M) → L = M

end IGBlueprint.Lib.N79_1RulMov
