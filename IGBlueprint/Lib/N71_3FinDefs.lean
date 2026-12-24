import IGBlueprint.S71SummaryData
import IGBlueprint.Lib.N69_1FinGrs
import IGBlueprint.Lib.ExtWangWuLevelPath

/-!
# Node 71.3, "Opposite side and zero letter at six": the statement and its steps

The steps, each of which stands alone: * `NearStep`: near the target the two banks are two sheets `a` (the bank `L`), `c` (the bank `R`) of
plane lines, and the ray of angle zero is a line between `c` and the next sheet of `a`. The input is `N56_9Fin.Used66_3`, a part of 66.3. *
`LensStep` (plane): between `c` and the next sheet of `a` there are bounded cells arbitrarily far to the left which the middle line enters.
* `DiskStep` (deterministic): the image of such a cell is a disk of the opposite band. * `OffStep` (deterministic): near the target the
projection of the opposite region does not meet the projection of the closed band. The assembly is `N71_3FinAsm`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N71_3Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks Used66_3)
/-- The band between the right bank and the next copy of the left bank (the text of `IGBlueprint.oppositeBank`). -/
def oppositeBank' (Z : BankPair) : BankPair :=
  fun s => if s = .left then (Z .right).map (coverShift 1) else Z .left
open IGBlueprint.Lib.N69_1Fin (Grm Pr Mid Fi Om trn)

/-- The statement of node 71.3, with the corrected band. -/
def Statement : Prop := ∀ (u : ℂ) (_hu : u ∈ H),
    (let w := Word.adjacent (-3/π) (3/π)
     w.branching 6 ∧ (3 : ℝ) ∈ rationalAngles) ∧
    ∀ᵐ g ∂(Word.bare.field 6),
      let Z := geometricBanks 6 .bare u g
      let Y := oppositeBank' Z
      let X := radialPath 6 .bare u g
      let A := (Ray.geometry hWin u
        (halfRay (dual 6) 0 (Word.bare.unsigned 6) u (-g)) 0)
      ∀ ε > 0, ∃ C ∈ Y.disks,
        let V := coverIn u '' C.U
        V ⊆ pt '' Metric.ball u ε ∧ V.Nonempty ∧
        InjOn (coverIn u) C.U ∧ Disjoint C.U Z.occupied ∧
        IsComp (half \ (coverIn u '' Z.rim)) V ∧
        Disjoint V ((X.map (diskToHalf u)).trace) ∧ (V ∩ A.trace).Nonempty

/-- **Both bands near the target.** `a` and `c` are the sheets of the two banks, `ϑ` is the line of the ray with the trace `A`; `P` is the trace of the radial path. -/
structure Near (u : ℂ) (Z : BankPair) (X : Curve) (P A : Set Sph) (a c : Passage) (ϑ : ℝ → ℂ) (b T T' : ℝ) (κ : Side → ℝ → ℝ) : Prop where
  grm : Grm u Z X a c 0 b T T' κ
  fin : X.finish = pt 0
  rad : P ⊆ coverDisk u '' Z.closed
  mid : Mid c (trn 1 a) ϑ
  cpt : ∀ U, IsComp (c.gapRegion (trn 1 a)) U → IsCompact (closure U)
  con : ∀ B : ℝ, ∃ z ∈ range c.pos ∩ range (trn 1 a).pos, z.re < B
  ray : ∃ R₀, ∀ r < R₀, ϑ r ∈ Om u → coverIn u (Fi u (ϑ r)) ∈ A

/-- **The picture near the target**, almost surely. -/
def NearStep : Prop := Used66_3 → ∀ u ∈ H, ∀ᵐ g ∂(Word.bare.field 6), ∃ a c ϑ b T T' κ,
  Near u (geometricBanks 6 .bare u g) (fullLift 6 .bare u g) (radialPath 6 .bare u g).trace
    (Ray.geometry hWin u (halfRay (dual 6) 0 (Word.bare.unsigned 6) u (-g)) 0).trace a c ϑ b T T' κ

/-- **Cells far to the left**, for any two ordered lines with a line between them. -/
def LensStep : Prop := ∀ (a c : Passage) (ϑ : ℝ → ℂ), Pr a c → Mid a c ϑ → (∀ U, IsComp (a.gapRegion c) U → IsCompact (closure U)) →
  (∀ B : ℝ, ∃ z ∈ range a.pos ∩ range c.pos, z.re < B) → ∀ B R : ℝ, ∃ j : Lens, j.incident a c ∧ IsCompact (closure (points j.dom)) ∧
    (∀ ζ ∈ closure (points j.dom), ζ.re < B) ∧ ∃ r < R, ϑ r ∈ points j.dom

/-- **A cell of the opposite region is a disk of the opposite band.** -/
def DiskStep : Prop := ∀ (u : ℂ) (Z : BankPair) (X : Curve) (a c : Passage) (b T T' : ℝ) (κ : Side → ℝ → ℝ), Grm u Z X a c 0 b T T' κ →
  ∀ j : Lens, j.incident c (trn 1 a) → IsCompact (closure (points j.dom)) → (∀ ζ ∈ closure (points j.dom), ζ.re < b) →
    ∃ C ∈ (oppositeBank' Z).disks, C.U = Fi u '' points j.dom

/-- **The opposite region does not meet the band**, also after the projection. -/
def OffStep : Prop := ∀ (u : ℂ) (Z : BankPair) (X : Curve) (a c : Passage) (b T T' : ℝ) (κ : Side → ℝ → ℝ), Grm u Z X a c 0 b T T' κ → X.finish = pt 0 →
  ∃ B : ℝ, ∀ ζ ∈ c.gapRegion (trn 1 a), ζ.re < B → ∀ y ∈ Z.closed, coverDisk u y ≠ coverDisk u (Fi u ζ)

/-- The first clause. -/
theorem letter : (let w := Word.adjacent (-3/π) (3/π); w.branching 6 ∧ (3 : ℝ) ∈ rationalAngles) := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_le_four
  have h0 := Real.pi_pos
  have h1 : 3/π < 1 := (div_lt_one h0).2 h3
  have h2 : 0 < 3/π := by positivity
  have e : -3/π = -(3/π) := neg_div _ _
  refine ⟨⟨ExtWangWuLevel.legal_adjacent (by rw [e]; linarith) (by linarith), fun s r hr => ?_⟩, ⟨by linarith, by linarith⟩, 3, by norm_num⟩
  rw [N3_2.cum_adjacent_side _ _ _ hr, e]
  cases s
  · show -(3/π) < 6 - 4; linarith
  · show 3/π < 6 - 4; linarith

end IGBlueprint.Lib.N71_3Fin
