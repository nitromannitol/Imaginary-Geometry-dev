import IGBlueprint.S72ConeData
import IGBlueprint.Lib.N72_2FinDefs
import IGBlueprint.Lib.N72_3FinText
import IGBlueprint.Lib.N72_0FinSrcDefs

/-!
# Node 72.0: the corrected text over our definitions

The text is `Stm72_0` of `Lib/N72_0Rep.lean`, word for word. What the shared main has in another form than our frozen files is taken from
`N72_2Fin` (`markedWord`, `markedLaw`, `Framed`, `Described`, `Compared`, `FullChord`), from `N72_3Fin` (`occupied`, `shape`, `banks`) and from
`N72_0FinSrc` (`sourceSeed`, `sourceMean`, `SourceVersion`, `sourceRay`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin

export IGBlueprint.Lib.N72_2Fin (markedWord markedLaw fusionTime Framed Described offTip ChordTests FullChord Compared)
export IGBlueprint.Lib.N72_3Fin (occupied shape banks)
export IGBlueprint.Lib.N72_0FinSrc (sourceSeed sourceMean SourceVersion sourceRay)

/-- The source ray with its absolute logarithm. Sheet zero is the sheet of the opening. -/
def sourceLine (p : ConeProfile) (θ : ℝ) (x : DiskPair) :=
  Passage.logLine (around dWin 0) (sourceRay p θ (-x.2)) (sourceSeed p) θ 0

/-- The logarithm of the covering half-plane, in the compact chart of the packed lines. -/
def packedLog (v : Sph) : Sph :=
  if v = pt 0 then pt (-1) else packed (coverTurn (value v))

/-- Both sides start as the actual source rays of heights `P/4` (right side) and `3P/4`
(left side), on the sheet of the opening. -/
def Germs (p : ConeProfile) (x : DiskPair) (Z : BankPair) :=
  ∀ s : Side, let L := sourceLine p (s.θ+π) x
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ T ∈ L.I, ((Z s).part 0 t).map packedLog = L.packedTo T

/-- A comparison which carries everything of the pair `Z` from the parameter `b` on: both sides,
the disks of `Z` which are left there, and the entrance of a disk which ends at the source. -/
def Carries {p : ConeProfile} {x : DiskPair} {t : ℝ≥0} (B : ConeComparison p x t)
    (Z : BankPair) (b : ℝ) :=
  (∀ s, (((Z s).part b 1).map coneProjection).subarc ((B.banks s).map B.chart)) ∧
  ∀ C ∈ Z.disks,
    (C.leave ∈ ((Z .left).part b 1).trace →
      ∃ E ∈ B.banks.disks, B.chord.finish ∉ closure E.U ∧
        E.image B.chart = C.image coneProjection) ∧
    (C.leave = pt 0 → C.enter ∈ ((Z .left).part b 1).trace →
      ∃ E ∈ B.banks.disks, E.leave = B.chord.finish ∧ B.chart E.enter = coneProjection C.enter)

/-- At every late fresh cut, and with all disks of the comparison at a dense set of late times. -/
def Late (p : ConeProfile) (T : ChordTests) (z : ℕ → ℂ) (x : DiskPair) (Z : BankPair) :=
  closure (⋃ t : ℝ≥0, (x.1.arc t).trace) = x.1.path.trace ∧
    ∀ b ∈ Ioo (0 : ℝ) 1, ∃ t : ℝ≥0,
      (∀ v ≥ t, x.1.freshBall v →
        ∃ B : ConeComparison p x v, Compared B T z (offTip B) ∧ Carries B Z b) ∧
      ∀ v ≥ t, ∀ w > v, ∃ u ∈ Ioo v w,
        ∃ B : ConeComparison p x u, Compared B T z univ ∧ Carries B Z b

/-- **72.0, corrected.** -/
def Stm72_0 : Prop :=
  ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → avoid p.K ≤ p.c → ∀ T : ChordTests, FullChord p.K T →
    ∀ z : ℕ → ℂ, denseList hWin z → ∀ᵐ x ∂markedLaw p,
      shape p x (banks p x) ∧ Germs p x (banks p x) ∧ Late p T z x (banks p x)

/-- The two copies of the marked law are the same. -/
theorem markedLaw_eq (p : ConeProfile) : N72_3Fin.markedLaw p = markedLaw p := rfl

end IGBlueprint.Lib.N72_0Fin
