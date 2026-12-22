import IGBlueprint.Lib.N47_2FinLawPal
import IGBlueprint.Lib.N47_2FinWalOrd
import IGBlueprint.Lib.N47_2FinWalTwo

/-!
# Node 47.2, step `LawStep`: the setting of the first paper for the data at the tip

`exists_setting`: on the space of the field there are the counterflow and regular histories of the two walks, the walks of the blueprint
have the points of the walks of the first paper, and the path which `jointGraph` reads is the counterflow.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin (tipPlan)

variable {K : ℝ} {b : Steps}

/-- The facts for almost every field. -/
structure Pth (K : ℝ) (b : Steps) (X : HField → Stage) (E : InteractingSLE.ExplSpec → ℕ → HField → (ℝ≥0 → ℝ) × ℝ≥0∞) (ω : HField) : Prop where
  nice : Nice (X ω)
  away : ∀ t : ℝ≥0, 0 < t → (X ω).η t ≠ 0
  path : jointGraph ((K, b.innerWord K), signedIn (dual K) ω) = (X ω).path
  tri : N47_2Fin.Wal.Tri (wks K b ω).1 (wks K b ω).2 (X ω).path
  lft : (wks K b ω).1.finiteTrace = ph (dual K) b.value b.changes E false ω
  rgt : (wks K b ω).2.finiteTrace = ph (dual K) b.value b.changes E true ω

theorem exists_setting (hK : 4 < K) (hb : b.valid) (ha : b.permits (dual K) tipPlan) [IsProbabilityMeasure b.law] :
    ∃ (X : HField → Stage) (E : InteractingSLE.ExplSpec → ℕ → HField → (ℝ≥0 → ℝ) × ℝ≥0∞),
      Setting (dual K) b.value b.changes b.law (fun ω => ω) (fun t ω => (X ω).W t) (fun ω => (X ω).life) E ∧
      (∀ᵐ ω ∂b.law, Pth K b X E ω) ∧ HasLawOn b.law (fun ω => (X ω).path) (chordal K (b.innerWord K)) := by
  have hk := N47_2Fin.dual_flowing hK
  have hl := N47_2Fin.Wal.inner_legal hK hb ha
  obtain ⟨X, E₀, F⟩ := N47_2Fin.Wal.frame_law hK hb hl
  let E : InteractingSLE.ExplSpec → ℕ → HField → (ℝ≥0 → ℝ) × ℝ≥0∞ := fun s => InteractingSLE.Theorem14.StagedReg.regHist s (E₀ s)
  have hE : IGHistories (dual K) b b.law (fun ω => ω) E := fun s hs =>
    ⟨InteractingSLE.Theorem14.StagedReg.isStagedHistory_regHist hb (F.hist s hs).1 (F.hist s hs).2,
      InteractingSLE.Theorem14.WalkLaw.stagedPiecesRegular_regHist (F.hist s hs).2⟩
  have hlife : ∀ᵐ ω ∂b.law, (X ω).life = ⊤ := F.live.mono fun _ h => h.2.1
  refine ⟨X, E, ⟨hk.1, hk.2, hb, F.gff, F.flow, hlife, fun s hs => (hE s hs).1, fun s hs => (hE s hs).2,
    fun s j ω => InteractingSLE.Theorem14.StagedReg.isRegularDriver_regHist j ω⟩, ?_, F.meas, F.law⟩
  filter_upwards [F.live, N47_2Fin.Wal.frame_path hK hl F, N47_2Fin.Wal.tri_fixed hK hb ha, N47_2Fin.two_walks hk hb ha hE,
    N15_1.relative_facts hk.1 hk.2 hb F.gff F.flow hlife] with ω a1 a2 a3 a4 a5
  rw [a2] at a3
  refine ⟨a1, a5.2.2 _ (by have := a1.trace; exact this), a2, a3, (a4 .left).trans (N15_1.walk_left _ _ _ _), (a4 .right).trans (N15_1.walk_right _ _ _ _)⟩

end IGBlueprint.Lib.N47_2FinLaw
