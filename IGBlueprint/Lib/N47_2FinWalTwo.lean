import IGBlueprint.Lib.N47_2FinWalInd
import IGBlueprint.CounterBands

/-!
# Node 47.2, the two walks of the tip

`two_walks`: for a boundary datum which permits the two walks at the angles `π/2` and `-π/2`, the two outward walks
trace the boundary walks of the first paper, for every history of the first paper on the space of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE LQGMetric
open InteractingSLE.Exist InteractingSLE.Exist.Staged InteractingSLE.Exist.StagedLaw
open InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW1WalkExit

variable {k : ℝ} {b : Steps}

theorem walk_right (hk : 0 < k) (ha : b.permits k tipPlan) : ∀ t, t < 0 → t ∉ b.changes →
    b.value t + Side.θ .right * QuantumZipper.chiC k < sleLambda k := by
  intro t ht hn
  have h1 := ha (foreverTurn (Side.θ .left) .left) (side_mem .left) .left t (show 0 < (-1 : ℝ) * t by linarith) hn
  have h2 : (0 : ℝ) < lam k := lam_pos hk
  have h3 : π * chi k = -avoid k * lam k := (div_eq_iff h2.ne').1 (lam_chi hk)
  have h4 : avoid k - 2 < -1 + (-1 : ℝ) * (b.value t + (-(-1 : ℝ) * π / 2) * chi k) / lam k := h1
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ h2] at h4
  show b.value t + (-(1 : ℝ) * π / 2) * chi k < lam k
  linarith

theorem walk_left (hk : 0 < k) (ha : b.permits k tipPlan) : ∀ t, 0 < t → t ∉ b.changes →
    -sleLambda k < b.value t + Side.θ .left * QuantumZipper.chiC k := by
  intro t ht hn
  have h1 := ha (foreverTurn (Side.θ .right) .right) (side_mem .right) .right t (show 0 < (1 : ℝ) * t by linarith) hn
  have h2 : (0 : ℝ) < lam k := lam_pos hk
  have h3 : π * chi k = -avoid k * lam k := (div_eq_iff h2.ne').1 (lam_chi hk)
  have h4 : avoid k - 2 < -1 + (1 : ℝ) * (b.value t + (-(1 : ℝ) * π / 2) * chi k) / lam k := h1
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ h2] at h4
  show -lam k < b.value t + (-(-1 : ℝ) * π / 2) * chi k
  linarith

theorem side_angle (s : Side) : s.θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := abs_le.1 (abs_θ s)

/-- **The two outward walks are the boundary walks of the first paper.** -/
theorem two_walks [IsProbabilityMeasure b.law] (hk : flowing k) (hb : b.valid) (ha : b.permits k tipPlan) {E : History HField}
    (hE : IGHistories k b b.law (fun ω => ω) E) : ∀ᵐ ω ∂b.law, ∀ s : Side,
      (Outward.result k b [foreverTurn s.θ s] ω).state.past.finiteTrace = boundaryWalkSet k b E s ω := by
  have hg := (gff_of_law hb).2
  refine ae_all_iff.2 fun s => ?_
  obtain ⟨h1, h2⟩ := hE (boundaryWalkSpec b.value b.changes s.θ (Wal.dir s))
    (isBoundaryContinuedProgram_boundaryWalkSpec b.value b.changes (side_angle s) (Wal.dir s))
  set F := StagedReg.regHist (boundaryWalkSpec b.value b.changes s.θ (Wal.dir s))
    (E (boundaryWalkSpec b.value b.changes s.θ (Wal.dir s))) with hF
  have h3 := StagedReg.isStagedHistory_regHist hb h1 h2
  have h4 := StagedReg.ae_run_regHist h2
  have hreg : ∀ j ω, IsRegularDriver (F j ω) := fun j ω => StagedReg.isRegularDriver_regHist j ω
  have hS : ∀ᵐ ω ∂b.law, WalkStageData k b.value b.changes s.θ (Wal.dir s) fun j => F j ω := by
    cases s
    · exact ae_walkStageData_left hk.1 hb hg h3 hreg (walk_left hk.1 ha)
    · exact ae_walkStageData_right hk.1 hb hg h3 hreg (walk_right hk.1 ha)
  have hP3 : ∀ᵐ ω ∂b.law, ∀ j c θ', (Wal.St1 k b s s.θ (fun j => F j ω) (j + 1)).2.2.2.1 j = some (c, θ') →
      GW1P.PieceRegular (F j ω).1 (min (instrTime (boundaryWalkSpec b.value b.changes s.θ (Wal.dir s)) j) (F j ω).2) :=
    (WalkLaw.stagedPiecesRegular_regHist h2).ae_pieceRegular
  have hyp : Wal.Hyp k b s s.θ F := ⟨hk, hb, side_valid s, permits_mono ha (side_sub s), h3, hreg, by
    filter_upwards [hS, hP3] with ω a1 a2
    exact ⟨fun j => hreg j ω, a1, a2⟩⟩
  filter_upwards [Wal.walk_set hyp, h4] with ω a1 a2
  have a3 := a2 (boundaryWalkSpec b.value b.changes s.θ (Wal.dir s)).2.2.length
  rw [a1]
  show ExplState.physSet k b.value b.changes (boundaryWalkSpec b.value b.changes s.θ (Wal.dir s)) (fun j => F j ω) =
    ExplState.physSet k b.value b.changes (boundaryWalkSpec b.value b.changes s.θ (Wal.dir s))
      fun j => E (boundaryWalkSpec b.value b.changes s.θ (Wal.dir s)) j ω
  unfold ExplState.physSet
  rw [a3]

end IGBlueprint.Lib.N47_2Fin

