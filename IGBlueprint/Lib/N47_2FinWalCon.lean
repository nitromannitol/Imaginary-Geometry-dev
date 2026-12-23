import IGBlueprint.Lib.N47_2FinWalPce
import IGBlueprint.Lib.N47_2FinSliPer
import InteractingSLE.Spec.Supplement.GW1WalkExitD4

/-!
# Node 47.2, the two walks: one round of the first paper

`cont_cases`: the boundary continuation of the first paper after an outward threshold, in the terms of `At.round`.
`Data`: the facts of the first paper about one path. `Data.launch`, `Data.fin`, `Data.top`: one launch.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE
open InteractingSLE.Exist InteractingSLE.Exist.Staged InteractingSLE.Exist.StagedLaw
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)
open InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW1WalkExit InteractingSLE.Theorem14.GW1WalkFinish
  InteractingSLE.Theorem14.GW1Bookkeep InteractingSLE.Theorem14.GW1WalkChain

variable {k : ℝ} {b : Steps} {s : Side} {θ : ℝ} {D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞} {S : ExplState}

/-- The direction of a side. -/
def dir (s : Side) : Bool := decide (s = .right)

theorem read_right (hk : 0 < k) (b : Steps) (θ x : ℝ) :
    -2 < outRead k b θ .right x ↔ -sleLambda k < rightLim b.value x + θ * QuantumZipper.chiC k := by
  have h1 : (0 : ℝ) < sleLambda k := lam_pos hk
  show -2 < -1 + (1 : ℝ) * (rightLim b.value x + θ * QuantumZipper.chiC k) / sleLambda k ↔ _
  rw [one_mul, ← sub_lt_iff_lt_add', lt_div_iff₀ h1]
  constructor <;> intro h <;> linarith

theorem read_left (hk : 0 < k) (b : Steps) (θ x : ℝ) :
    -2 < outRead k b θ .left x ↔ leftLim b.value x + θ * QuantumZipper.chiC k < sleLambda k := by
  have h1 : (0 : ℝ) < sleLambda k := lam_pos hk
  show -2 < -1 + (-1 : ℝ) * (leftLim b.value x + θ * QuantumZipper.chiC k) / sleLambda k ↔ _
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ h1]
  constructor <;> intro h <;> linarith

theorem bad_read (hk : 0 < k) (h : BadOutwardHeight k b.value (dir s) S) (hA : stAngle S = θ) :
    outRead k b θ s (stPt S) ≤ -2 := by
  subst hA
  cases s
  · rw [← not_lt, read_left hk, not_lt]
    exact h
  · rw [← not_lt, read_right hk, not_lt]
    exact h

/-- **The boundary continuation of the first paper.** -/
theorem cont_cases (hk : 0 < k) (hO : OutwardThreshold k b.value (dir s) S) (hA : stAngle S = θ) :
    let S' := ExplState.contStep k b.value b.changes S none (dir s)
    ((∀ x ∈ far s (stPt S), x ∈ jumpSet b.value b.changes → outRead k b θ s x ≤ -2) ∧ stStatus S' = stDone ∧
      statePhysicalSet 0 S' = statePhysicalSet 0 S ∪ tail s (stPt S)) ∨
    ∃ q ∈ far s (stPt S), q ∈ jumpSet b.value b.changes ∧ -2 < outRead k b θ s q ∧
      (∀ x ∈ far s (stPt S), x ∈ jumpSet b.value b.changes → s.sign * x < s.sign * q → outRead k b θ s x ≤ -2) ∧
      stPt S' = q ∧ stChart S' = (stChart S).recenter ((stChart S).1 q).re ∧
      statePhysicalSet 0 S' = statePhysicalSet 0 S ∪ seg s (stPt S) q ∧ stStatus S' ≠ stDone := by
  subst hA
  intro S'
  cases s
  · have heq : S' =
        if hC : (GW1W.restartSetL k b.value b.changes S).Nonempty then
          ExplState.moveAlong S false ((GW1W.restartSetL k b.value b.changes S).max' hC) true
        else ExplState.moveToEnd S false := by
      rcases (show OutwardThreshold k b.value false S from hO) with h | ⟨h, hR, hL⟩
      · exact GW1W.contStep_thr_false b.value b.changes S h false
      · exact GW1W.contStep_thr_none_left b.value b.changes S h hR hL
    have hmem : ∀ x, x ∈ GW1W.restartSetL k b.value b.changes S ↔ x ∈ jumpSet b.value b.changes ∧
        x ∈ far .left (stPt S) ∧ -2 < outRead k b (stAngle S) .left x := fun x => by
      rw [read_left hk, far_left]
      exact Finset.mem_filter
    rw [heq]
    split_ifs with hC
    · right
      have hm := (hmem _).1 ((GW1W.restartSetL k b.value b.changes S).max'_mem hC)
      refine ⟨_, hm.2.1, hm.1, hm.2.2, fun x hx hj hlt => ?_, GW1W.stPt_moveAlong _ _ _ _, by cases S; rfl, ?_,
        by cases S; intro h1; cases h1⟩
      · by_contra hn
        have h1 := (GW1W.restartSetL k b.value b.changes S).le_max' x ((hmem x).2 ⟨hj, hx, not_le.1 hn⟩)
        simp only [Side.sign] at hlt
        linarith
      · rw [statePhysicalSet_moveAlong]
        congr 2
        ext x
        simp only [Side.sign, Bool.false_eq_true, ↓reduceIte, mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · left
      refine ⟨fun x hx hj => ?_, by cases S; rfl, ?_⟩
      · by_contra hn
        exact hC ⟨x, (hmem x).2 ⟨hj, hx, not_le.1 hn⟩⟩
      · rw [statePhysicalSet_moveToEnd, range_realRay]
        congr 2
        ext x
        simp only [Side.sign, Bool.false_eq_true, ↓reduceIte, mem_Iic]
        constructor
        · intro h1
          show (-1 : ℝ) * _ ≤ (-1 : ℝ) * _
          linarith
        · intro h1
          have h2 : (-1 : ℝ) * _ ≤ (-1 : ℝ) * _ := h1
          linarith
  · have heq : S' =
        if hC : (GW1W.restartSet k b.value b.changes S).Nonempty then
          ExplState.moveAlong S true ((GW1W.restartSet k b.value b.changes S).min' hC) true
        else ExplState.moveToEnd S true := by
      rcases (show OutwardThreshold k b.value true S from hO) with h | ⟨h, hR⟩
      · exact GW1W.contStep_thr_true' b.value b.changes S h
      · exact GW1W.contStep_thr_none_right b.value b.changes S h hR
    have hmem : ∀ x, x ∈ GW1W.restartSet k b.value b.changes S ↔ x ∈ jumpSet b.value b.changes ∧
        x ∈ far .right (stPt S) ∧ -2 < outRead k b (stAngle S) .right x := fun x => by
      rw [read_right hk, far_right]
      exact Finset.mem_filter
    rw [heq]
    split_ifs with hC
    · right
      have hm := (hmem _).1 ((GW1W.restartSet k b.value b.changes S).min'_mem hC)
      refine ⟨_, hm.2.1, hm.1, hm.2.2, fun x hx hj hlt => ?_, GW1W.stPt_moveAlong _ _ _ _, by cases S; rfl, ?_,
        by cases S; intro h1; cases h1⟩
      · by_contra hn
        have h1 := (GW1W.restartSet k b.value b.changes S).min'_le x ((hmem x).2 ⟨hj, hx, not_le.1 hn⟩)
        simp only [Side.sign] at hlt
        linarith
      · rw [statePhysicalSet_moveAlong]
        congr 2
        ext x
        simp only [Side.sign, ↓reduceIte, mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · left
      refine ⟨fun x hx hj => ?_, by cases S; rfl, ?_⟩
      · by_contra hn
        exact hC ⟨x, (hmem x).2 ⟨hj, hx, not_le.1 hn⟩⟩
      · rw [statePhysicalSet_moveToEnd, range_realRay]
        congr 2
        ext x
        simp only [Side.sign, ↓reduceIte, mem_Ici]
        constructor
        · intro h1
          show (1 : ℝ) * _ ≤ (1 : ℝ) * _
          linarith
        · intro h1
          have h2 : (1 : ℝ) * _ ≤ (1 : ℝ) * _ := h1
          linarith

/-! ### One path of the first paper -/

/-- The states of the first paper. -/
def St1 (k : ℝ) (b : Steps) (s : Side) (θ : ℝ) (D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞) (m : ℕ) : ExplState :=
  ExplState.run k b.value b.changes (boundaryWalkSpec b.value b.changes θ (dir s)) D m

/-- The number of jumps. -/
def J (b : Steps) : ℕ := (jumpSet b.value b.changes).card

/-- The facts of the first paper about one path. -/
structure Data (k : ℝ) (b : Steps) (s : Side) (θ : ℝ) (D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞) : Prop where
  reg : ∀ j, IsRegularDriver (D j)
  stage : WalkStageData k b.value b.changes θ (dir s) D
  piece : ∀ j c θ', (St1 k b s θ D (j + 1)).2.2.2.1 j = some (c, θ') →
    GW1P.PieceRegular (D j).1 (min (instrTime (boundaryWalkSpec b.value b.changes θ (dir s)) j) (D j).2)

variable {j : ℕ}

/-- **The state at an even instruction.** -/
theorem Data.even (h : Data k b s θ D) (hk : 0 < k) (hb : b.valid) (hj : j ≤ J b + 1) :
    stStatus (St1 k b s θ D (2 * j)) = stDone ∨ (LaunchReady k b.value θ (dir s) (St1 k b s θ D (2 * j)) ∧
      RawRecordBound (dir s) 0 (St1 k b s θ D (2 * j)) ∧ ExteriorInverse (dir s) (St1 k b s θ D (2 * j))) :=
  walk_prefix_geometry hk hb D h.reg h.stage h.piece j hj

/-- **One launch.** -/
theorem Data.launch (hj : j ≤ J b) (hl : LaunchReady k b.value θ (dir s) (St1 k b s θ D (2 * j))) :
    St1 k b s θ D (2 * j + 1) = ExplState.launch (St1 k b s θ D (2 * j)) (2 * j) (D (2 * j)) θ ⊤ ∧
      (St1 k b s θ D (2 * j + 1)).2.2.2.1 (2 * j) = some (stChart (St1 k b s θ D (2 * j)), θ) := by
  have h1 := launch_at_even_of_launchReady D hj hl
  have h2 : St1 k b s θ D (2 * j + 1) = ExplState.launch (St1 k b s θ D (2 * j)) (2 * j) (D (2 * j)) θ ⊤ := h1.1
  refine ⟨h2, ?_⟩
  rw [h2, launches_launch, Function.update_self]

theorem Data.regular (h : Data k b s θ D) (hj : j ≤ J b)
    (hl : LaunchReady k b.value θ (dir s) (St1 k b s θ D (2 * j))) :
    GW1P.PieceRegular (D (2 * j)).1 (min ⊤ (D (2 * j)).2) := by
  have h1 := h.piece (2 * j) _ _ (Data.launch hj hl).2
  rwa [instrTime_walk_of_launch (launch_at_even_of_launchReady D hj hl).2] at h1

/-- The continuation instruction. -/
theorem Data.cont (hj : j ≤ J b) : St1 k b s θ D (2 * (j + 1)) =
    ExplState.contStep k b.value b.changes (St1 k b s θ D (2 * j + 1)) none (dir s) := by
  have h1 : St1 k b s θ D (2 * j + 1 + 1) = _ :=
    GW1W.run_succ_walk_cont (κ := k) (θ := θ) (D := D) (right := dir s) (b := b.value) (jumps := b.changes)
      (k := 2 * j + 1) (by rw [boundaryWalk_length]; unfold J at hj; omega) (by omega)
  exact h1

/-- **A piece which ends.** -/
theorem Data.fin (h : Data k b s θ D) (hk : 0 < k) (hb : b.valid) (hj : j ≤ J b)
    (hl : LaunchReady k b.value θ (dir s) (St1 k b s θ D (2 * j))) (hf : (D (2 * j)).2 ≠ ⊤) :
    Front s (stChart (St1 k b s θ D (2 * j + 1))) (statePhysicalSet 0 (St1 k b s θ D (2 * j + 1)))
        (stPt (St1 k b s θ D (2 * j + 1))) ∧
      stChart (St1 k b s θ D (2 * j + 1)) =
        (stChart (St1 k b s θ D (2 * j))).loewner (stopDrv ⊤ (D (2 * j))) (stopTime ⊤ (D (2 * j))) ∧
      stStatus (St1 k b s θ D (2 * j + 1)) ≠ stDone ∧
      OutwardThreshold k b.value (dir s) (St1 k b s θ D (2 * j + 1)) ∧
      outRead k b θ s (stPt (St1 k b s θ D (2 * j + 1))) ≤ -2 := by
  obtain ⟨h1, h2⟩ := Data.launch hj hl
  have hln : (St1 k b s θ D (2 * j + 1)).2.2.2.1 (2 * j) ≠ none := by rw [h2]; exact Option.some_ne_none _
  obtain ⟨hs, hr, hg, hC⟩ := h.stage (2 * j) hln
  obtain ⟨hE, hE'⟩ := (walk_recordGeometry hk hb D h.reg h.stage h.piece).2 (2 * j) hln
  have hne : min ⊤ (D (2 * j)).2 ≠ ⊤ := by rwa [min_eq_right le_top]
  obtain ⟨c1, c2, -, -, c5, -⟩ := launch_eq_of_ne_top (St1 k b s θ D (2 * j)) (2 * j) (D (2 * j)) θ ⊤ hne
  have hnd : stStatus (St1 k b s θ D (2 * j + 1)) ≠ stDone := by
    rw [h1, c5]
    unfold lStatus
    split_ifs
    · intro h3; cases h3
    · split <;> (intro h3; cases h3)
    · intro h3; cases h3
    · intro h3; cases h3
    · intro h3; cases h3
  rcases h.even hk hb (hj.trans (Nat.le_succ _)) with h0 | ⟨-, hB, hI⟩
  · exact absurd h0 hl.not_done
  have hC' : ClassifiedExit k b.value (dir s) (St1 k b s θ D (2 * j))
      (ExplState.launch (St1 k b s θ D (2 * j)) (2 * j) (D (2 * j)) θ ⊤) := by rw [← h1]; exact hC
  have hF := finiteLaunchData hB hI hs hr (2 * j) (h.reg (2 * j)) (pieceRegular_walk_of_launch h.piece hln) (hg hf) hf
    hC' (GW1Z.chartFiber_run _ D h.piece (2 * j))
  refine ⟨front_of (hasBdryLimits_chart_run _ D h.piece (2 * j + 1)) (hE' hf) ?_ ?_, by rw [h1, c1], hnd, ?_, ?_⟩
  · rw [h1]; exact hF.inverse
  · rw [h1]; exact hF.raw
  · rcases hC.1 with h3 | h3
    · exact absurd h3 hnd
    · exact h3.2
  · exact bad_read hk (hC.2 hnd) (by rw [h1, c2])

/-- **A piece which does not end.** -/
theorem Data.top (hj : j ≤ J b) (hl : LaunchReady k b.value θ (dir s) (St1 k b s θ D (2 * j)))
    (hf : (D (2 * j)).2 = ⊤) : stStatus (St1 k b s θ D (2 * j + 1)) = stDone := by
  rw [(Data.launch hj hl).1]
  exact (launch_eq_of_top _ _ _ _ _ (by rw [hf]; exact min_self _)).2.2.2.2.1

theorem Data.set (hj : j ≤ J b) (hl : LaunchReady k b.value θ (dir s) (St1 k b s θ D (2 * j))) :
    statePhysicalSet 0 (St1 k b s θ D (2 * j + 1)) =
      statePhysicalSet 0 (St1 k b s θ D (2 * j)) ∪ ptsW (stChart (St1 k b s θ D (2 * j))) (D (2 * j)) := by
  rw [(Data.launch hj hl).1]
  exact statePhysicalSet_launch _ _ _ _ _ _

/-- The records of the past. -/
theorem Data.ret (hj : j ≤ J b) (hl : LaunchReady k b.value θ (dir s) (St1 k b s θ D (2 * j))) :
    (St1 k b s θ D (2 * j + 1)).2.2.1 (2 * j) = retOf ⊤ (D (2 * j)) := by
  rw [(Data.launch hj hl).1, retained_launch, Function.update_self]
  rfl

end IGBlueprint.Lib.N47_2Fin.Wal
