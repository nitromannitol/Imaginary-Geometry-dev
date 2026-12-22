import IGBlueprint.Lib.N17_1FinCond
import IGBlueprint.Lib.N17_1FinTips
import InteractingSLE.Spec.Supplement.GW4SafeRConnLaw
import InteractingSLE.Spec.Supplement.GW1WalkExitRestart

/-!
# Node 19.1, corrected: a boundary walk which ends after one flow piece

`ord_one`: if no original mark beyond a threshold point is admissible, then after its first piece the walk follows the
boundary to its end, and its ordinary points are the points of its first piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Cor

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14 PiecewiseConstantBoundaryData
open IGBlueprint.Lib.N17_1Fin (first_tips drv_trace)
open InteractingSLE.Theorem14.GW1WalkExit InteractingSLE.Theorem14.GW1WalkFinish
open QuantumZipper (chiC)

variable {κ θ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞} {right : Bool}

/-- No original mark beyond a threshold point is admissible. -/
def NoReturn (κ θ : ℝ) (b : ℝ → ℝ) (J : Finset ℝ) (right : Bool) : Prop :=
  if right then ∀ q x, rightLim b q + θ * chiC κ ≤ -sleLambda κ → q < x → x ∈ jumpSet b J →
      rightLim b x + θ * chiC κ ≤ -sleLambda κ
  else ∀ q x, sleLambda κ ≤ leftLim b q + θ * chiC κ → x < q → x ∈ jumpSet b J →
      sleLambda κ ≤ leftLim b x + θ * chiC κ

theorem pieces_launch (s : ExplState) (k : ℕ) (d : (ℝ≥0 → ℝ) × ℝ≥0∞) (t : ℝ≥0∞) :
    (ExplState.launch s k d θ t).1 =
      s.1 ++ [(s.2.2.2.2.1, fun r : ℝ≥0 => d.1 (min (r : ℝ≥0∞) (min t d.2)).toNNReal, min t d.2)] := by
  obtain ⟨pieces, arcs, retained, launches, chart, status, pt, angle, recR, recL⟩ := s
  unfold ExplState.launch
  simp only
  split_ifs <;> first | rfl | (split <;> rfl)

theorem pieces_moveToEnd (s : ExplState) (r : Bool) : (ExplState.moveToEnd s r).1 = s.1 := rfl

theorem status_moveToEnd (s : ExplState) (r : Bool) :
    (ExplState.moveToEnd s r).2.2.2.2.2.1 = GW1Conn.stDone := rfl

/-- The step after a threshold beyond which no mark is admissible. -/
theorem step_end {s : ExplState} (hθ : s.2.2.2.2.2.2.2.1 = θ) (hO : OutwardThreshold κ b right s)
    (hB : BadOutwardHeight κ b right s) (hno : NoReturn κ θ b J right) :
    ExplState.contStep κ b J s none right = ExplState.moveToEnd s right := by
  classical
  subst hθ
  cases right
  · have hC : ¬ (GW1W.restartSetL κ b J s).Nonempty := by
      rintro ⟨x, hx⟩
      have hx := Finset.mem_filter.1 hx
      exact absurd hx.2.2 (not_lt.2 (hno _ x hB hx.2.1 hx.1))
    rcases hO with h | ⟨h, hR, hL⟩
    · rw [GW1W.contStep_thr_false b J s h false, dite_eq_right hC]
    · rw [GW1W.contStep_thr_none_left b J s h hR hL, dite_eq_right hC]
  · have hC : ¬ (GW1W.restartSet κ b J s).Nonempty := by
      rintro ⟨x, hx⟩
      have hx := Finset.mem_filter.1 hx
      exact absurd hx.2.2 (not_lt.2 (hno _ x hB hx.2.1 hx.1))
    rcases hO with h | ⟨h, hR⟩
    · rw [GW1W.contStep_thr_true' b J s h, dite_eq_right hC]
    · rw [GW1W.contStep_thr_none_right b J s h hR, dite_eq_right hC]

theorem pieces_first (θ : ℝ) (right : Bool) (D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞) :
    (ExplState.run κ b J (boundaryWalkSpec b J θ right) D 1).1 =
      [(Chart.id.recenter 0, fun r : ℝ≥0 => (D 0).1 (min (r : ℝ≥0∞) (D 0).2).toNNReal, (D 0).2)] := by
  rw [GW1Conn.run_one_boundaryWalkSpec, pieces_launch, top_inf_eq]; rfl

/-- **The pieces of a walk without return.** -/
theorem pieces_one (hS : WalkStageData κ b J θ right D) (hno : NoReturn κ θ b J right) :
    (ExplState.run κ b J (boundaryWalkSpec b J θ right) D (boundaryWalkSpec b J θ right).2.2.length).1 =
      [(Chart.id.recenter 0, fun r : ℝ≥0 => (D 0).1 (min (r : ℝ≥0∞) (D 0).2).toNNReal, (D 0).2)] := by
  have hlen := N17_1Fin.walk_length b J θ right
  have h1 := GW1Conn.run_one_boundaryWalkSpec κ b J θ right D
  have hp : (ExplState.run κ b J (boundaryWalkSpec b J θ right) D 1).1 =
      [(Chart.id.recenter 0, fun r : ℝ≥0 => (D 0).1 (min (r : ℝ≥0∞) (D 0).2).toNNReal, (D 0).2)] := by
    rw [h1, pieces_launch, top_inf_eq]; rfl
  obtain ⟨-, -, -, hF, hB⟩ := hS 0 (by
    rw [zero_add, h1, Exist.Staged.launches_launch, Function.update_self]
    exact Option.some_ne_none _)
  rw [zero_add] at hF hB
  by_cases hd : (ExplState.run κ b J (boundaryWalkSpec b J θ right) D 1).2.2.2.2.2.1 = GW1Conn.stDone
  · rw [Theorem14.SB.Lx.run_eq_of_done (boundaryWalkSpec b J θ right) D hd _ (by omega)]
    exact hp
  · have hO := (hF.resolve_left hd).2
    have h2 : ExplState.run κ b J (boundaryWalkSpec b J θ right) D 2 = ExplState.moveToEnd
        (ExplState.run κ b J (boundaryWalkSpec b J θ right) D 1) right := by
      rw [Theorem14.GW1W.run_succ_walk_cont (by omega) (by norm_num)]
      exact step_end (by rw [h1]; exact angle_launch _ _ _ _) hO (hB hd) hno
    rw [Theorem14.SB.Lx.run_eq_of_done (boundaryWalkSpec b J θ right) D (n := 2) (by rw [h2]; rfl) _ (by omega), h2,
      pieces_moveToEnd]
    exact hp

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The ordinary points of a walk without return**: those of its first piece. -/
theorem ord_one {k : ℝ} (hk : 0 < k) (hk4 : k < 4) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : IsGFFWithBoundaryData P h b.value b.changes) {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hcf : IsCenteredCounterflowDriver k P h W ζ) (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤) {E : History Ω}
    (hE : IGHistories k b P h E) (right : Bool)
    (hno : NoReturn k (if right then -(Real.pi / 2) else Real.pi / 2) b.value b.changes right) :
    ∀ᵐ ω ∂P, ExplState.ordinarySet k b.value b.changes (GW1Z.walkSpec b.value b.changes right)
        (fun j => E (GW1Z.walkSpec b.value b.changes right) j ω) =
      (Chart.id.recenter 0).tipSet (fun r : ℝ≥0 =>
        (E (GW1Z.walkSpec b.value b.changes right) 0 ω).1
          (min (r : ℝ≥0∞) (E (GW1Z.walkSpec b.value b.changes right) 0 ω).2).toNNReal)
        (E (GW1Z.walkSpec b.value b.changes right) 0 ω).2 := by
  obtain ⟨hE₁, hreg₁, hrun⟩ := StagedReg.regFam_spec hb (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2)
  have hprog := isBoundaryContinuedProgram_boundaryWalkSpec b.value b.changes (GW1Z.walkAngle_mem_Icc right) right
  have hS := walkStageData_of_theorem13 InteractingSLE.Wire.T14Asm7.h13₀ k hk hk4 b.value b.changes hb P h hh W ζ hcf hζ
    (StagedReg.regFam E) hE₁ hreg₁ right
  filter_upwards [hS, hrun _ hprog] with ω hs hr
  have h1 := pieces_one hs hno
  have h2 := pieces_first (κ := k) (b := b.value) (J := b.changes)
    (if right then -(Real.pi / 2) else Real.pi / 2) right (fun j => E (GW1Z.walkSpec b.value b.changes right) j ω)
  have h3 := pieces_first (κ := k) (b := b.value) (J := b.changes)
    (if right then -(Real.pi / 2) else Real.pi / 2) right
    (fun j => StagedReg.regFam E (GW1Z.walkSpec b.value b.changes right) j ω)
  have h4 := (congrArg Prod.fst (hr (GW1Z.walkSpec b.value b.changes right).2.2.length)).symm.trans h1
  have h5 := h2.symm.trans ((congrArg Prod.fst (hr 1)).symm.trans h3)
  have h6 := h4.trans h5.symm
  unfold ExplState.ordinarySet
  rw [h6]
  simp only [List.mem_singleton, iUnion_iUnion_eq_left]

end IGBlueprint.Lib.N19_1Cor
