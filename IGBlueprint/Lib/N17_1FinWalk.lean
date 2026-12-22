import IGBlueprint.Lib.N17_1FinFrame
import IGBlueprint.Lib.N17_1FinWord
import InteractingSLE.Spec.Supplement.SBTail2RetainWord
import InteractingSLE.Spec.Supplement.GW1ActiveRun

/-!
# Node 17.1: the walks of the past and of the future

The first pieces of the right walk (both fields) and of the left walk of the future have lifetime `0`; the
walks continue along the boundary. The states of these walks are computed explicitly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N16_1Fin
open InteractingSLE PiecewiseConstantBoundaryData
open QuantumZipper (chiC)

variable {κ θ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞}

/-- The stopped driver of a piece of lifetime `0`. -/
def still (d : (ℝ≥0 → ℝ) × ℝ≥0∞) : ℝ≥0 → ℝ := fun r => d.1 (min (r : ℝ≥0∞) 0).toNNReal

theorem still_eq (d : (ℝ≥0 → ℝ) × ℝ≥0∞) (r : ℝ≥0) : still d r = d.1 0 := by simp [still]

/-- The chart after a piece of lifetime `0` from the root. -/
def rootChart (d : (ℝ≥0 → ℝ) × ℝ≥0∞) : Chart :=
  (Chart.id.recenter 0).loewner (fun r => still d r.toNNReal) 0

/-- The state after a first piece of lifetime `0`. -/
def stateOne (d : (ℝ≥0 → ℝ) × ℝ≥0∞) (θ rR rL : ℝ) : ExplState :=
  ([(Chart.id.recenter 0, still d, 0)], [],
    Function.update (fun _ => (fun _ => 0, 0, false)) 0 (still d, 0, true),
    Function.update (fun _ => none) 0 (some (Chart.id.recenter 0, θ)),
    rootChart d, Sum.inr (Sum.inr (Sum.inl none)), 0, θ, rR, rL)

theorem state_one {d : (ℝ≥0 → ℝ) × ℝ≥0∞} (h0 : d.2 = 0) : ∃ rR rL : ℝ,
    ExplState.launch (ExplState.init 0) 0 d θ ⊤ = stateOne d θ rR rL := by
  refine ⟨(ExplState.launch (ExplState.init 0) 0 d θ ⊤).2.2.2.2.2.2.2.2.1,
    (ExplState.launch (ExplState.init 0) 0 d θ ⊤).2.2.2.2.2.2.2.2.2, ?_⟩
  unfold ExplState.launch ExplState.init stateOne rootChart still
  simp only [h0, not_top_lt, ite_false, ite_true, zero_le, decide_true, List.nil_append]
  rfl

/-- The right walk goes to `∞` along the boundary. -/
theorem step_right {d : (ℝ≥0 → ℝ) × ℝ≥0∞} {rR rL : ℝ}
    (h1 : rightLim b 0 + θ * chiC κ ≤ -sleLambda κ) (h2 : leftLim b 0 + θ * chiC κ < sleLambda κ)
    (h3 : ∀ x ∈ jumpSet b J, x ≤ 0) :
    ExplState.contStep κ b J (stateOne d θ rR rL) none true =
      ExplState.moveToEnd (stateOne d θ rR rL) true := by
  have hC : (jumpSet b J).filter (fun x => (0 : ℝ) < x ∧ -sleLambda κ < rightLim b x + θ * chiC κ) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx h => absurd h.1 (not_lt.2 (h3 x hx))
  unfold ExplState.contStep stateOne
  simp only [h1, not_le.2 h2, and_false, ite_false, ite_true, hC, Finset.not_nonempty_empty, dite_false]

/-- The left walk goes along the boundary to the next mark. -/
theorem step_left {d : (ℝ≥0 → ℝ) × ℝ≥0∞} {rR rL y : ℝ}
    (h1 : -sleLambda κ < rightLim b 0 + θ * chiC κ) (h2 : sleLambda κ ≤ leftLim b 0 + θ * chiC κ)
    (h3 : (jumpSet b J).filter (fun x => x < 0 ∧ leftLim b x + θ * chiC κ < sleLambda κ) = {y}) :
    ExplState.contStep κ b J (stateOne d θ rR rL) none false =
      ExplState.moveAlong (stateOne d θ rR rL) false y true := by
  unfold ExplState.contStep stateOne
  simp only [h2, not_le.2 h1, false_and, ite_false, ite_true, h3, Finset.singleton_nonempty, dite_true,
    Finset.max'_singleton]

/-- The chart of the left walk at the mark `y`. -/
def markChart (d : (ℝ≥0 → ℝ) × ℝ≥0∞) (y : ℝ) : Chart :=
  (rootChart d).recenter ((rootChart d).1 y).re

theorem step_launch {d e : (ℝ≥0 → ℝ) × ℝ≥0∞} {rR rL y : ℝ}
    (h1 : -sleLambda κ < rightLim b y + θ * chiC κ) (h2 : leftLim b y + θ * chiC κ < sleLambda κ) :
    ExplState.flowStep κ b false (ExplState.moveAlong (stateOne d θ rR rL) false y true) 2 e θ ⊤ =
      ExplState.launch (ExplState.moveAlong (stateOne d θ rR rL) false y true) 2 e θ ⊤ := by
  unfold ExplState.flowStep ExplState.moveAlong stateOne
  have h : ExplState.IsAdmissibleSeed κ (leftLim b y) (rightLim b y) θ := ⟨h2, h1⟩
  simp only [ExplState.heights, h, ite_true, Bool.false_eq_true, ite_false]

theorem launch_two {d e : (ℝ≥0 → ℝ) × ℝ≥0∞} {rR rL y : ℝ} :
    (ExplState.launch (ExplState.moveAlong (stateOne d θ rR rL) false y true) 2 e θ ⊤).2.2.2.1 2 =
      some (markChart d y, θ) := by
  rw [Exist.Staged.launches_launch, Function.update_self]
  rfl

theorem launch_done {d e : (ℝ≥0 → ℝ) × ℝ≥0∞} {rR rL y : ℝ} (he : e.2 = ⊤) :
    let s := ExplState.launch (ExplState.moveAlong (stateOne d θ rR rL) false y true) 2 e θ ⊤
    s.1 = [(Chart.id.recenter 0, still d, 0), (markChart d y, e.1, ⊤)] ∧ s.2.1 = [Icc y 0] ∧
      s.2.2.2.2.2.1 = Theorem14.GW1Conn.stDone := by
  unfold ExplState.launch ExplState.moveAlong stateOne markChart
  simp [he]

theorem walk_length (b : ℝ → ℝ) (J : Finset ℝ) (θ : ℝ) (r : Bool) :
    (boundaryWalkSpec b J θ r).2.2.length = 2 * ((jumpSet b J).card + 1) := by
  simp only [boundaryWalkSpec, List.length_flatten, List.map_replicate, List.length_cons, List.length_nil,
    List.sum_replicate, smul_eq_mul]
  omega

/-- **The right walk contains the positive ray.** -/
theorem right_sub (h0 : (D 0).2 = 0)
    (h1 : rightLim b 0 + θ * chiC κ ≤ -sleLambda κ) (h2 : leftLim b 0 + θ * chiC κ < sleLambda κ)
    (h3 : ∀ x ∈ jumpSet b J, x ≤ 0) :
    ((↑) : ℝ → ℂ) '' Ici 0 ⊆ ExplState.physSet κ b J (boundaryWalkSpec b J θ true) D := by
  obtain ⟨rR, rL, e1⟩ := state_one (θ := θ) h0
  have hlen := walk_length b J θ true
  have r2 : ExplState.run κ b J (boundaryWalkSpec b J θ true) D 2 =
      ExplState.moveToEnd (stateOne (D 0) θ rR rL) true := by
    rw [Theorem14.GW1W.run_succ_walk_cont (by omega) (by norm_num),
      Theorem14.GW1Conn.run_one_boundaryWalkSpec, e1, step_right h1 h2 h3]
  have r3 := Theorem14.SB.Lx.run_eq_of_done (κ := κ) (b := b) (jumps := J) (boundaryWalkSpec b J θ true) D
    (n := 2) (by rw [r2]; rfl) (boundaryWalkSpec b J θ true).2.2.length (by omega)
  unfold ExplState.physSet
  rw [r3, r2]
  intro z hz
  refine Or.inr (mem_iUnion₂.2 ⟨Ici 0, ?_, hz⟩)
  simp [ExplState.moveToEnd, stateOne]

/-- The first three states of the left walk with a connector to `y`. -/
theorem left_run (h0 : (D 0).2 = 0) {y : ℝ} (hy : y ∈ jumpSet b J)
    (h1 : -sleLambda κ < rightLim b 0 + θ * chiC κ) (h2 : sleLambda κ ≤ leftLim b 0 + θ * chiC κ)
    (h3 : (jumpSet b J).filter (fun x => x < 0 ∧ leftLim b x + θ * chiC κ < sleLambda κ) = {y})
    (h4 : -sleLambda κ < rightLim b y + θ * chiC κ) : ∃ rR rL : ℝ,
    ExplState.run κ b J (boundaryWalkSpec b J θ false) D 2 =
      ExplState.moveAlong (stateOne (D 0) θ rR rL) false y true ∧
    ExplState.run κ b J (boundaryWalkSpec b J θ false) D 3 =
      ExplState.launch (ExplState.moveAlong (stateOne (D 0) θ rR rL) false y true) 2 (D 2) θ ⊤ := by
  obtain ⟨rR, rL, e1⟩ := state_one (θ := θ) h0
  have hlen := walk_length b J θ false
  have hc : 0 < (jumpSet b J).card := Finset.card_pos.2 ⟨y, hy⟩
  have h5 : y < 0 ∧ leftLim b y + θ * chiC κ < sleLambda κ := by
    have h := Finset.mem_singleton_self y
    rw [← h3] at h
    exact (Finset.mem_filter.1 h).2
  have r2 : ExplState.run κ b J (boundaryWalkSpec b J θ false) D 2 =
      ExplState.moveAlong (stateOne (D 0) θ rR rL) false y true := by
    rw [Theorem14.GW1W.run_succ_walk_cont (by omega) (by norm_num),
      Theorem14.GW1Conn.run_one_boundaryWalkSpec, e1, step_left h1 h2 h3]
  refine ⟨rR, rL, r2, ?_⟩
  rw [Theorem14.GW1W.run_succ_walk_flow (by omega) (by norm_num), r2, step_launch h4 h5.2]

/-- **The left walk contains its connector and its complete second piece.** -/
theorem left_sub (h0 : (D 0).2 = 0) (hD : (D 2).2 = ⊤) {y : ℝ} (hy : y ∈ jumpSet b J)
    (h1 : -sleLambda κ < rightLim b 0 + θ * chiC κ) (h2 : sleLambda κ ≤ leftLim b 0 + θ * chiC κ)
    (h3 : (jumpSet b J).filter (fun x => x < 0 ∧ leftLim b x + θ * chiC κ < sleLambda κ) = {y})
    (h4 : -sleLambda κ < rightLim b y + θ * chiC κ) :
    ((↑) : ℝ → ℂ) '' Icc y 0 ∪ (markChart (D 0) y).tipSet (D 2).1 ⊤ ⊆
      ExplState.physSet κ b J (boundaryWalkSpec b J θ false) D := by
  obtain ⟨rR, rL, -, r3⟩ := left_run h0 hy h1 h2 h3 h4
  have hlen := walk_length b J θ false
  have hc : 0 < (jumpSet b J).card := Finset.card_pos.2 ⟨y, hy⟩
  obtain ⟨s1, s2, s3⟩ := launch_done (θ := θ) (d := D 0) (rR := rR) (rL := rL) (y := y) hD
  have r4 := Theorem14.SB.Lx.run_eq_of_done (κ := κ) (b := b) (jumps := J) (boundaryWalkSpec b J θ false) D
    (n := 3) (by rw [r3]; exact s3) (boundaryWalkSpec b J θ false).2.2.length (by omega)
  unfold ExplState.physSet
  rw [r4, r3]
  simp only [s1, s2]
  rintro z (hz | hz)
  · exact Or.inr (mem_iUnion₂.2 ⟨Icc y 0, by simp, hz⟩)
  · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hz⟩))

/-- The part of the left walk off its connector is ordinary. -/
theorem left_ord (h0 : (D 0).2 = 0) (hD : (D 2).2 = ⊤) {y : ℝ} (hy : y ∈ jumpSet b J)
    (h1 : -sleLambda κ < rightLim b 0 + θ * chiC κ) (h2 : sleLambda κ ≤ leftLim b 0 + θ * chiC κ)
    (h3 : (jumpSet b J).filter (fun x => x < 0 ∧ leftLim b x + θ * chiC κ < sleLambda κ) = {y})
    (h4 : -sleLambda κ < rightLim b y + θ * chiC κ) :
    (markChart (D 0) y).tipSet (D 2).1 ⊤ ⊆ ExplState.ordinarySet κ b J (boundaryWalkSpec b J θ false) D ∧
      ExplState.physSet κ b J (boundaryWalkSpec b J θ false) D ⊆
        ExplState.ordinarySet κ b J (boundaryWalkSpec b J θ false) D ∪ ((↑) : ℝ → ℂ) '' Icc y 0 := by
  obtain ⟨rR, rL, -, r3⟩ := left_run h0 hy h1 h2 h3 h4
  have hlen := walk_length b J θ false
  have hc : 0 < (jumpSet b J).card := Finset.card_pos.2 ⟨y, hy⟩
  have h5 : y < 0 := by
    have h := Finset.mem_singleton_self y
    rw [← h3] at h
    exact (Finset.mem_filter.1 h).2.1
  obtain ⟨s1, s2, s3⟩ := launch_done (θ := θ) (d := D 0) (rR := rR) (rL := rL) (y := y) hD
  have r4 := Theorem14.SB.Lx.run_eq_of_done (κ := κ) (b := b) (jumps := J) (boundaryWalkSpec b J θ false) D
    (n := 3) (by rw [r3]; exact s3) (boundaryWalkSpec b J θ false).2.2.length (by omega)
  unfold ExplState.physSet ExplState.ordinarySet
  rw [r4, r3]
  simp only [s1, s2]
  constructor
  · exact fun z hz => mem_iUnion₂.2 ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hz⟩
  · rintro z ((hz | hz) | hz)
    · exact Or.inr ⟨0, ⟨h5.le, le_rfl⟩, hz.symm⟩
    · exact Or.inl hz
    · obtain ⟨a, ha, hz⟩ := mem_iUnion₂.1 hz
      rw [List.mem_singleton] at ha
      exact Or.inr (ha ▸ hz)

end IGBlueprint.Lib.N17_1Fin
