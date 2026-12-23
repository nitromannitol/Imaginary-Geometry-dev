import IGBlueprint.Lib.N17_1FinPiece

/-!
# Node 63.1: a boundary walk with a dead first piece, on both sides

Node 17.1 has the left walk. Here `r = true` is the right walk and `r = false` the left walk. `Go`: the first piece dies at `0` and the walk
goes along the boundary to the mark `y`. Then the piece launched at `y` is the flow line of the recentred field (`Go.flow`), and the walk
contains the interval and this piece (`Go.sub`). `End`: the walk goes along the boundary to infinity, so it contains the ray (`End.sub`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint InteractingSLE PiecewiseConstantBoundaryData
open IGBlueprint.Lib.N17_1Fin
open QuantumZipper (chiC)

variable {κ θ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞} {r : Bool} {y : ℝ}

/-- The walk dies at `0` and goes to the mark `y`. -/
structure Go (κ : ℝ) (b : ℝ → ℝ) (J : Finset ℝ) (θ : ℝ) (r : Bool) (y : ℝ) : Prop where
  mem : y ∈ jumpSet b J
  dead : ¬ ExplState.IsAdmissibleSeed κ (leftLim b 0) (rightLim b 0) θ
  step : ∀ d rR rL, ExplState.contStep κ b J (stateOne d θ rR rL) none r = ExplState.moveAlong (stateOne d θ rR rL) r y true
  seed : ExplState.IsAdmissibleSeed κ (leftLim b y) (rightLim b y) θ

theorem go_left (hy : y ∈ jumpSet b J) (h1 : -sleLambda κ < rightLim b 0 + θ * chiC κ) (h2 : sleLambda κ ≤ leftLim b 0 + θ * chiC κ)
    (h3 : (jumpSet b J).filter (fun x => x < 0 ∧ leftLim b x + θ * chiC κ < sleLambda κ) = {y})
    (h4 : -sleLambda κ < rightLim b y + θ * chiC κ) : Go κ b J θ false y := by
  have h5 := Finset.mem_singleton_self y
  rw [← h3] at h5
  exact ⟨hy, fun h => absurd h.1 (not_lt.2 h2), fun d rR rL => N17_1Fin.step_left h1 h2 h3, ⟨(Finset.mem_filter.1 h5).2.2, h4⟩⟩

theorem go_right (hy : y ∈ jumpSet b J) (h1 : leftLim b 0 + θ * chiC κ < sleLambda κ) (h2 : rightLim b 0 + θ * chiC κ ≤ -sleLambda κ)
    (h3 : (jumpSet b J).filter (fun x => 0 < x ∧ -sleLambda κ < rightLim b x + θ * chiC κ) = {y})
    (h4 : leftLim b y + θ * chiC κ < sleLambda κ) : Go κ b J θ true y := by
  have h5 := Finset.mem_singleton_self y
  rw [← h3] at h5
  refine ⟨hy, fun h => absurd h.2 (not_lt.2 h2), fun d rR rL => ?_, ⟨h4, (Finset.mem_filter.1 h5).2.2⟩⟩
  unfold ExplState.contStep stateOne
  simp only [h2, not_le.2 h1, and_false, ite_false, ite_true, h3, Finset.singleton_nonempty, dite_true, Finset.min'_singleton]

/-- The first three states. -/
theorem Go.run (h : Go κ b J θ r y) (h0 : (D 0).2 = 0) : ∃ rR rL : ℝ,
    ExplState.run κ b J (boundaryWalkSpec b J θ r) D 2 = ExplState.moveAlong (stateOne (D 0) θ rR rL) r y true ∧
    ExplState.run κ b J (boundaryWalkSpec b J θ r) D 3 =
      ExplState.launch (ExplState.moveAlong (stateOne (D 0) θ rR rL) r y true) 2 (D 2) θ ⊤ := by
  obtain ⟨rR, rL, e1⟩ := state_one (θ := θ) h0
  have hlen := walk_length b J θ r
  have hc : 0 < (jumpSet b J).card := Finset.card_pos.2 ⟨y, h.mem⟩
  have r2 : ExplState.run κ b J (boundaryWalkSpec b J θ r) D 2 =
      ExplState.moveAlong (stateOne (D 0) θ rR rL) r y true := by
    rw [Theorem14.GW1W.run_succ_walk_cont (by omega) (by norm_num),
      Theorem14.GW1Conn.run_one_boundaryWalkSpec, e1, h.step]
  refine ⟨rR, rL, r2, ?_⟩
  rw [Theorem14.GW1W.run_succ_walk_flow (by omega) (by norm_num), r2]
  unfold ExplState.flowStep ExplState.moveAlong stateOne
  simp only [ExplState.heights, h.seed, ite_true, Bool.false_eq_true, ite_false]

theorem launch_two' {d e : (ℝ≥0 → ℝ) × ℝ≥0∞} {rR rL : ℝ} :
    (ExplState.launch (ExplState.moveAlong (stateOne d θ rR rL) r y true) 2 e θ ⊤).2.2.2.1 2 =
      some (markChart d y, θ) := by
  rw [Exist.Staged.launches_launch, Function.update_self]
  rfl

theorem launch_done' {d e : (ℝ≥0 → ℝ) × ℝ≥0∞} {rR rL : ℝ} (he : e.2 = ⊤) :
    let s := ExplState.launch (ExplState.moveAlong (stateOne d θ rR rL) r y true) 2 e θ ⊤
    s.1 = [(Chart.id.recenter 0, still d, 0), (markChart d y, e.1, ⊤)] ∧ s.2.1 = [if r then Icc 0 y else Icc y 0] ∧
      s.2.2.2.2.2.1 = Theorem14.GW1Conn.stDone := by
  unfold ExplState.launch ExplState.moveAlong stateOne markChart
  simp [he]

/-- **The walk contains the interval and its complete second piece.** -/
theorem Go.sub (h : Go κ b J θ r y) (h0 : (D 0).2 = 0) (hD : (D 2).2 = ⊤) :
    ((↑) : ℝ → ℂ) '' (if r then Icc 0 y else Icc y 0) ∪ (markChart (D 0) y).tipSet (D 2).1 ⊤ ⊆
      ExplState.physSet κ b J (boundaryWalkSpec b J θ r) D := by
  obtain ⟨rR, rL, -, r3⟩ := h.run (D := D) h0
  have hlen := walk_length b J θ r
  have hc : 0 < (jumpSet b J).card := Finset.card_pos.2 ⟨y, h.mem⟩
  obtain ⟨s1, s2, s3⟩ := launch_done' (θ := θ) (d := D 0) (r := r) (rR := rR) (rL := rL) (y := y) hD
  have r4 := Theorem14.SB.Lx.run_eq_of_done (κ := κ) (b := b) (jumps := J) (boundaryWalkSpec b J θ r) D
    (n := 3) (by rw [r3]; exact s3) (boundaryWalkSpec b J θ r).2.2.length (by omega)
  unfold ExplState.physSet
  rw [r4, r3]
  simp only [s1, s2]
  rintro z (hz | hz)
  · exact Or.inr (mem_iUnion₂.2 ⟨_, List.mem_singleton_self _, hz⟩)
  · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hz⟩))

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}

/-- **The piece launched at the mark is the flow line of the recentred field.** -/
theorem Go.flow (hκ : 0 < κ) (hb : IsPiecewiseConstantBoundaryData b J)
    (hh : IsGFFWithBoundaryData P h b J) {E : ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞} (hG : Go κ b J θ r y)
    (hE : IsStagedHistory κ b J P h (boundaryWalkSpec b J θ r) E) :
    IsFlowLineDriver κ (fun x => b (x + y)) (J.image (· - y)) θ P
      (fun ω => Exist.flowField y 0 (h ω)) (fun t ω => (E 2 ω).1 t) (fun ω => (E 2 ω).2) := by
  have hdead := first_dead hκ hb hh hE hG.dead
  have htriv : ∀ᵐ ω ∂P, condExpKernel P (pastSigma κ b J (boundaryWalkSpec b J θ r) E 2) ω = P := by
    refine kernel_trivial (hE.2.1 2) fun s hs => ?_
    refine trivial_of_const
      (x := fun i : Fin 2 => if (i : ℕ) = 0 then ((fun _ : ℚ => (0 : ℝ)), (0 : ℝ≥0∞), true)
        else ((fun _ : ℚ => (0 : ℝ)), (0 : ℝ≥0∞), false)) ?_ s hs
    filter_upwards [hdead] with ω h0
    obtain ⟨rR, rL, r2, -⟩ := hG.run (D := fun j => E j ω) h0.1
    funext i
    simp only [r2, ExplState.moveAlong, stateOne]
    fin_cases i
    · simp [still_const h0.2]
    · simp
  obtain ⟨ω₀, hω₀, h0, ht⟩ := ((hE.2.2.2 2).and (hdead.and htriv)).exists
  obtain ⟨rR, rL, -, r3⟩ := hG.run (D := fun j => E j ω₀) h0.1
  obtain ⟨b', J', h', hb', hT, hF⟩ := hω₀ (markChart (E 0 ω₀) y) θ (by rw [r3]; exact launch_two')
  rw [ht] at hF
  have hhh : h' = fun ω => Exist.flowField y 0 (h ω) :=
    funext fun ω => Theorem14.GW2aPiece.eq_flowField_of_isChartTransport (markChart_transport h0.2 y _ (hT ω))
  subst hhh
  obtain ⟨h'', 𝓕, VL, VR, B, htr, hC⟩ := hF
  have hshift : ∀ ω φ, h'' ω φ = Exist.flowField y 0 (h ω) φ + θ * QuantumZipper.chiC κ * ∫ z, φ z :=
    fun ω φ => htr ω φ φ (fun z => by rw [Complex.ofReal_zero, add_zero])
  have hbx := Exist.isPiecewiseConstant_comp_add hb y
  have hhx := Supp9.IsGFFWithBoundaryData.recenter hb y hh
  have hoff := Theorem14.GW1.eq_off_of_isGFF hκ hbx hb' θ hhx hshift hC.2.2.1
  have hlims := Theorem14.GW1.lims_eq_of_eq_off_finset
    (insert 0 (Exist.flowExcept b' J' 0 ∪ J.image (· - y)))
    (fun x hx => hoff x (fun h0 => hx (Finset.mem_insert.2 (Or.inl h0)))
      fun hm => hx (Finset.mem_insert_of_mem hm))
  have hL : leftLim b' = leftLim (fun x => b (x + y)) := funext fun x => (hlims x).1
  have hR : rightLim b' = rightLim (fun x => b (x + y)) := funext fun x => (hlims x).2
  exact Theorem14.GW1.isFlowLineDriver_congr (Theorem14.GW1.jumpSet_eq_of_lims hb' hbx hL hR) hL hR
    ⟨h'', 𝓕, VL, VR, B, htr, hC⟩

/-- **The walk to infinity contains the ray.** -/
theorem end_right (h0 : (D 0).2 = 0) (h1 : rightLim b 0 + θ * chiC κ ≤ -sleLambda κ) (h2 : leftLim b 0 + θ * chiC κ < sleLambda κ)
    (h3 : ∀ x ∈ jumpSet b J, x ≤ 0) : ((↑) : ℝ → ℂ) '' Ici 0 ⊆ ExplState.physSet κ b J (boundaryWalkSpec b J θ true) D :=
  right_sub h0 h1 h2 h3

theorem end_left (h0 : (D 0).2 = 0) (h1 : -sleLambda κ < rightLim b 0 + θ * chiC κ) (h2 : sleLambda κ ≤ leftLim b 0 + θ * chiC κ)
    (h3 : ∀ x ∈ jumpSet b J, 0 ≤ x) : ((↑) : ℝ → ℂ) '' Iic 0 ⊆ ExplState.physSet κ b J (boundaryWalkSpec b J θ false) D := by
  obtain ⟨rR, rL, e1⟩ := state_one (θ := θ) h0
  have hlen := walk_length b J θ false
  have hC : (jumpSet b J).filter (fun x => x < 0 ∧ leftLim b x + θ * chiC κ < sleLambda κ) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx h => absurd h.1 (not_lt.2 (h3 x hx))
  have hs : ExplState.contStep κ b J (stateOne (D 0) θ rR rL) none false = ExplState.moveToEnd (stateOne (D 0) θ rR rL) false := by
    unfold ExplState.contStep stateOne
    simp only [h2, not_le.2 h1, false_and, ite_false, ite_true, hC, Finset.not_nonempty_empty, dite_false]
  have r2 : ExplState.run κ b J (boundaryWalkSpec b J θ false) D 2 = ExplState.moveToEnd (stateOne (D 0) θ rR rL) false := by
    rw [Theorem14.GW1W.run_succ_walk_cont (by omega) (by norm_num), Theorem14.GW1Conn.run_one_boundaryWalkSpec, e1, hs]
  have r3 := Theorem14.SB.Lx.run_eq_of_done (κ := κ) (b := b) (jumps := J) (boundaryWalkSpec b J θ false) D
    (n := 2) (by rw [r2]; rfl) (boundaryWalkSpec b J θ false).2.2.length (by omega)
  unfold ExplState.physSet
  rw [r3, r2]
  intro z hz
  refine Or.inr (mem_iUnion₂.2 ⟨Iic 0, ?_, hz⟩)
  simp [ExplState.moveToEnd, stateOne]

end IGBlueprint.Lib.N63_1Fin
