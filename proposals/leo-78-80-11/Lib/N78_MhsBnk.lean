import IGBlueprint.Lib.N78_MhsLoc

/-!
# Node 78.1: the moving path on the bank

`flowPart_misses_bank` of `MeansFlowRoot.lean` of the other group is FALSE for `second = true` as it stands (`misses_bank_fails`): the held line begins at
`driver` and may touch the bank at a height `y` between `force` and `driver + 2π`. Then the moving line, which begins at `force` under this touch, leaves the pocket
through this point in every sample (`pocket_hit`), but the point one turn lower is not on the held line.

`flowPart_misses_bank'` is the corrected text: outside the heights of the second wall the old conclusion holds, and between `driver` and `driver + 2π` one of the
two points is on the held line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mhs

open IGBlueprint IGBlueprint.Lib.N78_Mhd
open IGBlueprint.Lib.N79_1Rul (complete IsLast)
open IGBlueprint.Lib.N79_1RulHld (Arm)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {y : ℝ}

theorem bank_inj {x y : ℝ} (h : pt ((x : ℂ) * Complex.I) = pt ((y : ℂ) * Complex.I)) : x = y := by
  simpa using congrArg Complex.im (N79_1RulHld.pt_emb.injective h)

theorem near_mem_right {A : Curve} (sep : I.force - I.driver ∈ Ioo 0 fullTurn) (hA : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A) :
    I.nearestBase A .right ∈ Icc (I.force - fullTurn) I.driver := by
  have contI : Continuous fun y : ℝ => pt ((y : ℂ) * Complex.I) := OnePoint.continuous_coe.comp (by fun_prop)
  have : sSup {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ (A.map (atInfinity (deck (-1)))).trace} ∈
      {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ (A.map (atInfinity (deck (-1)))).trace} := by
    refine IsClosed.csSup_mem (isClosed_Icc.inter ((IGBlueprint.Piece.closed_trace _).preimage contI)) ?_ ⟨I.driver, fun y hy => hy.1.2⟩
    refine ⟨I.force - fullTurn, ⟨le_rfl, by linarith [sep.2]⟩, ?_⟩
    have e : I.force - fullTurn = I.force + 2 * Real.pi * ((-1 : ℤ) : ℝ) := by unfold fullTurn; push_cast; ring
    rw [e, ← hA.shift_start (-1)]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact this.1

theorem near_mem_left {A : Curve} (sep : I.force - I.driver ∈ Ioo 0 fullTurn) (hA : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A) :
    I.nearestBase A .left ∈ Icc I.driver I.force := by
  have contI : Continuous fun y : ℝ => pt ((y : ℂ) * Complex.I) := OnePoint.continuous_coe.comp (by fun_prop)
  have : sInf {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} ∈ {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} := by
    refine IsClosed.csInf_mem (isClosed_Icc.inter ((IGBlueprint.Piece.closed_trace _).preimage contI)) ?_ ⟨I.driver, fun y hy => hy.1.1⟩
    refine ⟨I.force, ⟨by linarith [sep.1], le_rfl⟩, ?_⟩
    rw [← hA.start]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact this.1

theorem mem_line {a b : ℝ} : pt ((y : ℂ) * Complex.I) ∈ ((linePiece a b).map (atInfinity fun z => z * Complex.I)).trace ↔ y ∈ uIcc b a := by
  rw [N79_1RulHld.line_trace]
  exact ⟨fun ⟨t, ht, h⟩ => bank_inj h ▸ ht, fun h => ⟨y, h, rfl⟩⟩

/-- The walls beside a moving second line. -/
theorem walls_true (o : I.ordered (A, B)) (P : Arm A I.driver I.modulus (value A.finish).im) (x : Sph) :
    (x ∈ (I.pieces A true).1.trace ↔ x ∈ ((linePiece I.force I.driver).map (atInfinity (fun z => z*Complex.I))).trace ∨ x ∈ A.trace) ∧
    (x ∈ (I.pieces A true).2.trace ↔ x ∈ ((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).trace ∨
      x ∈ (AnnularCut.liftShift A 1).trace) := by
  have _ := o
  have e1 : (I.pieces A true).1.trace = (((linePiece I.force I.driver).map (atInfinity (fun z => z*Complex.I))).join A).trace := rfl
  have e2 : (I.pieces A true).2.trace = (((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).join
       (AnnularCut.liftShift A 1)).trace := rfl
  have e3 : ((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).finish = (AnnularCut.liftShift A 1).start := by
    rw [(N79_1Rul.line_spec _ _).2.1, (P.shift 1).start]; push_cast; rw [mul_one]
  rw [e1, e2, N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans P.start.symm), N7_3Fin.trace_join e3]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem start_true : I.start true = pt ((I.force : ℂ) * Complex.I) := rfl
theorem start_false : I.start false = pt ((I.driver : ℂ) * Complex.I) := rfl

theorem back_one (hA : pole ∉ A.trace) (h : pt ((y : ℂ) * Complex.I) ∈ (AnnularCut.liftShift A 1).trace) :
    pt ((y : ℂ) * Complex.I - 1 * (fullTurn * Complex.I)) ∈ A.trace := by
  have h4 := shift_back (j := 1) hA h
  convert h4 using 3
  simp

/-- **A contact of the walls on the bank which the moving path visits.** -/
theorem bank_contact (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hne : pt ((y : ℂ) * Complex.I) ≠ I.start second)
    (h : pt ((y : ℂ) * Complex.I) ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace) (hB : pt ((y : ℂ) * Complex.I) ∈ B.trace) :
    (pt ((y : ℂ) * Complex.I) ∈ A.trace ∧ pt ((y : ℂ) * Complex.I - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace) ∨
      (second = true ∧ y ∈ Ioo I.driver (I.driver + fullTurn) ∧
        (pt ((y : ℂ) * Complex.I) ∈ A.trace ∨ pt ((y : ℂ) * Complex.I - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  cases second
  · left
    have o : I.ordered (B, A) := o
    obtain ⟨-, P⟩ := arms_of hm o
    have hs := separated_of hI o
    have hH : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A := by
      obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
      exact ⟨q1, q2, q3, q4, q5, P.pole⟩
    have n1 := IGBlueprint.Piece.near_right hs hH
    have n2 := IGBlueprint.Piece.near_left hs hH
    have m1 := near_mem_right hs hH
    have m2 := near_mem_left hs hH
    have fin : ∀ d : Curve, d.finish ∈ d.trace := fun d => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    -- the first line keeps off the bank here
    have off : y ∉ Icc (I.force - fullTurn) I.force := fun hy => by
      refine Set.disjoint_left.1 o.2.1 ⟨hB, fun h' => hne ?_⟩ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact (mem_singleton_iff.1 h').trans (o.1 false).2.1
    obtain ⟨h1, h2⟩ := h
    have h1 : pt ((y : ℂ) * Complex.I) ∈ (((linePiece I.driver (I.nearestBase A .right)).map (atInfinity (fun z => z*Complex.I))).join
       ((AnnularCut.liftShift A (-1)).between (pt ((I.nearestBase A .right)*Complex.I)) (AnnularCut.liftShift A (-1)).finish)).trace := h1
    have h2 : pt ((y : ℂ) * Complex.I) ∈ (((linePiece I.driver (I.nearestBase A .left)).map (atInfinity (fun z => z*Complex.I))).join
       (A.between (pt ((I.nearestBase A .left)*Complex.I)) A.finish)).trace := h2
    rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start (d := AnnularCut.liftShift A (-1)) n1).symm)] at h1
    rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start n2).symm)] at h2
    have h1 := h1.resolve_left fun h => off (by
      have := mem_line.1 h
      rw [uIcc_of_le m1.2] at this
      exact ⟨m1.1.trans this.1, by linarith [this.2, hs.1]⟩)
    have h2 := h2.resolve_left fun h => off (by
      have := mem_line.1 h
      rw [uIcc_of_ge m2.1] at this
      exact ⟨by linarith [this.1, hs.2], this.2.trans m2.2⟩)
    refine ⟨IGBlueprint.Piece.between_sub n2 (fin _) h2, ?_⟩
    have h4 := shift_back (j := -1) P.pole (IGBlueprint.Piece.between_sub n1 (fin _) h1)
    convert h4 using 3
    simp
  · have o : I.ordered (A, B) := o
    obtain ⟨P, -⟩ := arms_of hm o
    have hs := separated_of hI o
    obtain ⟨w1, w2⟩ := walls_true o P (pt ((y : ℂ) * Complex.I))
    have h1 := w1.1 h.1
    have h2 := w2.1 h.2
    have hyf : y ≠ I.force := fun h => hne (by rw [h]; rfl)
    have hd : pt ((I.driver : ℂ) * Complex.I) ∈ A.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, P.start⟩
    simp only [ite_true, true_and]
    rw [mem_line, uIcc_of_le (by linarith [hs.1])] at h1
    rw [mem_line, uIcc_of_ge (by linarith [hs.2])] at h2
    have b2 := fun h => back_one (y := y) P.pole h
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (le_antisymm h1.2 h2.1) hyf
    · rcases h1.1.eq_or_lt with h3 | h3
      · left; rw [← h3] at b2 h2 ⊢; exact ⟨hd, b2 h2⟩
      · right; exact ⟨⟨h3, by linarith [h1.2, hs.2]⟩, Or.inr (b2 h2)⟩
    · rcases h2.2.eq_or_lt with h3 | h3
      · left
        refine ⟨h1, ?_⟩
        have e : (y : ℂ) * Complex.I - 1 * (fullTurn * Complex.I) = (I.driver : ℂ) * Complex.I := by rw [h3]; push_cast; ring
        rw [e]; exact hd
      · right; exact ⟨⟨by linarith [h2.1, hs.1], h3⟩, Or.inl h1⟩
    · left; exact ⟨h1, b2 h2⟩

/-- **The moving path on the bank.** -/
theorem misses_bank (hp : p.good) (hI : I.marked) {ν : Measure Curve} [IsProbabilityMeasure ν] (h : E3.FlowPart I p A second ν)
    (hne : pt ((y : ℂ) * Complex.I) ≠ I.start second) : ∀ᵐ B ∂ν, pt ((y : ℂ) * Complex.I) ∈ B.trace →
    (pt ((y : ℂ) * Complex.I) ∈ A.trace ∧ pt ((y : ℂ) * Complex.I - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace) ∨
      (second = true ∧ y ∈ Ioo I.driver (I.driver + fullTurn) ∧
        (pt ((y : ℂ) * Complex.I) ∈ A.trace ∨ pt ((y : ℂ) * Complex.I - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace)) := by
  obtain ⟨⟨G, hG, -⟩, ⟨D₀, hD₀, hne', w, hw, hlast⟩, -, hord⟩ := h
  have hζ : ((y : ℂ) * Complex.I).re < I.modulus := by simpa using hI.2.2.2.1
  by_cases hc : pt ((y : ℂ) * Complex.I) ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace
  · exact hord.mono fun B o hB => bank_contact hI o hne hc hB
  obtain ⟨B₀, o₀⟩ := hord.exists
  obtain ⟨hs, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S₀⟩ := exists_seat hI o₀
  have hL := last_of S₀.stage hD₀ hne'
  have hcount : Countable (complete I A second) := (countable_disks hI o₀).to_subtype
  have m1 : ∀ᵐ B ∂ν, ∀ D : complete I A second, pt ((y : ℂ) * Complex.I) ∉ (D.1.piece B).trace := by
    refine ae_all_iff.2 fun ⟨D, hD⟩ => ?_
    obtain ⟨a1, a2, a3⟩ := hG D hD
    refine miss_complete hp hD a1 a2 a3 (hord.mono fun B o => IGBlueprint.Piece.pocket_inside I hI hs A B second o D hD.1 hD.2) (fun h => hc ?_) fun h => hc ?_
    · rw [h]; exact hD.1.2.2.2.1
    · rw [h]
      refine (hD.1.2.2.2.2.resolve_left fun h1 => ?_).1
      exact Set.disjoint_left.1 hD.2 (N79_1Rul.leave_mem hD.1.2.1) h1
  have m2 := miss_last_lt hp hL (S₀.stage.last_spec hL).2.1 hw hlast hζ (fun h => hc (h ▸ hL.1.2.2.2.1))
  filter_upwards [hord, m1, m2] with B o c1 c2 hB
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
  rcases locate_lt S hL hζ hB with h | ⟨D, hD, h⟩ | h
  · exact absurd h hc
  · exact absurd h (c1 ⟨D, hD⟩)
  · exact absurd h c2

/-- **A touch of the held first line above `force` is on the second line**, in every ordered pair. -/
theorem pocket_hit (hI : I.marked) (o : I.ordered (A, B)) (hy : y ∈ Icc I.force (I.driver + fullTurn)) (h : pt ((y : ℂ) * Complex.I) ∈ A.trace) :
    pt ((y : ℂ) * Complex.I) ∈ B.trace := by
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat (second := true) hI o
  obtain ⟨P, -⟩ := arms_of hI.2.2.2.1 o
  obtain ⟨w1, w2⟩ := walls_true o P (pt ((y : ℂ) * Complex.I))
  exact hit_contact S ⟨w1.2 (Or.inr h), w2.2 (Or.inl (mem_line.2 (by rw [uIcc_of_ge (hy.1.trans hy.2)]; exact hy)))⟩

/-- The point one turn below such a touch is not on the held line. -/
theorem below_off (hI : I.marked) (o : I.ordered (A, B)) (hy : y ∈ Ioo I.force (I.driver + fullTurn)) :
    pt ((y : ℂ) * Complex.I - 1 * (fullTurn * Complex.I)) ∉ A.trace := by
  have hs := separated_of hI o
  have e : (y : ℂ) * Complex.I - 1 * (fullTurn * Complex.I) = ((y - fullTurn : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e]
  intro h
  refine Set.disjoint_left.1 o.2.1 ⟨h, fun h' => ?_⟩ ⟨_, ⟨y - fullTurn, ⟨by linarith [hy.1], by linarith [hy.2, hs.1]⟩, rfl⟩, rfl⟩
  have h1 : pt (((y - fullTurn : ℝ) : ℂ) * Complex.I) = pt ((I.driver : ℂ) * Complex.I) := (mem_singleton_iff.1 h').trans (o.1 false).2.1
  linarith [bank_inj h1, hy.2]

end IGBlueprint.Lib.N78_Mhs

namespace IGBlueprint.E3

/-- **CORRECTED TEXT** of `flowPart_misses_bank`. The moving crossing passes through a fixed point of the bank, other than its start, only where the held
crossing and its shift meet; or, when the first line is held, between the heights `driver` and `driver + 2π`, where one of the two touches the bank. -/
theorem flowPart_misses_bank' (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (second : Bool) (A : Curve)
    (hA : HeldPath I A second) (ν : Measure Curve) [IsProbabilityMeasure ν] (h : FlowPart I p A second ν) :
    ∀ ζ : ℂ, ζ.re = 0 → pt ζ ≠ I.start second → ∀ᵐ B ∂ν, pt ζ ∈ B.trace →
      (pt ζ ∈ A.trace ∧ pt (ζ - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace) ∨
      (second = true ∧ ζ.im ∈ Ioo I.driver (I.driver + fullTurn) ∧
        (pt ζ ∈ A.trace ∨ pt (ζ - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace)) := by
  have _ := hA
  intro ζ h0 hne
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, ζ = (y : ℂ) * Complex.I := ⟨ζ.im, Complex.ext (by simp [h0]) (by simp)⟩
  have := Lib.N78_Mhs.misses_bank hp hI h hne
  simpa using this

/-- **The old text fails** as soon as the held first line touches the bank between `force` and `driver + 2π`. -/
theorem flowPart_misses_bank_fails (p : PairParameters) (I : AnnularCut) (hI : I.marked) (A : Curve) (ν : Measure Curve) [IsProbabilityMeasure ν]
    (h : FlowPart I p A true ν) {y : ℝ} (hy : y ∈ Ioo I.force (I.driver + fullTurn)) (hA : pt ((y : ℂ) * Complex.I) ∈ A.trace) :
    ¬ ∀ ζ : ℂ, ζ.re = 0 → pt ζ ≠ I.start true → ∀ᵐ B ∂ν, pt ζ ∈ B.trace → pt ζ ∈ A.trace ∧
      pt (ζ - (if true then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace := by
  intro H
  have h1 := H ((y : ℂ) * Complex.I) (by simp) fun h => hy.1.ne' (Lib.N78_Mhs.bank_inj h)
  obtain ⟨B, h2, h3⟩ := (h1.and h.2.2.2).exists
  have o : I.ordered (A, B) := h3
  have h4 := (h2 (Lib.N78_Mhs.pocket_hit hI o ⟨hy.1.le, hy.2.le⟩ hA)).2
  simp only [ite_true] at h4
  exact Lib.N78_Mhs.below_off hI o hy h4

end IGBlueprint.E3
