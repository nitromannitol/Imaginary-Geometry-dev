import IGBlueprint.Lib.N79_1RulMat

/-!
# Node 79.1, step 1b: `MatchStep`

`off_held`: the end of the moving line is off the held pieces. `matchStep`: the first match in the last disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

variable {I : AnnularCut} {second : Bool} {A B : Curve}

theorem edge_only {c : Curve} (h : c.firstTime I.oneEdge = 1) {t : ℝ} (ht : t ∈ unitInterval) (he : c.run t ∈ I.oneEdge) : t = 1 := by
  have h1 : c.firstTime I.oneEdge ≤ t := csInf_le ⟨0, by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]⟩ (mem_insert_of_mem _ ⟨ht, he⟩)
  rw [h] at h1
  exact le_antisymm ht.2 h1

theorem edge_finish {c : Curve} (h : c.firstTime I.oneEdge = 1) {z : Sph} (hz : z ∈ c.trace) (he : z ∈ I.oneEdge) : z = c.finish := by
  obtain ⟨t, ht, rfl⟩ := hz
  rw [edge_only h ht he]; rfl

theorem isClosed_trace (c : Curve) : IsClosed c.trace := N9_8.isClosed_trace c

theorem cis_turns (x : ℝ) (n : ℤ) : cis (x - fullTurn * n) = cis x := by
  unfold cis fullTurn
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-n, by push_cast; ring⟩

/-- The two ends are apart, also after a number of turns. -/
theorem ends_apart (hI : I.marked) (hA : A.finish ∈ I.receive (!second)) (hB : B.finish ∈ I.receive second) (j : ℤ) :
    B.finish ≠ atInfinity (deck j) A.finish := by
  intro h
  obtain ⟨⟨a, -, ha⟩, hA⟩ := hA
  obtain ⟨-, hB⟩ := hB
  rw [h, ← ha] at hB
  rw [← ha] at hA
  have h1 : (value (atInfinity (deck j) (pt a))).im = a.im - fullTurn * ((-j : ℤ) : ℝ) := by
    show (deck j a).im = _
    simp [deck]
  have h2 : (value (pt a)).im = a.im := rfl
  rw [h1, N79_1Pos.edge_turns hI] at hB
  rw [h2] at hA
  have h3 := hI.1.2.2.2.2.2.2.2.2.1
  have key : ∀ s, cis (I.edgeAngle a.im) ∈ cis '' I.outer.receivers s → s = second ∨ s = !second := fun s _ => by
    cases s <;> cases second <;> simp
  have e1 : cis (I.edgeAngle a.im) ∈ cis '' I.outer.receivers (!second) := ⟨_, hA, cis_turns _ _⟩
  have e2 : cis (I.edgeAngle a.im) ∈ cis '' I.outer.receivers second := by
    refine ⟨_, hB, ?_⟩
    rw [cis_turns, cis_turns]
  cases second
  · exact disjoint_left.1 h3 e2 e1
  · exact disjoint_left.1 h3 e1 e2

theorem part_sub (c : Curve) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) : (c.part a b).trace ⊆ c.trace := by
  have hc : ContinuousOn (fun s => c.run (a + (b - a) * s)) (Icc 0 1) :=
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, h⟩ := N62_7Fin.exists_clocked hc
  rw [show (c.part a b).trace = _ from h.trace]
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨a + (b - a) * s, ⟨?_, ?_⟩, rfl⟩
  · nlinarith [mul_nonneg ha.1 (sub_nonneg.2 hs.2), mul_nonneg hb.1 hs.1]
  · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hs.2), mul_nonneg (sub_nonneg.2 hb.2) hs.1]

theorem between_spec {c : Curve} {x : Sph} (hx : x ∈ c.trace) (y : Sph) :
    (c.between x y).start = x ∧ (c.between x y).trace ⊆ c.trace := by
  refine ⟨?_, part_sub c (N15_3G1Cut.firstTime_mem c _) (N15_3G1Cut.firstTime_mem c _)⟩
  exact (N1_1J.part_start c _ _).trans (N17_2Step.firstTime_spec hx).2

/-- The points of a closed set on a bounded part of the left edge are a closed set. -/
theorem closed_base {K : Set Sph} (hK : IsClosed K) (a b : ℝ) : IsClosed {y ∈ Icc a b | pt (y * Complex.I) ∈ K} := by
  have : Continuous fun y : ℝ => pt (y * Complex.I) := OnePoint.continuous_coe.comp (by fun_prop)
  exact isClosed_Icc.inter (hK.preimage this)

/-- A joined piece which starts on the left edge meets the outer edge only in points of the second curve. -/
theorem join_edge (hm : 0 < I.modulus) {x y : ℝ} {c : Curve} (hc : c.start = pt (y * Complex.I)) {z : Sph}
    (hz : z ∈ (((linePiece x y).map (atInfinity fun z => z * Complex.I)).join c).trace) (he : z ∈ I.oneEdge) : z ∈ c.trace := by
  obtain ⟨-, h2, h3⟩ := line_spec x y
  rw [N7_3Fin.trace_join (h2.trans hc.symm)] at hz
  refine hz.resolve_left fun h4 => ?_
  obtain ⟨t, rfl⟩ := h3 h4
  exact left_off_edge hm t he

/-- The outer edge meets the held pieces only at the end of the held line and its translates. -/
theorem held_edge (hI : I.marked) (h1 : A.start = I.start (!second)) (h2 : A.firstTime I.oneEdge = 1) {z : Sph}
    (hz : z ∈ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) (he : z ∈ I.oneEdge) :
    ∃ j : ℤ, z = atInfinity (deck j) A.finish := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hfd : I.force - I.driver ∈ Icc 0 fullTurn := hI.2.2.2.2.2.2.1
  have hdeck : ∀ (j : ℤ) (y : ℝ), atInfinity (deck j) (pt (y * Complex.I)) = pt (((y + fullTurn * j : ℝ) : ℂ) * Complex.I) := fun j y => by
    show pt (deck j (y * Complex.I)) = _
    congr 1; unfold deck; push_cast; ring
  have hshift : ∀ j : ℤ, z ∈ (AnnularCut.liftShift A j).trace → ∃ j : ℤ, z = atInfinity (deck j) A.finish := fun j hj => by
    rw [shift_trace] at hj
    obtain ⟨a, ha, rfl⟩ := hj
    refine ⟨j, congrArg _ (edge_finish h2 ha ?_)⟩
    obtain ⟨w, hw, hw'⟩ := he
    obtain ⟨b, rfl⟩ : ∃ b, a = pt b := by
      rcases a with _ | b
      · exact absurd hw' (OnePoint.coe_ne_infty w)
      · exact ⟨b, rfl⟩
    have h3 : w = deck j b := OnePoint.coe_injective hw'
    refine ⟨b, ?_, rfl⟩
    show b.re = I.modulus
    rw [← (show w.re = I.modulus from hw), h3]; simp [deck]
  have hself : z ∈ A.trace → ∃ j : ℤ, z = atInfinity (deck j) A.finish := fun h => by
    refine hshift 0 ?_
    rw [shift_trace]
    refine ⟨z, h, ?_⟩
    obtain ⟨w, -, rfl⟩ := he
    show pt (deck 0 w) = pt w
    simp [deck]
  have hst : ∀ j, (AnnularCut.liftShift A j).start = atInfinity (deck j) A.start := fun j =>
    N53_2Fin.start_map_on (cont_deck j).continuousOn
  cases second
  · -- the second line is held
    have hA : A.start = pt (I.force * Complex.I) := h1
    set B := AnnularCut.liftShift A (-1) with hB
    have hBs : pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) ∈ B.trace := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, (hst (-1)).trans ?_⟩
      rw [hA, hdeck]; congr 3; push_cast; ring
    have hAs : pt ((I.force : ℂ) * Complex.I) ∈ A.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, hA⟩
    have hu : pt ((I.nearestBase A .right : ℂ) * Complex.I) ∈ B.trace := by
      have hcl := closed_base (isClosed_trace B) (I.force - fullTurn) I.driver
      have h3 := hcl.csSup_mem ⟨_, ⟨le_rfl, by linarith [hfd.2]⟩, hBs⟩ (bddAbove_Icc.mono fun y hy => hy.1)
      exact h3.2
    have hv : pt ((I.nearestBase A .left : ℂ) * Complex.I) ∈ A.trace := by
      have hcl := closed_base (isClosed_trace A) I.driver I.force
      have h3 := hcl.csInf_mem ⟨_, ⟨by linarith [hfd.1], le_rfl⟩, hAs⟩ (bddBelow_Icc.mono fun y hy => hy.1)
      exact h3.2
    rcases hz with hz | hz
    · have h3 := between_spec hu B.finish
      exact hshift (-1) (h3.2 (join_edge hm h3.1 hz he))
    · have h3 := between_spec hv A.finish
      exact hself (h3.2 (join_edge hm h3.1 hz he))
  · have hA : A.start = pt (I.driver * Complex.I) := h1
    rcases hz with hz | hz
    · exact hself (join_edge hm hA hz he)
    · refine hshift 1 (join_edge hm ?_ hz he)
      rw [hst 1, hA, hdeck, Int.cast_one, mul_one]

end IGBlueprint.Lib.N79_1Rul
