import IGBlueprint.Lib.N78_MzcRun

/-!
# Node 78.1, `cx_mass`, the lens step: the three pins

The edge of the last chamber shows one open turn, which begins or ends in the receiver of the held line and holds the receiver of the moving line. `pin_moving`, `pin_near`, `pin_far`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzc

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N79_1Rul (place chart_inj)

attribute [-instance] IGBlueprint.curveTopology

variable {e : Exp} {m : Curve × Curve} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

/-- A run seen at all angles near an angle of the closed turn is pinned. -/
theorem pin_of (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) (hl : (closure D.U ∩ I.oneEdge).Nonempty) {i : Bool} {k : ℤ}
    {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (lowE second (value A.finish).im) (topE second (value A.finish).im))
    (h : ∀ᶠ x in 𝓝 (I.edgeAngle y₀), ∃ up, RunAt e m i k up x) : Pinned e m I D i k := by
  set c := lowE second (value A.finish).im with hc
  set d := topE second (value A.finish).im with hd
  have hcd : c < d := by rw [hd, low_top]; linarith [N79_1Pos.turn_pos]
  have h1 : ∀ᶠ y in 𝓝 y₀, ∃ up, RunAt e m i k up (I.edgeAngle y) := (I.edgeAngle_continuous hI).continuousAt.eventually h
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨y1, y2, h12, hs⟩ : ∃ y1 y2 : ℝ, y1 < y2 ∧ Ioo y1 y2 ⊆ Ioo c d ∩ Ioo (y₀ - δ) (y₀ + δ) := by
    refine ⟨max c (y₀ - δ), min d (y₀ + δ), max_lt (lt_min hcd (by linarith [hy₀.1])) (lt_min (by linarith [hy₀.2]) (by linarith)), fun y hy => ?_⟩
    exact ⟨⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩, (le_max_right _ _).trans_lt hy.1, hy.2.trans_le (min_le_right _ _)⟩
  have him : ∀ y : ℝ, (value (pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I))).im = y := fun y => by
    show ((I.modulus : ℂ) + (y : ℂ) * Complex.I).im = y
    simp
  refine Set.Infinite.of_image (place D) (((Ioo_infinite h12).sdiff (Set.toFinite {(value D.leave).im, place D 0})).mono ?_)
  rintro y ⟨hy, hne⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  obtain ⟨t, ht⟩ := edge_seen hI o hD hl (hs hy).1 fun hL => hne.1 (by rw [hL, him])
  have hp : place D t = y := by unfold N79_1Rul.place; rw [ht, him]
  refine ⟨t, ⟨fun h0 => hne.2 (by rw [← h0, hp]), ht ▸ mem_edge y, ?_⟩, hp⟩
  obtain ⟨up, hup⟩ := h2 (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(hs hy).2.1, (hs hy).2.2])
  exact ⟨up, y, ht, hup⟩

/-- Runs near a receiver angle. -/
theorem recv_runs (hf : Piece.Fit e m) (s : Bool) {a : ℝ} (ha : a ∈ Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2) (n : ℤ) :
    ∀ᶠ x in 𝓝 (a + fullTurn * (Datum.offsets e m s : ℝ) - fullTurn * (n : ℝ)), ∃ up, RunAt e m s (-n) up x := by
  obtain ⟨ε, hε, τ, h1, h2⟩ := Piece.local_data e m hf s a ha n _ rfl
  set u := a + fullTurn * (Datum.offsets e m s : ℝ) - fullTurn * (n : ℝ) with hu
  filter_upwards [Ioo_mem_nhds (show u - ε < u by linarith) (show u < u + ε by linarith)] with x hx
  obtain ⟨r, hr, hs⟩ : ∃ r > 0, Ioo (x - r) (x + r) ⊆ Ioo (u - ε) (u + ε) :=
    ⟨min (x - (u - ε)) (u + ε - x), lt_min (by linarith [hx.1]) (by linarith [hx.2]), fun z hz =>
      ⟨by linarith [hz.1, min_le_left (x - (u - ε)) (u + ε - x)], by linarith [hz.2, min_le_right (x - (u - ε)) (u + ε - x)]⟩⟩
  refine ⟨!(e.side false), r, hr, τ, fun b hb => ⟨Ioo_subset_Ico_self (hf.arc_sub s (h1 b (hs hb)).1), (h1 b (hs hb)).2.2⟩, ?_⟩
  cases hsd : e.side false
  · rw [hsd] at h2; exact (show StrictMonoOn τ _ from h2).mono hs
  · rw [hsd] at h2; exact (show StrictAntiOn τ _ from h2).mono hs

/-- The marks of the cut are the true marks. -/
def TrueM (e : Exp) (m : Curve × Curve) (I : AnnularCut) : Prop :=
  (∀ s, I.outer.receivers s = Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2) ∧ ∀ s, I.outer.offsets s = Datum.offsets e m s

/-- **The three pins.** -/
theorem pins {p : PairParameters} {j : Bool} (hI : I.marked) (hM : I.outer.matched p) (o : I.ordered (if !j then (A, B) else (B, A))) (hD : D ∈ I.disks A (!j))
    (hl : (closure D.U ∩ I.oneEdge).Nonempty) (hf : Piece.Fit e m) (hm : TrueM e m I) (hA : A.finish ∈ I.receive j) :
    Pinned e m I D (!j) 0 ∧ Pinned e m I D j 0 ∧ Pinned e m I D j (far j) := by
  obtain ⟨hr, hoff⟩ := hm
  have hT := N79_1Pos.turn_pos
  have hA2 := hA.2
  set a := (value A.finish).im with ha
  have ht : ∀ z : ℝ, I.edgeAngle (z + fullTurn) = I.edgeAngle z + fullTurn := fun z => by simpa using N79_1Pos.edge_turns hI z (-1)
  have ht' : ∀ z : ℝ, I.edgeAngle (z - fullTurn) = I.edgeAngle z - fullTurn := fun z => by simpa using N79_1Pos.edge_turns hI z 1
  have hA3 := hA2
  rw [hr] at hA3
  have hc := I.edgeAngle_continuous hI
  have hmid : Datum.midAngle e m (!j) ∈ I.outer.receivers (!j) := by rw [hr]; exact Piece.mid_mem_ends e m hf (!j)
  have near : ∀ n : ℤ, ∀ᶠ x in 𝓝 (I.edgeAngle a - fullTurn * (n : ℝ)), ∃ up, RunAt e m j (-n) up x := fun n => by
    have := recv_runs hf j hA3 n
    rwa [← hoff j, sub_add_cancel] at this
  refine ⟨?_, ?_, ?_⟩
  · have hrun := recv_runs hf (!j) (Piece.mid_mem_ends e m hf (!j)) 0
    rw [← hoff, Int.cast_zero, mul_zero, sub_zero, neg_zero] at hrun
    obtain ⟨y₀, hy₀, e0⟩ : ∃ y₀ ∈ Icc (lowE (!j) a) (topE (!j) a), I.edgeAngle y₀ = Datum.midAngle e m (!j) + fullTurn * (I.outer.offsets (!j) : ℝ) := by
      refine intermediate_value_Icc (by rw [low_top]; linarith) hc.continuousOn ?_
      cases j
      · have h4 := hM.1 _ hA2 _ hmid
        show _ ∈ Icc (I.edgeAngle a) (I.edgeAngle (a + fullTurn))
        rw [ht]
        rw [sub_add_cancel] at h4
        simp only [Bool.not_false] at h4 ⊢
        exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
      · have h4 := hM.1 _ hmid _ hA2
        show _ ∈ Icc (I.edgeAngle (a - fullTurn)) (I.edgeAngle a)
        rw [ht']
        rw [sub_add_cancel] at h4
        simp only [Bool.not_true] at h4 ⊢
        exact ⟨by linarith [h4.2], by linarith [h4.1]⟩
    exact pin_of hI o hD hl hy₀ (e0 ▸ hrun)
  · refine pin_of hI o hD hl (y₀ := a) ?_ ?_
    · cases j <;> simp [lowE, topE, ← ha, hT.le]
    · have := near 0
      rwa [Int.cast_zero, mul_zero, sub_zero, neg_zero] at this
  · have e1 : far false = -(-1) := by decide
    have e2 : far true = -1 := by decide
    have t1 : I.edgeAngle a + fullTurn = I.edgeAngle a - fullTurn * ((-1 : ℤ) : ℝ) := by push_cast; ring
    have t2 : I.edgeAngle a - fullTurn = I.edgeAngle a - fullTurn * ((1 : ℤ) : ℝ) := by push_cast; ring
    have n1 := near (-1)
    have n2 := near 1
    cases j
    · rw [← t1, ← ht, ← e1] at n1
      refine pin_of hI o hD hl (y₀ := a + fullTurn) ?_ n1
      simp [lowE, topE, ← ha, hT.le]
    · rw [← t2, ← ht', ← e2] at n2
      refine pin_of hI o hD hl (y₀ := a - fullTurn) ?_ n2
      simp [lowE, topE, ← ha, hT.le]

end IGBlueprint.Lib.N78_Mzc
