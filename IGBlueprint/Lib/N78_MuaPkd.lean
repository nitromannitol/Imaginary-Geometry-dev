import IGBlueprint.Lib.N78_MuaPku

/-!
# Node 78.1, `heldValue_unique`: a pocket and a chamber have no common point

`side_true`, `side_false`: the bank side of a pocket lies beyond the nearest contact of its lift with the bank. There the chambers do not reach the
bank (`pocket_disk`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.E3 (HeldPath)
open IGBlueprint.Lib.N79_1RulHld (Arm Tame)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {I : AnnularCut} {A : Curve} {D D' : Chamber} {r : Bool}

/-- All bank heights are on one side of a missing height. -/
theorem one_side {T : Set ℝ} (hT : IsPreconnected T) {v : ℝ} (hv : v ∉ T) : (∀ y ∈ T, v < y) ∨ ∀ y ∈ T, y < v := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := h
  exact hv (hT.ordConnected.out ha hb ⟨ha', hb'⟩)

theorem held_of (hA : HeldPath I A false) (hm : 0 < I.modulus) : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A := by
  obtain ⟨B, o⟩ := hA
  obtain ⟨-, P⟩ := arms_of hm (show I.ordered (B, A) from o)
  obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
  exact ⟨q1, q2, q3, q4, q5, P.pole⟩

variable (h : Hold I A) (hc : CleanBank I A)
include h hc

theorem side_true (hP : E3.Pocket I A true D) (hH : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A) :
    ∀ y ∈ side D true, I.nearestBase A .left < y := by
  have hv := IGBlueprint.Piece.near_left h.sep hH
  rcases one_side (side_conn hP) (v := I.nearestBase A .left) (fun hy => (side_off hc hP hy).1 hv) with h1 | h1
  · exact h1
  exfalso
  have hs : side D true ⊆ Icc (I.force - fullTurn) (I.nearestBase A .left) := fun y hy => ⟨(side_heights h hc hP hy).1.le, (h1 y hy).le⟩
  have hvf : I.nearestBase A .left ≤ I.force := by
    refine csInf_le ⟨I.driver, fun y hy => hy.1.1⟩ ⟨⟨h.sep.1.le |> sub_nonneg.1, le_rfl⟩, ?_⟩
    rw [← hH.start]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨-, h2, -, -, h5, h6, -⟩ := pocket_iff.1 hP
  have key : ∀ {x : Sph}, x ∈ A.trace → (∃ y ∈ Icc (I.force - fullTurn) (I.nearestBase A .left), x = pt ((y : ℂ) * Complex.I)) →
      x = pt ((I.nearestBase A .left : ℂ) * Complex.I) := by
    rintro x hx ⟨y, hy, rfl⟩
    have h7 := h.lift_true ⟨hy.1, hy.2.trans hvf⟩ hx
    have h8 : I.nearestBase A .left ≤ y := csInf_le ⟨I.driver, fun y hy => hy.1.1⟩ ⟨⟨h7.le, hy.2.trans hvf⟩, hx⟩
    rw [le_antisymm hy.2 h8]
  exact ends_ne h2 ((key h5.1 (end_height isCompact_Icc hs hP (end_limits (r := true) h2).1)).trans
    (key h6.1 (end_height isCompact_Icc hs hP (end_limits (r := true) h2).2)).symm)

theorem side_false (hP : E3.Pocket I A false D) (hH : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A) :
    ∀ y ∈ side D false, y < I.nearestBase A .right := by
  have hv := IGBlueprint.Piece.near_right h.sep hH
  rcases one_side (side_conn hP) (v := I.nearestBase A .right) (fun hy => (side_off hc hP hy).2 hv) with h1 | h1
  swap
  · exact h1
  exfalso
  have hs : side D false ⊆ Icc (I.nearestBase A .right) I.force := fun y hy => ⟨(h1 y hy).le, (side_heights h hc hP hy).2.le⟩
  have hvf : I.force - fullTurn ≤ I.nearestBase A .right := by
    refine le_csSup ⟨I.driver, fun y hy => hy.1.2⟩ ⟨⟨le_rfl, by have := h.sep.2; linarith⟩, ?_⟩
    have e : I.force - fullTurn = I.force + 2 * Real.pi * ((-1 : ℤ) : ℝ) := by unfold fullTurn; push_cast; ring
    rw [e, ← hH.shift_start (-1)]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨-, h2, -, -, h5, h6, -⟩ := pocket_iff.1 hP
  have key : ∀ {x : Sph}, x ∈ (AnnularCut.liftShift A (-1)).trace → (∃ y ∈ Icc (I.nearestBase A .right) I.force, x = pt ((y : ℂ) * Complex.I)) →
      x = pt ((I.nearestBase A .right : ℂ) * Complex.I) := by
    rintro x hx ⟨y, hy, rfl⟩
    have h7 := h.lift_false ⟨hvf.trans hy.1, hy.2⟩ hx
    have h8 : y ≤ I.nearestBase A .right := le_csSup ⟨I.driver, fun y hy => hy.1.2⟩ ⟨⟨hvf.trans hy.1, h7.le⟩, hx⟩
    rw [le_antisymm h8 hy.1]
  exact ends_ne h2 ((key h5.1 (end_height isCompact_Icc hs hP (end_limits (r := false) h2).1)).trans
    (key h6.1 (end_height isCompact_Icc hs hP (end_limits (r := false) h2).2)).symm)

/-- **A pocket and a chamber have no common point.** -/
theorem pocket_disk (hI : I.marked) (hA : HeldPath I A false) (hP : E3.Pocket I A r D) (hD' : D' ∈ I.disks A false) : ¬ (D.U ∩ D'.U).Nonempty := by
  intro hx
  have hm := hI.2.2.2.1
  have hH := held_of hA hm
  have hgap := (pocket_iff.1 hP).2.2.1
  have n1 := IGBlueprint.Piece.near_right h.sep hH
  have n2 := IGBlueprint.Piece.near_left h.sep hH
  have fin : ∀ d : Curve, d.finish ∈ d.trace := fun d => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have d1 : I.driver ≤ I.nearestBase A .left := le_csInf ⟨I.force, ⟨h.sep.1.le |> sub_nonneg.1, le_rfl⟩, by
    rw [← hH.start]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ fun y hy => hy.1.1
  have d2 : I.nearestBase A .right ≤ I.driver := csSup_le ⟨I.force - fullTurn, ⟨le_rfl, by have := h.sep.2; linarith⟩, by
    have e : I.force - fullTurn = I.force + 2 * Real.pi * ((-1 : ℤ) : ℝ) := by unfold fullTurn; push_cast; ring
    rw [e, ← hH.shift_start (-1)]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ fun y hy => hy.1.2
  -- the two walls
  have wB : ∀ x, x ∈ (I.pieces A false).1.trace → x ∈ ((linePiece I.driver (I.nearestBase A .right)).map (atInfinity (fun z => z*Complex.I))).trace ∨
      x ∈ (AnnularCut.liftShift A (-1)).trace := fun x hx => by
    have h : x ∈ (((linePiece I.driver (I.nearestBase A .right)).map (atInfinity (fun z => z*Complex.I))).join
         ((AnnularCut.liftShift A (-1)).between (pt ((I.nearestBase A .right)*Complex.I)) (AnnularCut.liftShift A (-1)).finish)).trace := hx
    rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start (d := AnnularCut.liftShift A (-1)) n1).symm)] at h
    exact h.imp_right fun h => IGBlueprint.Piece.between_sub n1 (fin _) h
  have wC : ∀ x, x ∈ (I.pieces A false).2.trace → x ∈ ((linePiece I.driver (I.nearestBase A .left)).map (atInfinity (fun z => z*Complex.I))).trace ∨
      x ∈ A.trace := fun x hx => by
    have h : x ∈ (((linePiece I.driver (I.nearestBase A .left)).map (atInfinity (fun z => z*Complex.I))).join
         (A.between (pt ((I.nearestBase A .left)*Complex.I)) A.finish)).trace := hx
    rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start n2).symm)] at h
    exact h.imp_right fun h => IGBlueprint.Piece.between_sub n2 (fin _) h
  have hU : D.U = D'.U := by
    refine region_eq (pocket_iff.1 hP).1 hD'.1 (fun x hx => ⟨pocket_strip hP hx, fun h' => ?_⟩) (fun x hx => ?_) hx
    · obtain ⟨z, hz, rfl⟩ := pocket_strip hP hx
      have hzs : z ∈ I.openStrip := hz
      rcases h' with h' | h'
      · exact Set.disjoint_left.1 (h.gap_off false hgap) hx ((wB _ h').resolve_left (off_line hzs))
      · exact Set.disjoint_left.1 (h.gap_off true hgap) hx ((wC _ h').resolve_left (off_line hzs))
    · obtain ⟨z, -, e⟩ := hD'.1
      have h1 : x ∈ I.strip := by rw [e] at hx; exact (connectedComponentIn_subset _ _ hx).1
      exact ⟨h1, fun h' => Set.disjoint_left.1 (h.gap_off r hD'.2.2.1) hx h'⟩
  obtain ⟨B, o⟩ := hA
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat (second := false) hI o
  have hHd : H = I.driver := by
    have h1 : pt ((I.driver : ℂ) * Complex.I) = pt ((H : ℂ) * Complex.I) := S.stage.start
    exact (bank_eq h1).symm
  obtain ⟨U, W, hUD, -, -, hUG, -⟩ := S.stage.read_disk hD'
  obtain ⟨y, hy, -⟩ := bank_point hP one_pos
  have hcl : (y : ℂ) * Complex.I ∈ closure U := N79_1RulHld.closure_pt.1 (by rw [← hUD, ← hU]; exact side_closure hP hy)
  have hoff := side_off hc hP hy
  have near : ∀ O : Set ℂ, IsOpen O → (y : ℂ) * Complex.I ∈ O → ∃ z ∈ O, z.re < 0 ∧ z.im = y := fun O hO h1 => by
    obtain ⟨δ, hδ, -, h2⟩ := N79_1RulPas.shift_open hO h1
    exact ⟨_, h2, by simp [hδ], by simp⟩
  cases r
  · have hlt := side_false h hc hP hH y hy
    have hn : (y : ℂ) * Complex.I ∉ range (N79_1RulHld.dev f s₀ H) := fun h1 => by
      rcases wB _ ((S.stage.frame.B.mem _).2 ⟨h1, by simp [hm.le]⟩) with h2 | h2
      · rw [N79_1RulHld.line_trace] at h2
        obtain ⟨t, ht, e⟩ := h2
        rw [← bank_eq e, uIcc_of_le d2] at ht; linarith [ht.1]
      · exact hoff.2 h2
    have sF := S.stage.two.pF.sides
    have h1 : (y : ℂ) * Complex.I ∈ downSet (N79_1RulHld.dev f s₀ H) := by
      have h2 : (y : ℂ) * Complex.I ∈ upSet (N79_1RulHld.dev f s₀ H) ∪ downSet (N79_1RulHld.dev f s₀ H) := by rw [sF.2.2.2.1]; exact hn
      refine h2.resolve_left fun h3 => ?_
      obtain ⟨z, h4, h5, h6⟩ := near _ sF.1 h3
      exact Set.disjoint_left.1 sF.2.2.1 h4 (N79_1RulPas.ray_down S.stage.frame.X.D h5 (by rw [h6, hHd]; linarith))
    obtain ⟨z, h4, h5⟩ := mem_closure_iff.1 hcl _ sF.2.1 h1
    exact Set.disjoint_left.1 sF.2.2.1 (hUG h5).1 h4
  · have hlt := side_true h hc hP hH y hy
    have hn : (y : ℂ) * Complex.I ∉ range (N79_1RulHld.dev g s₀' H) := fun h1 => by
      rcases wC _ ((S.stage.frame.C.mem _).2 ⟨h1, by simp [hm.le]⟩) with h2 | h2
      · rw [N79_1RulHld.line_trace] at h2
        obtain ⟨t, ht, e⟩ := h2
        rw [← bank_eq e, uIcc_of_ge d1] at ht; linarith [ht.2]
      · exact hoff.1 h2
    have sK := S.stage.two.pK.sides
    have h1 : (y : ℂ) * Complex.I ∈ upSet (N79_1RulHld.dev g s₀' H) := by
      have h2 : (y : ℂ) * Complex.I ∈ upSet (N79_1RulHld.dev g s₀' H) ∪ downSet (N79_1RulHld.dev g s₀' H) := by rw [sK.2.2.2.1]; exact hn
      refine h2.resolve_right fun h3 => ?_
      obtain ⟨z, h4, h5, h6⟩ := near _ sK.2.1 h3
      exact Set.disjoint_left.1 sK.2.2.1 (N79_1RulPas.ray_up S.stage.frame.X.D' h5 (by rw [h6, hHd]; linarith)) h4
    obtain ⟨z, h4, h5⟩ := mem_closure_iff.1 hcl _ sK.1 h1
    exact Set.disjoint_left.1 sK.2.2.1 h4 (hUG h5).2

end IGBlueprint.Lib.N78_Mua
