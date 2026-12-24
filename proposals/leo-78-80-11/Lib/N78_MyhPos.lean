import IGBlueprint.Lib.N78_MyfArc
import IGBlueprint.Lib.N78_MxdCor
import IGBlueprint.Lib.N78_MhsLoc
import IGBlueprint.Lib.N78_MwcHit
import IGBlueprint.Lib.N78_MxsLow

/-!
# Node 78.1, `MoveSideStep`: where the moving path is

`in_chamber`: a point of the open strip in the closure of a chamber, off the two walls, is in the chamber. `some_chamber`: a point of the moving path off the two walls
is in a chamber (so never in a pocket). `time_in`: the times of the moving path in a chamber are between the entrance and the exit. `dense_off`: every arc of the
moving path has points off the walls and off the bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Myh

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mub IGBlueprint.Lib.N78_Mhd
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N79_1RulHld (Arm pt_emb)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (rail complete IsLast)
open IGBlueprint.Lib.N79_1Rul.Rai (copy rail_eq)
open IGBlueprint.Lib.N78_LastChamber (Held)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

/-- The walls in the open strip are the two rails. -/
theorem wall_rail (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) {ζ : ℂ} (hζ : 0 < ζ.re)
    (h : pt ζ ∈ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) : ∃ e : Side, ζ ∈ range (rail I A second e) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  cases second
  · have o : I.ordered (B, A) := o
    obtain ⟨-, P⟩ := arms_of hm o
    have hs := separated_of hI o
    have hH : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A := by
      obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
      exact ⟨q1, q2, q3, q4, q5, P.pole⟩
    have n1 := IGBlueprint.Piece.near_right hs hH
    have n2 := IGBlueprint.Piece.near_left hs hH
    have fin : ∀ d : Curve, d.finish ∈ d.trace := fun d => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rcases h with h | h
    · have h : pt ζ ∈ (((linePiece I.driver (I.nearestBase A .right)).map (atInfinity (fun z => z*Complex.I))).join
         ((AnnularCut.liftShift A (-1)).between (pt ((I.nearestBase A .right)*Complex.I)) (AnnularCut.liftShift A (-1)).finish)).trace := h
      rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start (d := AnnularCut.liftShift A (-1)) n1).symm)] at h
      have h1 := IGBlueprint.Piece.between_sub n1 (fin _) (h.resolve_left (off_left hζ))
      refine ⟨.right, ?_⟩
      rw [rail_eq]
      show ζ ∈ range (deck (-1) ∘ ext A)
      rw [← P.range_shift (-1)]; exact (P.shift (-1)).range_iff.2 (Or.inr (Or.inl h1))
    · have h : pt ζ ∈ (((linePiece I.driver (I.nearestBase A .left)).map (atInfinity (fun z => z*Complex.I))).join
         (A.between (pt ((I.nearestBase A .left)*Complex.I)) A.finish)).trace := h
      rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start n2).symm)] at h
      have h1 := IGBlueprint.Piece.between_sub n2 (fin _) (h.resolve_left (off_left hζ))
      refine ⟨.left, ?_⟩
      rw [rail_eq]
      show ζ ∈ range (deck 0 ∘ ext A)
      rw [N78_Myf.dk0]; exact P.range_iff.2 (Or.inr (Or.inl h1))
  · have o : I.ordered (A, B) := o
    obtain ⟨P, -⟩ := arms_of hm o
    rcases h with h | h
    · have h : pt ζ ∈ (((linePiece I.force I.driver).map (atInfinity (fun z => z*Complex.I))).join A).trace := h
      rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans P.start.symm)] at h
      refine ⟨.right, ?_⟩
      rw [rail_eq]
      show ζ ∈ range (deck 0 ∘ ext A)
      rw [N78_Myf.dk0]; exact P.range_iff.2 (Or.inr (Or.inl (h.resolve_left (off_left hζ))))
    · have h : pt ζ ∈ (((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).join
         (AnnularCut.liftShift A 1)).trace := h
      have e2 : ((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).finish = (AnnularCut.liftShift A 1).start := by
        rw [(N79_1Rul.line_spec _ _).2.1, (P.shift 1).start]; push_cast; rw [mul_one]
      rw [N7_3Fin.trace_join e2] at h
      refine ⟨.left, ?_⟩
      rw [rail_eq]
      show ζ ∈ range (deck 1 ∘ ext A)
      rw [← P.range_shift 1]; exact (P.shift 1).range_iff.2 (Or.inr (Or.inl (h.resolve_left (off_left hζ))))

/-- **Off the walls the closure of a chamber is the chamber.** -/
theorem in_chamber (hD : D ∈ I.disks A second) {ζ : ℂ} (hζ : ζ ∈ I.openStrip)
    (hc : pt ζ ∈ closure D.U) (hr : pt ζ ∉ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) : pt ζ ∈ D.U :=
  N78_Mwc.comp_closed hD.1 hc ⟨⟨ζ, hζ, rfl⟩, hr⟩

theorem move_simple (o : I.ordered (if second then (A, B) else (B, A))) : B.Simple := by cases second; exacts [(o.1 false).1, (o.1 true).1]

/-- The piece in a complete chamber, and the path after the entrance of a last one. -/
theorem piece_sub (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) :
    (Disjoint (closure D.U) I.oneEdge → (D.piece B).trace ⊆ closure D.U) ∧
      (¬ Disjoint (closure D.U) I.oneEdge → (B.after (B.through {D.enter})).trace ⊆ closure D.U) := by
  have hs : I.separated := (exists_seat hI o).1
  refine ⟨fun dis => IGBlueprint.Piece.pocket_inside I hI hs A B second o D hD dis, fun dis => ?_⟩
  have hB := move_simple o
  obtain ⟨qB, off⟩ := IGBlueprint.PassesProof.passes_at I hI hs A B second o _ hD.2.2.2.1
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := N78_Mpq.exists_fr I hI hs A B second o
  obtain ⟨t1, t2⟩ := N17_2Step.firstTime_spec qB
  rw [N14_1.after_through_simple hB, N15_1.trace_part B t1.1 t1.2 le_rfl]
  rintro _ ⟨t, h, rfl⟩
  exact Fr.last_in R hI.2.2.2.1 (finish_off hI o) hD (not_disjoint_iff_nonempty_inter.1 dis) qB off t h

/-- **A point of the moving path off the walls is in a chamber**, and it is on the piece of this chamber. -/
theorem some_chamber (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) {ζ : ℂ} (hζ : ζ ∈ I.openStrip) (hB : pt ζ ∈ B.trace)
    (hr : pt ζ ∉ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) :
    (∃ D ∈ complete I A second, pt ζ ∈ D.U ∧ pt ζ ∈ (D.piece B).trace) ∨
      ∃ D, IsLast I A second D ∧ pt ζ ∈ D.U ∧ pt ζ ∈ (B.after (B.through {D.enter})).trace := by
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
  obtain ⟨D₀, hD₀⟩ : ∃ D, IsLast I A second D := by
    obtain ⟨D, hD, h1, -⟩ := S.stage.frame.last
    exact ⟨D, by rw [S.stage.disks]; exact hD, h1⟩
  have dis₀ : ¬ Disjoint (closure D₀.U) I.oneEdge := fun h => disjoint_left.1 h (N79_1Rul.Nea.ends_closure hD₀.1.2.1).2 hD₀.2
  rcases S.locate hD₀ hζ hB with h | ⟨D, hD, h⟩ | h
  · exact absurd (Or.inl h.1) hr
  · exact Or.inl ⟨D, hD, in_chamber hD.1 hζ ((piece_sub hI o hD.1).1 hD.2 h) hr, h⟩
  · exact Or.inr ⟨D₀, hD₀, in_chamber hD₀.1 hζ ((piece_sub hI o hD₀.1).2 dis₀ h) hr, h⟩

/-- A time close to the end, after which the walls do not meet. -/
theorem far_time {e y ρ : ℝ} (P : Arm B e I.modulus y) (hρ : ρ < I.modulus) {t : ℝ} (ht : t < 1) :
    ∃ u ∈ Ioo (0 : ℝ) 1, t < u ∧ ρ < (value (B.run u)).re := by
  have h1 : ContinuousAt (fun u => (ext B u).re) 1 := (Complex.continuous_re.comp P.proper.cont).continuousAt
  have h2 : ∀ᶠ u in 𝓝 (1 : ℝ), ρ < (ext B u).re := h1.eventually (lt_mem_nhds (by
    show ρ < (ext B 1).re; rw [P.ext_right le_rfl]; simpa using hρ))
  obtain ⟨a, ha, h3⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (nhdsWithin_le_nhds h2 : ∀ᶠ u in 𝓝[≤] (1 : ℝ), ρ < (ext B u).re)
  obtain ⟨u, hu, hu'⟩ := exists_between (max_lt (max_lt ht one_pos) ha)
  have h4 := h3 ⟨(le_max_right _ _).trans_lt hu, hu'.le⟩
  have h6 : max t 0 < u := (le_max_left _ _).trans_lt hu
  have h5 : u ∈ Icc (0 : ℝ) 1 := ⟨(le_max_right _ _).trans h6.le, hu'.le⟩
  refine ⟨u, ⟨(le_max_right _ _).trans_lt h6, hu'⟩, (le_max_left _ _).trans_lt h6, ?_⟩
  rwa [mem_ofPred_eq, Arm.ext_mid h5] at h4

/-- The times of the moving path in a chamber: from the entrance `α` to the exit `β`. -/
structure Stay (I : AnnularCut) (B : Curve) (D : Chamber) (α β : ℝ) : Prop where
  pos : 0 ≤ α
  lt : α < β
  le : β ≤ 1
  first : B.firstTime {D.enter} = α
  run : B.run α = D.enter
  only : ∀ t ∈ Icc (0 : ℝ) 1, B.run t ∈ D.U → t ∈ Icc α β
  sub : ∀ t ∈ Icc α β, B.run t ∈ closure D.U
  last : D.leave ∈ I.oneEdge ∨ B.run β = D.leave
  piece : cellPiece I D B = (B.part α β).map (InverseOn D.chart (closure half))

theorem exists_stay (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) : ∃ α β, Stay I B D α β := by
  have hs : I.separated := (exists_seat hI o).1
  have hB := move_simple o
  have sub := piece_sub hI o hD
  obtain ⟨qB, off⟩ := IGBlueprint.PassesProof.passes_at I hI hs A B second o _ hD.2.2.2.1
  obtain ⟨t1, t2⟩ := N17_2Step.firstTime_spec qB
  -- the chamber of a point of the path
  have key : ∀ t ∈ Icc (0 : ℝ) 1, B.run t ∈ D.U → (Disjoint (closure D.U) I.oneEdge → B.run t ∈ (D.piece B).trace) ∧
      (¬ Disjoint (closure D.U) I.oneEdge → B.run t ∈ (B.after (B.through {D.enter})).trace) := fun t ht hU => by
    obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
    obtain ⟨ζ, hζ, e1⟩ := N79_1RulMov.disk_sub hD hU
    have hT : B.run t ∈ B.trace := ⟨t, ht, rfl⟩
    have hw : B.run t ∉ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace := by
      obtain ⟨z, -, e2⟩ := hD.1
      rw [e2] at hU; exact (connectedComponentIn_subset _ _ hU).2
    rw [← e1] at hU hT hw ⊢
    rcases some_chamber hI o hζ hT hw with ⟨D', hD', h1, h2⟩ | ⟨D', hD', h1, h2⟩
    · have hU' := N78_Mua.disks_region hD hD'.1 ⟨_, hU, h1⟩
      have dis : Disjoint (closure D.U) I.oneEdge := by rw [hU']; exact hD'.2
      have : D = D' := N78_Mhg.same_marks hI o ⟨hD, dis⟩ hD' hU'
      subst this
      exact ⟨fun _ => h2, fun h => absurd dis h⟩
    · have hU' := N78_Mua.disks_region hD hD'.1 ⟨_, hU, h1⟩
      have ne : (closure D.U ∩ I.oneEdge).Nonempty := ⟨D'.leave, by rw [hU']; exact (N79_1Rul.Nea.ends_closure hD'.1.2.1).2, hD'.2⟩
      have hl := last_of S.stage hD ne
      have he : D.enter = D'.enter := (S.stage.last_spec hl).1.trans (S.stage.last_spec hD').1.symm
      refine ⟨fun h => absurd h (not_disjoint_iff_nonempty_inter.2 ne), fun _ => ?_⟩
      rw [he]; exact h2
  by_cases dis : Disjoint (closure D.U) I.oneEdge
  · -- a complete chamber
    obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
    obtain ⟨u, hu, -, hfar⟩ := far_time S.arm.choose_spec S.stage.two.ρM (t := 0) one_pos
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := N79_1RulWtr.walk_complete S.stage (S.walk hu.1 hu.2) (by rw [show (B.part 0 u).run 1 = B.run u from N1_1J.part_finish B 0 u]; exact hfar)
      (show D ∈ complete I A second from ⟨hD, dis⟩)
    have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
    rw [N1_1.part_run B hu' a1] at a3
    rw [N1_1.part_run B hu' a2] at a4
    have m : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → u * v ∈ Icc (0 : ℝ) 1 := fun hv => ⟨mul_nonneg hu'.1 hv.1, (mul_le_of_le_one_right hu'.1 hv.2).trans hu'.2⟩
    have f1 : B.firstTime {D.enter} = u * D.first (B.part 0 u) := by rw [← a3]; exact N79_1RulMov.first_eq hB (m a1)
    have f2 : B.firstTime {D.leave} = u * D.last (B.part 0 u) := by rw [← a4]; exact N79_1RulMov.first_eq hB (m a2)
    set α := u * D.first (B.part 0 u) with hα
    set β := u * D.last (B.part 0 u) with hβ
    have lt : α < β := mul_lt_mul_of_pos_left a5 hu.1
    have ep : D.piece B = B.part α β := by unfold Chamber.piece Curve.between; rw [f1, f2]
    have et : (B.part α β).trace = B.run '' Icc α β := N15_1.trace_part B (m a1).1 lt.le (m a2).2
    refine ⟨α, β, (m a1).1, lt, (m a2).2, f1, a3, fun t ht hU => ?_, fun t ht => sub.1 dis ?_, Or.inr a4, by unfold cellPiece; rw [ite_eq_left dis, ep]⟩
    · have := (key t ht hU).1 dis
      rw [ep, et] at this
      obtain ⟨r, hr, h⟩ := this
      rwa [← hB (Icc_subset_Icc (m a1).1 (m a2).2 hr) ht h]
    · rw [ep, et]; exact ⟨t, ht, rfl⟩
  · have lt : B.firstTime {D.enter} < 1 := lt_of_le_of_ne t1.2 fun h => off (by
      rw [← t2, h]; cases second; exacts [(o.1 false).2.2.1, (o.1 true).2.2.1])
    have ep : B.after (B.through {D.enter}) = B.part (B.firstTime {D.enter}) 1 := N14_1.after_through_simple hB _
    have et : (B.part (B.firstTime {D.enter}) 1).trace = B.run '' Icc (B.firstTime {D.enter}) 1 := N15_1.trace_part B t1.1 t1.2 le_rfl
    refine ⟨B.firstTime {D.enter}, 1, t1.1, lt, le_rfl, rfl, t2, fun t ht hU => ?_, fun t ht => sub.2 dis ?_, Or.inl ?_, by unfold cellPiece; rw [ite_eq_right dis, ep]⟩
    · have := (key t ht hU).2 dis
      rw [ep, et] at this
      obtain ⟨r, hr, h⟩ := this
      rwa [← hB (Icc_subset_Icc_left t1.1 hr) ht h]
    · rw [ep, et]; exact ⟨t, ht, rfl⟩
    · obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
      exact (last_of S.stage hD (not_disjoint_iff_nonempty_inter.1 dis)).2

/-- **Every arc of the moving path has points off the walls and off the bank.** -/
theorem dense_off (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hb : N78_Mue.NoBank B) {γ : ℝ → ℂ} {a b : ℝ} (h : a < b)
    (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) (hB : ∀ x ∈ Icc a b, pt (γ x) ∈ B.trace) :
    ∃ x ∈ Icc a b, (γ x).re ≠ 0 ∧ ∀ e, γ x ∉ range (rail I A second e) := by
  by_contra hno
  push Not at hno
  obtain ⟨-, -, ⟨y, P⟩, _, _, _, _, _, _, _, _, _, _, _, S⟩ := exists_seat hI o
  obtain ⟨y', Q⟩ := S.arm
  have cl : ∀ e, IsClosed (range (rail I A second e)) := fun e => by
    rw [rail_eq]; exact N79_1RulPas.closed_line (N29_2.properLine_deck P.proper _)
  have rB : ∀ x ∈ Icc a b, γ x ∈ range (ext B) := fun x hx => Q.range_iff.2 (Or.inr (Or.inl (hB x hx)))
  obtain ⟨c, d, hcd, hs, h1 | h1⟩ := N78_Mxs.split_arc h hc (F := {z : ℂ | z.re = 0}) (G := {z | ∃ e, z ∈ range (rail I A second e)})
    (isClosed_eq Complex.continuous_re continuous_const) fun x hx => by
      by_cases h0 : (γ x).re = 0
      exacts [Or.inl h0, Or.inr (hno x hx h0)]
  · exact N78_Myf.no_bank hb hcd (hc.mono hs) (hi.mono hs) h1 fun x hx => hB x (hs hx)
  · obtain ⟨c', d', hcd', hs', h2⟩ := N78_Mxs.split_arc hcd (hc.mono hs) (F := range (rail I A second .left)) (G := range (rail I A second .right)) (cl _)
      fun x hx => by obtain ⟨e, he⟩ := h1 x hx; cases e; exacts [Or.inl he, Or.inr he]
    have hs2 := hs'.trans hs
    rcases h2 with h2 | h2
    · exact N78_Myf.no_other hI o .left hcd' (hc.mono hs2) (hi.mono hs2) h2 fun x hx => rB x (hs2 hx)
    · exact N78_Myf.no_other hI o .right hcd' (hc.mono hs2) (hi.mono hs2) h2 fun x hx => rB x (hs2 hx)

end IGBlueprint.Lib.N78_Myh
