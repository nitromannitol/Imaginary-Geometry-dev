import IGBlueprint.Lib.N78_MyoDns
import IGBlueprint.Lib.N78_MubCel

/-!
# Node 78.1, `PieceStep`: the piece of the crossing in a complete chamber

`eq_of_sub`: two simple curves with the same ends are equal if one contains the other. `piece_simple`: the piece in a complete chamber is simple, with the marks
of the chamber as ends. `piece_sub`: a closed set which holds the points of the crossing in the open chamber holds the piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myo
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N78_Mxh

/-- **Two simple curves with the same ends**, one in the other, are equal. -/
theorem eq_of_sub {a b : Curve} (ha : a.Simple) (hb : b.Simple) (hs : a.start = b.start) (hf : a.finish = b.finish) (h : a.trace ⊆ b.trace) : a = b := by
  refine N7_4.eq_of_simple_trace_ends ha hb hs hf (h.antisymm ?_)
  rintro _ ⟨t, ht, rfl⟩
  have ca := N17_2Window.continuous_run a
  have cb := N17_2Window.continuous_run b
  have pc : IsPreconnected a.trace := isPreconnected_Icc.image _ ca.continuousOn
  have k1 : IsClosed (b.run '' Icc 0 t) := (isCompact_Icc.image cb).isClosed
  have k2 : IsClosed (b.run '' Icc t 1) := (isCompact_Icc.image cb).isClosed
  have cov : a.trace ⊆ b.run '' Icc 0 t ∪ b.run '' Icc t 1 := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := h hx
    rcases le_total r t with h1 | h1
    exacts [Or.inl ⟨r, ⟨hr.1, h1⟩, rfl⟩, Or.inr ⟨r, ⟨h1, hr.2⟩, rfl⟩]
  obtain ⟨_, hx, ⟨r, hr, rfl⟩, r', hr', e⟩ := isPreconnected_closed_iff.1 pc _ _ k1 k2 cov
    ⟨a.start, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hs ▸ ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩⟩ ⟨a.finish, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hf ▸ ⟨1, ⟨ht.2, le_rfl⟩, rfl⟩⟩
  have h1 := hb ⟨ht.1.trans hr'.1, hr'.2⟩ ⟨hr.1, hr.2.trans ht.2⟩ e
  rw [show r = t from le_antisymm hr.2 (h1 ▸ hr'.1)] at hx
  exact hx

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

/-- The piece in a complete chamber. -/
theorem piece_simple (hI : I.marked) (hs : I.separated) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second)
    (dis : Disjoint (closure D.U) I.oneEdge) :
    ∃ t₁ ∈ Icc (0:ℝ) 1, ∃ t₂ ∈ Icc (0:ℝ) 1, t₁ ≠ t₂ ∧ D.piece B = B.part t₁ t₂ ∧ (D.piece B).Simple ∧ (D.piece B).start = D.enter ∧
      (D.piece B).finish = D.leave ∧ (D.piece B).trace = B.run '' uIcc t₁ t₂ := by
  have hB : B.Simple := by cases second; exacts [(o.1 false).1, (o.1 true).1]
  have pas := fun w hw => IGBlueprint.PassesProof.passes_at I hI hs A B second o w hw
  obtain ⟨qB, off⟩ := pas _ hD.2.2.2.1
  have hl : D.leave ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace ∧
      (I.pieces A second).1.firstTime {D.enter} < (I.pieces A second).1.firstTime {D.leave} := by
    rcases hD.2.2.2.2 with h | h
    · exact absurd h fun h => disjoint_left.1 dis (by
        rw [← N79_1RulWtr.chart_onto hD.2.1]
        exact ⟨pole, N4_5.pole_mem_closure_half, (N79_1Rul.chart_strip hD.2.1).1.2.2⟩) h
    · exact h
  obtain ⟨t1, t2⟩ := N17_2Step.firstTime_spec qB
  obtain ⟨t3, t4⟩ := N17_2Step.firstTime_spec (pas _ hl.1).1
  have ne : B.firstTime {D.enter} ≠ B.firstTime {D.leave} := fun h1 => by
    have h2 : D.enter = D.leave := by rw [← t2, ← t4, h1]
    exact absurd hl.2 (by rw [h2]; exact lt_irrefl _)
  refine ⟨_, t1, _, t3, ne, rfl, N12_2Fin.part_simple hB (s := ⟨_, t1⟩) (t := ⟨_, t3⟩) fun h => ne (congrArg Subtype.val h),
    (N60_4Fin.part_start B _ _).trans t2, (N60_4Fin.part_finish B _ _).trans t4, ?_⟩
  exact N11_3Fin.seg_trace (N17_2Window.continuous_run B).continuousOn t1 t3

variable {a b : ℝ → ℂ} {Φ : ℂ → ℂ} {β : ℝ → ℂ} {θ : ℝ → ℝ} {dm : Set ℝ} {y : ℝ → ℝ} {τ : ℝ}

/-- **The piece is in every closed set which holds the points of the crossing in the open chamber.** -/
theorem piece_sub (R : Rd I A B second a b Φ β θ dm y τ) (hfree : ∀ s t : ℝ, s < t → ∃ r ∈ Icc s t, b r ∈ upSet a ∩ downSet (deck 1 ∘ a))
    (hD : D ∈ I.disks A second) (dis : Disjoint (closure D.U) I.oneEdge) {K : Set Sph} (hK : IsClosed K)
    (h : ∀ u ∈ Ioo (0:ℝ) 1, β u ∈ I.openStrip → pt (β u) ∈ D.U → pt (β u) ∈ K) : (D.piece B).trace ⊆ K := by
  obtain ⟨t₁, h1, t₂, h2, ne, -, -, -, -, tr⟩ := piece_simple R.marked R.sep R.ord hD dis
  have ins := IGBlueprint.Piece.pocket_inside I R.marked R.sep A B second R.ord D hD dis
  obtain ⟨u₁, q1, rfl⟩ := R.ride.onto h1
  obtain ⟨u₂, q2, rfl⟩ := R.ride.onto h2
  have cB := N17_2Window.continuous_run B
  rw [tr] at ins ⊢
  have hθ : ∀ v ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1, v < w → θ v < θ w := fun v hv w hw h => R.ride.mono hv hw h
  have huv : min (θ u₁) (θ u₂) < max (θ u₁) (θ u₂) := min_lt_max.2 ne
  have cl : uIcc (θ u₁) (θ u₂) = closure (Ioo (min (θ u₁) (θ u₂)) (max (θ u₁) (θ u₂))) := (closure_Ioo huv.ne).symm
  have lo : (0:ℝ) ≤ min (θ u₁) (θ u₂) := le_min h1.1 h2.1
  have hi : max (θ u₁) (θ u₂) ≤ 1 := max_le h1.2 h2.2
  -- in every interval there is a point in `K`
  have key : ∀ r ∈ Ioo (min (θ u₁) (θ u₂)) (max (θ u₁) (θ u₂)), r ∈ closure (B.run ⁻¹' K) := by
    intro r hr
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨r₂, k1, k2⟩ := exists_between (lt_min hr.2 (lt_add_of_pos_right r hε))
    have k3 := k2.trans_le (min_le_left _ _)
    have k4 := k2.trans_le (min_le_right _ _)
    obtain ⟨v, hv, rfl⟩ := R.ride.onto (show r ∈ Icc (0:ℝ) 1 from ⟨lo.trans hr.1.le, hr.2.le.trans hi⟩)
    obtain ⟨w, hw, rfl⟩ := R.ride.onto (show r₂ ∈ Icc (0:ℝ) 1 from ⟨lo.trans (hr.1.trans k1).le, k3.le.trans hi⟩)
    have vw : v < w := (R.ride.mono.lt_iff_lt hv hw).1 k1
    have v0 : 0 < v := lt_of_le_of_ne hv.1 fun h => by
      rw [← h, R.ride.zero] at hr; exact absurd hr.1 (not_lt.2 lo)
    have w1 : w < 1 := lt_of_le_of_ne hw.2 fun h => by
      rw [h, R.ride.one] at k3; exact absurd k3 (not_lt.2 hi)
    obtain ⟨u, hu, ho, hoff⟩ := free_time R hfree v0 vw w1
    have hu0 : u ∈ Ioo (0:ℝ) 1 := ⟨v0.trans_le hu.1, hu.2.trans_lt w1⟩
    have huI := Ioo_subset_Icc_self hu0
    have g1 := R.ride.mono.monotoneOn hv huI hu.1
    have g2 := R.ride.mono.monotoneOn huI hw hu.2
    have e := R.ride.run u huI
    have hc : pt (β u) ∈ closure D.U := ins ⟨θ u, ⟨hr.1.le.trans g1, g2.trans k3.le⟩, e⟩
    have hs : pt (β u) ∈ I.strip \ ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) := ⟨⟨_, ho, rfl⟩, hoff⟩
    refine ⟨θ u, ?_, ?_⟩
    · show B.run (θ u) ∈ K
      rw [e]; exact h u hu0 ho (N78_Mwc.comp_closed hD.1 hc hs)
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  rintro _ ⟨r, hr, rfl⟩
  have h3 : IsClosed (B.run ⁻¹' K) := hK.preimage cB
  have h4 : closure (Ioo (min (θ u₁) (θ u₂)) (max (θ u₁) (θ u₂))) ⊆ B.run ⁻¹' K := closure_minimal (fun r hr => h3.closure_eq ▸ key r hr) h3
  exact h4 (cl ▸ hr)

end IGBlueprint.Lib.N78_Myo
