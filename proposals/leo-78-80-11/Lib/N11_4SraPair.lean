import IGBlueprint.Lib.N11_4SqjFat
import IGBlueprint.Lib.N11_4RflSet

/-! # Node 11.4, `HullStepA`: a pair from two closed containers

`pair_of`: two closed disjoint sets `P`, `Q` in the closed half plane, with a point of the line in each: the components of these points lie in the two sets of a `Pair`
(finitely many half discs are added; nothing is asked about local connectedness). `cup_conn`, `cap_conn`: the levels beyond `r` in the closed half plane are connected. -/

set_option autoImplicit false
open Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Sra
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Rfl

/-- Half discs around a connected closed set. -/
theorem fat_of {N U : Set Sph} (h1 : IsClosed N) (h2 : IsPreconnected N) (h4 : N ⊆ closure half) (hU : IsOpen U) (hN : N ⊆ U) :
    ∃ N' : Set Sph, IsClosed N' ∧ IsPreconnected N' ∧ SphereRiemann.LocConn N' ∧ N' ⊆ closure half ∩ U ∧ N ⊆ N' := by
  choose! D O d1 d2 d3 d4 d5 d6 d7 using fun p (hp : p ∈ N) => N11_4Sqj.cell (hU.mem_nhds (hN hp))
  obtain ⟨t, ht, hc⟩ := h1.isCompact.elim_nhds_subcover O fun p hp => (d5 p hp).mem_nhds (d6 p hp)
  have key : ∀ s : Finset Sph, (∀ p ∈ s, p ∈ N) → ∃ M : Set Sph, IsClosed M ∧ IsPreconnected (N ∪ M) ∧ SphereRiemann.LocConn M ∧ M ⊆ closure half ∩ U ∧
      ∀ p ∈ s, D p ⊆ M := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨∅, isClosed_empty, by rwa [union_empty], fun x hx => absurd hx (notMem_empty x), empty_subset _, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | insert a s _ ih =>
      intro hs
      obtain ⟨M, m1, m2, m3, m4, m6⟩ := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have ha := hs a (Finset.mem_insert_self a s)
      refine ⟨M ∪ D a, m1.union (d1 a ha), ?_, HydroTrack.locConn_union m1 (d1 a ha) m3 (d3 a ha), union_subset m4 (d4 a ha), fun p hp => ?_⟩
      · rw [← union_assoc]
        exact m2.union a (Or.inl ha) (d7 a ha ⟨d6 a ha, h4 ha⟩) (d2 a ha)
      · rcases Finset.mem_insert.1 hp with rfl | hp
        · exact subset_union_right
        · exact (m6 p hp).trans subset_union_left
  obtain ⟨M, m1, m2, m3, m4, m6⟩ := key t ht
  have hNM : N ⊆ M := fun q hq => by
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hc hq)
    exact m6 p hp (d7 p (ht p hp) ⟨hqp, h4 hq⟩)
  exact ⟨M, m1, by rwa [union_eq_self_of_subset_left hNM] at m2, m3, m4, hNM⟩

theorem comp_closed {P : Set Sph} (hP : IsClosed P) {p : Sph} (hp : p ∈ P) : IsClosed (connectedComponentIn P p) := by
  refine isClosed_of_closure_subset ?_
  refine isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hp)) ?_
  exact closure_minimal (connectedComponentIn_subset P p) hP

/-- **The pair from two containers.** -/
theorem pair_of {P Q : Set Sph} (hP : IsClosed P) (hQ : IsClosed Q) (hd : Disjoint P Q) (sP : P ⊆ closure half) (sQ : Q ⊆ closure half) {p q : Sph}
    (hp : p ∈ P) (hq : q ∈ Q) (hp' : p ∉ half) (hq' : q ∉ half) :
    ∃ N C, Pair N C ∧ connectedComponentIn P p ⊆ N ∧ connectedComponentIn Q q ⊆ C := by
  obtain ⟨U, hU, hPU, hUc⟩ := normal_exists_closure_subset hP hQ.isOpen_compl (disjoint_left.1 hd)
  have cP := connectedComponentIn_subset P p
  have cQ := connectedComponentIn_subset Q q
  obtain ⟨N, n1, n2, n3, n4, n5⟩ := fat_of (comp_closed hP hp) isPreconnected_connectedComponentIn (cP.trans sP) hU (cP.trans hPU)
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := fat_of (comp_closed hQ hq) isPreconnected_connectedComponentIn (cQ.trans sQ)
    (isClosed_closure (s := U)).isOpen_compl (cQ.trans fun x hx k => hUc k hx)
  exact ⟨N, C, ⟨n1, c1, n2, c2, n3, c3, fun x hx => (n4 hx).1, fun x hx => (c4 hx).1,
    disjoint_left.2 fun x hx k => (c4 k).2 (subset_closure (n4 hx).2), ⟨p, n5 (mem_connectedComponentIn hp), hp'⟩, ⟨q, c5 (mem_connectedComponentIn hq), hq'⟩⟩, n5, c5⟩

/-- A connected piece which meets the component lies in it. -/
theorem in_comp {P T : Set Sph} {p x : Sph} (hT : IsPreconnected T) (hs : T ⊆ P) (hx : x ∈ T) (h : x ∈ connectedComponentIn P p) : T ⊆ connectedComponentIn P p := by
  rw [connectedComponentIn_eq h]
  exact hT.subset_connectedComponentIn hx hs

/-! ### Levels -/

theorem low_conn (h : ℝ) : IsPreconnected (closure half ∩ {p | ¬ high h p}) := by
  have e : closure half ∩ {p | ¬ high h p} = pt '' (closedBall 0 (Real.exp h) ∩ {z : ℂ | 0 ≤ z.im}) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      induction p using OnePoint.rec with
      | infty => exact absurd (Or.inl rfl) h2
      | coe z =>
        refine ⟨z, ⟨mem_closedBall_zero_iff.2 ?_, N6_3Fin.closure_half_coe h1⟩, rfl⟩
        by_contra k
        have hz : 0 < ‖z‖ := (Real.exp_pos h).trans (not_le.1 k)
        refine h2 (Or.inr ⟨fun e => (norm_pos_iff.1 hz) (OnePoint.coe_injective e), ?_⟩)
        show h < Real.log ‖z‖
        exact (Real.lt_log_iff_exp_lt hz).2 (not_le.1 k)
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      refine ⟨N4_5.pt_mem_closure_half h2, ?_⟩
      rintro (k | ⟨k, k'⟩)
      · exact OnePoint.coe_ne_infty _ k
      · have hz : 0 < ‖z‖ := norm_pos_iff.2 fun e => k (by rw [e])
        have k2 : h < Real.log ‖z‖ := k'
        exact absurd (mem_closedBall_zero_iff.1 h1) (not_le.2 ((Real.lt_log_iff_exp_lt hz).1 k2))
  rw [e]
  exact ((convex_closedBall _ _).inter (convex_halfSpace_im_ge 0)).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

theorem turn_half (e : End) : MapsTo e.turn (closure half) (closure half) := by
  cases e
  · exact fun _ h => h
  · exact N3_2.mapsTo_exchange

theorem turn_turn (e : End) (q : Sph) : e.turn (e.turn q) = q := by
  cases e
  · rfl
  · exact N3_2.exchange_exchange q

/-- The levels from `r` on towards the end, with the level itself. -/
def cup (e : End) (r : ℝ) : Set Sph := closure half ∩ (bey e r)ᶜ

/-- The levels beyond `r` on the other side. -/
def cap (e : End) (r : ℝ) : Set Sph := closure half \ e.near r

theorem cup_closed (e : End) (r : ℝ) : IsClosed (cup e r) := isClosed_closure.inter (isOpen_bey e r).isClosed_compl
theorem cap_closed (e : End) (r : ℝ) : IsClosed (cap e r) := isClosed_closure.inter (N10_9Fin.isOpen_near e r).isClosed_compl

theorem cup_conn (e : End) (r : ℝ) : IsPreconnected (cup e r) := by
  have h : cup e r = e.turn '' (closure half ∩ {p | ¬ high (-r) p}) := by
    ext p
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨e.turn p, ⟨turn_half e h1, h2⟩, turn_turn e p⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      refine ⟨turn_half e h1, fun k => h2 ?_⟩
      have k' : high (-r) (e.turn (e.turn q)) := k
      rwa [turn_turn] at k'
  rw [h]
  exact (low_conn _).image _ (N11_4Rfl.turn_cont e).continuousOn

theorem cap_conn (e : End) (r : ℝ) : IsPreconnected (cap e r) := by
  have h : cap e r = (fun p => e.turn (exchange p)) '' (closure half ∩ {p | ¬ high r p}) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨exchange (e.turn p), ⟨N3_2.mapsTo_exchange (turn_half e h1), fun k => h2 ?_⟩, ?_⟩
      · exact N10_8Fin.high_exch.1 k
      · show e.turn (exchange (exchange (e.turn p))) = p
        rw [N3_2.exchange_exchange, turn_turn]
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      refine ⟨turn_half e (N3_2.mapsTo_exchange h1), fun k => h2 ?_⟩
      have k' : low (-r) (e.turn (e.turn (exchange q))) := k
      rw [turn_turn] at k'
      have := N10_8Fin.low_exch.1 k'
      rwa [neg_neg] at this
  rw [h]
  exact (low_conn _).image _ ((N11_4Rfl.turn_cont e).comp N17_2Rev.continuous_exchange).continuousOn

theorem not_bey {e : End} {r r' : ℝ} (h : r' < r) {q : Sph} (hq : q ∉ bey e r) : q ∈ e.near r' := N10_8Fin.not_high_low (neg_lt_neg h) hq

theorem near_cup {e : End} {r r' : ℝ} (h : r' ≤ r) {q : Sph} (hq : q ∈ e.near r) : q ∉ bey e r' := near_bey (N11_4Rdn.near_mono h hq)

theorem cup_mono {e : End} {r r' : ℝ} (h : r' ≤ r) : cup e r ⊆ cup e r' := fun q hq => by
  refine ⟨hq.1, ?_⟩
  rcases h.eq_or_lt with rfl | h
  · exact hq.2
  · exact near_bey (not_bey h hq.2)

theorem cup_cap {e : End} {r r' : ℝ} (h : r' < r) : Disjoint (cup e r) (cap e r') := disjoint_left.2 fun _ h1 h2 => h2.2 (not_bey h h1.2)

theorem end_cup (e : End) (r : ℝ) : e.turn (pt 0) ∈ cup e r :=
  ⟨turn_half e (N4_5.pt_mem_closure_half le_rfl), near_bey (end_near e r)⟩

theorem other_cap (e : End) (r : ℝ) : e.turn pole ∈ cap e r := by
  refine ⟨turn_half e ?_, other_not_near e r⟩
  have := N3_2.mapsTo_exchange (N4_5.pt_mem_closure_half (z := 0) le_rfl)
  rwa [N33_1Fin.exchange_zero] at this

theorem not_half_zero : pt 0 ∉ half := fun h => by
  have := (N11_4FrD.half_eq 0).1 h
  simp at this

theorem not_half_pole : pole ∉ half := by
  rintro ⟨z, -, h⟩
  exact OnePoint.coe_ne_infty _ h

theorem end_off (e : End) : e.turn (pt 0) ∉ half := by
  cases e
  · exact not_half_zero
  · show exchange (pt 0) ∉ half
    rw [N33_1Fin.exchange_zero]; exact not_half_pole

theorem other_off (e : End) : e.turn pole ∉ half := by
  cases e
  · exact not_half_pole
  · show exchange pole ∉ half
    rw [N33_1Fin.exchange_pole]; exact not_half_zero

/-- Off the two caps the levels are bounded. -/
theorem lies_of {e : End} {a : ℝ} {p : Sph} (h1 : p ∉ e.near a) (h2 : p ∈ e.near (-a)) : |level p| ≤ a := by
  have n0 : p ≠ e.turn (pt 0) := fun h => h1 (h ▸ end_near e a)
  have np : p ≠ e.turn pole := fun h => other_not_near e (-a) (h ▸ h2)
  rw [abs_le]
  cases e
  · have h1' : ¬ low (-a) p := h1
    have h2' : low (- -a) p := h2
    rcases h2' with h | ⟨-, h⟩
    · exact absurd h n0
    · have h3 := not_lt.1 fun k => h1' (Or.inr ⟨np, k⟩)
      constructor <;> linarith
  · rw [near_top] at h1 h2
    have e0 : End.top.turn (pt 0) = pole := N33_1Fin.exchange_zero
    have ep : End.top.turn pole = pt 0 := N33_1Fin.exchange_pole
    rw [e0] at n0
    rw [ep] at np
    rcases h2 with h | ⟨-, h⟩
    · exact absurd h n0
    · have h3 := not_lt.1 fun k => h1 (Or.inr ⟨np, k⟩)
      constructor <;> linarith

end IGBlueprint.Lib.N11_4Sra
