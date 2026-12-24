import IGBlueprint.Lib.N78_BtlLoc
import IGBlueprint.Lib.N78_BdsPts

/-!
# Node 78.1: `TailReads`

The boundary of the region at an angle over the tail of a path, off its beginning. Near the angle the chart is off both paths; a logarithm
of it lies in the gap of two consecutive ordered lifts (`exists_gap`), its boundary values are read on the two lifts (`local_walls`), and
the time on a lift is a time on the line (`reads_of_seen`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open QuantumZipper (H)

namespace IGBlueprint.Lib.N78_Btl

open IGBlueprint IGBlueprint.E3 N78_Bds

theorem range_deck {c : Passage} {A : Curve} (h : c.lifts A) (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    pt z ∈ A.trace ↔ z ∈ Complex.exp '' range (deck n ∘ c.pos) := by
  rw [trace_iff h hz]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, he⟩
    exact ⟨_, mem_range_self s, by rw [Function.comp_apply, N29_5Fin.exp_deck]; exact he⟩
  · rintro ⟨_, ⟨s, rfl⟩, he⟩
    exact ⟨_, mem_range_self s, by rwa [Function.comp_apply, N29_5Fin.exp_deck] at he⟩

/-- What holds near an angle over a tail, off its beginning. -/
theorem near_tail {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) {j : Bool} {y : ℝ}
    (hy : Datum.edge e (two e x γ) y ∈ ((pr x j).part (arrive e x γ j) 1).trace \ {(aux e x γ j).finish}) :
    (∀ i, Datum.edge e (two e x γ) y ∈ (pr x i).trace → Datum.edge e (two e x γ) y ∈ (line e x γ i).trace) ∧
    ∃ r > 0, r ≤ 1 ∧ (∀ z ∈ H ∩ ball (y : ℂ) r, ∀ i, up e (two e x γ) z ∉ (pr x i).trace) ∧
      ∀ s ∈ Ioo (y - r) (y + r), ∃ i, Datum.edge e (two e x γ) s ∈ (pr x i).trace := by
  have hF : N78_Dec.Fine e (two e x γ) := N78_Dec.fine_of_base (q := (x, γ)) hB
  have hb := hB
  obtain ⟨-, -, -, -, -, -, hc, -⟩ := hb
  have harr : ∀ i, arrive e x γ i ∈ Icc (0 : ℝ) 1 ∧ (pr x i).run (arrive e x γ i) = (aux e x γ i).finish := fun i => by
    obtain ⟨-, -, -, -, -, -, -, hfin, -⟩ := hc i
    exact N17_2Step.firstTime_spec hfin
  have hU : ∀ i, (pr x i).run '' Ico 0 (arrive e x γ i) ⊆ Rg (two e x γ) := fun i => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hU, -⟩ := hc i
    exact hU
  have htl : ∀ i, ((pr x i).part (arrive e x γ i) 1).trace = (pr x i).run '' Icc (arrive e x γ i) 1 := fun i =>
    N15_1.trace_part _ (harr i).1.1 (harr i).1.2 le_rfl
  have hyj : Datum.edge e (two e x γ) y ∈ (pr x j).trace := by
    have h1 := hy.1
    rw [htl] at h1
    obtain ⟨t, ht, he⟩ := h1
    exact ⟨t, ⟨(harr j).1.1.trans ht.1, ht.2⟩, he⟩
  have hpx : ∀ i, (pr x i).trace ⊆ x.1.trace ∪ x.2.trace := by
    rintro (_ | _)
    exacts [subset_union_left, subset_union_right]
  -- the beginnings of the tails
  have hfi : ∀ i, Datum.edge e (two e x γ) y ≠ (aux e x γ i).finish := by
    intro i he
    by_cases hij : i = j
    · subst hij; exact hy.2 he
    · obtain rfl : j = !i := by cases i <;> cases j <;> simp_all
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hfa, -, -, hd, -⟩ := hc i
      refine Set.disjoint_left.1 hd (he ▸ hfa) ?_
      rw [line_trace hB]; exact Or.inr hy.1
  have hK : ∀ i, Datum.edge e (two e x γ) y ∉ (pr x i).run '' Icc 0 (arrive e x γ i) := by
    rintro i ⟨t, ht, he⟩
    rcases ht.2.eq_or_lt with h | h
    · rw [h, (harr i).2] at he; exact hfi i he.symm
    · exact edge_off hF y (he ▸ hU i (mem_image_of_mem _ ⟨ht.1, h⟩))
  have hL : ∀ i, Datum.edge e (two e x γ) y ∉ (aux e x γ i).trace := by
    intro i h1
    obtain ⟨-, -, -, -, -, -, -, -, hd, -⟩ := hc i
    exact Set.disjoint_left.1 hd ⟨h1, hfi i⟩ (hpx j hyj)
  have hsplit : ∀ i, ∀ w ∈ (pr x i).trace, w ∉ (pr x i).run '' Icc 0 (arrive e x γ i) → w ∈ (line e x γ i).trace := by
    rintro i _ ⟨t, ht, rfl⟩ h1
    rw [line_trace hB, htl]
    refine Or.inr ⟨t, ⟨?_, ht.2⟩, rfl⟩
    by_contra h2
    exact h1 ⟨t, ⟨ht.1, (not_le.1 h2).le⟩, rfl⟩
  have hKc : ∀ i, IsClosed ((pr x i).run '' Icc 0 (arrive e x γ i)) := fun i =>
    (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
  have hLc : ∀ i, IsClosed (aux e x γ i).trace := fun i => (N77_4Cht.trace_compact _).isClosed
  -- neighbourhoods
  have n1 : ∀ i, ∃ r > 0, ∀ z ∈ H ∩ ball (y : ℂ) r, up e (two e x γ) z ∉ (pr x i).run '' Icc 0 (arrive e x γ i) := by
    intro i
    have h1 := (cont_up hF) (y : ℂ) (by simp)
    have h2 := h1.preimage_mem_nhdsWithin ((hKc i).isOpen_compl.mem_nhds (by rw [up_real]; exact hK i))
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.1 h2
    exact ⟨r, hr, fun z hz => hs ⟨hz.2, show 0 ≤ z.im from (show 0 < z.im from hz.1).le⟩⟩
  have n2 : ∀ i, ∃ r > 0, ∀ s ∈ Ioo (y - r) (y + r), Datum.edge e (two e x γ) s ∉ (aux e x γ i).trace := by
    intro i
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.1 ((cont_edge hF).continuousAt.preimage_mem_nhds ((hLc i).isOpen_compl.mem_nhds (hL i)))
    rw [Real.ball_eq_Ioo] at hs
    exact ⟨r, hr, fun s h => hs h⟩
  obtain ⟨r1, p1, q1⟩ := n1 false
  obtain ⟨r2, p2, q2⟩ := n1 true
  obtain ⟨r3, p3, q3⟩ := n2 false
  obtain ⟨r4, p4, q4⟩ := n2 true
  refine ⟨fun i hi => hsplit i _ hi (hK i), ?_⟩
  obtain ⟨r, hr, l0, l1, l2, l3, l4⟩ : ∃ r > 0, r ≤ 1 ∧ r ≤ r1 ∧ r ≤ r2 ∧ r ≤ r3 ∧ r ≤ r4 :=
    ⟨min 1 (min (min r1 r2) (min r3 r4)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)), (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hline : ∀ i, (line e x γ i).trace ⊆ (two e x γ).1.trace ∪ (two e x γ).2.trace := by
    rintro (_ | _)
    exacts [subset_union_left, subset_union_right]
  refine ⟨r, hr, l0, fun z hz i hi => ?_, fun s hs => ?_⟩
  · have h1 : up e (two e x γ) z ∉ (pr x i).run '' Icc 0 (arrive e x γ i) := by
      cases i
      · exact q1 z ⟨hz.1, ball_subset_ball l1 hz.2⟩
      · exact q2 z ⟨hz.1, ball_subset_ball l2 hz.2⟩
    exact Set.disjoint_left.1 (Rg_off _) (up_mem hF hz.1) (hline i (hsplit i _ hi h1))
  · obtain ⟨i, hi⟩ : ∃ i, Datum.edge e (two e x γ) s ∈ (line e x γ i).trace := (edge_mem hF s).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    have h1 : Datum.edge e (two e x γ) s ∉ (aux e x γ i).trace := by
      cases i
      · exact q3 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · exact q4 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [line_trace hB, htl] at hi
    obtain ⟨t, ht, he⟩ := hi.resolve_left h1
    exact ⟨i, t, ⟨(harr i).1.1.trans ht.1, ht.2⟩, he⟩

/-- **`TailReads` of `N78_BdsPts`.** -/
theorem tailReads : TailReads := by
  intro e x γ hB j y hy
  have hF : N78_Dec.Fine e (two e x γ) := N78_Dec.fine_of_base (q := (x, γ)) hB
  obtain ⟨hyl, r, hr, hr1, hoff, hon⟩ := near_tail hB hy
  have hb := hB
  obtain ⟨p1, p2, hO, -, -, -, hc, -⟩ := hb
  set D := H ∩ ball (y : ℂ) r with hD
  have hz0 : ∀ i, pt 0 ∈ (pr x i).trace := by
    rintro (_ | _)
    exacts [⟨0, unitInterval.zero_mem, p1.1⟩, ⟨0, unitInterval.zero_mem, p2.1⟩]
  -- the logarithm
  have hsub1 : D ⊆ H ∩ ball (y : ℂ) 1 := inter_subset_inter_right _ (ball_subset_ball hr1)
  have hv : ∀ z ∈ D, pt (value (up e (two e x γ) z)) = up e (two e x γ) z := fun z hz => N78_Dec.pt_value (up_ne hF hz.1)
  have hv0 : ∀ z ∈ D, value (up e (two e x γ) z) ≠ 0 := fun z hz h0 => hoff z hz false (by rw [← hv z hz, h0]; exact hz0 false)
  obtain ⟨g1, g2⟩ := up_holo hF y
  have hDc : Convex ℝ D := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hDo : IsOpen D := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hz₀ : ((y : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I) ∈ D := by
    refine ⟨show 0 < ((y : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I).im by simp; linarith, ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hsc : IsSimplyConnected D := by
    have := hDc.contractibleSpace ⟨_, hz₀⟩
    exact (inferInstance : SimplyConnectedSpace D)
  obtain ⟨Φ, hΦc, hΦe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hDo ((g1.mono hsub1).continuousOn)
    (by rintro ⟨z, hz, h0⟩; exact hv0 z hz h0)
  have hΦe' : ∀ z ∈ D, Complex.exp (Φ z) = value (up e (two e x γ) z) := fun z hz => hΦe hz
  have hΦd : DifferentiableOn ℂ Φ D := diff_of_exp hDo hΦc (g1.mono hsub1) hΦe'
  -- the end, for a pair of lines
  have key : ∀ (i : Bool) (c c' : Passage) (n n' m : ℤ), c.lifts (pr x i) → c'.lifts (pr x (!i)) → Pair (deck n ∘ c.pos) (deck n' ∘ c'.pos) →
      deck m (Φ (y + ((r / 2 : ℝ) : ℂ) * Complex.I)) ∈ N29_5Fin.Gap (deck n ∘ c.pos) (deck n' ∘ c'.pos) → Good e (two e x γ) y := by
    intro i c c' n n' m hc1 hc2 hP hg
    have hex : ∀ z ∈ D, pt (Complex.exp (deck m (Φ z))) = up e (two e x γ) z := fun z hz => by
      rw [N29_5Fin.exp_deck, hΦe' z hz, hv z hz]
    have hi' : ∀ k : Bool, k = i ∨ k = !i := fun k => by cases k <;> cases i <;> simp
    have hne : ∀ s w, Datum.edge e (two e x γ) s = pt w → w ≠ 0 := by
      rintro s w he rfl
      exact hF.off (he ▸ edge_mem hF s)
    obtain ⟨ε, hε, -, h1, h2, h3⟩ := local_walls hP (Φ := fun z => deck m (Φ z)) (E := Datum.edge e (two e x γ)) hr
      (by unfold deck; exact hΦd.add_const _)
      (fun z hz w hw he => g2 (hsub1 hz) (hsub1 hw) (by rw [← hex z hz, ← hex w hw]; exact congrArg (fun q => pt (Complex.exp q)) he))
      (fun z hz => ⟨fun q => hoff z hz i (by rw [← hex z hz]; exact (range_deck hc1 n (Complex.exp_ne_zero _)).2 q),
        fun q => hoff z hz (!i) (by rw [← hex z hz]; exact (range_deck hc2 n' (Complex.exp_ne_zero _)).2 q)⟩)
      hz₀ hg
      (fun s hs => (tendsto_up hF s).congr' (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_real.2 hs))] with z k1 k2
          using (hex z ⟨k1, k2⟩).symm))
      (fun s hs w he => by
        obtain ⟨k, hk⟩ := hon s hs
        rw [he] at hk
        rcases hi' k with rfl | rfl
        · exact Or.inl ((range_deck hc1 n (hne s w he)).1 hk)
        · exact Or.inr ((range_deck hc2 n' (hne s w he)).1 hk))
      (fun h0 => hne y 0 h0 rfl)
    have conv : ∀ {a b : ℝ}, Seen (deck n ∘ c.pos) (Datum.edge e (two e x γ)) (Ioo a b) ∨ Seen (deck n' ∘ c'.pos) (Datum.edge e (two e x γ)) (Ioo a b) →
        Reads e (two e x γ) (Ioo a b) := fun q => q.elim (reads_of_seen hB hc1 n) (reads_of_seen hB hc2 n')
    refine ⟨⟨ε, hε, conv h1, conv h2⟩, ?_⟩
    rintro ⟨k, t, ht, he⟩
    refine ⟨ε, hε, conv (h3 ?_ fun w hw k1 k2 => ?_)⟩
    · rw [← he]; exact hF.ne_pole k (Ioo_subset_Ico_self (hF.arc k ht))
    · have m1 := (range_deck hc1 n (hne y w hw)).2 k1
      have m2 := (range_deck hc2 n' (hne y w hw)).2 k2
      rw [← hw] at m1 m2
      have m3 : ∀ l, Datum.edge e (two e x γ) y ∈ (line e x γ l).trace := fun l => by
        rcases hi' l with rfl | rfl
        exacts [hyl _ m1, hyl _ m2]
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := hc k
      rw [line_of] at he
      exact Set.disjoint_left.1 hd ⟨t, ht, he⟩ (m3 (!k))
  -- the gap
  have hu : ∀ (c : Passage) (i : Bool), c.lifts (pr x i) → Complex.exp (Φ (y + ((r / 2 : ℝ) : ℂ) * Complex.I)) ∉ Complex.exp '' range c.pos := by
    intro c i hci q
    refine hoff _ hz₀ i ?_
    rw [← hv _ hz₀, ← hΦe' _ hz₀]
    exact (trace_iff hci (Complex.exp_ne_zero _)).2 q
  have hP := pair_of_ordered hO
  have ea : ∀ c : Passage, deck 0 ∘ c.pos = c.pos := fun c => N29_5Fin.deck_zero_comp _
  obtain ⟨m, hm | hm⟩ := exists_gap hO (hu _ false hO.1) (hu _ true hO.2.1)
  · exact key false (liftA x) (liftB x) 0 0 m hO.1 hO.2.1 (by rw [ea, ea]; exact hP) (by rw [ea, ea]; exact hm)
  · exact key true (liftB x) (liftA x) 0 1 m hO.2.1 hO.1 (by rw [ea]; exact hP.next) (by rw [ea]; exact hm)

end IGBlueprint.Lib.N78_Btl
