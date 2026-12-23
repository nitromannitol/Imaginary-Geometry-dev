import IGBlueprint.Lib.N46_3FinTes
import IGBlueprint.Lib.N46_3FinOut
import IGBlueprint.Lib.N40_4FinCmp

/-!
# Node 46.3: the domains are bounded or unbounded, by the contacts of the two walls across the sheets

`Lft`: the projected chord with its lift. `Lft.open_of`: if the upper wall does not meet the next lower wall, no domain is bounded. `Lft.bdd_of`: if
they meet far out on both sides, every domain is bounded.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below pk continuous_pk pk_re Gap turn LiftOn turn_eq_of_unbounded mem_closure_upSet mem_closure_downSet mem_range_of_notMem range_notMem_sides)

variable {a b : Passage} {l : Lens}

/-- The closed strip is in the closure of the open strip. -/
theorem Ful.cs_closure (F : Ful a b l) {w : ℂ} (hw : w ∈ Cs a b) : w ∈ closure (a.gapRegion b) := by
  have ha := F.str.la
  have hb := F.str.lc
  by_cases h1 : w ∈ upSet a.pos
  · exact ha.sides.1.inter_closure ⟨h1, (mem_closure_downSet hb).2 hw.2⟩
  · have h2 := mem_range_of_notMem ha h1 hw.1
    have h3 : w ∈ downSet b.pos := by
      by_contra h
      have h4 : w ∈ range a.pos ∩ range b.pos := ⟨h2, mem_range_of_notMem hb hw.2 h⟩
      rw [F.apart] at h4; exact h4
    have h4 := hb.sides.2.1.inter_closure ⟨h3, (mem_closure_upSet ha).2 hw.1⟩
    rwa [inter_comm] at h4

/-- **Every point of the closed strip** is a value. -/
theorem Ful.lpr_surj (F : Ful a b l) {w : ℂ} (hw : w ∈ Cs a b) : ∃ x ∈ Aa, lpr l x = w := by
  have h1 : pt (pk w) ∈ closure l.room := by
    have h2 := image_closure_subset_closure_image (OnePoint.continuous_coe.comp continuous_pk) (mem_image_of_mem _ (F.cs_closure hw))
    have h3 : l.room = (OnePoint.some ∘ pk) '' a.gapRegion b := by rw [← dom_full F.conn F.inc]; rfl
    rw [h3]; exact h2
  obtain ⟨x, hx, e⟩ := F.inc.1.2.2.2.1.surjOn h1
  have hE := ends_full F.str F.apart F.inc
  have hs := abs_lt.1 (N29_5Fin.abs_squeeze_lt w.re)
  have hne : ∀ r : ℝ, r = 1 ∨ r = -1 → l.chart x ≠ pt (r : ℂ) := fun r hr h => by
    have h4 := congrArg Complex.re (OnePoint.coe_injective (e.symm.trans h))
    rw [pk_re, Complex.ofReal_re] at h4
    rcases hr with rfl | rfl <;> linarith [hs.1, hs.2]
  refine ⟨exchange x, ⟨N17_2Raw.mapsTo_exchange hx, ?_⟩, ?_⟩
  · rintro (h | h)
    · have h5 : x = pole := by rw [← N3_2.exchange_exchange x, show exchange x = pt 0 from h, N17_2Ends.exchange_pt_zero]
      exact hne 1 (.inl rfl) (by rw [h5, Complex.ofReal_one]; exact hE.2)
    · have h5 : x = pt 0 := by
        rw [← N3_2.exchange_exchange x, show exchange x = pole from h, ← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]
      exact hne (-1) (.inr rfl) (by rw [h5, Complex.ofReal_neg, Complex.ofReal_one]; exact hE.1)
  · show unpack (l.chart (exchange (exchange x))) = w
    rw [N3_2.exchange_exchange, e, N29_5Fin.unpack_pk]

/-- The projected chord with its lift. -/
structure Lft (a b : Passage) (l : Lens) (c : Curve) (d : InwardLift) (θ : ℝ → ℝ) : Prop where
  ful : Ful a b l
  run : Run c (epr l) d θ
  L : ∀ t, d.L t = lpr l (c.run (θ t))

namespace Lft

variable {c : Curve} {d : InwardLift} {θ : ℝ → ℝ} (V : Lft a b l c d θ)
include V

theorem mem (t : ℝ) : d.L t ∈ Cs a b := by rw [V.L]; exact V.ful.lpr_mem (V.run.cut.mem (V.run.clk.mem t))

theorem hits {w : ℂ} (hw : w ∈ Cs a b) : ∃ t, d.L t = w := by
  obtain ⟨x, hx, rfl⟩ := V.ful.lpr_surj hw
  have h1 : x ∈ c.trace := V.run.cut.full ▸ hx.1
  obtain ⟨r, hr, e⟩ := h1
  have h2 : r ≠ 0 := fun h => hx.2 (.inl (by rw [← e, h]; exact V.run.cut.start))
  have h3 : r ≠ 1 := fun h => hx.2 (.inr (by rw [← e, h]; exact V.run.cut.finish))
  obtain ⟨t, rfl⟩ := V.run.clk.surj r ⟨lt_of_le_of_ne hr.1 (Ne.symm h2), lt_of_le_of_ne hr.2 h3⟩
  exact ⟨t, by rw [V.L, e]⟩

theorem re_log (t : ℝ) : (d.L t).re = Real.log ‖d.X t‖ := by rw [← V.run.exp t, Complex.norm_exp, Real.log_exp]

/-- After a time the lift stays to the left. -/
theorem right_bd (t : ℝ) : ∃ M, ∀ r ≥ t, (d.L r).re ≤ M := by
  have h1 : Tendsto (fun r => ‖d.X r‖) atTop (𝓝 0) := by simpa using V.run.X_top.norm
  obtain ⟨B, hB⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds one_pos))
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := t) (b := B)).image (Complex.continuous_re.comp V.run.L) |>.bddAbove
  refine ⟨max m 0, fun r hr => ?_⟩
  rcases le_total r B with h | h
  · exact (hm ⟨r, ⟨hr, h⟩, rfl⟩).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [V.re_log]; exact Real.log_nonpos (norm_nonneg _) (hB r h).le

/-- **Contacts far to the right** make every domain bounded. -/
theorem bdd_of (h : ∀ M : ℝ, ∃ z ∈ range b.pos ∩ range (deck 1 ∘ a.pos), M < z.re) (t : ℝ) : IsBounded (d.dom t) := by
  obtain ⟨M, hM⟩ := V.right_bd t
  obtain ⟨z, ⟨⟨u, hu⟩, v, hv⟩, hz⟩ := h M
  have hv : deck 1 (a.pos v) = z := hv
  have H := V.ful.str
  obtain ⟨r, hr⟩ := V.hits (w := z) ⟨hu ▸ H.h1.up H.lc u, hu ▸ (range_notMem_sides H.lc u).1⟩
  obtain ⟨r', hr'⟩ := V.hits (w := a.pos v) ⟨(range_notMem_sides H.la v).2, H.h1.down H.la v⟩
  have ht : r < t := by
    by_contra hn; have := hM r (not_lt.1 hn); rw [hr] at this; linarith
  have ht' : r' < t := by
    by_contra hn; have := hM r' (not_lt.1 hn); rw [hr'] at this
    rw [← hv, deck_re] at hz; linarith
  have hd : d.L r = d.L r' + 2 * π * Complex.I := by rw [hr, hr', ← hv]; unfold deck fullTurn; push_cast; ring
  have hX : d.X r = d.X r' := by rw [← V.run.exp, ← V.run.exp, hd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- a loop in the past which turns once around zero
  obtain ⟨p, q, hpq, hq, hXe, hLe⟩ : ∃ p q, p ≤ q ∧ q < t ∧ d.X p = d.X q ∧ d.L q - d.L p ≠ 0 := by
    rcases le_total r r' with h | h
    · exact ⟨r, r', h, ht', hX, by rw [hd]; simp⟩
    · exact ⟨r', r, h, ht, hX.symm, by rw [hd]; simp⟩
  by_contra hub
  have hoff : ∀ s ≤ t, d.X s ∉ d.dom t := fun s hs h => (connectedComponentIn_subset _ _ h) ⟨s, hs, rfl⟩
  have h0 : (0:ℂ) ∈ d.dom t := mem_connectedComponentIn (V.run.zero_mem t)
  have h3 := turn_eq_of_unbounded (u := d.X) (v := fun _ => d.X p) (a := p) (b := q) (c := 0) (d := 0) hpq le_rfl V.run.X_cont.continuousOn
    continuousOn_const rfl hXe.symm isPreconnected_connectedComponentIn (fun s hs => hoff s (hs.2.trans hq.le)) (fun s _ => hoff p (hpq.trans hq.le)) hub h0
  have h4 : LiftOn d.X p q 0 d.L := ⟨V.run.L.continuousOn, fun s _ => by rw [V.run.exp, sub_zero]⟩
  have h5 : LiftOn (fun _ => d.X p) 0 0 0 fun _ => d.L p := ⟨continuousOn_const, fun s _ => by rw [V.run.exp, sub_zero]⟩
  rw [h4.turn_eq hpq, h5.turn_eq le_rfl, sub_self] at h3
  exact hLe h3

/-- **No contacts** make every domain unbounded. -/
theorem open_of (h : range b.pos ∩ range (deck 1 ∘ a.pos) = ∅) (t : ℝ) : ¬ IsBounded (d.dom t) := by
  have H := V.ful.str
  have hA := N29_2.properLine_deck H.la 1
  -- the gap has points near each point of the upper wall
  have far : ∀ (u : ℝ), ∃ z ∈ Gap b.pos (deck 1 ∘ a.pos), |z.re - (b.pos u).re| < 1 := fun u => by
    have h1 : b.pos u ∈ downSet (deck 1 ∘ a.pos) := by
      by_contra hn
      have h2 : b.pos u ∈ range b.pos ∩ range (deck 1 ∘ a.pos) := ⟨⟨u, rfl⟩, mem_range_of_notMem hA (H.h2.down H.lc u) hn⟩
      rw [h] at h2; exact h2
    have h2 : b.pos u ∈ closure (Gap b.pos (deck 1 ∘ a.pos)) := by
      have h3 := hA.sides.2.1.inter_closure ⟨h1, (mem_closure_upSet H.lc).2 (range_notMem_sides H.lc u).2⟩
      rwa [inter_comm] at h3
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 h2 1 one_pos
    refine ⟨z, hz, ?_⟩
    rw [dist_comm, dist_eq_norm] at hd
    exact (Complex.abs_re_le_norm _).trans_lt hd
  obtain ⟨z₀, hz₀, -⟩ := far 0
  have hG : IsConnected (Gap b.pos (deck 1 ∘ a.pos)) := N40_4Fin.gap_connected H.lc hA H.h2 h ⟨z₀, hz₀⟩
  -- it does not meet the path
  have off : Complex.exp '' Gap b.pos (deck 1 ∘ a.pos) ⊆ (d.X '' Iic t)ᶜ := by
    rintro _ ⟨u, hu, rfl⟩ ⟨r, -, e⟩
    rw [← V.run.exp] at e
    have hw := V.mem r
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e.symm
    have hd : u = deck n (d.L r) := by rw [hn]; unfold deck fullTurn; push_cast; ring
    have hba : Below b.pos (deck 1 ∘ b.pos) := by
      refine H.h2.trans ⟨fun z hz => ?_, fun z hz => ?_⟩
      · have := (N29_5Fin.side_deck H.la 0 1 (deck (-1) z)).2; have h' := (N29_5Fin.side_deck H.lc 0 1 (deck (-1) z)).2
        rw [show deck 1 (deck (-1) z) = z by unfold deck; push_cast; ring, zero_add, N29_5Fin.deck_zero_comp] at this h'
        exact h'.2 (H.h1.1 (this.1 hz))
      · have := (N29_5Fin.side_deck H.la 0 1 (deck (-1) z)).1; have h' := (N29_5Fin.side_deck H.lc 0 1 (deck (-1) z)).1
        rw [show deck 1 (deck (-1) z) = z by unfold deck; push_cast; ring, zero_add, N29_5Fin.deck_zero_comp] at this h'
        exact this.2 (H.h1.2 (h'.1 hz))
    rcases le_or_gt n 0 with h1 | h1
    · have h2 := (N29_5Fin.below_deck H.lc hba h1).2
      rw [N29_5Fin.deck_zero_comp] at h2
      have h3 := h2 hu.1
      rw [hd] at h3
      exact hw.2 ((N50_2Fin.LastZ.deck_side H.lc n _).1.1 h3)
    · have h3 := (N29_5Fin.below_deck H.la (H.h1.trans H.h2) (show 1 ≤ n from h1)).1 hu.2
      rw [hd] at h3
      exact hw.1 ((N50_2Fin.LastZ.deck_side H.la n _).2.1 h3)
  -- a point near zero
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (V.run.past_open t) 0 (V.run.zero_mem t)
  have hball : ball (0:ℂ) ε ⊆ d.dom t := (convex_ball _ _).isPreconnected.subset_connectedComponentIn (mem_ball_self hε) hb
  obtain ⟨u, hu⟩ := (H.lc.lo.eventually (eventually_lt_atBot (Real.log ε - 1))).exists
  have hu : (b.pos u).re < Real.log ε - 1 := hu
  obtain ⟨z, hz, hz'⟩ := far u
  have h1 : Complex.exp z ∈ d.dom t := hball (by
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hε).1 (by linarith [(abs_lt.1 hz').2]))
  have h2 : Complex.exp '' Gap b.pos (deck 1 ∘ a.pos) ⊆ d.dom t := by
    unfold InwardLift.dom at h1 ⊢
    rw [connectedComponentIn_eq h1]
    exact (hG.isPreconnected.image _ Complex.continuous_exp.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hz) off
  intro hbd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbd
  obtain ⟨u', hu'⟩ := (H.lc.hi.eventually (eventually_gt_atTop (R + 1))).exists
  have hu' : R + 1 < (b.pos u').re := hu'
  obtain ⟨z', hz1, hz2⟩ := far u'
  have h3 := hR _ (h2 (mem_image_of_mem _ hz1))
  rw [Complex.norm_exp] at h3
  linarith [Real.add_one_le_exp z'.re, (abs_lt.1 hz2).1]

end Lft

end IGBlueprint.Lib.N46_3Fin
