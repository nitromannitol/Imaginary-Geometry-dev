import IGBlueprint.Lib.N14_1FinTrcTrbWrd
import IGBlueprint.Lib.N14_1FinTrcInnWin

/-!
# Node 14.1: the laws in the pictures, `TurnTopS` and `TurnBotS`

`s` is the side of the curve which is sampled, `x` the given curve on the other side.
`turnTopS`: at the top the picture of the curve, against its direction, is the image under `antiExchange` without a reversal; the
chord of the word `W s w x` is read in the chart `antiExchange ∘ dl n ∘ chr s x ∘ mirror` with the reflected word.
`turnBotS`: at the bottom the chart is `dl (-n) ∘ chr s x`. The chord with the one mark at the origin is reversed by `rev_one`.
`turnTop`, `turnBot` are the cases `s = .right`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcTrb
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {s : Side} {k : ℝ} {w : Word} {x z : Curve} {n : ℕ}

theorem ready_of {v : Word} (hl : v.legal) : v.ready := N6_3Fin.ready_of_cum hl.1 fun s => hl.2 s 0 le_rfl

/-- The chart in the lower picture. -/
def fB (s : Side) (n : ℕ) (x : Curve) : SphereMap := N10_9Fin.dl (lev n .bottom) ∘ chr s x

/-- The chart in the upper picture. -/
def fT (s : Side) (n : ℕ) (x : Curve) : SphereMap := antiExchange ∘ (N10_9Fin.dl (lev n .top) ∘ chr s x) ∘ mirror

theorem strip_shift (hx : Cur s x) (h : ℝ) : ∃ U, StripChart (N10_9Fin.dl h ∘ chr s x) U (pt 0) pole ∧ U ⊆ half := by
  have hc := cfg hx
  obtain ⟨V, hV⟩ := hc.strip
  have h1 := strip_dl h hV
  refine ⟨_, h1, ?_⟩
  rw [← h1.1.1.1.2.2.1.image_eq]
  rintro _ ⟨p, hp, rfl⟩; exact dl_half (hc.up hp)

theorem up_shift (hx : Cur s x) (h : ℝ) : MapsTo (N10_9Fin.dl h ∘ chr s x) half half := fun _ hp => dl_half ((cfg hx).up hp)

theorem bank_shift (hx : Cur s x) (h : ℝ) : bank (N10_9Fin.dl h ∘ chr s x) s = s.physicalRay ∧
    bank (N10_9Fin.dl h ∘ chr s x) s.opp = (moveHeight h x).openTrace := by
  have hc := cfg hx
  constructor
  · rw [bank_comp, hc.wall, image_dl_ray]
  · rw [bank_comp, hc.crv]
    exact (open_map hc.simple (N10_9Fin.dil_cont h) (N10_9Fin.dl_inj h)).symm

theorem shift_simple (hx : Cur s x) (h : ℝ) : (moveHeight h x).Simple :=
  N7_4Fin.simple_map' (cfg hx).simple (N10_9Fin.dil_cont h).continuousOn (N10_9Fin.dl_inj h).injOn

theorem cont_shift (hx : Cur s x) (h : ℝ) : ContinuousOn (N10_9Fin.dl h ∘ chr s x) (closure half) :=
  (N10_9Fin.dil_cont h).comp_continuousOn (cfg hx).cont

theorem lawS_eq (s : Side) (k : ℝ) (w : Word) (x : Curve) : lawS s k w x = (⟨W s w x, chr s x⟩ : ChordData).law k := by
  cases s <;> rfl

theorem lawS_shift (hk : ordinary k) (hw : w.legal) (hx : Cur s x) (h : ℝ) :
    (lawS s k w x).map (moveHeight h) = (⟨W s w x, N10_9Fin.dl h ∘ chr s x⟩ : ChordData).law k := by
  rw [lawS_eq]
  exact law_post hk (d := ⟨W s w x, chr s x⟩) (ready_of (W_legal hw hx).1) (cfg hx).cont (N10_9Fin.dil_cont h)

/-! ### The top -/

theorem cen_top_rev (n : ℕ) (y : Curve) : (cen n .top y).rev = (moveHeight (lev n .top) y).map antiExchange :=
  N6_5Fin.rev_rev _

theorem swap_legal {v : Word} (hv : v.legal) : v.swap.legal :=
  ⟨N15_3.ordered_swap hv.1, fun s r hr => by rw [N5_4.cum_swap]; exact hv.2 _ r hr⟩

theorem swap_side (v : Word) (t : Side) : v.swap.atSide t = (v.atSide t.opp).map fun p => (-p.1, p.2) := by cases t <;> rfl

theorem bank_top (s t : Side) (n : ℕ) (x : Curve) :
    bank (fT s n x) t = antiExchange '' bank (N10_9Fin.dl (lev n .top) ∘ chr s x) t.opp := by
  show bank (antiExchange ∘ (N10_9Fin.dl (lev n .top) ∘ chr s x) ∘ mirror) t = _
  rw [bank_comp, bank_mirror]

theorem top_in (hw : w.legal) (hx : Cur s x) (n : ℕ) : InS s (cen n .top x) ⟨(W s w x).swap, fT s n x⟩ where
  legal := swap_legal (W_legal hw hx).1
  strip := by
    obtain ⟨U, hU, h1⟩ := strip_shift hx (lev n .top)
    exact strip_anti hU h1
  up := fun p hp => anti_half (up_shift hx _ ((N5_4.mirror_mem_half_iff p).2 hp))
  ray := by rw [bank_top, opp_opp, (bank_shift hx _).1, image_anti_ray]
  crv := by
    have hs := shift_simple hx (lev n .top)
    have hi : Function.Injective antiExchange := Function.LeftInverse.injective anti_anti
    rw [bank_top, (bank_shift hx _).2, ← open_map hs N3_2.continuous_antiExchange hi,
      ← open_rev (N7_4Fin.simple_map' hs N3_2.continuous_antiExchange.continuousOn hi.injOn)]
    rfl
  only := by show (W s w x).swap.atSide s = []; rw [swap_side, W_opp]; rfl

theorem top_law (hk : ordinary k) (hw : w.legal) (hx : Cur s x) (n : ℕ) :
    (lawS s k w x).map (fun y => (cen n .top y).rev) = (⟨(W s w x).swap, fT s n x⟩ : ChordData).law k := by
  have hr := ready_of (W_legal hw hx).1
  have hc := cont_shift hx (lev n .top)
  have ha := N3_2.continuous_antiExchange
  have h1 := law_swap hk (d := ⟨W s w x, antiExchange ∘ (N10_9Fin.dl (lev n .top) ∘ chr s x)⟩) hr (ha.comp_continuousOn hc)
  have h2 := law_post hk (d := ⟨W s w x, N10_9Fin.dl (lev n .top) ∘ chr s x⟩) hr hc ha
  rw [← lawS_shift hk hw hx, Measure.map_map (N17_2Chart.continuous_mapCurve ha).measurable (measurable_moveHeight _)] at h2
  refine Eq.trans ?_ (h2.trans h1.symm)
  exact congrArg (Measure.map · (lawS s k w x)) (funext fun y => cen_top_rev n y)

theorem top_far (hw : w.legal) (hx : Cur s x) {Λ a : ℝ} (hΛ : ∀ p ∈ w.atSide s, |Real.log p.1| ≤ Λ) (hn : 5 * a + Λ < n) :
    Far (5 * a) ⟨(W s w x).swap, fT s n x⟩ := by
  intro t m hm
  change m ∈ (W s w x).swap.atSide t at hm
  rw [swap_side] at hm
  rcases side_cases s t with rfl | rfl
  · rw [W_opp] at hm; exact absurd hm List.not_mem_nil
  · rw [opp_opp] at hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
    rcases W_marks hw hx hq with h | ⟨p, hp, hp0, e⟩
    · left; show -q.1 = 0; rw [h, neg_zero]
    · right
      obtain ⟨h1, h2, h3⟩ := level_real hp0
      show high (5 * a) (antiExchange (N10_9Fin.dl (lev n .top) (chr s x (mirror (realPt (-q.1))))))
      rw [N5_4.mirror_realPt, neg_neg, e, N14_1FinTrcInn.high_anti, N10_9Fin.low_dl]
      refine Or.inr ⟨h2, ?_⟩
      have h4 := (abs_le.1 (hΛ p hp)).2
      rw [h3, show lev n .top = n by simp [lev, End.sign]]; linarith

theorem neg_ray {t : ℝ} (ht : t ∈ s.opp.ray) : -t ∈ s.ray := by
  have h : 0 < s.opp.sign * t := ht
  show 0 < s.sign * -t
  cases s <;> simp only [Side.opp, Side.sign] at * <;> linarith

theorem top_same (hw : w.legal) (hx : Cur s x) (hz : Cur s z) (n : ℕ) :
    SameS s ⟨(W s w x).swap, fT s n x⟩ ⟨(W s w z).swap, fT s n z⟩ := by
  intro j t t' ht ht' h _
  show (W s w x).swap.cum j |t| = (W s w z).swap.cum j |t'|
  rw [N5_4.cum_swap, N5_4.cum_swap]
  rcases side_cases s j with rfl | rfl
  · exact (sw_opp _ w _ _).trans (sw_opp _ w _ _).symm
  · rw [opp_opp, ← abs_neg t, ← abs_neg t']
    refine W_same hw hx hz (neg_ray ht) (neg_ray ht') ?_
    have h1 := N10_9Fin.dl_inj _ ((Function.LeftInverse.injective anti_anti)
      (show antiExchange (N10_9Fin.dl (lev n .top) (chr s x (mirror (realPt t)))) =
        antiExchange (N10_9Fin.dl (lev n .top) (chr s z (mirror (realPt t')))) from h))
    rwa [N5_4.mirror_realPt, N5_4.mirror_realPt] at h1

theorem top_bdd (s : Side) (w : Word) (x : Curve) (f : SphereMap) :
    (⟨(W s w x).swap, f⟩ : ChordData).bounded ((w.atSide s).length + 1) (bd s w) := by
  intro t
  refine ⟨?_, fun r _ => ?_⟩
  · show ((W s w x).swap.atSide t).length ≤ _
    rw [swap_side, List.length_map]; exact W_len s w x _
  · show |(W s w x).swap.cum t r| ≤ _
    rw [N5_4.cum_swap]; exact W_cum_le s w x _ r

theorem top_total (s : Side) (w : Word) (x : Curve) : (W s w x).swap.total s.opp = w.total s := by
  rw [← W_total s w x, total_eq, total_eq, swap_side, opp_opp, List.map_map]; rfl

/-- A level beyond the marks. -/
theorem exists_level (l : Marks) : ∃ Λ : ℝ, (∀ p ∈ l, |Real.log p.1| ≤ Λ) ∧
    ∀ (a : ℝ) (n : ℕ), ⌈5 * a + Λ⌉₊ + 1 ≤ n → 5 * a + Λ < n := by
  obtain ⟨Λ, h⟩ := marks_level l
  refine ⟨Λ, h, fun a n hn => (Nat.le_ceil _).trans_lt ?_⟩
  exact_mod_cast hn

/-- **The top.** -/
theorem turnTopS (s : Side) (hk : ordinary k) (hw : w.legal) : TurnTopS s k w := by
  obtain ⟨Λ, hΛ, hN⟩ := exists_level (w.atSide s)
  refine ⟨(w.atSide s).length + 1, bd s w, w.total s, bd_pos s w, total_gt hw _, fun a _ =>
    ⟨⌈5 * a + Λ⌉₊ + 1, fun n hn x z hx hz => ?_⟩⟩
  exact ⟨_, _, top_in hw hx n, top_in hw hz n, top_bdd s w x _, top_bdd s w z _, top_far hw hx hΛ (hN a n hn),
    top_far hw hz hΛ (hN a n hn), top_same hw hx hz n, top_total s w x, top_total s w z, top_law hk hw hx n, top_law hk hw hz n⟩

/-! ### The bottom -/

theorem bot_out {v : Word} (hv : v.legal) (h0 : v.atSide s.opp = []) (hx : Cur s x) (n : ℕ) :
    OutS s (cen n .bottom x) ⟨v, fB s n x⟩ where
  legal := hv
  strip := by obtain ⟨U, hU, -⟩ := strip_shift hx (lev n .bottom); exact ⟨U, hU⟩
  up := up_shift hx _
  ray := (bank_shift hx _).1
  crv := (bank_shift hx _).2
  only := h0

theorem o1_opp (s : Side) (r : ℝ) : (o1 s r).atSide s.opp = [] ∧ (o1 s.opp r).atSide s = [] := by cases s <;> exact ⟨rfl, rfl⟩

theorem bank_exch (f : SphereMap) (s : Side) : bank (f ∘ exchange) s = bank f s.opp := by
  have := DefectA03.bank_exchange f s.opp; rwa [opp_opp] at this

theorem bot_in {r : ℝ} (hr : -2 < r) (hx : Cur s x) (n : ℕ) : InS s (cen n .bottom x) ⟨o1 s.opp r, fB s n x ∘ exchange⟩ where
  legal := o1_legal _ hr
  strip := by
    obtain ⟨U, hU, -⟩ := strip_shift hx (lev n .bottom)
    exact ⟨U, DefectA03.stripChart_exchange hU⟩
  up := fun _ hp => up_shift hx _ (N17_2Raw.mapsTo_exchange_half hp)
  ray := (DefectA03.bank_exchange (fB s n x) s).trans (bank_shift hx _).1
  crv := (bank_exch (fB s n x) s).trans (bank_shift hx _).2
  only := (o1_opp s r).2

theorem bot_far (hw : w.legal) (hx : Cur s x) {Λ a : ℝ} (hΛ : ∀ p ∈ w.atSide s, |Real.log p.1| ≤ Λ) (hn : 5 * a + Λ < n) :
    Far (5 * a) ⟨W s w x, fB s n x⟩ := by
  intro t m hm
  change m ∈ (W s w x).atSide t at hm
  rcases side_cases s t with rfl | rfl
  · rcases W_marks hw hx hm with h | ⟨p, hp, hp0, e⟩
    · exact Or.inl h
    · right
      obtain ⟨h1, h2, h3⟩ := level_real hp0
      show high (5 * a) (N10_9Fin.dl (lev n .bottom) (chr _ x (realPt m.1)))
      rw [e, N10_9Fin.high_dl]
      refine Or.inr ⟨h1, ?_⟩
      have h4 := (abs_le.1 (hΛ p hp)).1
      rw [h3, show lev n .bottom = -n by simp [lev, End.sign]]; linarith
  · rw [W_opp] at hm; exact absurd hm List.not_mem_nil

theorem bot_same (hw : w.legal) (hx : Cur s x) (hz : Cur s z) (n : ℕ) : SameS s ⟨W s w x, fB s n x⟩ ⟨W s w z, fB s n z⟩ := by
  intro j t t' ht ht' h _
  show (W s w x).cum j |t| = (W s w z).cum j |t'|
  rcases side_cases s j with rfl | rfl
  · exact W_same hw hx hz ht ht' (N10_9Fin.dl_inj _ h)
  · exact (sw_opp _ w _ _).trans (sw_opp _ w _ _).symm

theorem o1_marks (s t : Side) (r : ℝ) : ∀ m ∈ (o1 s r).atSide t, m.1 = 0 := by
  intro m hm
  cases s <;> cases t <;> simp [o1, Word.one, Word.atSide, Side.select] at hm <;> rw [hm]

theorem o1_far (s : Side) (r b : ℝ) (f : SphereMap) : Far b ⟨o1 s r, f⟩ := fun t m hm => Or.inl (o1_marks s t r m hm)

theorem o1_same (s j : Side) (r : ℝ) (f g : SphereMap) : SameS j ⟨o1 s r, f⟩ ⟨o1 s r, g⟩ := by
  intro t u u' _ _ _ _
  show (o1 s r).cum t |u| = (o1 s r).cum t |u'|
  obtain ⟨h1, h2⟩ := o1_cum s r (abs_nonneg u)
  obtain ⟨h3, h4⟩ := o1_cum s r (abs_nonneg u')
  rcases side_cases s t with rfl | rfl
  · exact h1.trans h3.symm
  · exact h2.trans h4.symm

theorem o1_bdd (s t : Side) (f : SphereMap) :
    (⟨o1 t (w.cum s 0), f⟩ : ChordData).bounded ((w.atSide s).length + 1) (bd s w) := by
  intro j
  refine ⟨?_, fun u hu => ?_⟩
  · cases t <;> cases j <;> simp [o1, Word.one, Word.atSide, Side.select]
  · have h0 : |w.cum s 0| ≤ bd s w := (cum_abs_le w s 0).trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨h1, h2⟩ := o1_cum t (w.cum s 0) hu
    show |(o1 t _).cum j u| ≤ _
    rcases side_cases t j with rfl | rfl
    · rw [h1]; exact h0
    · rw [h2, abs_zero]; exact (bd_pos s w).le

theorem o1_total (s : Side) (r : ℝ) : (o1 s r).total s = r := by
  rw [total_eq]; cases s <;> simp [o1, Word.one, Word.atSide, Side.select]

/-- **The bottom.** -/
theorem turnBotS (s : Side) (hk : ordinary k) (hw : w.legal) : TurnBotS s k w := by
  obtain ⟨Λ, hΛ, hN⟩ := exists_level (w.atSide s)
  have hr : -2 < w.cum s 0 := hw.2 _ 0 le_rfl
  have hW : ∀ x f, (⟨W s w x, f⟩ : ChordData).bounded ((w.atSide s).length + 1) (bd s w) := fun x f t =>
    ⟨W_len s w x t, fun r _ => W_cum_le s w x t r⟩
  refine ⟨(w.atSide s).length + 1, bd s w, w.cum s 0, bd_pos s w, hr, fun a _ => ⟨⌈5 * a + Λ⌉₊ + 1, fun n hn x z hx hz => ?_⟩⟩
  obtain ⟨U, hU, -⟩ := strip_shift hx (lev n .bottom)
  obtain ⟨V, hV, -⟩ := strip_shift hz (lev n .bottom)
  refine ⟨⟨W s w x, fB s n x⟩, ⟨W s w z, fB s n z⟩, ⟨o1 s (w.cum s 0), fB s n x⟩, ⟨o1 s (w.cum s 0), fB s n z⟩,
    ⟨o1 s.opp (w.cum s 0), fB s n x ∘ exchange⟩, ⟨o1 s.opp (w.cum s 0), fB s n z ∘ exchange⟩,
    bot_out (W_legal hw hx).1 (W_opp s w x) hx n, bot_out (W_legal hw hz).1 (W_opp s w z) hz n,
    bot_out (o1_legal _ hr) (o1_opp s _).1 hx n, bot_out (o1_legal _ hr) (o1_opp s _).1 hz n, bot_in hr hx n, bot_in hr hz n, ?_,
    bot_same hw hx hz n, o1_same _ _ _ _ _, o1_same _ _ _ _ _, rfl, rfl, (W_legal hw hx).2.trans (o1_cum s _ le_rfl).1.symm,
    o1_marks s s _, o1_marks s s _, o1_total _ _, o1_total _ _,
    lawS_shift hk hw hx _, lawS_shift hk hw hz _, rev_one hk hr hU s, rev_one hk hr hV s⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro h (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨hW _ _, bot_far hw hx hΛ (hN a n hn)⟩
  · exact ⟨hW _ _, bot_far hw hz hΛ (hN a n hn)⟩
  all_goals exact ⟨o1_bdd _ _ _, o1_far _ _ _ _⟩

/-- **The top, for the right curve.** -/
theorem turnTop (hk : ordinary k) (hw : w.legal) : TurnTop k w := turnTopS_right (turnTopS .right hk hw)

/-- **The bottom, for the right curve.** -/
theorem turnBot (hk : ordinary k) (hw : w.legal) : TurnBot k w := turnBotS_right (turnBotS .right hk hw)

end IGBlueprint.Lib.N14_1FinTrcTrb
