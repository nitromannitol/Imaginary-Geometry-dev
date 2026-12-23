import IGBlueprint.Lib.N79_1RulStnAsm

/-!
# Step 1b of 79.1, `TrackStep`: the moving line runs neither along the held line nor along the inner edge

`ThinStep`: between any two times a stopped moving line is in the open gap of the held line, off the inner edge. `thinStep_of_near`: this follows from the
local calibration `CalNear`, by the same comparison with the two walls as `StayStep` (`Guest.no_common`, `Guest.no_reversed`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulWtr

open IGBlueprint IGBlueprint.Lib N79_1Rul N79_1RulOrd N79_1RulSty N79_1RulStn
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1Cross (ext value_pt pt_ne pt_value)
open IGBlueprint.Lib.N79_1RulBas (EdgeNear Fine)
open IGBlueprint.Lib.N79_1Pos (turn)

/-- **The moving line has no arc on the held line, on its translate, or on the inner edge.** -/
def ThinStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second, ∀ L, I.lineBefore p h second L →
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, ∃ z ∈ I.gap (held second (I.experiment p h)) second, 0 < z.re ∧ L.run r = pt z

/-- An arc of the second line on the first one is impossible. -/
theorem arc_absurd {k : ℝ} {x y : Passage} {a b : ℂ} {e : Side} (g : Guest k 1 x y a b e) {u v : ℝ} (huv : u < v) (hv : v < 1)
    (h : ∀ w ∈ Icc u v, y.pos w ∈ range x.pos) : False := by
  obtain ⟨r, s, -, -, h2 | h2⟩ := piece_of_range g.fst.line g.snd.line huv h
  · exact g.no_common h2.1 huv hv.le (fun w hw => (mem_near g.fst.line).2 (g.stay (hw.trans_lt hv))) h2.2
  · exact g.no_reversed h2.1 huv hv h2.2

/-- **Thinness for two walls.** `B` runs between `f` and `g`, is not on one of them for a time interval and visits no point of a countable dense set
of the edge. -/
theorem thin_of {B f g : ℝ → ℂ} (hB : Continuous B) (hi : InjOn B (Icc 0 1)) (hf : ProperLine f) (hg : ProperLine g)
    (h1 : ∀ t ∈ Icc (0:ℝ) 1, B t ∉ downSet f) (h2 : ∀ t ∈ Icc (0:ℝ) 1, B t ∉ upSet g)
    (af : ∀ u v, 0 ≤ u → u < v → v < 1 → ¬ ∀ w ∈ Icc u v, B w ∈ range f) (ag : ∀ u v, 0 ≤ u → u < v → v < 1 → ¬ ∀ w ∈ Icc u v, B w ∈ range g)
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (B t).re) (hq : ∀ t ∈ Ioo (0:ℝ) 1, ∀ q : ℚ, B t ≠ (((q : ℝ) : ℝ) : ℂ) * Complex.I)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : ∃ r ∈ Ioo u v, B r ∈ upSet f ∩ downSet g ∧ 0 < (B r).re := by
  -- a closed interval inside an open set of times
  have shrink : ∀ {O : Set ℝ} {r : ℝ}, IsOpen O → r ∈ O → ∃ a b, a < r ∧ r < b ∧ Icc a b ⊆ O := by
    intro O r hO hr
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO r hr
    exact ⟨r - ε/2, r + ε/2, by linarith, by linarith, fun w hw => hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2])⟩
  have cf : IsClosed (range f) := by rw [← isOpen_compl_iff, ← hf.sides.2.2.2.1]; exact hf.sides.1.union hf.sides.2.1
  -- a time off the edge
  obtain ⟨r₀, hr₀, hr₀'⟩ : ∃ r ∈ Ioo u v, 0 < (B r).re := by
    by_contra hno
    push Not at hno
    have e0 : ∀ r ∈ Ioo u v, (B r).re = 0 := fun r hr => le_antisymm (hno r hr) (h0 r ⟨hu.trans hr.1.le, hr.2.le.trans hv⟩)
    obtain ⟨a, ha1, ha2⟩ := exists_between huv
    obtain ⟨b, hb1, hb2⟩ := exists_between ha2
    have hab : (B a).im ≠ (B b).im := fun h => hb1.ne (hi ⟨hu.trans ha1.le, ha2.le.trans hv⟩ ⟨hu.trans (ha1.trans hb1).le, hb2.le.trans hv⟩
      (Complex.ext ((e0 a ⟨ha1, ha2⟩).trans (e0 b ⟨ha1.trans hb1, hb2⟩).symm) h))
    have hc : ContinuousOn (fun t => (B t).im) (uIcc a b) := (Complex.continuous_im.comp hB).continuousOn
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (min_lt_max.2 hab)
    obtain ⟨r, hr, hr'⟩ := intermediate_value_uIcc hc (show (q:ℝ) ∈ uIcc (B a).im (B b).im from ⟨hq1.le, hq2.le⟩)
    rw [uIcc_of_le hb1.le] at hr
    have hr1 : r ∈ Ioo u v := ⟨ha1.trans_le hr.1, hr.2.trans_lt hb2⟩
    refine hq r ⟨hu.trans_lt hr1.1, hr1.2.trans_le hv⟩ q (Complex.ext ?_ ?_)
    · rw [e0 r hr1]; simp
    · have : (B r).im = q := hr'
      rw [this]; simp
  obtain ⟨a, b, ha, hb, hab⟩ := shrink (isOpen_Ioo.inter (isOpen_lt continuous_const (Complex.continuous_re.comp hB)) : IsOpen (Ioo u v ∩ {r | 0 < (B r).re})) ⟨hr₀, hr₀'⟩
  by_contra hno
  push Not at hno
  have hall : ∀ r ∈ Icc a b, B r ∈ range f ∨ B r ∈ range g := fun r hr => by
    obtain ⟨m1, m2⟩ := hab hr
    have m3 : r ∈ Icc (0:ℝ) 1 := ⟨hu.trans m1.1.le, m1.2.le.trans hv⟩
    by_contra hn
    push Not at hn
    refine absurd m2 (not_lt.2 (hno r m1 ⟨?_, ?_⟩))
    · by_contra h; exact hn.1 (N29_5Fin.mem_range_of_notMem hf h (h1 r m3))
    · by_contra h; exact hn.2 (N29_5Fin.mem_range_of_notMem hg (h2 r m3) h)
  have hab1 : a < b := ha.trans hb
  have ma := hab ⟨le_rfl, hab1.le⟩
  have mb := hab ⟨hab1.le, le_rfl⟩
  have ha0 : 0 ≤ a := hu.trans ma.1.1.le
  have hb1 : b < 1 := mb.1.2.trans_le hv
  by_cases h : ∀ w ∈ Icc a b, B w ∈ range f
  · exact af a b ha0 hab1 hb1 h
  push Not at h
  obtain ⟨w, hw, hw'⟩ := h
  obtain ⟨c, d, hc, hd, hcd⟩ := shrink (cf.isOpen_compl.preimage hB) hw'
  have h3 : max a c < min b d := max_lt (lt_min hab1 (hw.1.trans_lt hd)) (lt_min (hc.trans_le hw.2) (hc.trans hd))
  refine ag (max a c) (min b d) (ha0.trans (le_max_left _ _)) h3 ((min_le_left _ _).trans_lt hb1) fun t ht => ?_
  exact (hall t ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩).resolve_left
    (hcd ⟨(le_max_right _ _).trans ht.1, ht.2.trans (min_le_right _ _)⟩)

/-- **`ThinStep` from the local calibration.** -/
theorem thinStep_of_run (hC : CalRun) (hCov : N79_1Cov.CoverHalf) : ThinStep := by
  intro p hp hL I hI hs hm second
  have hM : 0 < I.modulus := hI.2.2.2.1
  set Q : Set ℝ := (range fun x : ℤ × Bool => (if x.2 then I.force else I.driver) + fullTurn * x.1) ∪ range (fun q : ℚ => (q : ℝ)) with hQd
  have hQ : Q.Countable := (countable_range _).union (countable_range _)
  have hd := hp.2.1
  have hr := hp.2.2
  have hs1 : I.driver < I.force := by linarith [hs.1]
  have hs2 : I.force < I.driver + fullTurn := by linarith [hs.2]
  filter_upwards [N79_1RulHld.held_graph hI (hL I hI hs) (receiveStep I hI _), ae_restrict_of_ae (lines_long hI (hL I hI hs)),
    ae_restrict_of_ae (ae_all_iff.2 fun j : ℤ => ae_all_iff.2 fun s : Bool => meet_run hC j s (!s) p hp hL I hI hs),
    ae_restrict_of_ae (N79_1RulBas.ae_fine hp hI), ae_restrict_of_ae (N79_1RulBas.nearEdges_of hCov p hp hL I hI hs),
    ae_restrict_of_ae (ae_all_iff.2 fun s : Bool => N79_1Clo.ae_edges hCov hp hI s), ae_restrict_of_ae (N79_1RulMrk.markStep p hp hL I hI hs),
    ae_restrict_of_ae (ae_all_iff.2 fun s : Bool => line_off hp hI s hQ)]
    with h gA hlong hmeet hfine hnear hedge hmark hoff L hL'
  obtain ⟨n, B, hn, hB, hf, h1, T, hT, e⟩ := hlong second L hL'
  have gB : Strand p I h second B := ⟨hB, _, hn, strand_of hM hB hn hf h1⟩
  obtain ⟨m, -, GB⟩ := gB.2
  set A := held second (I.experiment p h) with hA
  have GA := graph_of hM gA
  obtain ⟨m1, -, m3⟩ := hmark _ _ gA
  have mB : ∀ (i : ℤ) (e : Bool), pt (deck i (value (I.start e))) ∉ B.openTrace := by
    rintro i e ⟨t, ht, e1⟩
    exact hoff second B hB.1 hB.2.2.2.2 t ht _ (Or.inl ⟨(i, e), rfl⟩) (e1.trans (N79_1RulMrk.mark_eq I i e))
  have nB : EdgeNear p I h second B := fun t ht hst N hN =>
    N79_1Clo.near_base hM (hedge second) hB.1 hB.2.1 hB.2.2.2.1 hB.2.2.2.2 ht hst hN
  have hss : (!(!second)) = second := by cases second <;> rfl
  have G := fun (j : ℤ) (e : Side) (a1 : 0 < -e.sign * ((deck j (value (I.start second))).im - (deck 0 (value (I.start (!second)))).im))
      (a2 : 0 < e.sign * ((-turn p second - j * p.r) - -turn p (!second))) =>
    guest_of hI gA gB (fun u hu v hv => by
      have := hmeet j (!second) A B (Or.inl gA) (by rw [hss]; exact Or.inr gB) u hu v hv
      rwa [hss] at this) hfine (hnear _ _ gA) nB m1 mB m3 a1 a2
  have hd0 : ∀ f : ℝ → ℂ, deck 0 ∘ f = f := fun f => funext fun t => deck_zero _
  have cB : Continuous (ext B) := GB.proper.cont
  have iB : InjOn (ext B) (Icc 0 1) := GB.proper.inj.injOn
  have pB : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (ext B t).re := fun t ht => GB.re_nonneg ht.1
  have qB : ∀ t ∈ Ioo (0:ℝ) 1, ∀ q : ℚ, ext B t ≠ (((q : ℝ) : ℝ) : ℂ) * Complex.I := fun t ht q h' =>
    hoff second B hB.1 hB.2.2.2.2 t ht _ (Or.inr ⟨q, rfl⟩) (by rw [← GB.pt_ext ⟨ht.1.le, ht.2.le⟩, h'])
  have pm : ProperLine (deck (-1) ∘ ext A) := N79_1PosLan.translate_proper (a := I.extendedLine A) GA.proper (-1)
  have pp : ProperLine (deck 1 ∘ ext A) := N79_1PosLan.translate_proper (a := I.extendedLine A) GA.proper 1
  -- the complete line
  have key : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, ext B r ∈ I.gap A second ∧ 0 < (ext B r).re := by
    intro u v hu huv hv
    cases second
    · have g1 := G 0 .right (by rw [deck_im, deck_im, start_value, start_value]; simp [Side.sign]; linarith)
        (by simp [Side.sign, turn]; linarith)
      have g2 := G 1 .left (by rw [deck_im, deck_im, start_value, start_value]; simp [Side.sign]; linarith)
        (by simp [Side.sign, turn]; linarith)
      refine thin_of (f := deck (-1) ∘ ext A) (g := ext A) cB iB pm GA.proper (fun t ht => ?_) (fun t ht => ?_)
        (fun a b ha hab hb hw => arc_absurd g2 hab hb fun w hw' => ?_) (fun a b ha hab hb hw => arc_absurd g1 hab hb fun w hw' => ?_) pB qB hu huv hv
      · have k2 := g2.closed ht.2
        change deck 1 (ext B t) ∉ far .left (deck 0 ∘ ext A) at k2
        rw [hd0, show (1:ℤ) = -(-1) by norm_num, far_deck] at k2
        exact k2
      · have k1 := g1.closed ht.2
        change deck 0 (ext B t) ∉ far .right (deck 0 ∘ ext A) at k1
        rw [hd0, deck_zero] at k1
        exact k1
      · obtain ⟨x, hx⟩ := hw w hw'
        have hx : deck (-1) (ext A x) = ext B w := hx
        refine ⟨x, ?_⟩
        show deck 0 (ext A x) = deck 1 (ext B w)
        rw [← hx, deck_deck]; rfl
      · obtain ⟨x, hx⟩ := hw w hw'
        exact ⟨x, congrArg (deck 0) hx⟩
    · have g1 := G 0 .left (by rw [deck_im, deck_im, start_value, start_value]; simp [Side.sign]; linarith)
        (by simp [Side.sign, turn]; linarith)
      have g2 := G (-1) .right (by rw [deck_im, deck_im, start_value, start_value]; simp [Side.sign]; linarith)
        (by simp [Side.sign, turn]; linarith)
      refine thin_of (f := ext A) (g := deck 1 ∘ ext A) cB iB GA.proper pp (fun t ht => ?_) (fun t ht => ?_)
        (fun a b ha hab hb hw => arc_absurd g1 hab hb fun w hw' => ?_) (fun a b ha hab hb hw => arc_absurd g2 hab hb fun w hw' => ?_) pB qB hu huv hv
      · have k1 := g1.closed ht.2
        change deck 0 (ext B t) ∉ far .left (deck 0 ∘ ext A) at k1
        rw [hd0, deck_zero] at k1
        exact k1
      · have k2 := g2.closed ht.2
        change deck (-1) (ext B t) ∉ far .right (deck 0 ∘ ext A) at k2
        rw [hd0, far_deck] at k2
        exact k2
      · obtain ⟨x, hx⟩ := hw w hw'
        exact ⟨x, congrArg (deck 0) hx⟩
      · obtain ⟨x, hx⟩ := hw w hw'
        have hx : deck 1 (ext A x) = ext B w := hx
        refine ⟨x, ?_⟩
        show deck 0 (ext A x) = deck (-1) (ext B w)
        rw [← hx, deck_deck]; rfl
  -- its initial pieces
  intro u v hu huv hv
  have hT0 : 0 < T := lt_of_le_of_ne hT.1 fun h0 => zero_ne_one (hL'.1 (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ Icc (0:ℝ) 1) (⟨zero_le_one, le_rfl⟩ : (1:ℝ) ∈ Icc (0:ℝ) 1) (by
    rw [← e, ← h0, N48_3Fin.part_run B ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, N48_3Fin.part_run B ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
    simp))
  obtain ⟨r, hr, h3, h4⟩ := key (T * u) (T * v) (mul_nonneg hT.1 hu) (mul_lt_mul_of_pos_left huv hT0) (by nlinarith [hT.2])
  have hrT : T * (r / T) = r := mul_div_cancel₀ _ hT0.ne'
  have hr1 : r / T ∈ Ioo u v := ⟨(lt_div_iff₀' hT0).2 hr.1, (div_lt_iff₀' hT0).2 hr.2⟩
  refine ⟨r / T, hr1, _, h3, h4, ?_⟩
  rw [← e, N48_3Fin.part_run B hT ⟨hu.trans hr1.1.le, hr1.2.le.trans hv⟩, hrT]
  exact (GB.pt_ext ⟨(mul_nonneg hT.1 hu).trans hr.1.le, hr.2.le.trans (by nlinarith [hT.2])⟩).symm

theorem thinStep_of_near (h : N79_1RulCal.CalNear) : ThinStep := thinStep_of_run (calRun_of_near h) N79_1Cov.coverHalf

end IGBlueprint.Lib.N79_1RulWtr
