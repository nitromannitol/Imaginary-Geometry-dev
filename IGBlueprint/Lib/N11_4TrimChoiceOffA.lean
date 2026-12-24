import IGBlueprint.Lib.N11_4TrimChoiceConn
import IGBlueprint.Lib.N10_9FinBan

/-! # Node 11.4: `OffA`, the point of the past and the deep point are joined off the gates

The path goes along the part of the past before the crossing, from `p` back towards the end until it is `8 L`
deep, thickened into the half plane, and then inside the half disc of that depth. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval ComplexConjugate

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F

namespace Choice

namespace OffAProof

/-! ### The chart turned to the end -/

theorem dil_dil (a b : ℝ) (z : Sph) : dilation a (dilation b z) = dilation (a * b) z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    change (((a : ℂ) * ((b : ℂ) * w) : ℂ) : Sph) = ((((a * b : ℝ) : ℂ) * w : ℂ) : Sph)
    rw [Complex.ofReal_mul, mul_assoc]

theorem dil_one (z : Sph) : dilation 1 z = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    change ((((1 : ℝ) : ℂ) * w : ℂ) : Sph) = (w : Sph)
    rw [Complex.ofReal_one, one_mul]

theorem dil_exp (a b : ℝ) (z : Sph) :
    dilation (Real.exp a) (dilation (Real.exp b) z) = dilation (Real.exp (a + b)) z := by
  rw [dil_dil, Real.exp_add]

theorem dil_cancel (a b : ℝ) (h : a + b = 0) (z : Sph) :
    dilation (Real.exp a) (dilation (Real.exp b) z) = z := by
  rw [dil_exp, h, Real.exp_zero, dil_one]

theorem dil_inj (a : ℝ) : Function.Injective (dilation (Real.exp a)) := by
  intro x y h
  have := congrArg (dilation (Real.exp (-a))) h
  rwa [dil_cancel _ _ (neg_add_cancel a), dil_cancel _ _ (neg_add_cancel a)] at this

theorem dil_cont (a : ℝ) : Continuous (dilation (Real.exp a)) := N17_2Rev.continuous_dilation (Real.exp_pos _)

theorem exch_coe {w : ℂ} (hw : w ≠ 0) : exchange (w : Sph) = ((-w⁻¹ : ℂ) : Sph) := by
  have h1 : invert (w : Sph) = ((w⁻¹ : ℂ) : Sph) := if_neg hw
  show dilation (-1) (invert (w : Sph)) = _
  rw [h1]
  change (((((-1 : ℝ)) : ℂ) * w⁻¹ : ℂ) : Sph) = _
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]

theorem exch_zero : exchange ((0 : ℂ) : Sph) = OnePoint.infty := by
  have h1 : invert ((0 : ℂ) : Sph) = OnePoint.infty := if_pos rfl
  show dilation (-1) (invert ((0 : ℂ) : Sph)) = _
  rw [h1]
  rfl

theorem exch_infty : exchange (OnePoint.infty : Sph) = ((0 : ℂ) : Sph) := by
  show (((((-1 : ℝ)) : ℂ) * 0 : ℂ) : Sph) = _
  rw [mul_zero]

theorem exch_exch (z : Sph) : exchange (exchange z) = z := by
  induction z using OnePoint.rec with
  | infty => rw [exch_infty, exch_zero]
  | coe w =>
    by_cases hw : w = 0
    · rw [hw, exch_zero, exch_infty]
    · rw [exch_coe hw, exch_coe (neg_ne_zero.2 (inv_ne_zero hw)), inv_neg, inv_inv, neg_neg]

theorem turn_bottom (z : Sph) : End.turn .bottom z = z := by
  unfold End.turn
  rw [if_pos rfl]
  rfl

theorem turn_top (z : Sph) : End.turn .top z = exchange z := by
  unfold End.turn
  rw [if_neg (by decide)]

theorem turn_turn' (e : End) (z : Sph) : e.turn (e.turn z) = z := by
  cases e
  · rw [turn_bottom, turn_bottom]
  · rw [turn_top, turn_top, exch_exch]

theorem turn_cont (e : End) : Continuous e.turn := by
  cases e
  · have : End.turn .bottom = id := funext turn_bottom
    rw [this]
    exact continuous_id
  · have : End.turn .top = exchange := funext turn_top
    rw [this]
    exact N17_2Rev.continuous_exchange

theorem exch_dil (a : ℝ) (z : Sph) :
    exchange (dilation (Real.exp a) z) = dilation (Real.exp (-a)) (exchange z) := by
  have ha : ((Real.exp a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  induction z using OnePoint.rec with
  | infty =>
    have h1 : dilation (Real.exp a) (OnePoint.infty : Sph) = OnePoint.infty := rfl
    rw [h1, exch_infty]
    change _ = ((((Real.exp (-a) : ℝ) : ℂ) * 0 : ℂ) : Sph)
    rw [mul_zero]
  | coe w =>
    change exchange (((Real.exp a : ℂ) * w : ℂ) : Sph) = _
    by_cases hw : w = 0
    · rw [hw, mul_zero, exch_zero]
      rfl
    · rw [exch_coe (mul_ne_zero ha hw), exch_coe hw]
      change _ = ((((Real.exp (-a) : ℝ) : ℂ) * -w⁻¹ : ℂ) : Sph)
      rw [Real.exp_neg, Complex.ofReal_inv, mul_inv, mul_neg]

theorem turn_dil (e : End) (h : ℝ) (z : Sph) :
    e.turn (dilation (Real.exp (e.sign * h)) z) = dilation (Real.exp (-h)) (e.turn z) := by
  cases e
  · rw [turn_bottom, turn_bottom, show End.sign .bottom * h = -h by simp [End.sign]]
  · rw [turn_top, turn_top, show End.sign .top * h = h by simp [End.sign], exch_dil]

theorem coe_mem_half {w : ℂ} : ((w : Sph)) ∈ half ↔ 0 < w.im := by
  constructor
  · rintro ⟨v, hv, e⟩
    have : v = w := OnePoint.coe_injective e
    exact this ▸ hv
  · exact fun h => ⟨w, h, rfl⟩

theorem coe_mem_closure_half {w : ℂ} (h : ((w : Sph)) ∈ closure half) : 0 ≤ w.im := by
  have e : closure H = (fun z : ℂ => (z : Sph)) ⁻¹' closure half :=
    (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image H
  have hw : w ∈ closure H := e ▸ h
  have : closure H ⊆ {z : ℂ | 0 ≤ z.im} :=
    closure_minimal (fun z (hz : 0 < z.im) => le_of_lt hz) (isClosed_le continuous_const Complex.continuous_im)
  exact this hw

theorem turn_mem_half (e : End) {z : Sph} (hz : z ∈ half) : e.turn z ∈ half := by
  cases e
  · rwa [turn_bottom]
  · rw [turn_top]
    obtain ⟨w, hw, rfl⟩ := hz
    have hw' : (0 : ℝ) < w.im := hw
    have w0 : w ≠ 0 := fun h => by rw [h] at hw'; simp at hw'
    change exchange (w : Sph) ∈ half
    rw [exch_coe w0, coe_mem_half, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hw' (Complex.normSq_pos.2 w0)

theorem turn_mem_closure_half (e : End) {z : Sph} (hz : z ∈ closure half) : e.turn z ∈ closure half :=
  map_mem_closure (turn_cont e) hz fun _ h => turn_mem_half e h

theorem dil_mem_closure_half (a : ℝ) {z : Sph} (hz : z ∈ closure half) :
    dilation (Real.exp a) z ∈ closure half := by
  refine map_mem_closure (dil_cont a) hz fun y hy => ?_
  obtain ⟨w, hw, rfl⟩ := hy
  have hw' : (0 : ℝ) < w.im := hw
  change (((Real.exp a : ℂ) * w : ℂ) : Sph) ∈ half
  rw [coe_mem_half, Complex.im_ofReal_mul]
  exact mul_pos (Real.exp_pos _) hw'

/-! ### Depth in the turned chart -/

theorem near_eq (e : End) (d : ℝ) :
    e.near d = e.turn ⁻¹' ((fun w : ℂ => (w : Sph)) '' Metric.ball 0 (Real.exp (-d))) := by
  ext z
  change low (-d) (e.turn z) ↔ e.turn z ∈ (fun w : ℂ => (w : Sph)) '' Metric.ball 0 (Real.exp (-d))
  generalize e.turn z = u
  induction u using OnePoint.rec with
  | infty =>
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact absurd h (OnePoint.infty_ne_coe 0)
      · exact absurd rfl h
    · rintro ⟨w, -, h⟩
      exact absurd h (OnePoint.coe_ne_infty w)
  | coe w =>
    have key : low (-d) (w : Sph) ↔ ‖w‖ < Real.exp (-d) := by
      by_cases hw : w = 0
      · subst hw
        rw [norm_zero]
        exact ⟨fun _ => Real.exp_pos _, fun _ => Or.inl rfl⟩
      have n0 : 0 < ‖w‖ := norm_pos_iff.2 hw
      rw [← Real.log_lt_iff_lt_exp n0]
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact absurd (OnePoint.coe_injective h) hw
        · exact h
      · exact fun h => Or.inr ⟨OnePoint.coe_ne_infty w, h⟩
    rw [key, OnePoint.coe_injective.mem_set_image, mem_ball_zero_iff]

theorem isOpen_near (e : End) (d : ℝ) : IsOpen (e.near d) := by
  rw [near_eq]
  exact ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _ Metric.isOpen_ball).preimage (turn_cont e)

theorem turn_near (e : End) {d : ℝ} {w : ℂ} (hw : ‖w‖ < Real.exp (-d)) : e.turn (w : Sph) ∈ e.near d := by
  rw [near_eq]
  show e.turn (e.turn (w : Sph)) ∈ (fun w : ℂ => (w : Sph)) '' Metric.ball 0 (Real.exp (-d))
  rw [turn_turn']
  exact ⟨w, mem_ball_zero_iff.2 hw, rfl⟩

theorem near_turn {e : End} {d : ℝ} {z : Sph} (hz : z ∈ e.near d) :
    ∃ w : ℂ, e.turn z = (w : Sph) ∧ ‖w‖ < Real.exp (-d) := by
  rw [near_eq] at hz
  obtain ⟨w, hw, h⟩ := hz
  exact ⟨w, h.symm, mem_ball_zero_iff.1 hw⟩

theorem atLevel_turn {e : End} {d : ℝ} {z : Sph} (hz : z ∈ atLevel (e.sign * d)) :
    ∃ w : ℂ, e.turn z = (w : Sph) ∧ ‖w‖ = Real.exp (-d) := by
  obtain ⟨h1, h2⟩ := hz
  induction z using OnePoint.rec with
  | infty => exact absurd (Or.inl rfl) h1
  | coe a =>
    have a0 : a ≠ 0 := fun h => h2 (Or.inl (by rw [h]; rfl))
    have n0 : 0 < ‖a‖ := norm_pos_iff.2 a0
    have lv : Real.log ‖a‖ = e.sign * d := by
      refine le_antisymm (le_of_not_gt fun k => ?_) (le_of_not_gt fun k => ?_)
      · exact h1 (Or.inr ⟨fun h => h2 (Or.inl h), k⟩)
      · exact h2 (Or.inr ⟨OnePoint.coe_ne_infty a, k⟩)
    cases e
    · refine ⟨a, turn_bottom _, ?_⟩
      rw [← Real.exp_log n0, lv]
      simp [End.sign]
    · refine ⟨-a⁻¹, by rw [turn_top, exch_coe a0], ?_⟩
      rw [norm_neg, norm_inv, ← Real.exp_log n0, lv, ← Real.exp_neg]
      simp [End.sign]

/-! ### Tubes -/

theorem follows_mem {T : Tube} (hT : T.valid) {d : Curve} (h : T.follows d) {z : Sph} (hz : z ∈ d.trace) :
    ∃ i, i < T.n ∧ z ∈ T.patch i := by
  obtain ⟨a, ⟨a0, a1, am⟩, hp⟩ := h
  obtain ⟨s, hs, rfl⟩ := hz
  have mono : ∀ j k, j ≤ k → k ≤ T.n → a j ≤ a k := by
    intro j k hjk
    induction hjk with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun hk => (ih (by omega)).trans (am _ (by omega))
  have ex : ∀ m, m ≤ T.n → 0 < m → s ≤ a m → ∃ i, i < m ∧ a i ≤ s ∧ s ≤ a (i + 1) := by
    intro m
    induction m with
    | zero => exact fun _ h => absurd h (lt_irrefl _)
    | succ m ih =>
      intro hm _ hsm
      by_cases hc : a m ≤ s
      · exact ⟨m, m.lt_succ_self, hc, hsm⟩
      have m0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, a0] at hc
          exact absurd hs.1 hc
        · exact h
      obtain ⟨i, hi, h⟩ := ih (by omega) m0 (le_of_lt (not_le.1 hc))
      exact ⟨i, by omega, h⟩
  obtain ⟨i, hi, l, r⟩ := ex T.n le_rfl hT.1 (by rw [a1]; exact hs.2)
  have m0 : a i ∈ I := ⟨a0 ▸ mono 0 i (Nat.zero_le _) hi.le, a1 ▸ mono i T.n hi.le le_rfl⟩
  have m1 : a (i + 1) ∈ I := ⟨a0 ▸ mono 0 (i + 1) (Nat.zero_le _) hi, a1 ▸ mono (i + 1) T.n hi le_rfl⟩
  refine ⟨i, hi, hp i hi ?_⟩
  have tr : (d.part (a i) (a (i + 1))).trace = d.run '' uIcc (a i) (a (i + 1)) :=
    N11_3Fin.seg_trace (N11_3Fin.run_cont d) m0 m1
  rw [tr, uIcc_of_le (l.trans r)]
  exact ⟨s, ⟨l, r⟩, rfl⟩

/-! ### The flanks from their cuts on -/

/-- From its cut on, a flank with a label lies on the central part of the label. -/
theorem beyond_central {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {t : Side} {P : Piece}
    (hP : J.flank κ t = some P) {D H : ℝ} {c : Curve} (hc : FlankAt J D H κ t c) :
    ∃ cp : Curve, closure (c.trace \ (c.cutTo J.e (cutOf J κ t D)).trace) ⊆
        dilation (Real.exp (J.e.sign * (D + P.off))) '' cp.trace ∧
      startIn P.K J.e (20 * J.L) (15 * J.L) cp := by
  have hok := hc.ok
  rw [hP] at hok
  obtain ⟨huses, hstart⟩ := hok
  refine ⟨_, ?_, hstart⟩
  set cp0 : Set Sph := (centralPart P.X J.e (zoomEnd J.e (D + P.off) c)).run '' Icc 0 1 with hcp0
  change _ ⊆ dilation (Real.exp (J.e.sign * (D + P.off))) '' cp0
  set h := D + P.off with hh'
  set a := J.e.outward c with ha
  set z := zoomEnd J.e h c with hz
  set b := J.e.outward z with hb
  set g := dilation (Real.exp (-(J.e.sign * h))) with hg
  set g' := dilation (Real.exp (J.e.sign * h)) with hg'
  have gc : Continuous g := dil_cont _
  have gc' : Continuous g' := dil_cont _
  have inv : ∀ w, g' (g w) = w := fun w => dil_cancel _ _ (add_neg_cancel _) w
  have e : b = a.map g := outward_zoom J.e h c
  have as' : a.Simple := outward_simple hc.simple J.e
  have bt : b.trace = g '' a.trace := e ▸ N30_2Trace.trace_map a gc
  obtain ⟨-, hB, -, -⟩ := flank_facts hJ hP
  obtain ⟨T, sg, cut, -, hv⟩ := N11_3Fin.exists_cut hB b
  have hbc := N11_3Fin.run_cont b
  have hσ : sg ∈ I := ⟨cut.σ_mem.1, cut.σ_mem.2.trans cut.T_mem.2⟩
  have hf : P.X.B.fromV b = N11_3Fin.seg b.run sg 1 := by
    unfold EndBox.fromV
    rw [cut.toV]
    have h := N11_3Fin.seg_after (F := b.run) hbc N11_3Fin.I0 N11_3Fin.I1 hσ
    rw [← N11_3Fin.seg_run b, show (0 : ℝ) + (1 - 0) * sg = sg by ring] at h
    exact h
  have ftr : (centralPart P.X J.e z).trace = b.run '' Icc sg 1 := by
    change (P.X.B.fromV b).trace = _
    rw [hf, N11_3Fin.seg_trace hbc hσ N11_3Fin.I1, uIcc_of_le hσ.2]
  -- the cut of the flank, as a time on the flank
  set Z := cutOf J κ t D with hZ
  have eZ : Z = dilation (Real.exp (J.e.sign * h)) '' P.X.B.v := by
    rw [hZ]
    unfold cutOf
    rw [hP]
    rfl
  set r := a.rev with hr
  have rs : r.Simple := N14_1.simple_rev as'
  set τ := r.firstTime Z with hτ
  have τ01 : τ ∈ I := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have ac := N11_3Fin.run_cont a
  have rseg : r = N11_3Fin.seg a.run 1 0 := by
    rw [hr]
    conv_lhs => rw [N11_3Fin.seg_run a]
    exact N11_3Fin.seg_rev ac N11_3Fin.I0 N11_3Fin.I1
  have cutT : (c.cutTo J.e Z).trace = r.run '' Icc τ 1 := by
    have e1 : c.cutTo J.e Z = (r.part τ 1).rev := by
      show (r.after (r.through Z)).rev = _
      rw [N14_1.after_through_simple rs Z]
    have e2 : (r.part τ 1).trace = r.run '' uIcc τ 1 :=
      N11_3Fin.seg_trace (N11_3Fin.run_cont r) τ01 N11_3Fin.I1
    rw [e1, N14_1.trace_rev_eq, e2, uIcc_of_le τ01.2]
  have fin : (c.cutTo J.e Z).finish = r.run τ := by
    show (r.after (r.through Z)).rev.finish = _
    rw [N14_1.after_through_simple rs Z, rev_finish']
    exact Lib.N1_1J.part_start _ _ _
  have mp := cut_mem hJ hκ hc
  rw [← hZ] at mp
  obtain ⟨sc, hsc, esc⟩ : (c.cutTo J.e Z).finish ∈ a.trace := by rw [ha, outward_trace]; exact mp.2
  have cpc : IsCompact cp0 := isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont _)
  have ecp : cp0 = b.run '' Icc sg 1 := ftr
  refine closure_minimal ?_ (cpc.image gc').isClosed
  rw [ecp]
  rintro y ⟨yc, yn⟩
  set C := r.run '' Icc τ 1 with hC
  have pC : IsPreconnected C := by
    have := isPreconnected_arc r τ01 unitInterval.one_mem
    rwa [uIcc_of_le τ01.2] at this
  have sC : C ⊆ a.trace := by
    rintro _ ⟨q, hq, rfl⟩
    rw [← N14_1.trace_rev_eq a]
    exact ⟨q, ⟨τ01.1.trans hq.1, hq.2⟩, rfl⟩
  have m0 : a.run 0 ∈ C := ⟨1, ⟨τ01.2, le_rfl⟩, rev_finish' a⟩
  have msc : a.run sc ∈ C := ⟨τ, ⟨le_rfl, τ01.2⟩, by rw [esc, fin]⟩
  have arc := sub_min as' pC sC N11_3Fin.I0 hsc m0 msc
  obtain ⟨s, hs, es⟩ : y ∈ a.trace := by rw [ha, outward_trace]; exact yc
  have scs : sc < s := by
    by_contra k
    apply yn
    rw [cutT, ← es]
    exact arc ⟨s, by rw [uIcc_of_le hsc.1]; exact ⟨hs.1, not_lt.1 k⟩, rfl⟩
  obtain ⟨s', hs', es'⟩ : g (a.run s) ∈ b.trace := bt ▸ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  refine ⟨b.run s', ⟨s', ⟨?_, hs'.2⟩, rfl⟩, by rw [es', inv, es]⟩
  rcases cut.σ_mem.1.eq_or_lt with h0 | h0
  · rw [← h0]; exact hs'.1
  have m : b.run sg ∈ b.trace := ⟨sg, hσ, rfl⟩
  rw [bt] at m
  obtain ⟨_, ⟨w, hw, rfl⟩, ew⟩ := m
  have inZ : a.run w ∈ c.trace ∩ Z := by
    refine ⟨by rw [← outward_trace J.e c]; exact ⟨w, hw, rfl⟩, ?_⟩
    rw [eZ]
    refine ⟨b.run sg, hv h0, ?_⟩
    rw [← ew]
    exact inv _
  obtain ⟨q, hq, eq⟩ := cut_last hc.simple J.e hsc esc inZ
  have qw : q = w := as' ⟨hq.1, hq.2.trans hsc.2⟩ hw eq
  have ws : w ≤ s := (qw ▸ hq.2).trans scs.le
  have bs : b.Simple := outward_simple huses.2.1 J.e
  have gi' : Function.Injective g' := dil_inj _
  have back : g' '' b.trace ⊆ a.trace := by
    rw [bt]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [inv]
    exact hq
  have s0 : g' b.start = a.run 0 := by
    have b0 : b.start = g a.start := e ▸ N62_6Fin.start_map' gc.continuousOn
    rw [b0, inv]
    rfl
  exact ord as' bs gc' gi' back N11_3Fin.I0 s0 hw hs hσ hs' hw.1 ws (by rw [← ew, inv]) (by rw [es', inv])

/-! ### The central arcs and the box of a flank miss the tube of the crossed box -/

theorem disj_shift (a t : ℝ) {A B : Set Sph} (h : Disjoint (closure (dilation (Real.exp a) '' A)) B) :
    Disjoint (closure (dilation (Real.exp (t + a)) '' A)) (dilation (Real.exp t) '' B) := by
  have c : closure (dilation (Real.exp t) '' (dilation (Real.exp a) '' A)) =
      dilation (Real.exp t) '' closure (dilation (Real.exp a) '' A) :=
    ((N14_2.dilationHomeo (Real.exp_pos t)).image_closure _).symm
  have e : dilation (Real.exp (t + a)) '' A = dilation (Real.exp t) '' (dilation (Real.exp a) '' A) := by
    rw [image_image]
    exact image_congr fun z _ => (dil_exp t a z).symm
  rw [e, c]
  exact (disjoint_image_iff (dil_inj t)).2 h

theorem tube_flank {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) (hfar : J.FarArc κ) {t : Side}
    {P : Piece} (hP : J.flank κ t = some P) :
    Disjoint (closure (tubeAt J.e (J.box κ).off (J.box κ).X.broad)) (boxAt J.e P.off P.X.B) ∧
      ∀ c ∈ P.K, ∀ k, k + 1 < (J.box κ).X.broad.n →
        Disjoint (closure (patchAt J.e (J.box κ).off (J.box κ).X.broad k)) (movedTo J.e P.off c).trace := by
  have mt : ∀ (c : Curve) (m : ℝ), (movedTo J.e m c).trace = dilation (Real.exp (J.e.sign * m)) '' c.trace :=
    fun c m => N30_2Trace.trace_map c (dil_cont _)
  cases κ with
  | redraw =>
    simp only [Junction.flank] at hP
    split at hP
    · rename_i hw
      cases hP
      refine ⟨(hJ.models.apart J.i J.h J.j J.a J.b hJ.fits t hw).1.left, fun c hc k hk => ?_⟩
      obtain ⟨y, hy, -⟩ := hfar
      have m := (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t hw y hy c hc).2.2.1 k (Nat.zero_le _) hk
      have r := disj_shift _ (J.e.sign * (((max J.a J.b : ℕ) : ℝ) * J.L)) m
      rw [← mul_add, add_sub_cancel] at r
      rw [mt]
      exact r
    · exact absurd hP (by simp)
  | walk s =>
    simp only [Junction.flank] at hP
    split at hP
    · exact absurd hP (by simp)
    · cases hP
      have hw : J.e.wallValue (J.p.wall s) ≠ 0 := hκ
      refine ⟨(hJ.models.apart J.i J.h J.j J.a J.b hJ.fits s hw).1.right.symm, fun c hc k hk => ?_⟩
      obtain ⟨y, hy, -⟩ := hfar
      have m := (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits s hw c hc y hy).2.1 k (Nat.zero_le _) hk
      have r := disj_shift _ (J.e.sign * (((max J.a J.b : ℕ) : ℝ) * J.L)) m
      rw [← mul_add, add_zero, mt, image_image] at r
      rw [mt]
      have e : (fun x => dilation (Real.exp (J.e.sign * (((max J.a J.b : ℕ) : ℝ) * J.L)))
            (dilation (Real.exp (J.e.sign * ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L))) x)) =
          dilation (Real.exp (J.e.sign * ((J.a : ℝ) * J.L))) := by
        funext x
        rw [dil_exp, ← mul_add, add_sub_cancel]
      rw [e] at r
      exact r
  | free => exact absurd hP (by simp [Junction.flank])

/-- No point of the closed half plane in the tube of the crossed box, seen from the height `D`, is on the central
part of a flank. -/
theorem central_miss {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) (hfar : J.FarArc κ) {t : Side}
    {P : Piece} (hP : J.flank κ t = some P) {cp : Curve} (hst : startIn P.K J.e (20 * J.L) (15 * J.L) cp)
    (D : ℝ) {k : ℕ} (hk : k < (J.box κ).X.broad.n) {w : Sph} (hw : w ∈ (J.box κ).X.broad.patch k)
    (hwh : w ∈ closure half) :
    dilation (Real.exp (J.e.sign * (D + (J.box κ).off))) w ∉
      dilation (Real.exp (J.e.sign * (D + P.off))) '' cp.trace := by
  rintro ⟨y, ⟨s, hs, rfl⟩, ey⟩
  have L0 := hJ.pos
  obtain ⟨⟨n, hn, th⟩, -⟩ := box_facts hJ hκ
  have ob := off_bounds hJ κ
  have o0 := ob.1
  have o1 := (ob.2.2 t P hP).1
  set o := (J.box κ).off with ho
  have ew : cp.run s = dilation (Real.exp (J.e.sign * (o - P.off))) w := by
    apply dil_inj (J.e.sign * (D + P.off))
    rw [ey, dil_exp, show J.e.sign * (D + P.off) + J.e.sign * (o - P.off) = J.e.sign * (D + o) by ring]
  have deep : ∀ d, w ∈ J.e.near d → cp.run s ∈ J.e.near (d + (o - P.off)) := fun d h => by
    rw [ew, near_up, add_sub_cancel_right]
    exact h
  obtain ⟨t0, ht0, hK, -, hlate⟩ := hst
  rcases le_or_gt s t0 with hle | hgt
  swap
  · have h4 := deep _ (th.banks k hk ⟨hw, hwh⟩)
    exact hlate s ⟨hgt.le, hs.2⟩ (near_mono J.e (by linarith [o0.1, o1.2]) h4)
  have mem : cp.run s ∈ (cp.part 0 t0).trace := by
    have tr : (cp.part 0 t0).trace = cp.run '' uIcc 0 t0 :=
      N11_3Fin.seg_trace (N11_3Fin.run_cont cp) N11_3Fin.I0 ht0
    rw [tr, uIcc_of_le ht0.1]
    exact ⟨s, ⟨hs.1, hle⟩, rfl⟩
  by_cases hk1 : k + 1 < (J.box κ).X.broad.n
  · refine Set.disjoint_left.1 ((tube_flank hJ hκ hfar hP).2 _ hK k hk1)
      (subset_closure ⟨w, hw, rfl⟩) ?_
    rw [show (movedTo J.e P.off (cp.part 0 t0)).trace =
      dilation (Real.exp (J.e.sign * P.off)) '' (cp.part 0 t0).trace from N30_2Trace.trace_map _ (dil_cont _)]
    refine ⟨_, mem, ?_⟩
    rw [ew, dil_exp, ← mul_add, add_sub_cancel]
  · have kn : k = (J.box κ).X.broad.n - 1 := by omega
    have h7 := deep _ (th.ends.2.2.1 ⟨kn ▸ hw, hwh⟩)
    have h5 : cp.run s ∈ J.e.near (5 * J.L) := by
      refine near_mono J.e ?_ h7
      have : 7 * J.L ≤ (n - 1) * J.L := mul_le_mul_of_nonneg_right (by linarith) L0.le
      linarith [o0.1, o1.2]
    exact Set.disjoint_left.1 (((flank_facts hJ hP).2.2.2 _ hK).1) mem (subset_closure h5)

/-- The central part of a flank, seen from the height `D`, is not `8 L` deep. -/
theorem central_shallow {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (hP : J.flank κ t = some P)
    {cp : Curve} (hst : startIn P.K J.e (20 * J.L) (15 * J.L) cp) (D : ℝ) {z : Sph}
    (hz : z ∈ dilation (Real.exp (J.e.sign * (D + P.off))) '' cp.trace) : z ∉ J.e.near (D + 8 * J.L) := by
  obtain ⟨y, ⟨s, hs, rfl⟩, rfl⟩ := hz
  intro h
  have L0 := hJ.pos
  have o1 := ((off_bounds hJ κ).2.2 t P hP).1
  rw [near_up] at h
  obtain ⟨t0, ht0, hK, -, hlate⟩ := hst
  rcases le_or_gt s t0 with hle | hgt
  swap
  · exact hlate s ⟨hgt.le, hs.2⟩ (near_mono J.e (by linarith [o1.2]) h)
  have mem : cp.run s ∈ (cp.part 0 t0).trace := by
    have tr : (cp.part 0 t0).trace = cp.run '' uIcc 0 t0 :=
      N11_3Fin.seg_trace (N11_3Fin.run_cont cp) N11_3Fin.I0 ht0
    rw [tr, uIcc_of_le ht0.1]
    exact ⟨s, ⟨hs.1, hle⟩, rfl⟩
  exact Set.disjoint_left.1 (((flank_facts hJ hP).2.2.2 _ hK).1) mem
    (subset_closure (near_mono J.e (by linarith [o1.2]) h))

/-- A point of a box of level width `L / 2` is not `L` deep. -/
theorem band_not_near (e : End) {L d : ℝ} (hd : L / 2 ≤ d) {y : Sph} (hy : y ∈ band 0 (L / 2)) :
    y ∉ e.near d := by
  intro h
  have h' := near_mono e hd h
  cases e
  · change low (-(L / 2)) (End.turn .bottom y) at h'
    rw [turn_bottom] at h'
    exact hy.2 (by rwa [zero_sub])
  · exact hy.1 (by rw [zero_add]; exact N10_9Fin.near_top.1 h')

/-! ### The directions of the closing rays -/

theorem arg_value_mem {u : Sph} (hu : u ∈ closure half) : Complex.arg (value u) ∈ Icc (0 : ℝ) π := by
  induction u using OnePoint.rec with
  | infty =>
    have : value (OnePoint.infty : Sph) = 0 := rfl
    rw [this, Complex.arg_zero]
    exact ⟨le_rfl, Real.pi_pos.le⟩
  | coe w => exact ⟨Complex.arg_nonneg_iff.2 (coe_mem_closure_half hu), Complex.arg_le_pi _⟩

theorem dirOf_mem {J : Junction} {κ : Shape} {x₀ : MidChord} (hs : HalfFlanks x₀) (D : ℝ) (t : Side) :
    dirOf J κ x₀ D t ∈ Icc (0 : ℝ) π := by
  unfold dirOf
  split
  · rename_i P _
    refine arg_value_mem (turn_mem_closure_half _ (dil_mem_closure_half _ ?_))
    set c := x₀.c t with hc
    have cs : c.Simple := (hs t).2
    set Z := cutOf J κ t x₀.D₀ with hZ
    set r := (J.e.outward c).rev with hr
    have rs : r.Simple := N14_1.simple_rev (outward_simple cs J.e)
    have e1 : c.cutTo J.e Z = (r.part (r.firstTime Z) 1).rev := by
      show (r.after (r.through Z)).rev = _
      rw [N14_1.after_through_simple rs Z]
    have τ01 : r.firstTime Z ∈ I := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
    have sub : (c.cutTo J.e Z).trace ⊆ c.trace := by
      have e2 : (r.part (r.firstTime Z) 1).trace = r.run '' uIcc (r.firstTime Z) 1 :=
        N11_3Fin.seg_trace (N11_3Fin.run_cont r) τ01 N11_3Fin.I1
      rw [e1, N14_1.trace_rev_eq, e2]
      refine (image_mono (uIcc_subset_Icc τ01 N11_3Fin.I1)).trans ?_
      change r.trace ⊆ c.trace
      rw [hr, N14_1.trace_rev_eq, outward_trace]
    set a := (c.cutTo J.e Z).rev with ha
    set L := extendedLevel J.e (x₀.D₀ + P.off + 10 * J.L) with hL
    have f : (farTail J κ c x₀.D₀ t P).finish = a.run (a.firstTime L) := Lib.N1_1J.part_finish a 0 _
    have m : a.run (a.firstTime L) ∈ a.trace :=
      ⟨_, ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩, rfl⟩
    rw [ha, N14_1.trace_rev_eq] at m
    rw [f]
    exact (hs t).1.2.2 (sub m)
  · split
    · exact ⟨Real.pi_pos.le, le_rfl⟩
    · exact ⟨le_rfl, Real.pi_pos.le⟩

end OffAProof

/-! ### The statement -/

open OffAProof in
theorem offA_joined (κ : Shape) : OffA κ := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St _ _ _ x ok hs hP b p q hp hq
  have hJ := St.ends.ok₀
  have hκ := St.allows₀
  have hfar := St.room₀.1
  have L0 := hJ.pos
  set e := J₀.e with he
  set D := x.D₀ with hD
  set L := J₀.L with hL
  have ob := off_bounds hJ κ
  have o0 := ob.1
  set o := (J₀.box κ).off with ho
  set h := x.height₀ J₀ κ with hh
  have hDo : h = D + o := rfl
  obtain ⟨⟨n, hn, th⟩, -, fbox, fout, barea, bv, tv, -⟩ := box_facts hJ hκ
  have bB : (J₀.box κ).F.box.valid := bv.1
  obtain ⟨-, -, hK, hfol, hext⟩ := ok.front
  set past := x.past J₀ κ with hpastdef
  set V := (J₀.box κ).F.box.toV past with hV
  have Ptr : past.trace = dilation (Real.exp (-(e.sign * h))) '' x.P.trace :=
    N30_2Trace.trace_map _ (dil_cont _)
  have Psimple : past.Simple := map_simple' ok.path_simple (Real.exp_pos _)
  obtain ⟨T, sg, cut, -, -⟩ := N11_3Fin.exists_cut bB past
  have pc := N11_3Fin.run_cont past
  have sgI : sg ∈ I := ⟨cut.σ_mem.1, cut.σ_mem.2.trans cut.T_mem.2⟩
  have Vseg : V = N11_3Fin.seg past.run 0 sg := cut.toV
  have Vtr : V.trace = past.run '' Icc 0 sg := by
    rw [Vseg, N11_3Fin.seg_trace pc N11_3Fin.I0 sgI, uIcc_of_le sgI.1]
  have Vsub : V.trace ⊆ past.trace := Vtr ▸ image_mono (Icc_subset_Icc le_rfl sgI.2)
  have Vfin : V.finish = past.run sg := by
    rw [Vseg]
    exact (N11_3Fin.seg_ends pc N11_3Fin.I0 sgI).2
  have Vc := N11_3Fin.run_cont V
  -- the path: the part of `P` before the crossing
  set π' : ℝ → Sph := fun v => dilation (Real.exp (e.sign * h)) (V.run v) with hπ
  have down : ∀ v, dilation (Real.exp (-(e.sign * h))) (π' v) = V.run v := fun v =>
    dil_cancel _ _ (neg_add_cancel _) _
  have πP : ∀ v ∈ I, π' v ∈ x.P.trace := by
    intro v hv
    have m : V.run v ∈ past.trace := Vsub ⟨v, hv, rfl⟩
    rw [Ptr] at m
    obtain ⟨y, hy, ey⟩ := m
    change dilation _ (V.run v) ∈ _
    rw [← ey, dil_cancel _ _ (add_neg_cancel _)]
    exact hy
  have Vhalf : ∀ v ∈ I, V.run v ∈ closure half := fun v hv => by
    rw [← down v]
    exact dil_mem_closure_half _ (hP (πP v hv))
  have Vfol : (J₀.box κ).X.broad.follows V.rev := fout ▸ hfol
  have πtube : ∀ v ∈ I, ∃ i, i < (J₀.box κ).X.broad.n ∧ V.run v ∈ (J₀.box κ).X.broad.patch i := by
    intro v hv
    refine follows_mem tv Vfol ?_
    rw [N14_1.trace_rev_eq]
    exact ⟨v, hv, rfl⟩
  have πdeep : ∀ v ∈ I, π' v ∈ e.near (h - 4 * L) := by
    intro v hv
    obtain ⟨i, hi, m⟩ := πtube v hv
    change dilation _ (V.run v) ∈ _
    rw [near_up, show h - 4 * L - h = -(4 * L) by ring]
    exact th.banks i hi ⟨m, Vhalf v hv⟩
  -- a deep point of the path
  obtain ⟨v₀, hv₀, w', ew', nw'⟩ : ∃ v₀ ∈ I, ∃ w' : ℂ, e.turn (V.run v₀) = (w' : Sph) ∧
      ‖w'‖ = Real.exp (-(n * L)) := by
    obtain ⟨tm, htm, hat, -⟩ := th.ends.2.2.2 V.rev Vfol
    have m : V.rev.run tm ∈ V.rev.trace := ⟨tm, htm, rfl⟩
    rw [N14_1.trace_rev_eq] at m
    obtain ⟨v₀, hv₀, ev⟩ := m
    exact ⟨v₀, hv₀, atLevel_turn (ev ▸ hat)⟩
  set R := Real.exp (-(D + 8 * L)) with hR
  have nL : 8 * L ≤ n * L := mul_le_mul_of_nonneg_right hn L0.le
  -- the turned path
  set Wp : ℝ → ℂ := fun v => value (e.turn (π' v)) with hWp
  have Wpe : ∀ v ∈ I, ((Wp v : ℂ) : Sph) = e.turn (π' v) := by
    intro v hv
    obtain ⟨w, ew, -⟩ := near_turn (πdeep v hv)
    have : Wp v = w := by
      change value (e.turn (π' v)) = w
      rw [ew]
      rfl
    rw [this, ew]
  have Wim : ∀ v ∈ I, 0 ≤ (Wp v).im := fun v hv =>
    coe_mem_closure_half (by rw [Wpe v hv]; exact turn_mem_closure_half _ (hP (πP v hv)))
  have Wc : ContinuousOn Wp I := by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    refine ContinuousOn.congr ?_ fun v hv => Wpe v hv
    exact (turn_cont e).comp_continuousOn ((dil_cont _).comp_continuousOn Vc)
  have Wv₀ : ‖Wp v₀‖ ≤ R := by
    have e1 : e.turn (π' v₀) = (((Real.exp (-h) : ℂ) * w' : ℂ) : Sph) := by
      change e.turn (dilation (Real.exp (e.sign * h)) (V.run v₀)) = _
      rw [turn_dil, ew']
      rfl
    have e2 : Wp v₀ = (Real.exp (-h) : ℂ) * w' := by
      change value (e.turn (π' v₀)) = _
      rw [e1]
      rfl
    rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, nw', ← Real.exp_add,
      hR, Real.exp_le_exp]
    linarith [o0.1]
  obtain ⟨u, hu, rfl, phalf, hpu⟩ := hp
  change π' u ∈ half at phalf
  have huI : u ∈ I := ⟨hu.1, hu.2.le⟩
  have v₀u : v₀ < u := by
    by_contra k
    have m : π' v₀ ∈ e.near (D + 7 * L) := by
      have := turn_near e (d := D + 7 * L) (w := Wp v₀)
        (lt_of_le_of_lt Wv₀ (Real.exp_lt_exp.2 (by linarith)))
      rwa [Wpe v₀ hv₀, turn_turn'] at this
    exact (hpu v₀ ⟨not_lt.1 k, hv₀.2⟩).2 (subset_closure m)
  -- the pieces of the obstacle
  have sgpos : 0 < sg := by
    refine lt_of_le_of_ne sgI.1 fun k => ?_
    have m : V.run v₀ ∈ V.trace := ⟨v₀, hv₀, rfl⟩
    rw [Vtr, ← k, Icc_self, image_singleton, mem_singleton_iff, k, ← Vfin] at m
    have inB : V.run v₀ ∈ (J₀.box κ).X.B.area := by
      rw [m, ← fbox]
      have := hext.1
      obtain ⟨z, hz, ez⟩ := this
      exact ⟨z, hz.1, ez⟩
    refine band_not_near e (d := L) (by linarith) (barea inB) ?_
    have := turn_near e (d := L) (w := w') (by rw [nw']; exact Real.exp_lt_exp.2 (by linarith))
    rwa [← ew', turn_turn'] at this
  have Vsimple : V.Simple := by
    rw [Vseg]
    exact N4_5B.simple_part Psimple le_rfl sgpos sgI.2
  have boxpt : ∀ z ∈ (J₀.box κ).X.B.area, dilation (Real.exp (e.sign * h)) z ∉ e.near (D + 8 * L) := by
    intro z hz k
    rw [near_up] at k
    exact band_not_near e (by linarith [o0.2]) (barea hz) k
  have rsub : roomStart ⊆ EndBox.frame := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hz
    exact ⟨⟨by linarith, by linarith⟩, h3.trans (by norm_num)⟩
  have rconv : Convex ℝ roomStart := by
    have : roomStart = {z : ℂ | 1 / 2 < z.re} ∩ {z | z.re < 3 / 2} ∩ ({z | -2 ≤ z.im} ∩ {z | z.im ≤ 2}) := by
      ext z
      simp only [roomStart, mem_setOf_eq, mem_inter_iff, abs_le]
      tauto
    rw [this]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
      ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
  -- the crossing
  have crossK : ((x.cross J₀ κ).trace) ⊆ (J₀.box κ).X.B.area := by
    rw [← fbox]
    refine ((bv.2.2.2.2.2.2.2.1 _ hK).2.2.2).trans (image_mono fun z hz => ?_)
    exact hz.1.1
  have crossπ : ∀ v ∈ I, v < 1 → π' v ∉ up J₀ κ x '' (x.cross J₀ κ).trace := by
    rintro v hv v1 ⟨z, hz, ez⟩
    have ez' : z = V.run v := dil_inj _ ez
    have zc : z ∈ past.run '' Icc sg T := by
      have c1 : x.cross J₀ κ = N11_3Fin.seg past.run sg T := cut.cross
      rw [c1, N11_3Fin.seg_trace pc sgI cut.T_mem, uIcc_of_le cut.σ_mem.2] at hz
      exact hz
    have zv : z ∈ past.run '' Icc 0 sg := Vtr ▸ ez' ▸ ⟨v, hv, rfl⟩
    obtain ⟨a, ha, ea⟩ := zv
    obtain ⟨c, hc, ec⟩ := zc
    have ac : a = c := Psimple ⟨ha.1, ha.2.trans sgI.2⟩ ⟨sgI.1.trans hc.1, hc.2.trans cut.T_mem.2⟩
      (ea.trans ec.symm)
    have asg : a = sg := le_antisymm ha.2 (ac ▸ hc.1)
    have : V.run v = V.run 1 := by
      rw [← ez', ← ea, asg, ← Vfin]
      rfl
    exact v1.ne (Vsimple hv N11_3Fin.I1 this)
  -- the flanks
  have flank : ∀ t : Side, ∃ B : Set Sph, IsClosed B ∧ (beyond J₀ κ x t ∩ half ∩ e.near (h - 5 * L) ⊆ B) ∧
      (∀ v ∈ I, π' v ∉ B) ∧ ∀ z ∈ B, z ∉ e.near (D + 8 * L) := by
    intro t
    have fa : FlankAt J₀ D h κ t (x.c t) := flankAt₀ ok hs t
    cases hf : J₀.flank κ t with
    | none =>
      refine ⟨∅, isClosed_empty, ?_, fun _ _ => Set.notMem_empty _, fun z hz => absurd hz (Set.notMem_empty z)⟩
      rintro z ⟨⟨zb, zh⟩, zn⟩
      have zc : z ∈ (x.c t).trace :=
        closure_minimal diff_subset
          (isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont (x.c t))).isClosed zb
      have hok := fa.ok
      rw [hf] at hok
      have zr : z ∈ closure t.physicalRay := hok ⟨zc, near_mono e (by linarith) zn⟩
      have ho : IsOpen (half : Set Sph) :=
        (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)
      obtain ⟨y, yh, yr⟩ := mem_closure_iff.1 zr _ ho zh
      have : ∃ a : ℝ, y = ((a : ℂ) : Sph) := by
        cases t <;> obtain ⟨a, -, ea⟩ := yr <;> exact ⟨a, ea.symm⟩
      obtain ⟨a, rfl⟩ := this
      rw [coe_mem_half, Complex.ofReal_im] at yh
      exact absurd yh (lt_irrefl _)
    | some P =>
      obtain ⟨cp, sub, st⟩ := beyond_central hJ hκ hf fa
      refine ⟨dilation (Real.exp (e.sign * (D + P.off))) '' cp.trace,
        ((isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont cp) : IsCompact cp.trace).image
          (dil_cont _)).isClosed, fun z hz => sub hz.1.1, fun v hv k => ?_,
        fun z hz => central_shallow hJ hf st D hz⟩
      obtain ⟨i, hi, m⟩ := πtube v hv
      exact central_miss hJ hκ hfar hf st D hi m (Vhalf v hv) k
  choose B Bcl Bsub Bπ Bsh using flank
  -- the arms
  have armπ : ∀ (s : Side), ∀ v ∈ I, π' v ∉ b.arm s := by
    intro s v hv k
    obtain ⟨i, hi, m⟩ := πtube v hv
    have mo : dilation (Real.exp (e.sign * o)) (V.run v) ∈ patchAt e o (J₀.box κ).X.broad i := ⟨_, m, rfl⟩
    have back : dilation (Real.exp (-(e.sign * D))) (π' v) = dilation (Real.exp (e.sign * o)) (V.run v) := by
      change dilation _ (dilation _ (V.run v)) = _
      rw [dil_exp, show -(e.sign * D) + e.sign * h = e.sign * o by rw [hDo]; ring]
    rcases k with (k | k) | k
    · obtain ⟨z, ⟨y, hy, rfl⟩, ez⟩ := k
      have ez' : (J₀.box κ).X.B.F y = V.run v := dil_inj _ ez
      have yr : y ∈ roomStart := rconv.segment_subset b.start (b.face s).1 hy
      refine Set.disjoint_left.1 hext.2 (show V.run v ∈ V.trace from ⟨v, hv, rfl⟩) ?_
      rw [← ez', fbox]
      exact ⟨y, ⟨rsub yr, yr.1.le, yr.2.2⟩, rfl⟩
    · obtain ⟨z, ⟨τ, hτ, rfl⟩, ez⟩ := k
      have eg : b.γ s τ = dilation (Real.exp (e.sign * o)) (V.run v) := by
        rw [← back, ← ez, dil_cancel _ _ (neg_add_cancel _)]
      refine Set.disjoint_left.1 (b.block s) ⟨τ, hτ, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_)))))
      rw [eg]
      exact mem_biUnion (x := i) hi (subset_closure mo)
    · simp only [mem_iUnion] at k
      obtain ⟨P, hf, z, ⟨y, hy, rfl⟩, ez⟩ := k
      have tie := b.tie s P hf
      have yr : y ∈ roomStart := rconv.segment_subset tie.1 tie.2.1 hy
      have eg : dilation (Real.exp (e.sign * P.off)) (P.X.B.F y) = dilation (Real.exp (e.sign * o)) (V.run v) := by
        rw [← back, ← ez, dil_exp, show -(e.sign * D) + e.sign * (D + P.off) = e.sign * P.off by ring]
      refine Set.disjoint_left.1 (tube_flank hJ hκ hfar hf).1 (subset_closure (mem_biUnion (x := i) hi mo)) ?_
      rw [← eg]
      exact ⟨_, ⟨y, rsub yr, rfl⟩, rfl⟩
  have armE : ∀ (s : Side), ∀ z ∈ b.arm s, z ∉ e.near (D + 8 * L) := by
    intro s z k kn
    rcases k with (k | k) | k
    · obtain ⟨z', ⟨y, hy, rfl⟩, rfl⟩ := k
      have yr : y ∈ roomStart := rconv.segment_subset b.start (b.face s).1 hy
      exact boxpt _ ⟨y, rsub yr, rfl⟩ kn
    · obtain ⟨z', ⟨τ, hτ, rfl⟩, rfl⟩ := k
      rw [near_up, show D + 8 * L - D = 8 * L by ring] at kn
      exact (b.level s ⟨τ, hτ, rfl⟩).2 (subset_closure kn)
    · simp only [mem_iUnion] at k
      obtain ⟨P, hf, z', ⟨y, hy, rfl⟩, rfl⟩ := k
      have tie := b.tie s P hf
      have yr : y ∈ roomStart := rconv.segment_subset tie.1 tie.2.1 hy
      rw [near_up, show D + 8 * L - (D + P.off) = 8 * L - P.off by ring] at kn
      have o1 := (ob.2.2 s P hf).1
      exact band_not_near e (by linarith [o1.2]) ((flank_facts hJ hf).2.2.1 ⟨y, rsub yr, rfl⟩) kn
  have armcl : ∀ s : Side, IsClosed (b.arm s) := by
    intro s
    have frameF : ∀ (E : EndBox), E.valid → ∀ a c : ℂ, a ∈ roomStart → c ∈ roomStart →
        IsCompact (E.F '' segment ℝ a c) := by
      intro E hE a c ha hc
      have sc : IsCompact (segment ℝ a c) := by
        rw [segment_eq_image_lineMap]
        exact isCompact_Icc.image AffineMap.lineMap_continuous
      exact sc.image_of_continuousOn (hE.1.mono ((rconv.segment_subset ha hc).trans rsub))
    refine ((IsCompact.union ?_ ?_).union ?_).isClosed
    · exact (frameF _ (fbox ▸ bB) _ _ b.start (b.face s).1).image (dil_cont _)
    · refine (isCompact_Icc.image_of_continuousOn ((b.cont s).mono ?_)).image (dil_cont _)
      exact Icc_subset_Icc (b.time s).1.le le_rfl
    · cases hf : J₀.flank κ s with
      | none => simp
      | some P =>
        have tie := b.tie s P hf
        have e1 : (⋃ Q ∈ (some P : Option Piece), dilation (Real.exp (J₀.e.sign * (x.D₀ + Q.off))) ''
              (Q.X.B.F '' segment ℝ (b.ζ s) (b.ξ' s))) =
            dilation (Real.exp (J₀.e.sign * (x.D₀ + P.off))) '' (P.X.B.F '' segment ℝ (b.ζ s) (b.ξ' s)) := by
          simp
        rw [e1]
        exact (frameF _ (flank_facts hJ hf).2.1 _ _ tie.1 tie.2.1).image (dil_cont _)
  -- the obstacle in the half plane
  have fin : Finite Side := Finite.of_surjective (fun i : Bool => if i then Side.left else Side.right)
    (fun s => by cases s; exacts [⟨true, rfl⟩, ⟨false, rfl⟩])
  set K : Set Sph := (e.near (h - 5 * L))ᶜ ∪ (⋃ i, closure (phys (x.key J₀ J₁ κ) i '' withRails)) ∪
    (⋃ t, B t) ∪ up J₀ κ x '' (x.cross J₀ κ).trace ∪ ⋃ s, b.arm s with hKdef
  have Kcl : IsClosed K := by
    refine ((((isOpen_near _ _).isClosed_compl.union (isClosed_iUnion_of_finite fun _ => isClosed_closure)).union
      (isClosed_iUnion_of_finite Bcl)).union ?_).union (isClosed_iUnion_of_finite armcl)
    exact ((isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont _) :
      IsCompact (x.cross J₀ κ).trace).image (dil_cont _)).isClosed
  have free : ∀ z ∈ half, z ∉ K → z ∉ setA J₀ J₁ κ phys x b := by
    intro z zh zK za
    apply zK
    rcases za with ((((za | za) | za) | za) | za) | za
    · exact absurd zh za
    · obtain ⟨t, zt⟩ := mem_iUnion.1 za
      by_cases zn : z ∈ e.near (h - 5 * L)
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, Bsub t ⟨⟨zt, zh⟩, zn⟩⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl zn)))
    · exact Or.inl (Or.inr za)
    · exact Or.inr za
    · exact Or.inl (Or.inl (Or.inl (Or.inr za)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl za)))
  have gates := St.closed x ok hs
  have πK : ∀ v ∈ Icc v₀ u, π' v ∉ K := by
    intro v hv k
    have vI : v ∈ I := ⟨hv₀.1.trans hv.1, hv.2.trans huI.2⟩
    rcases k with (((k | k) | k) | k) | k
    · exact k (near_mono e (by linarith) (πdeep v vI))
    · obtain ⟨i, ki⟩ := mem_iUnion.1 k
      exact Set.disjoint_left.1 (gates i) ki (Or.inr ⟨V.run v, ⟨v, vI, rfl⟩, rfl⟩)
    · obtain ⟨t, kt⟩ := mem_iUnion.1 k
      exact Bπ t v vI kt
    · exact crossπ v vI (lt_of_le_of_lt hv.2 hu.2) k
    · obtain ⟨s, ks⟩ := mem_iUnion.1 k
      exact armπ s v vI ks
  have EK : ∀ z ∈ e.near (D + 8 * L), z ∉ K := by
    intro z zn k
    rcases k with (((k | k) | k) | k) | k
    · exact k (near_mono e (by linarith [o0.2]) zn)
    · obtain ⟨i, ki⟩ := mem_iUnion.1 k
      exact Set.disjoint_left.1 (gates i) ki (Or.inl (Or.inl (subset_closure zn)))
    · obtain ⟨t, kt⟩ := mem_iUnion.1 k
      exact Bsh t z kt zn
    · obtain ⟨y, hy, rfl⟩ := k
      exact boxpt y (crossK hy) zn
    · obtain ⟨s, ks⟩ := mem_iUnion.1 k
      exact armE s z ks zn
  -- thicken the path and add the half disc
  set φ : ℂ → Sph := fun z => e.turn (z : Sph) with hφ
  have φc : Continuous φ := (turn_cont e).comp OnePoint.continuous_coe
  have vsub : Icc v₀ u ⊆ I := Icc_subset_Icc hv₀.1 huI.2
  have Cco : IsCompact (Wp '' Icc v₀ u) := isCompact_Icc.image_of_continuousOn (Wc.mono vsub)
  have Cfree : Wp '' Icc v₀ u ⊆ (φ ⁻¹' K)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ k
    change e.turn ((Wp v : ℂ) : Sph) ∈ K at k
    rw [Wpe v (vsub hv), turn_turn'] at k
    exact πK v hv k
  obtain ⟨δ, δ0, hδ⟩ := Cco.exists_thickening_subset_open (Kcl.preimage φc).isOpen_compl Cfree
  set Hp : Set ℂ := {z | 0 < z.im} with hHp
  have Hconv : Convex ℝ Hp := convex_halfSpace_im_gt 0
  set Bv : ℝ → Set ℂ := fun v => Metric.ball (Wp v) δ ∩ Hp with hBv
  have Bpc : ∀ v, IsPreconnected (Bv v) := fun v => ((convex_ball _ _).inter Hconv).isPreconnected
  set cen : ℝ → ℂ := fun v => Wp v + ((δ / 2 : ℝ) : ℂ) * Complex.I with hcen
  have cmem : ∀ v ∈ Icc v₀ u, cen v ∈ Bv v := by
    intro v hv
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      change ‖Wp v + _ - Wp v‖ < δ
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    · change 0 < (Wp v + ((δ / 2 : ℝ) : ℂ) * Complex.I).im
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      linarith [Wim v (vsub hv)]
  set Tu : Set ℂ := ⋃ v ∈ Icc v₀ u, Bv v with hTu
  have v₀m : v₀ ∈ Icc v₀ u := ⟨le_rfl, v₀u.le⟩
  have um : u ∈ Icc v₀ u := ⟨v₀u.le, le_rfl⟩
  have Tpc : IsPreconnected Tu := by
    have Cc : IsPreconnected (cen '' Icc v₀ u) :=
      isPreconnected_Icc.image _ ((Wc.mono vsub).add continuousOn_const)
    refine isPreconnected_of_forall (cen v₀) fun y hy => ?_
    obtain ⟨v, hv, yv⟩ := mem_iUnion₂.1 hy
    refine ⟨cen '' Icc v₀ u ∪ Bv v, union_subset ?_ (subset_biUnion_of_mem (u := Bv) hv),
      Or.inl ⟨v₀, v₀m, rfl⟩, Or.inr yv,
      Cc.union (cen v) ⟨v, hv, rfl⟩ (cmem v hv) (Bpc v)⟩
    rintro _ ⟨a, ha, rfl⟩
    exact mem_biUnion (x := a) ha (cmem a ha)
  set Ed : Set ℂ := Metric.ball 0 R ∩ Hp with hEd
  have R0 : 0 < R := Real.exp_pos _
  have Epc : IsPreconnected Ed := ((convex_ball _ _).inter Hconv).isPreconnected
  have meet : (Tu ∩ Ed).Nonempty := by
    have cl : Wp v₀ ∈ closure Ed := by
      set f : ℝ → ℂ := fun τ => (1 - τ) • Wp v₀ + τ • (((R / 2 : ℝ) : ℂ) * Complex.I) with hf
      have fc : Continuous f :=
        ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
      have f0 : f 0 = Wp v₀ := by simp [hf]
      have mem : MapsTo f (Ioc 0 1) Ed := by
        intro τ hτ
        have nI : ‖((R / 2 : ℝ) : ℂ) * Complex.I‖ = R / 2 := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff]
          refine lt_of_le_of_lt (norm_add_le _ _) ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hτ.2] : (0 : ℝ) ≤ 1 - τ),
            Real.norm_of_nonneg hτ.1.le, nI]
          have := mul_le_mul_of_nonneg_left Wv₀ (by linarith [hτ.2] : (0 : ℝ) ≤ 1 - τ)
          nlinarith [hτ.1]
        · change 0 < (f τ).im
          rw [hf]
          simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.im_ofReal_mul, Complex.I_im, mul_one]
          have := mul_nonneg (by linarith [hτ.2] : (0 : ℝ) ≤ 1 - τ) (Wim v₀ hv₀)
          have := mul_pos hτ.1 (half_pos R0)
          linarith
      have z : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
        rw [closure_Ioc zero_ne_one]
        exact ⟨le_rfl, zero_le_one⟩
      have := map_mem_closure fc z mem
      rwa [f0] at this
    obtain ⟨z, hz, dz⟩ := Metric.mem_closure_iff.1 cl δ δ0
    refine ⟨z, mem_biUnion (x := v₀) v₀m ⟨?_, hz.2⟩, hz⟩
    rw [Metric.mem_ball, dist_comm]
    exact dz
  set Sc : Set Sph := φ '' (Tu ∪ Ed) with hSc
  have Spc : IsPreconnected Sc := by
    obtain ⟨z, zT, zE⟩ := meet
    exact (Tpc.union z zT zE Epc).image _ φc.continuousOn
  have Ssub : Sc ⊆ (setA J₀ J₁ κ phys x b)ᶜ := by
    rintro _ ⟨z, zz, rfl⟩
    have zH : z ∈ Hp := by
      rcases zz with zz | zz
      · obtain ⟨v, -, zv⟩ := mem_iUnion₂.1 zz
        exact zv.2
      · exact zz.2
    have zh : φ z ∈ half := turn_mem_half e (coe_mem_half.2 zH)
    refine free _ zh ?_
    rcases zz with zz | zz
    · obtain ⟨v, hv, zv⟩ := mem_iUnion₂.1 zz
      exact hδ (Metric.mem_thickening_iff.2 ⟨Wp v, ⟨v, hv, rfl⟩, zv.1⟩)
    · exact EK _ (turn_near e (mem_ball_zero_iff.1 zz.1))
  have pS : π' u ∈ Sc := by
    have e1 : φ (Wp u) = π' u := by
      change e.turn ((Wp u : ℂ) : Sph) = _
      rw [Wpe u huI, turn_turn']
    have im : 0 < (Wp u).im := coe_mem_half.1 (by rw [Wpe u huI]; exact turn_mem_half _ phalf)
    exact ⟨Wp u, Or.inl (mem_biUnion (x := u) um ⟨Metric.mem_ball_self δ0, im⟩), e1⟩
  have qS : q ∈ Sc := by
    obtain ⟨ϱ, θ, hϱ, hθ, hqe, hqn⟩ := hq
    have dl := dirOf_mem (J := J₀) (κ := κ) St.simple D .left
    have dr := dirOf_mem (J := J₀) (κ := κ) St.simple D .right
    have θ0 : 0 < θ := lt_of_le_of_lt (le_min dl.1 dr.1) hθ.1
    have θπ : θ < π := lt_of_lt_of_le hθ.2 (max_le dl.2 dr.2)
    set wq : ℂ := (ϱ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hwq
    have qe : q = φ wq := hqe
    have nq : ‖wq‖ = ϱ := by
      rw [hwq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hϱ.le]
    have imq : 0 < wq.im := by
      rw [hwq, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_pos hϱ (Real.sin_pos_of_pos_of_lt_pi θ0 θπ)
    obtain ⟨w, ew, nw⟩ := near_turn hqn
    have : w = wq := by
      rw [qe] at ew
      change e.turn (e.turn (wq : Sph)) = _ at ew
      rw [turn_turn'] at ew
      exact (OnePoint.coe_injective ew).symm
    rw [this] at nw
    refine ⟨wq, Or.inr ⟨mem_ball_zero_iff.2 ?_, imq⟩, qe.symm⟩
    exact nw.trans_le (Real.exp_le_exp.2 (by linarith))
  exact Spc.subset_connectedComponentIn pS Ssub qS

end Choice

end IGBlueprint.Lib.N11_4
