import IGBlueprint.Lib.N7_4FinQ
import IGBlueprint.Lib.N8_2FinJn
import IGBlueprint.Lib.N8_2FinCong

/-!
# Node 7.4: a pass seen through a chart

`pre P g x` is the state `x` seen through the chart `g`, with the path `P` in front of it.
`VV_pre`: its value is the value of `x` for the payoff read through `g` after `P`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst Fit Emb Trav imgB_eq realPt_mem lst)
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N8_1Fin (Inv actS conS outS arcOf sit nxt rdr val Reg AeFit bk fill_bk bk_congr imgB ch
  ch_cont)

variable {Z : Type} [MeasurableSpace Z] {k : ℝ} {s : Side} {P : Curve} {g : SphereMap}

theorem mark_breaks {w : Word} {σ : Side} {m : ℝ × ℝ} (h : m ∈ w.atSide σ) : m.1 ∈ (w.breaks : Set ℝ) := by
  refine Finset.mem_coe.2 (Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨m, ?_, rfl⟩)))
  cases σ
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

theorem opp_sgn (s : Side) : s.opp.sign = -s.sign := N7_3Fin.sign_opp s

/-- What is used of a state: its chart follows its arc, and on the opposite side the partial sums are not
below those of a flow line. -/
structure Inw (k : ℝ) (s : Side) (x : Cst) : Prop where
  trav : Trav s (ch x) x.1
  rel : N8_2Fin.Rel k s x.2.1 x.2.1

theorem Inw.ord {x : Cst} (h : Inw k s x) : x.2.1.ordered := h.rel.ord

theorem Inw.of_inv (hk : ordinary k) {u : Wall} {x : Cst} (h : Inv k s u x) : Inw k s x :=
  ⟨h.trav, N8_2Fin.Rel.refl h.ord fun _ hr => h.hgt.cum_opp hk h.ord hr⟩

theorem inw_fit (hk : ordinary k) {x : Cst} (hx : Inw k s x) (hr : x.2.1.ready) :
    ∀ᵐ c ∂chordal k x.2.1, (rdr k x.2.1 c).path = c ∧ N7_3Fin.Facts x.2.1 (rdr k x.2.1 c) ∧
      Fit s x.2.1 (rdr k x.2.1 c) := by
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec hk hr
  have h4 := N8_1Fin.aeFit hk s x.2.1 hr hx.rel.opp
  rw [← h2] at h4
  filter_upwards [h3, ae_of_ae_map h1.aemeasurable h4] with c h5 h6 using ⟨h5.1, h5.2, h6⟩

theorem inw_act (hk : ordinary k) {x : Cst} (hx : Inw k s x) {a : Stage} (ha : Fit s x.2.1 a)
    (hl : a.life ≠ ⊤) : Inw k s (actS x a) := by
  obtain ⟨xa, Sa, wa, ho⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  have he := N8_1Fin.ch_bk (N8_1Fin.comp_cont (ch_cont x) Sa.emb) (arcOf x a.path)
    (a.reword x.2.1 a.life.toNNReal)
  refine ⟨N8_1Fin.trav_congr (hx.trav.comp Sa.trav ha.simple) he, ?_⟩
  have o1 := ho hx.ord
  show N8_2Fin.Rel k s (a.reword x.2.1 a.life.toNNReal) (a.reword x.2.1 a.life.toNNReal)
  rw [wa] at o1 ⊢
  exact hx.rel.act hk Sa.drv Sa.lnd o1 o1

theorem inw_con (hk : ordinary k) {x : Cst} (hx : Inw k s x) (hr : ¬ x.2.1.ready) (hE : sit s x.2.1 ≠ ∅) :
    0 < s.sign * nxt s x.2.1 ∧ Inw k s (conS k s x) := by
  obtain ⟨h1, h2⟩ := N7_3Fin.nextMark_spec hE
  have hpos : 0 < s.sign * nxt s x.2.1 := (Finset.mem_filter.1 h1).2
  obtain ⟨h3, h4, -⟩ := N7_3Fin.trav_translate hpos
  have he := N8_1Fin.ch_bk (N8_1Fin.comp_cont (ch_cont x) h3.emb) (arcOf x (linePiece 0 (nxt s x.2.1)))
    (x.2.1.atNewRoot k (nxt s x.2.1))
  refine ⟨hpos, N8_1Fin.trav_congr (hx.trav.comp h3 h4) he, N8_2Fin.Rel.refl (N5_2.word_ordered _ _ _ _) ?_⟩
  have hlow := hx.rel.low hk hr
  set w := x.2.1 with hw
  set n := nxt s w with hn
  have ho : w.ordered := hx.ord
  have hlam := lam_pos hk.1
  have hav : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  -- the partial sums before the next site
  have hcum : ∀ r, 0 ≤ r → r < s.sign * n → w.cum s r = w.cum s 0 := fun r h0 hrn => by
    rw [N14_1.cum_list', N14_1.cum_list']
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have h5 := N8_2Fin.mark_side ho hp
    have h6 : |p.1| = s.sign * p.1 := N8_2Fin.abs_of_side h5
    rcases h5.eq_or_lt with h7 | h7
    · rw [h6, ← h7, ite_eq_left h0, ite_eq_left le_rfl]
    · have h8 := h2 p.1 (N7_3Fin.mem_ahead.2 ⟨⟨p.2, hp⟩, h7⟩)
      rw [h6, ite_eq_right (not_le.2 (hrn.trans_le h8)), ite_eq_right (not_le.2 h7)]
  intro r hr0
  have hval : (⟨w.heights k, w.breaks⟩ : Steps).valid := N7_3Fin.breaks_valid w k
  have hword : w.atNewRoot k n = wdOf k (w.heights k) n := wdOf_eq hval k n
  show avoid k ≤ (w.atNewRoot k n).cum s.opp r
  rw [hword]
  refine cum_ge hk.1 ⟨_, hval⟩ hr0 ?_
  have hss : s.sign * s.sign = 1 := N7_3Fin.sign_sq s
  have hy : ∀ z : ℝ, s.sign * (s.opp.sign * z + n) = s.sign * n - z := fun z => by
    rw [opp_sgn]; linear_combination (-z) * hss
  have hne : ∀ᶠ z in 𝓝[>] r, z ≠ s.sign * n := by
    rcases eq_or_ne r (s.sign * n) with h5 | h5
    · filter_upwards [self_mem_nhdsWithin] with z hz h6
      exact absurd (h6.trans h5.symm) (ne_of_gt hz)
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h5)
  filter_upwards [hne, sgn_fin s.opp n r w.breaks.finite_toSet, self_mem_nhdsWithin] with z hz hzb hzr
  have hz0 : 0 < z := lt_of_le_of_lt hr0 hzr
  rcases lt_or_gt_of_ne hz with h5 | h5
  · have h6 : 0 < s.sign * (s.opp.sign * z + n) := by rw [hy]; linarith
    rw [N7_3Fin.heights_cum ho s h6 fun m hm h9 => hzb (h9 ▸ mark_breaks hm), hy, hcum _ (by linarith) (by linarith), opp_sgn]
    nlinarith [mul_nonneg hlam.le (show (0 : ℝ) ≤ -2 - w.cum s 0 by linarith)]
  · have h6 : 0 < s.opp.sign * (s.opp.sign * z + n) := by
      have := hy z
      rw [opp_sgn] at this ⊢
      nlinarith
    rw [N7_3Fin.heights_cum ho s.opp h6 fun m hm h9 => hzb (h9 ▸ mark_breaks hm)]
    have h7 := hx.rel.opp (s.opp.sign * (s.opp.sign * z + n)) h6.le
    have h8 : s.opp.sign * s.opp.sign = 1 := N7_3Fin.sign_sq s.opp
    calc lam k * (1 + avoid k) ≤ lam k * (1 + w.cum s.opp (s.opp.sign * (s.opp.sign * z + n))) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam.le
      _ = _ := by rw [← mul_assoc, ← mul_assoc, h8, one_mul]

/-- The state `x` seen through `g`, after the path `P`. -/
def pre (P : Curve) (g : SphereMap) (x : Cst) : Cst := (P.join (x.1.map g), x.2.1, bk (g ∘ ch x))

/-- The payoff read through `g` after `P`. -/
def pull (P : Curve) (g : SphereMap) (F : Z × Curve → ℝ≥0∞) (p : Z × Curve) : ℝ≥0∞ :=
  F (p.1, P.join (imgB (bk g, p.2)))

theorem measurable_pull {F : Z × Curve → ℝ≥0∞} (hF : Measurable F) : Measurable (pull P g F) :=
  hF.comp (measurable_fst.prodMk (CurveMeas.measurable_join.comp
    (measurable_const.prodMk (N8_1Fin.measurable_imgB.comp (measurable_const.prodMk measurable_snd)))))

theorem imgB_bk (hg : ContinuousOn g (closure half)) {d : Curve} (hd : d.trace ⊆ closure half) :
    imgB (bk g, d) = d.map g :=
  (imgB_eq hd).trans (N17_2Chart.map_congr hd (fill_bk hg))

/-- The arc after a piece `c`. -/
theorem arcOf_pre (hg : ContinuousOn g (closure half)) (hP : P.finish = g (pt 0)) {x : Cst}
    (hx : Inw k s x) {c : Curve} (hc : c.trace ⊆ closure half) (h0 : c.start = pt 0) :
    (arcOf x c).trace ⊆ closure half ∧ arcOf (pre P g x) c = P.join ((arcOf x c).map g) := by
  have hcl : IsCompact (closure half) := isClosed_closure.isCompact
  have hE := hx.trav.emb
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts hc hE.cont
  have hd : (c.map (ch x)).trace ⊆ closure half := by
    rw [m3]; rintro _ ⟨p, hp, rfl⟩; exact hE.maps (hc hp)
  have hj : x.1.finish = (c.map (ch x)).start := by rw [m1, h0]; exact hx.trav.tip
  have hA : arcOf x c = x.1.join (c.map (ch x)) := rfl
  have hs := hx.trav.walk.sub
  refine ⟨?_, ?_⟩
  · rw [hA, N7_3Fin.trace_join hj]
    exact union_subset hs hd
  · obtain ⟨n1, n2, -⟩ := N7_3Fin.map_facts hs hg
    obtain ⟨p1, -, -⟩ := N7_3Fin.map_facts hd hg
    have hq : c.map (fillChart (bk (g ∘ ch x))) = (c.map (ch x)).map g := by
      rw [N17_2Chart.map_map hcl hcl hc hE.cont hE.maps hg]
      exact N17_2Chart.map_congr hc (fill_bk (hg.comp hE.cont hE.maps))
    show (P.join (x.1.map g)).join (c.map (fillChart (bk (g ∘ ch x)))) = _
    rw [hq, hA, N8_2Fin.map_join' hj hs hd hg]
    refine N8_2Fin.join_assoc' ?_ ?_
    · rw [n1, hx.trav.walk.start, hP]
    · rw [n2, p1, hj]

theorem chart_pre (hg : ContinuousOn g (closure half)) {x : Cst} (hx : Inw k s x) {θ : SphereMap} (hθ : Emb θ) :
    bk (fillChart (pre P g x).2.2 ∘ θ) = bk (g ∘ fillChart (bk (ch x ∘ θ))) := by
  refine bk_congr fun p hp => ?_
  have h1 := fill_bk (hg.comp hx.trav.emb.cont hx.trav.emb.maps) (hθ.maps hp)
  have h2 := fill_bk (hx.trav.emb.cont.comp hθ.cont hθ.maps) hp
  show fillChart (bk (g ∘ ch x)) (θ p) = g (fillChart (bk (ch x ∘ θ)) p)
  rw [h1, h2]
  rfl

theorem alongRay_start (s : Side) : (alongRay s).start = pt 0 := (N7_3Fin.last_alongRay s).walk.start

theorem line_facts (s : Side) (w : Word) : (linePiece 0 (nxt s w)).trace ⊆ closure half ∧
    (linePiece 0 (nxt s w)).start = pt 0 := by
  refine ⟨N8_1Fin.line_sub s w, ?_⟩
  rw [N7_3Fin.linePiece_eq, N4_3Rep.start_ofRaw]
  show realPt (((0 : unitInterval) : ℝ) * nxt s w) = pt 0
  simp [realPt]

omit [MeasurableSpace Z] in
theorem VV_stop (hk : ordinary k) (F : Z × Curve → ℝ≥0∞) (n : ℕ) (z : Z) {x : Cst} (ho : x.2.1.ordered)
    (hr : ¬ x.2.1.ready) {E : Set ℝ} (hE : sit s x.2.1 = E) :
    VV k s F (n + 1) (z, x) = if E = ∅ then F (z, arcOf x (alongRay s)) else VV k s F n (z, conS k s x) := by
  subst hE
  rw [VV_wait hk n ho hr]
  unfold pay
  by_cases hE : sit s x.2.1 = ∅
  · rw [ite_eq_left (show (x, (default : Stage)) ∈ lst s from Or.inr ⟨hr, hE⟩), ite_eq_left hE]
    refine congrArg (fun c => F (z, c)) ?_
    show x.1.join (imgB (x.2.2, N7_3Fin.pce s (x, default))) = _
    rw [show N7_3Fin.pce s (x, (default : Stage)) = alongRay s from (ite_eq_right hr).trans (ite_eq_left hE),
      imgB_eq (N8_1Fin.along_sub s)]
    rfl
  · have h3 : (x, (default : Stage)) ∉ lst s := by
      rintro (h | h)
      · exact hr h.1
      · exact hE h.2
    rw [ite_eq_right h3, ite_eq_right hE]
    refine congrArg (fun y => VV k s F n (z, y)) ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show x.1.join (imgB (x.2.2, N7_3Fin.pce s (x, default))) = _
      rw [show N7_3Fin.pce s (x, (default : Stage)) = linePiece 0 (nxt s x.2.1) from
        (ite_eq_right hr).trans (ite_eq_right hE), imgB_eq (N8_1Fin.line_sub s x.2.1)]
      rfl
    · exact ite_eq_right hr
    · show bk (fillChart x.2.2 ∘ fillChart (N7_3Fin.zet s (x, default))) = _
      rw [show N7_3Fin.zet s (x, (default : Stage)) = bk (translate ((nxt s x.2.1 : ℝ) : ℂ)) from
        ite_eq_right hr]
      refine bk_congr fun p hp => ?_
      show fillChart x.2.2 (fillChart _ p) = fillChart x.2.2 _
      rw [fill_bk (N5_2.continuous_translate _).continuousOn hp]

omit [MeasurableSpace Z] in
theorem pay_pre (hg : ContinuousOn g (closure half)) (hP : P.finish = g (pt 0)) (F : Z × Curve → ℝ≥0∞) (z : Z)
    {x : Cst} (hx : Inw k s x) {c : Curve} (hc : c.trace ⊆ closure half) (h0 : c.start = pt 0) :
    F (z, arcOf (pre P g x) c) = pull P g F (z, arcOf x c) := by
  obtain ⟨h1, h2⟩ := arcOf_pre hg hP hx hc h0
  show _ = F (z, P.join (imgB (bk g, arcOf x c)))
  rw [h2, imgB_bk hg h1]

/-- **The value of a state seen through a chart.** -/
theorem VV_pre (hk : ordinary k) {F : Z × Curve → ℝ≥0∞} (hF : Measurable F)
    (hg : ContinuousOn g (closure half)) (hP : P.finish = g (pt 0)) (n : ℕ) (z : Z) {x : Cst}
    (hx : Inw k s x) : VV k s F n (z, pre P g x) = VV k s (pull P g F) n (z, x) := by
  have hF' : Measurable (pull P g F) := measurable_pull hF
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases hr : x.2.1.ready
    · rw [(VV_ready (x := pre P g x) hk hF n hr).2, (VV_ready hk hF' n hr).2]
      show ∫⁻ c, _ ∂chordal k x.2.1 = _
      refine lintegral_congr_ae ?_
      have h0 : ∀ᵐ c ∂chordal k x.2.1, rdr k x.2.1 c ∈ Reg := by
        have h1 := N8_1Fin.ae_reg hk hr
        rw [← (N8_1Fin.rdr_spec hk hr).2.1] at h1
        exact ae_of_ae_map (N8_1Fin.rdr_spec hk hr).1.aemeasurable h1
      filter_upwards [inw_fit hk hx hr, h0] with c hc hR
      have hf : Fit s x.2.1 (rdr k x.2.1 c) := hc.2.2
      show pay k s F (VV k s F n) ((z, pre P g x), rdr k x.2.1 c) =
        pay k s (pull P g F) (VV k s (pull P g F) n) ((z, x), rdr k x.2.1 c)
      rw [pay_out (x := pre P g x) hr hR hf.walk.sub, pay_out hr hR hf.walk.sub]
      unfold outS
      split_ifs with hl
      · exact pay_pre hg hP F z hx hf.walk.sub hf.walk.start
      · obtain ⟨xa, Sa, -, -⟩ := hf.stop_at (lt_top_iff_ne_top.2 hl)
        have hi := inw_act hk hx hf hl
        have he : actS (pre P g x) (rdr k x.2.1 c) = pre P g (actS x (rdr k x.2.1 c)) :=
          Prod.ext (arcOf_pre hg hP hx hf.walk.sub hf.walk.start).2 (Prod.ext rfl (chart_pre hg hx Sa.emb))
        rw [he]
        exact ih hi
    · have hv : ∀ {G : Z × Curve → ℝ≥0∞} (hG : Measurable G) {y : Cst} (_ : y.2.1 = x.2.1),
          VV k s G (n + 1) (z, y) = if sit s x.2.1 = ∅ then G (z, arcOf y (alongRay s)) else
            VV k s G n (z, conS k s y) := fun {G} hG {y} hy =>
        VV_stop hk G n z (by rw [hy]; exact hx.ord) (by rw [hy]; exact hr) (by rw [hy])
      rw [hv hF (y := pre P g x) rfl, hv hF' rfl]
      split_ifs with hE
      · exact pay_pre hg hP F z hx (N8_1Fin.along_sub s) (alongRay_start s)
      · obtain ⟨hpos, hi⟩ := inw_con hk hx hr hE
        obtain ⟨h1, -, -⟩ := N7_3Fin.trav_translate hpos
        obtain ⟨l1, l2⟩ := line_facts s x.2.1
        have he : conS k s (pre P g x) = pre P g (conS k s x) :=
          Prod.ext (arcOf_pre hg hP hx l1 l2).2 (Prod.ext rfl (chart_pre hg hx h1.emb))
        rw [he]
        exact ih hi

end IGBlueprint.Lib.N7_4Fin
