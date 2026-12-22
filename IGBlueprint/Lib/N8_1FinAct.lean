import IGBlueprint.Lib.N8_1FinCv
import IGBlueprint.Lib.N8_1FinIso
import IGBlueprint.Lib.N1_1Mirror

/-!
# Node 8.1: an active piece keeps the convergence of the states

`cv_act`: the states after the pieces `b j`, dilations of the piece `a` which follow the motion of the
mark where `a` ends, converge to the state after `a`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (Stop Drv loc Emb Trav Walk Fit realPt_mem sign_ne sign_sq sign_opp
  realPt_zero spots pushed atSide_pushed mem_spots signs)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem word_ext {w v : Word} (h : ∀ s, w.atSide s = v.atSide s) : w = v := by
  obtain ⟨l, r⟩ := w
  obtain ⟨l', r'⟩ := v
  have h1 : l = l' := by simpa [Word.atSide, Side.select] using h .left
  have h2 : r = r' := by simpa [Word.atSide, Side.select] using h .right
  rw [h1, h2]

theorem side_cases (s s' : Side) : s' = s ∨ s' = s.opp := by
  cases s <;> cases s' <;> simp [Side.opp]

/-- The factor at a mark of a moved word. -/
theorem fac_mv {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {w : Word} (hw : w.ordered) {s : Side} {z : ℝ}
    (hz : z ∈ spots w s) (hz0 : z ≠ 0) : fac w (mvW T w) (realPt z) * z = T z := by
  obtain ⟨b, hb⟩ := mem_spots.1 hz
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hb
  have h1 : position w s i = z := by
    unfold position
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, e]
    rfl
  have h2 := fac_mul (v := mvW T w) hw (s := s) (i := i) (by rw [h1]; exact hz0) fun j hj => by
    rw [mvW_position h0, mvW_position h0, hj]
  rw [h1, mvW_position h0, h1] at h2
  exact h2.symm

theorem dilation_one (q : Sph) : dilation 1 q = q := by
  rw [N17_2Chart.dilation_eq]
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (((1 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) = pt z
    simp

theorem path_tendsto {c : Curve} (hc : c.trace ⊆ closure half) {d : ℕ → ℝ} (hd0 : ∀ j, 0 < d j)
    (hd : Tendsto d atTop (𝓝 1)) :
    Tendsto (fun j => c.map (dilation (d j))) atTop (𝓝 c) := by
  have h2 : CC (fun j => dilation (d j)) (dilation 1) := by
    simp_rw [N17_2Chart.dilation_eq]
    exact cc_aff hd tendsto_const_nhds one_pos
  have h3 := h2.map (fun j => (N61_1.continuous_dilation (hd0 j).ne').continuousOn)
    (N61_1.continuous_dilation one_ne_zero).continuousOn
    (tendsto_const_nhds (x := c)) (fun _ => hc) hc
  have h4 : c.map (dilation 1) = c := by
    rw [show dilation 1 = id from funext dilation_one]
    exact N1_1.map_id c
  rwa [h4] at h3

/-- **The active piece keeps the convergence.** -/
theorem cv_act {s : Side} {X : ℕ → St} {x : St} (h : Cv s X x)
    (hX : ∀ j, Trav s (ch (X j)) (X j).1) (hx : Trav s (ch x) x.1) (hxo : x.2.1.ordered)
    {a : Stage} (ha : Fit s x.2.1 a) (hl : a.life ≠ ⊤) {b : ℕ → Stage}
    (hb : ∀ j, Fit s (X j).2.1 (b j)) {d : ℕ → ℝ≥0} (hd0 : ∀ j, 0 < d j)
    (hd : Tendsto (fun j => (d j : ℝ)) atTop (𝓝 1)) (hs : ∀ j, Scaled (d j) a (b j))
    (hp : ∀ j, (b j).path = a.path.map (dilation (d j)))
    (hf : ∀ j, (d j : ℝ) = fac x.2.1 (X j).2.1 a.path.finish) :
    Cv s (fun j => actS (X j) (b j)) (actS x a) := by
  obtain ⟨T, hT, hw, y, hy, hy0, hyT⟩ := id h.word
  obtain ⟨xa, Sa, wa, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  have hlb : ∀ j, (b j).life ≠ ⊤ := fun j => by
    rw [(hs j).life]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hl
  have hSb := fun j => (hb j).stop_at (lt_top_iff_ne_top.2 (hlb j))
  choose xb Sb wb _ using hSb
  set w := x.2.1 with hwdef
  set Wa := a.toDrive.realDriver with hWa
  set Za := a.zipChart a.life.toNNReal with hZa
  have hd0' : ∀ j, (0 : ℝ) < d j := fun j => NNReal.coe_pos.2 (hd0 j)
  have hdc : ∀ j, ContinuousOn (dilation (d j)) (closure half) := fun j =>
    (N61_1.continuous_dilation (hd0' j).ne').continuousOn
  -- the landing points
  have hxb : ∀ j, xb j = d j * xa := fun j => by
    have h1 := (Sb j).fin
    rw [hp j, (N7_3Fin.map_facts ha.walk.sub (hdc j)).2.1, Sa.fin] at h1
    refine N7_3Fin.realPt_inj (h1.symm.trans ?_)
    rw [N17_2Chart.dilation_eq]
    show pt _ = pt _
    push_cast
    rw [add_zero]
  have hxbl : Tendsto xb atTop (𝓝 xa) := by
    have := hd.mul_const xa
    rw [one_mul] at this
    exact this.congr fun j => (hxb j).symm
  -- the charts of the pieces
  have hdi : Tendsto (fun j => (d j : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using hd.inv₀ one_ne_zero
  have hZ : CC (fun j => (b j).zipChart (b j).life.toNNReal) Za := by
    have h1 : CC (fun j => dilation (d j)) (dilation 1) := by
      simp_rw [N17_2Chart.dilation_eq]
      exact cc_aff hd tendsto_const_nhds one_pos
    have h2 : CC (fun j => dilation (d j : ℝ)⁻¹) (dilation 1) := by
      simp_rw [N17_2Chart.dilation_eq]
      exact cc_aff hdi tendsto_const_nhds one_pos
    have h3 := h1.comp ((CC.const Sa.cut.chart).comp h2
      (fun j => dilation_mem (inv_pos.2 (hd0' j))) (dilation_mem one_pos))
      (fun j => Sa.emb.maps.comp (dilation_mem (inv_pos.2 (hd0' j))))
      (Sa.emb.maps.comp (dilation_mem one_pos))
    refine h3.congr (.of_forall fun j => scale (hd0 j) (hs j) Sa (Sb j)) fun p _ => ?_
    simp only [Function.comp_apply, dilation_one]
  have hea := ch_bk (comp_cont (ch_cont x) Sa.emb) (arcOf x a.path) (a.reword w a.life.toNNReal)
  have heb := fun j => ch_bk (comp_cont (ch_cont (X j)) (Sb j).emb) (arcOf (X j) (b j).path)
    ((b j).reword (X j).2.1 (b j).life.toNNReal)
  -- the images of the marks
  let P : Side → ℝ → ℝ := fun σ z => loc σ Wa a.life.toNNReal z
  let Q : ℕ → Side → ℝ → ℝ := fun j σ z => loc σ (b j).toDrive.realDriver (b j).life.toNNReal (T j z)
  have hoT : ∀ {z : ℝ}, 0 ≤ s.opp.sign * z → ∀ᶠ j in atTop, 0 ≤ s.opp.sign * T j z := fun {z} hz =>
    hT.2.mono fun j hj => (sign_mv0 hj _ z).2 hz
  have limO : ∀ z, 0 ≤ s.opp.sign * z → Tendsto (fun j => Q j s.opp z) atTop (𝓝 (P s.opp z)) := by
    intro z hz
    refine tendsto_realPt (hZ.inv Sa.emb.inj (fun j => realPt_mem _) (realPt_mem _) ?_)
    rw [back_opp Sa hz]
    refine ((continuous_realPt.tendsto z).comp (hT.1 z)).congr' ?_
    filter_upwards [hoT hz] with j hj
    exact (back_opp (Sb j) hj).symm
  have zeroS : ∀ z ∈ spots w s, s.sign * z ≤ s.sign * xa →
      P s z = 0 ∧ ∀ᶠ j in atTop, Q j s z = 0 := by
    intro z hzs hz
    refine ⟨(Sa.lnd.iff z).2 hz, ?_⟩
    have hle : ∀ᶠ j in atTop, s.sign * T j z ≤ s.sign * xb j := by
      rcases hz.eq_or_lt with e | hz
      · have e' : z = xa := mul_left_cancel₀ (sign_ne s) e
        have hz0 : z ≠ 0 := by
          rintro rfl
          have := Sa.lnd.pos
          rw [← e'] at this
          simp at this
        filter_upwards [hw, hT.2] with j h1 h2
        have h3 := hf j
        rw [Sa.fin, h1, ← e'] at h3
        rw [hxb j, h3, ← e', fac_mv h2 hxo hzs hz0]
      · exact (((hT.1 z).const_mul s.sign).eventually_lt (hxbl.const_mul s.sign) hz).mono
          fun j hj => hj.le
    exact hle.mono fun j hj => ((Sb j).lnd.iff _).2 hj
  have limS : ∀ z ∈ spots w s, Tendsto (fun j => Q j s z) atTop (𝓝 (P s z)) := by
    intro z hzs
    rcases le_or_gt (s.sign * z) (s.sign * xa) with hz | hz
    · obtain ⟨h1, h2⟩ := zeroS z hzs hz
      rw [h1]
      exact tendsto_const_nhds.congr' (h2.mono fun j hj => hj.symm)
    · refine tendsto_realPt (hZ.inv Sa.emb.inj (fun j => realPt_mem _) (realPt_mem _) ?_)
      rw [back_side Sa hz.le]
      refine ((continuous_realPt.tendsto z).comp (hT.1 z)).congr' ?_
      filter_upwards [(hxbl.const_mul s.sign).eventually_lt ((hT.1 z).const_mul s.sign) hz] with j hj
      exact (back_side (Sb j) hj.le).symm
  have zeroS' : ∀ z ∈ spots w s, P s z = 0 → s.sign * z ≤ s.sign * xa := fun z _ hz =>
    (Sa.lnd.iff z).1 hz
  have oppW : ∀ z ∈ insert y (spots w s.opp), 0 ≤ s.opp.sign * z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hy
    · obtain ⟨m, hm⟩ := mem_spots.1 hz
      exact signs hxo s.opp _ hm
  -- the motion of the images
  let ι := Option ((spots w s : Finset ℝ) ⊕ (insert y (spots w s.opp) : Finset ℝ))
  let p : ι → ℝ := fun i => i.elim 0 (Sum.elim (fun z => P s z) fun z => P s.opp z)
  let q : ℕ → ι → ℝ := fun j i => i.elim 0 (Sum.elim (fun z => Q j s z) fun z => Q j s.opp z)
  have hzero : ∀ i, p i = 0 → ∀ᶠ j in atTop, q j i = 0 := by
    rintro (_ | z | z) hi
    · exact .of_forall fun j => rfl
    · exact (zeroS z z.2 (zeroS' z z.2 hi)).2
    · exact absurd hi (opp_ne Sa (oppW z z.2))
  have hcross : ∀ (z : (spots w s : Finset ℝ)) (z' : (insert y (spots w s.opp) : Finset ℝ)),
      P s z ≠ P s.opp z' := by
    intro z z' e
    have h1 := opp_ne Sa (oppW z' z'.2)
    have h2 : s.sign * xa < s.sign * z := by
      by_contra hn
      exact h1 (e.symm.trans (zeroS z z.2 (not_lt.1 hn)).1)
    have h3 := back_side Sa h2.le
    have h4 := back_opp Sa (oppW z' z'.2)
    rw [show loc s Wa a.life.toNNReal (z : ℝ) = loc s.opp Wa a.life.toNNReal z' from e, h4] at h3
    have h5 : (z : ℝ) = z' := (N7_3Fin.realPt_inj h3).symm
    have h6 := oppW z' z'.2
    rw [← h5, sign_opp] at h6
    linarith [Sa.lnd.pos]
  obtain ⟨T', hT', hTq⟩ := exists_iso (p := p) (q := q) (by
    rintro (_ | z | z)
    · exact tendsto_const_nhds
    · exact limS z z.2
    · exact limO z (oppW z z.2)) (by
    have key : ∀ i i', p i = p i' → p i ≠ 0 → i = i' := by
      rintro (_ | z | z) (_ | z' | z') e hne
      · rfl
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact absurd e hne
      · have h1 : s.sign * xa < s.sign * z := by
          by_contra hn
          exact hne (zeroS z z.2 (not_lt.1 hn)).1
        have h2 : s.sign * xa < s.sign * z' := by
          by_contra hn
          exact hne (e.trans (zeroS z' z'.2 (not_lt.1 hn)).1)
        have h3 := back_side Sa h1.le
        have h4 := back_side Sa h2.le
        rw [show loc s Wa a.life.toNNReal (z : ℝ) = loc s Wa a.life.toNNReal z' from e, h4] at h3
        rw [Subtype.ext (N7_3Fin.realPt_inj h3)]
      · exact absurd e (hcross z z')
      · exact absurd e hne
      · exact absurd e.symm (hcross z' z)
      · have h3 := back_opp Sa (oppW z z.2)
        have h4 := back_opp Sa (oppW z' z'.2)
        rw [show loc s.opp Wa a.life.toNNReal (z : ℝ) = loc s.opp Wa a.life.toNNReal z' from e,
          h4] at h3
        rw [Subtype.ext (N7_3Fin.realPt_inj h3)]
    intro i i' e
    by_cases h0 : p i = 0
    · filter_upwards [hzero i h0, hzero i' (e ▸ h0)] with j h1 h2
      rw [h1, h2]
    · rw [key i i' e h0]
      exact .of_forall fun j => rfl)
  have hPy : 0 ≤ s.opp.sign * P s.opp y := by
    by_contra hn
    have hn' : 0 < s.sign * P s.opp y := by
      rw [sign_opp, neg_mul, not_le] at hn
      linarith
    obtain ⟨z, h1, -, -, h4⟩ := Sa.side_val hn'
    have h5 := N7_3Fin.realPt_inj ((back_opp Sa hy).symm.trans h4)
    rw [h5, sign_opp] at hy
    linarith [Sa.lnd.pos]
  refine ⟨?_, ?_, T', ⟨hT', hTq.mono fun j hj => hj none⟩, ?_, P s.opp y, hPy, ?_, ?_⟩
  · have h1 := path_tendsto ha.walk.sub hd0' hd
    exact arcOf_tendsto h hX hx (h1.congr fun j => (hp j).symm) (fun j => (hb j).walk) ha.walk
  · exact (h.chart.comp hZ (fun j => (Sb j).emb.maps) Sa.emb.maps).congr (.of_forall heb) hea
  · filter_upwards [hw, hTq] with j h1 h2
    show (b j).reword (X j).2.1 _ = mvW (T' j) (a.reword w _)
    rw [wa, wb j, h1]
    refine word_ext fun σ => ?_
    rw [mvW_atSide, mvM, atSide_pushed, atSide_pushed, mvW_atSide, mvM, List.map_map, List.map_map]
    refine List.map_congr_left fun m hm => ?_
    show (Q j σ m.1, m.2) = (T' j (P σ m.1), m.2)
    have hms : m.1 ∈ spots w σ := mem_spots.2 ⟨m.2, hm⟩
    rcases side_cases s σ with rfl | rfl
    · rw [show T' j (P σ m.1) = Q j σ m.1 from h2 (some (Sum.inl ⟨m.1, hms⟩))]
    · rw [show T' j (P s.opp m.1) = Q j s.opp m.1 from
        h2 (some (Sum.inr ⟨m.1, Finset.mem_insert_of_mem hms⟩))]
  · rw [show ch (actS x a) (realPt (P s.opp y)) = _ from hea (realPt_mem _)]
    show ch x (Za (realPt _)) = _
    rw [back_opp Sa hy, hy0]
  · filter_upwards [hTq, hyT, hoT hy] with j h1 h2 h3
    rw [show T' j (P s.opp y) = Q j s.opp y from
      h1 (some (Sum.inr ⟨y, Finset.mem_insert_self _ _⟩))]
    rw [show ch (actS (X j) (b j)) (realPt (Q j s.opp y)) = _ from heb j (realPt_mem _)]
    show ch (X j) ((b j).zipChart _ (realPt _)) = _
    rw [back_opp (Sb j) h3, h2]

end IGBlueprint.Lib.N8_1Fin
