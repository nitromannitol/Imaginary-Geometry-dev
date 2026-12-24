import IGBlueprint.Lib.N11_4SchLeg
import IGBlueprint.Lib.N11_4SdgSt
import IGBlueprint.Lib.N11_4SpfLin
import IGBlueprint.Lib.N11_4CupPart
import IGBlueprint.Lib.N8_4FinTail
import IGBlueprint.Lib.N7_4FinAM
import IGBlueprint.Lib.N8_2ArcTwist

/-! # Node 11.4, the middle of a walk: a cursor runs along the wall to the next mark

`line_eval`: in the chart of a cursor the boundary line beside the wall is the ray from the tip on, and the cumulative weights of the word are the
values of the wall there. `advance`: from the tip `r₀` the connectors lead to the first point `r₁` where the wall is positive. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4Sch

variable {k : ℝ} {t : Side} {w : Wall} {h : HField} {c : Cursor}

/-! ### Pieces of the line -/

theorem line_fp (t : Side) (a b : ℝ) : leg t id a b = linePiece (t.sign * a) (t.sign * b) := N15_8Fin.map_ident _ fun _ => rfl

theorem line_facts (t : Side) (a b : ℝ) : (linePiece (t.sign * a) (t.sign * b)).start = realPt (t.sign * a) ∧
    (linePiece (t.sign * a) (t.sign * b)).finish = realPt (t.sign * b) ∧
    (a ≤ b → (linePiece (t.sign * a) (t.sign * b)).trace = (fun r => realPt (t.sign * r)) '' Icc a b) := by
  have := leg_facts (φ := id) t continuousOn_id a b
  rwa [line_fp] at this

theorem line_simple (t : Side) {a b : ℝ} (hab : a < b) : (linePiece (t.sign * a) (t.sign * b)).Simple :=
  N7_4.linePiece_simple fun e => hab.ne (mul_left_cancel₀ (sign_ne t) e)

theorem line_const (x : ℝ) : linePiece x x = Curve.const (realPt x) := by
  unfold linePiece
  simp only [sub_self, mul_zero, add_zero]
  rfl

theorem line_inj (t : Side) {a b : ℝ} (e : realPt (t.sign * a) = realPt (t.sign * b)) : a = b :=
  mul_left_cancel₀ (sign_ne t) (realPt_inj e)

theorem line_join (t : Side) {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) :
    (linePiece (t.sign * a) (t.sign * b)).join (linePiece (t.sign * b) (t.sign * d)) = linePiece (t.sign * a) (t.sign * d) := by
  obtain ⟨a1, a2, a3⟩ := line_facts t a b
  obtain ⟨b1, b2, b3⟩ := line_facts t b d
  obtain ⟨c1, c2, c3⟩ := line_facts t a d
  rcases hab.eq_or_lt with rfl | hab
  · rw [line_const]
    have := N7_4Fin.const_join_all (linePiece (t.sign * a) (t.sign * d))
    rwa [c1] at this
  rcases hbd.eq_or_lt with rfl | hbd
  · rw [line_const]
    have := N8_4Fin.join_const (linePiece (t.sign * a) (t.sign * b))
    rwa [a2] at this
  have hj := a2.trans b1.symm
  refine N6_4.eq_of_trace (simple_join hj (line_simple t hab) (line_simple t hbd) fun p hp hq => ?_) (line_simple t (hab.trans hbd)) ?_ ?_ ?_
  · rw [a3 hab.le] at hp; rw [b3 hbd.le] at hq
    obtain ⟨r, hr, rfl⟩ := hp
    obtain ⟨r', hr', e⟩ := hq
    have e := line_inj t e
    subst e
    rw [b1, le_antisymm hr.2 hr'.1]
  · rw [trace_join hj, a3 hab.le, b3 hbd.le, c3 (hab.trans hbd).le, ← image_union, Icc_union_Icc_eq_Icc hab.le hbd.le]
  · rw [N42_1Fin.start_join hj, a1, c1]
  · rw [N42_1Fin.finish_join hj, b2, c2]

/-! ### The line in the chart of a cursor -/

/-- The boundary line beside the wall in the chart of a cursor, read by the function `G`. -/
structure Line (t : Side) (w : Wall) (c : Cursor) (G : ℝ → ℝ) : Prop where
  cont : Continuous G
  mono : StrictMonoOn G (Ici 0)
  eq : ∀ r, 0 ≤ r → c.chart (realPt (t.sign * r)) = realPt (t.sign * G r)
  nonneg : 0 ≤ G 0
  onto : ∀ v, G 0 ≤ v → ∃ r, 0 ≤ r ∧ G r = v
  val : ∀ r, 0 ≤ r → c.w.cum t r = w.val (G r) - 2

theorem line_eval (hk : ordinary k) (hS : St k t w h c) : ∃ G, Line t w c G := by
  obtain ⟨g, hg, hm⟩ := hS.trav.real
  have hE := hS.trav.emb
  have ssr : ∀ r : ℝ, t.sign * (t.sign * r) = r := N8_4Fin.ss t
  let G : ℝ → ℝ := fun r => t.sign * (value (c.chart (realPt (t.sign * r)))).re
  have hc : Continuous G := continuous_const.mul (hE.continuous_re.comp (continuous_const.mul continuous_id))
  have e1 : ∀ r, 0 ≤ r → G r = t.sign * g (t.sign * r) := fun r hr => by
    show t.sign * _ = _
    rw [Emb.re_eq (hg _ (by rw [ssr]; exact hr))]
  have e2 : ∀ r, 0 ≤ r → c.chart (realPt (t.sign * r)) = realPt (t.sign * G r) := fun r hr => by
    rw [e1 r hr, ssr]; exact hg _ (by rw [ssr]; exact hr)
  have n0 : 0 ≤ G 0 := by
    by_contra hn
    refine disjoint_left.1 hS.trav.walk.off (finish_mem c.past) ?_
    have e : pt 0 = realPt (t.sign * 0) := by rw [mul_zero]; exact realPt_zero.symm
    rw [hS.trav.tip, e, e2 0 le_rfl]
    refine ⟨_, ?_, rfl⟩
    show 0 < t.opp.sign * (t.sign * G 0)
    rw [N8_4Fin.os]; linarith [not_le.1 hn]
  -- monotone: injective, and the side which is avoided
  have im : StrictMonoOn G (Ici 0) := by
    intro a ha b hb hab
    have ha' : (0 : ℝ) ≤ a := ha
    have hb' : (0 : ℝ) ≤ b := hb
    rw [e1 a ha', e1 b hb']
    have m1 : t.sign * a ∈ {x | 0 ≤ t.sign * x} := by rw [mem_ofPred_eq, ssr]; exact ha'
    have m2 : t.sign * b ∈ {x | 0 ≤ t.sign * x} := by rw [mem_ofPred_eq, ssr]; exact hb'
    cases t
    · have := hm m2 m1 (by simp only [Side.sign]; linarith)
      simp only [Side.sign] at this ⊢; linarith
    · have := hm m1 m2 (by simp only [Side.sign]; linarith)
      simp only [Side.sign] at this ⊢; linarith
  have tend : ∀ v, ∃ r, 0 ≤ r ∧ v ≤ G r := by
    intro v
    by_contra hn
    push Not at hn
    let K : Set Sph := (fun r => realPt (t.sign * r)) '' Icc 0 v
    have hK : IsClosed K := (isCompact_Icc.image (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).isClosed
    have hin : ∀ r, 0 ≤ r → c.chart (realPt (t.sign * r)) ∈ K := fun r hr =>
      ⟨G r, ⟨n0.trans (im.monotoneOn self_mem_Ici hr hr), (hn r hr).le⟩, (e2 r hr).symm⟩
    have hp : Tendsto (fun r : ℝ => realPt (t.sign * r)) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r => realPt_mem _⟩
      have q1 : Tendsto (fun r : ℝ => ((t.sign * r : ℝ) : ℂ)) atTop (Filter.coclosedCompact ℂ) := by
        rw [Filter.coclosedCompact_eq_cocompact]
        refine tendsto_norm_atTop_iff_cobounded.1 ?_ |>.mono_right (by rw [Metric.cobounded_eq_cocompact])
        have q2 : ∀ r : ℝ, ‖((t.sign * r : ℝ) : ℂ)‖ = |r| := fun r => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
          cases t <;> norm_num [Side.sign]
        simp only [q2]
        exact tendsto_abs_atTop_atTop
      exact OnePoint.tendsto_coe_infty.comp q1
    have h1 : c.chart pole ∈ K := hK.mem_of_tendsto ((hE.cont pole N17_2Chart.pole_mem).tendsto.comp hp)
      (Filter.eventually_atTop.2 ⟨0, hin⟩)
    rw [hE.inf] at h1
    obtain ⟨r, -, hr⟩ := h1
    exact OnePoint.coe_ne_infty _ hr
  refine ⟨G, hc, im, e2, n0, fun v hv => ?_, fun r hr => ?_⟩
  · obtain ⟨R, hR, h1⟩ := tend v
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc hR hc.continuousOn ⟨hv, h1⟩
    exact ⟨r, hr.1, e⟩
  · obtain ⟨S, hSf, hS1⟩ := hS.hgt
    have h5 : ((fun r : ℝ => t.sign * r) ⁻¹' (S ∪ spots c.w t)).Finite :=
      (hSf.union (Finset.finite_toSet _)).preimage fun a _ b _ e => mul_left_cancel₀ (sign_ne t) e
    have h6 : Tendsto G (𝓝[>] r) (𝓝[>] (G r)) := tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto r).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz => im hr (hr.trans (le_of_lt hz)) hz⟩
    obtain ⟨z, h1, h2, h3, h4⟩ := (((N8_4Fin.off_finite h5 r).filter_mono nhdsWithin_le_nhds).and ((h6.eventually (val_right w _)).and
      ((cum_right_cont hS.ord t r).and self_mem_nhdsWithin))).exists
    have hrz : r < z := h4
    have hz0 : 0 < z := hr.trans_lt hrz
    have h7 := h1 hrz.ne'
    have hS2 : t.sign * z ∉ S := fun h => h7 (Or.inl h)
    have hS3 : t.sign * z ∉ spots c.w t := fun h => h7 (Or.inr h)
    have gz : ∀ y, 0 < y → 0 < G y := fun y hy => n0.trans_lt (im self_mem_Ici hy.le hy)
    have hnear : near t c.chart (t.sign * z) := by
      have : ∀ᶠ y in 𝓝 (t.sign * z), 0 < t.sign * y := (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds (by
        show 0 < t.sign * (t.sign * z); rw [ssr]; exact hz0))
      refine this.mono fun y hy => ⟨t.sign * G (t.sign * y), ?_, ?_⟩
      · show 0 < t.sign * _
        rw [ssr]; exact gz _ hy
      · have := e2 (t.sign * y) hy.le
        rw [ssr] at this; exact this.symm
    have hno : c.chart (realPt (t.sign * z)) ∉ t.opp.physicalRay := by
      rw [e2 z hz0.le]
      rintro ⟨y, hy, e⟩
      have hy : 0 < t.opp.sign * y := hy
      rw [realPt_inj e, N8_4Fin.os] at hy
      linarith [gz z hz0]
    have h8 := (hS1 _ hS2).2.1 hno
    have h9 : 0 < t.sign * (t.sign * z) := by rw [ssr]; exact hz0
    rw [heights_cum hS.ord t h9 (not_spot hS3), ssr] at h8
    have h10 := mul_left_cancel₀ (mul_ne_zero (sign_ne t) (lam_pos hk.1).ne') h8
    unfold seen at h10
    rw [ite_eq_left hnear, e2 z hz0.le] at h10
    have habs : |(value (realPt (t.sign * G z))).re| = G z := by
      show |((t.sign * G z : ℝ) : ℂ).re| = _
      rw [Complex.ofReal_re, abs_mul, abs_of_pos (gz z hz0)]
      cases t <;> norm_num [Side.sign]
    rw [habs, h2, h3] at h10
    linarith

/-! ### The connectors -/

theorem tip_eq (hS : St k t w h c) {G : ℝ → ℝ} (hG : Line t w c G) {r : ℝ} (hr : c.past.finish = realPt (t.sign * r)) : G 0 = r := by
  rw [hS.trav.tip, ← realPt_zero, show (0 : ℝ) = t.sign * 0 by rw [mul_zero], hG.eq 0 le_rfl] at hr
  exact line_inj t hr

/-- **A cursor can draw exactly where the wall at its tip is positive.** -/
theorem ready_iff (hk : ordinary k) (hS : St k t w h c) {r : ℝ} (hr : c.past.finish = realPt (t.sign * r)) : c.w.ready ↔ 0 < w.val r := by
  obtain ⟨G, hG⟩ := line_eval hk hS
  have e := hG.val 0 le_rfl
  rw [tip_eq hS hG hr] at e
  constructor
  · intro h1; have := N8_1Fin.cum_of_ready h1 t; linarith
  · intro h1; by_contra h2; have := hS.hgt.thr hk hS.ord h2; linarith

/-- One connector: the next mark is not beyond the first point where the wall is positive. -/
theorem conn_once (hk : ordinary k) (hS : St k t w h c) {r₀ r₁ : ℝ} (hr : c.past.finish = realPt (t.sign * r₀)) (h01 : r₀ ≤ r₁)
    (h1 : 0 < w.val r₁) (h0 : w.val r₀ ≤ 0) : c.w.sites t ∩ t.ray ≠ ∅ ∧ ∃ r₂, r₀ ≤ r₂ ∧ r₂ ≤ r₁ ∧
      (c.connect k t).past = c.past.join (linePiece (t.sign * r₀) (t.sign * r₂)) ∧ (c.connect k t).past.finish = realPt (t.sign * r₂) := by
  obtain ⟨G, hG⟩ := line_eval hk hS
  have eG := tip_eq hS hG hr
  obtain ⟨ρ, hρ, eρ⟩ := hG.onto r₁ (eG.trans_le h01)
  have v0 := hG.val 0 le_rfl
  have v1 := hG.val ρ hρ
  rw [eG] at v0; rw [eρ] at v1
  have hm : ∃ m ∈ c.w.atSide t, 0 < t.sign * m.1 ∧ t.sign * m.1 ≤ ρ := by
    by_contra hn
    push Not at hn
    have : c.w.cum t ρ = c.w.cum t 0 := by
      rw [N7_3Fin.cum_eq hS.ord, N7_3Fin.cum_eq hS.ord]
      congr 1
      refine List.map_congr_left fun m hm => ?_
      have h2 := signs hS.ord t m hm
      rcases h2.eq_or_lt with h3 | h3
      · rw [← h3, ite_eq_left hρ, ite_eq_left le_rfl]
      · rw [ite_eq_right (not_le.2 (hn m hm h3)), ite_eq_right (not_le.2 h3)]
    linarith
  obtain ⟨m, m1, m2, m3⟩ := hm
  have ma : m.1 ∈ ahead c.w t := Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨m, m1, rfl⟩), m2⟩
  have hE : c.w.sites t ∩ t.ray ≠ ∅ := (nonempty_iff_ne_empty.1 ⟨m.1, mem_ahead.1 ma⟩)
  obtain ⟨n1, n2⟩ := nextMark_spec hE
  have n3 : 0 < t.sign * nextMark c.w t := (Finset.mem_filter.1 n1).2
  set q := t.sign * nextMark c.w t with hq
  have eq1 : nextMark c.w t = t.sign * q := by rw [hq, N8_4Fin.ss]
  have hqρ : q ≤ ρ := (n2 _ ma).trans m3
  have hcl : (linePiece (t.sign * 0) (t.sign * q)).trace ⊆ closure half := by
    rw [(line_facts t 0 q).2.2 n3.le]; rintro _ ⟨r, -, rfl⟩; exact realPt_mem _
  have hE' := hS.trav.emb
  have hlt : G 0 < G q := hG.mono self_mem_Ici n3.le n3
  have eL : (linePiece 0 (nextMark c.w t)).map c.chart = linePiece (t.sign * r₀) (t.sign * G q) := by
    rw [eq1, show (0 : ℝ) = t.sign * 0 by rw [mul_zero], ← eG]
    obtain ⟨a1, a2, a3⟩ := leg_facts t hE'.cont 0 q
    obtain ⟨b1, b2, b3⟩ := line_facts t (G 0) (G q)
    refine N6_4.eq_of_trace (simple_map (line_simple t n3) hcl hE'.cont hE'.inj) (line_simple t hlt) ?_ ?_ ?_
    · refine (a3 n3.le).trans ?_
      rw [b3 hlt.le]
      ext p; constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨G r, ⟨hG.mono.monotoneOn self_mem_Ici hr.1 hr.1, hG.mono.monotoneOn hr.1 n3.le hr.2⟩, (hG.eq r hr.1).symm⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc n3.le hG.cont.continuousOn hv
        exact ⟨r, hr, hG.eq r hr.1⟩
    · exact a1.trans ((hG.eq 0 le_rfl).trans b1.symm)
    · exact a2.trans ((hG.eq q n3.le).trans b2.symm)
  have eC : (c.connect k t).past = c.past.join (linePiece (t.sign * r₀) (t.sign * G q)) := by
    rw [← eL]; unfold Cursor.connect; simp only [ite_eq_right hE]; rfl
  refine ⟨hE, G q, eG ▸ hlt.le, eρ ▸ hG.mono.monotoneOn n3.le hρ hqρ, eC, ?_⟩
  rw [eC, N42_1Fin.finish_join (hr.trans (line_facts t _ _).1.symm), (line_facts t _ _).2.1]

/-- **The connectors run to the next mark where the wall is positive.** -/
theorem advance (hk : ordinary k) (hw : w.valid) : ∀ (n : ℕ) (c : Cursor), N11_4Sdg.Runs k t w c → (ahead c.w t).card ≤ n → ∀ r₀ r₁ : ℝ,
    c.past.finish = realPt (t.sign * r₀) → r₀ ≤ r₁ → 0 < w.val r₁ → (∀ q, r₀ ≤ q → q < r₁ → w.val q ≤ 0) →
      ∃ c', N11_4Sdg.Runs k t w c' ∧ c'.w.ready ∧ c'.past = c.past.join (linePiece (t.sign * r₀) (t.sign * r₁)) := by
  intro n
  induction n with
  | zero =>
    intro c hc hn r₀ r₁ hr h01 h1 h2
    obtain ⟨h, hS⟩ := N11_4Sdg.runs_st hk hw hc
    rcases lt_or_ge 0 (w.val r₀) with h3 | h3
    · have e : r₀ = r₁ := h01.eq_or_lt.resolve_right fun h4 => absurd (h2 r₀ le_rfl h4) (not_le.2 h3)
      exact ⟨c, hc, (ready_iff hk hS hr).2 h3, by rw [← e, line_const, ← hr, N8_4Fin.join_const]⟩
    · have hE := (conn_once hk hS hr h01 h1 h3).1
      have := Finset.card_pos.2 ⟨_, (nextMark_spec hE).1⟩
      omega
  | succ n ih =>
    intro c hc hn r₀ r₁ hr h01 h1 h2
    obtain ⟨h, hS⟩ := N11_4Sdg.runs_st hk hw hc
    rcases lt_or_ge 0 (w.val r₀) with h3 | h3
    · have e : r₀ = r₁ := h01.eq_or_lt.resolve_right fun h4 => absurd (h2 r₀ le_rfl h4) (not_le.2 h3)
      exact ⟨c, hc, (ready_iff hk hS hr).2 h3, by rw [← e, line_const, ← hr, N8_4Fin.join_const]⟩
    · obtain ⟨hE, r₂, h4, h5, h6, h7⟩ := conn_once hk hS hr h01 h1 h3
      have hnr : ¬c.w.ready := fun h => absurd ((ready_iff hk hS hr).1 h) (not_lt.2 h3)
      have hl : ¬isLast k t c := by unfold isLast; rw [ite_eq_right hnr]; exact hE
      have h8 := (st_step hk hS (fun h => absurd h hnr) hl).2
      have e : c.step k t = c.connect k t := by
        unfold Cursor.step
        rw [hS.run]; simp only [Bool.false_eq_true, ite_false, hnr]
      rw [e] at h8
      obtain ⟨c', a1, a2, a3⟩ := ih _ (.conn c hc hnr hE) (by omega) r₂ r₁ h7 h5 h1 fun q hq => h2 q (h4.trans hq)
      refine ⟨c', a1, a2, ?_⟩
      rw [a3, h6, N8_2Arc.join_assoc (hr.trans (line_facts t _ _).1.symm) ((line_facts t _ _).2.1.trans (line_facts t _ _).1.symm),
        line_join t h4 h5]

end IGBlueprint.Lib.N11_4Shd
