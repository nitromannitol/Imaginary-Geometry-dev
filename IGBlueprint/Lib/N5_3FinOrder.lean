import IGBlueprint.Lib.N5_3FinShore

/-! A curve pasted on one side of a chord visits the points common to the two curves in the
same order as the chord. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region

variable {σ : Side} {c y : Curve} {p : Pocket}

theorem good_pasted (h : Pasted c y σ) : Good y := ⟨h.2.1,h.1⟩

/-- Time of a point on the second curve. -/
abbrev clk (y : Curve) (z : Sph) : ℝ := y.firstTime {z}

theorem clk_run (hy : Good y) {v : ℝ} (hv : v ∈ unitInterval) : clk y (y.run v) = v := by
  obtain ⟨h1,h2⟩ := N17_2Step.firstTime_spec (N9_8.run_mem_trace y v)
  exact hy.1 h1 hv h2

theorem entry_eq (hp : p.ofChord c) : p.entry = c.run p.first := hp.2.2.2.2.1.1.2.1
theorem exit_eq (hp : p.ofChord c) : p.exit = c.run p.last := hp.2.2.2.2.1.1.2.2

theorem contact_mem (h : Pasted c y σ) {t : ℝ} (ht : t ∈ contacts σ c) : c.run t ∈ y.trace := by
  rcases shore_cases ht.2 with e|⟨x,hx,e⟩
  · rw [e,← h.1.2.1]; exact N9_8.run_mem_trace y 1
  by_cases h0 : x = 0
  · rw [e,h0,show realPt 0 = pt 0 by simp [realPt],← h.1.1]; exact N9_8.run_mem_trace y 0
  · refine h.2.2.1 _ ⟨N9_8.run_mem_trace c t,?_⟩
    rw [e]
    refine N9_8.mem_physicalRay.2 (lt_of_le_of_ne hx fun he => h0 ?_)
    exact (mul_eq_zero.1 he.symm).resolve_left (by cases σ <;> norm_num [Side.sign])

theorem contact_clk (h : Pasted c y σ) {t : ℝ} (ht : t ∈ contacts σ c) :
    clk y (c.run t) ∈ contacts σ y := by
  obtain ⟨h1,h2⟩ := N17_2Step.firstTime_spec (contact_mem h ht)
  exact ⟨h1,by change y.run _ ∈ shore σ; rw [h2]; exact ht.2⟩

theorem clk_mono (hc : Good c) (h : Pasted c y σ) {s t : ℝ} (hs : s ∈ contacts σ c)
    (ht : t ∈ contacts σ c) (hst : s ≤ t) : clk y (c.run s) ≤ clk y (c.run t) := by
  have h' := contact_order (σ := σ) (good_pasted h)
  rw [← h'.le_iff_le (contact_clk h hs) (contact_clk h ht)]
  change N3_2.heightOf (y.run _) ≤ N3_2.heightOf (y.run _)
  rw [(N17_2Step.firstTime_spec (contact_mem h hs)).2,(N17_2Step.firstTime_spec (contact_mem h ht)).2]
  exact (contact_order hc).monotoneOn hs ht hst

theorem between_trace (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ) :
    (y.between p.entry p.exit).trace = y.run '' Icc (clk y p.entry) (clk y p.exit) := by
  obtain ⟨⟨h1,h2,h3⟩,-⟩ := h.2.2.2.1 p hp hs
  exact N15_1.trace_part y (N17_2Step.firstTime_spec h1).1.1 h3 (N17_2Step.firstTime_spec h2).1.2

/-- A visit off the shore belongs to one of the pasted pieces. -/
theorem visit (h : Pasted c y σ) {v : ℝ} (hv : v ∈ unitInterval) (hn : v ∉ contacts σ y) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = σ ∧ v ∈ Icc (clk y p.entry) (clk y p.exit) := by
  have hy := good_pasted h
  obtain ⟨a,ha,b,hb,hvab,hd⟩ := gap_ends hy hv hn
  have hK : IsClosed (y.run '' (Icc 0 1 \ Ioo a b)) :=
    ((isCompact_Icc.diff isOpen_Ioo).image (N17_2Window.continuous_run y)).isClosed
  have hnK : y.run v ∈ (y.run '' (Icc 0 1 \ Ioo a b))ᶜ := by
    rintro ⟨u,hu,he⟩
    exact hu.2 (hy.1 hu.1 hv he ▸ hvab)
  obtain ⟨z,hzK,hz⟩ := mem_closure_iff.1 (h.2.2.2.2.2 (N9_8.run_mem_trace y v)) _ hK.isOpen_compl hnK
  obtain ⟨p,⟨hp,hs⟩,hzp⟩ := mem_iUnion₂.1 hz
  rw [between_trace h hp hs] at hzp
  obtain ⟨u,hu,rfl⟩ := hzp
  obtain ⟨hf,hl⟩ := left_contacts hp hs
  have h1 := contact_clk h hf
  have h2 := contact_clk h hl
  rw [← entry_eq hp] at h1
  rw [← exit_eq hp] at h2
  have huab : u ∈ Ioo a b := by
    by_contra hn
    exact hzK ⟨u,⟨⟨h1.1.1.trans hu.1,hu.2.trans h2.1.2⟩,hn⟩,rfl⟩
  have hd' := disjoint_left.1 hd
  refine ⟨p,hp,hs,?_,?_⟩
  · exact (le_of_not_gt fun h' => hd' ⟨h',hu.1.trans_lt huab.2⟩ h1).trans hvab.1.le
  · exact hvab.2.le.trans (le_of_not_gt fun h' => hd' ⟨huab.1.trans_le hu.2,h'⟩ h2)

theorem same_marks (hc : Good c) {q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c)
    (hd : p.dom = q.dom) : p.entry = q.entry ∧ p.exit = q.exit :=
  same_ends hp hq hc.1 (congrArg onSphere hd)

/-- A common point strictly inside a pocket interval is visited during that pasted piece. -/
theorem visit_pocket (hc : Good c) (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    {t v : ℝ} (ht : t ∈ Ioo p.first p.last) (hv : v ∈ unitInterval) (he : c.run t = y.run v) :
    v ∈ Icc (clk y p.entry) (clk y p.exit) := by
  have ht' : t ∈ unitInterval := ⟨hp.1.trans ht.1.le,ht.2.le.trans hp.2.2.1⟩
  have hnc := disjoint_left.1 (gap_left hc hp hs) ht
  have hn : v ∉ contacts σ y := fun hm => hnc ⟨ht',by
    change c.run t ∈ shore σ; rw [he]; exact hm.2⟩
  obtain ⟨q,hq,hqs,hvq⟩ := visit h hv hn
  have hm : c.run t ∈ closure (onSphere q.dom) := by
    refine (h.2.2.2.1 q hq hqs).2 ?_
    rw [between_trace h hq hqs,he]
    exact mem_image_of_mem _ hvq
  have htq := (run_mem hq hc.1 ht').1 hm
  obtain ⟨hf,hl⟩ := left_contacts hq hqs
  have htq' : t ∈ Ioo q.first q.last := ⟨lt_of_le_of_ne htq.1 fun e => hnc (e ▸ hf),
    lt_of_le_of_ne htq.2 fun e => hnc (e ▸ hl)⟩
  obtain ⟨e1,e2⟩ := same_marks hc hp hq (dom_of_overlap hc hp hs hq hqs ht htq')
  rwa [e1,e2]

/-- Position of a point of the holder arc on the opposite ray of the chart. -/
theorem arc_real (hc : Good c) (hp : p.ofChord c) {t : ℝ} (ht : t ∈ Ioo p.first p.last) :
    ∃ x ∈ p.side.opp.ray, p.chart (realPt x) = c.run t ∧
      arcPos p c ((t-p.first)/(p.last-p.first)) = toRound (realPt x) ∧
      (t-p.first)/(p.last-p.first) ∈ Ioo (0:ℝ) 1 := by
  have h := sub_pos.2 hp.2.1
  have hu : (t-p.first)/(p.last-p.first) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.2 ht.1) h,(div_lt_one h).2 (sub_lt_sub_right ht.2 _)⟩
  have ht' : arcTime p ((t-p.first)/(p.last-p.first)) = t := by unfold arcTime; field_simp; ring
  obtain ⟨x,hx,he⟩ := arc_open hc hp hu
  refine ⟨x,hx,?_,he,hu⟩
  have := chart_arcPos hc hp (Ioo_subset_Icc_self hu)
  rw [he,ht',roundChart,ofRound_toRound (N9_8.realPt_mem_closure_half x),roundRun] at this
  refine injOn_toRound ?_ (run_mem_half hc t) this
  have hcl := closure_mono ((dom_in hp).trans sdiff_subset)
  exact hcl (N6_6Branch.closed_image hp ▸ mem_image_of_mem _ (N9_8.realPt_mem_closure_half x))

theorem arc_real_lt (hc : Good c) (hp : p.ofChord c) {s t a b : ℝ} (hs : s ∈ Ioo p.first p.last)
    (ht : t ∈ Ioo p.first p.last) (hst : s < t) (ha : a ∈ p.side.opp.ray) (hb : b ∈ p.side.opp.ray)
    (ea : p.chart (realPt a) = c.run s) (eb : p.chart (realPt b) = c.run t) : |a| < |b| := by
  have hh := N9_8.realPt_mem_closure_half
  obtain ⟨a',_,ea',ra,ua⟩ := arc_real hc hp hs
  obtain ⟨b',_,eb',rb,ub⟩ := arc_real hc hp ht
  have e1 : a = a' := N4_5D.realPt_inj (chart_inj hp (hh a) (hh a') (ea.trans ea'.symm))
  have e2 : b = b' := N4_5D.realPt_inj (chart_inj hp (hh b) (hh b') (eb.trans eb'.symm))
  subst e1 e2
  have hm := arcPos_mono hc hp (Ioo_subset_Icc_self ua) (Ioo_subset_Icc_self ub)
    (div_lt_div_of_pos_right (sub_lt_sub_right hst _) (sub_pos.2 hp.2.1))
  simp only [ra,rb] at hm
  rcases lt_trichotomy |a| |b| with h|h|h
  · exact h
  · rw [abs_inj (σ := p.side.opp) (le_of_lt ha) (le_of_lt hb) h] at hm
    exact (lt_irrefl _ hm).elim
  · exact (hm.not_gt (real_re_lt h)).elim

theorem branch_good (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ) : Good (p.branch y) := by
  obtain ⟨h1,h2,h3,h4,-⟩ := N6_6Branch.branch_geometry hp h.2.1 (h.2.2.2.1 p hp hs)
  exact ⟨h1,h2,h3,h4⟩

/-- Order inside one pocket. -/
theorem order_pocket (hc : Good c) (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    {t₁ t₂ v₁ v₂ : ℝ} (ht₁ : t₁ ∈ Ioo p.first p.last) (ht₂ : t₂ ∈ Ioo p.first p.last)
    (hv₁ : v₁ ∈ unitInterval) (hv₂ : v₂ ∈ unitInterval) (e₁ : c.run t₁ = y.run v₁)
    (e₂ : c.run t₂ = y.run v₂) (hlt : t₁ < t₂) : v₁ < v₂ := by
  have hy := good_pasted h
  obtain ⟨⟨h1,h2,hle⟩,hsub⟩ := h.2.2.2.1 p hp hs
  have m₁ := visit_pocket hc h hp hs ht₁ hv₁ e₁
  have m₂ := visit_pocket hc h hp hs ht₂ hv₂ e₂
  obtain ⟨i1,r1⟩ := N17_2Step.firstTime_spec h1
  obtain ⟨i2,r2⟩ := N17_2Step.firstTime_spec h2
  have hb := branch_good h hp hs
  obtain ⟨a₁,ha₁,ea₁,-⟩ := arc_real hc hp ht₁
  obtain ⟨a₂,ha₂,ea₂,-⟩ := arc_real hc hp ht₂
  have hab := arc_real_lt hc hp ht₁ ht₂ hlt ha₁ ha₂ ea₁ ea₂
  set A := clk y p.entry
  set B := clk y p.exit
  have hAB : A < B := by
    refine hle.lt_of_ne fun e => ?_
    have h3 : p.entry = p.exit := by rw [← r1,← r2]; exact congrArg y.run e
    have := chart_inj hp (by simpa [realPt] using N9_8.realPt_mem_closure_half 0)
      N17_2Chart.pole_mem h3
    exact OnePoint.coe_ne_infty _ this
  have hsub' : (y.between p.entry p.exit).trace ⊆ closure (onSphere p.dom) := hsub
  have htr : ∀ u : unitInterval, N4_5B.partP y A B u ∈ closure (onSphere p.dom) := fun u => by
    refine hsub' ?_
    rw [between_trace h hp hs]
    refine ⟨A+(B-A)*u,⟨?_,?_⟩,rfl⟩ <;> nlinarith [u.2.1,u.2.2]
  have hbr : p.branch y = Curve.ofRaw (N17_2Chart.comp (InverseOn p.chart (closure half))
      (N4_5B.partP y A B) (N6_6Branch.inverse_continuous hp) htr) := by
    unfold Pocket.branch Curve.between
    rw [N4_5B.part_eq]
    exact N17_2Chart.map_ofRaw isClosed_closure.isCompact htr (N6_6Branch.inverse_continuous hp)
  set r := N17_2Chart.comp (InverseOn p.chart (closure half))
      (N4_5B.partP y A B) (N6_6Branch.inverse_continuous hp) htr with hr
  have hri : Function.Injective r := by
    intro s t hst
    refine N4_5B.partP_inj hy.1 i1.1 hAB i2.2 ?_
    have hst' : InverseOn p.chart (closure half) (N4_5B.partP y A B s) =
      InverseOn p.chart (closure half) (N4_5B.partP y A B t) := hst
    rw [← (inverse_mem hp (htr s)).2,hst',(inverse_mem hp (htr t)).2]
  have key {v a : ℝ} (hv : v ∈ Icc A B) (he : p.chart (realPt a) = y.run v) :
      ∃ s : unitInterval, A+(B-A)*s = v ∧ (p.branch y).run (N4_3Rep.Phi r s) = realPt a := by
    have hd := sub_pos.2 hAB
    refine ⟨⟨(v-A)/(B-A),div_nonneg (sub_nonneg.2 hv.1) hd.le,
      (div_le_one hd).2 (sub_le_sub_right hv.2 _)⟩,by field_simp; ring,?_⟩
    rw [hbr,N4_5B.run_Phi hri]
    change InverseOn p.chart (closure half) (y.run (A+(B-A)*((v-A)/(B-A)))) = _
    rw [show A+(B-A)*((v-A)/(B-A)) = v by field_simp; ring,← he]
    exact N6_6Branch.inverse_at hp (N9_8.realPt_mem_closure_half a)
  obtain ⟨s₁,q₁,w₁⟩ := key m₁ (ea₁.trans e₁)
  obtain ⟨s₂,q₂,w₂⟩ := key m₂ (ea₂.trans e₂)
  have hrec := N6_6Rec.rec_of_simple hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have hlt' := N4_5D.times_lt hb.1 hb.2.1 hb.2.2.1 hrec (N4_3Rep.Phi r s₁).2 (N4_3Rep.Phi r s₂).2
    w₁ w₂ hab (same_sign (σ := p.side.opp) (le_of_lt ha₁) (le_of_lt ha₂))
  have hs' : s₁ < s₂ := by
    by_contra hn
    exact hlt'.not_ge (N4_3Rep.Phi_mono r (not_lt.1 hn))
  rw [← q₁,← q₂]
  have : (s₁:ℝ) < s₂ := hs'
  linarith [mul_lt_mul_of_pos_left this (sub_pos.2 hAB)]

/-- **Common order.** -/
theorem common_order (hc : Good c) (h : Pasted c y σ) {t₁ t₂ v₁ v₂ : ℝ}
    (ht₁ : t₁ ∈ unitInterval) (ht₂ : t₂ ∈ unitInterval) (hv₁ : v₁ ∈ unitInterval)
    (hv₂ : v₂ ∈ unitInterval) (e₁ : c.run t₁ = y.run v₁) (e₂ : c.run t₂ = y.run v₂)
    (hlt : t₁ < t₂) : v₁ < v₂ := by
  have hy := good_pasted h
  refine lt_of_le_of_ne ?_ fun e => hlt.ne (hc.1 ht₁ ht₂ (by rw [e₁,e₂,e]))
  have cl {t v : ℝ} (hv : v ∈ unitInterval) (e : c.run t = y.run v) : clk y (c.run t) = v := by
    rw [e,clk_run hy hv]
  by_cases h₁ : t₁ ∈ contacts σ c
  · by_cases h₂ : t₂ ∈ contacts σ c
    · rw [← cl hv₁ e₁,← cl hv₂ e₂]; exact clk_mono hc h h₁ h₂ hlt.le
    · obtain ⟨p,hp,hs,hm⟩ := interval_exists hc ht₂ h₂
      have hle : t₁ ≤ p.first := le_of_not_gt fun h' =>
        disjoint_left.1 (gap_left hc hp hs) ⟨h',hlt.trans hm.2⟩ h₁
      rw [← cl hv₁ e₁]
      refine (clk_mono hc h h₁ (left_contacts hp hs).1 hle).trans ?_
      rw [← entry_eq hp]
      exact (visit_pocket hc h hp hs hm hv₂ e₂).1
  · obtain ⟨p,hp,hs,hm⟩ := interval_exists hc ht₁ h₁
    by_cases h₂ : t₂ ∈ contacts σ c
    · have hle : p.last ≤ t₂ := le_of_not_gt fun h' =>
        disjoint_left.1 (gap_left hc hp hs) ⟨hm.1.trans hlt,h'⟩ h₂
      rw [← cl hv₂ e₂]
      refine (visit_pocket hc h hp hs hm hv₁ e₁).2.trans ?_
      rw [exit_eq hp]
      exact clk_mono hc h (left_contacts hp hs).2 h₂ hle
    · obtain ⟨q,hq,hqs,hmq⟩ := interval_exists hc ht₂ h₂
      by_cases hle : p.last ≤ q.first
      · refine (visit_pocket hc h hp hs hm hv₁ e₁).2.trans (le_trans ?_
          (visit_pocket hc h hq hqs hmq hv₂ e₂).1)
        rw [exit_eq hp,entry_eq hq]
        exact clk_mono hc h (left_contacts hp hs).2 (left_contacts hq hqs).1 hle
      · have hle := not_le.1 hle
        obtain ⟨u,hu1,hu2⟩ := exists_between (max_lt (lt_min hp.2.1 (hm.1.trans (hlt.trans hmq.2)))
          (lt_min hle hq.2.1))
        have hd := dom_of_overlap hc hp hs hq hqs ⟨(le_max_left _ _).trans_lt hu1,hu2.trans_le
          (min_le_left _ _)⟩ ⟨(le_max_right _ _).trans_lt hu1,hu2.trans_le (min_le_right _ _)⟩
        obtain ⟨e1,e2⟩ := times_of_dom hc hp hq hd
        exact (order_pocket hc h hp hs hm ⟨e1 ▸ hmq.1,e2 ▸ hmq.2⟩ hv₁ hv₂ e₁ e₂ hlt).le

end IGBlueprint.Lib.N5_3Fin
