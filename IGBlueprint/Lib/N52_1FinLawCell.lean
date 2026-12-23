import IGBlueprint.Lib.N52_1FinLawDefs
import IGBlueprint.Lib.N52_1FinHeiB
import IGBlueprint.Lib.N27_5FinLead
import IGBlueprint.Lib.N27_5FinLocal
import IGBlueprint.Lib.N27_5FinAsmB
import IGBlueprint.Lib.N29_12FinFollow

/-!
# Node 52.1, step 5: a box gives a cell

`lawCell`: the facts on the contacts of the gate pair in a box, read in the logarithmic plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N27_5Fin
open IGBlueprint.Lib.N28_2Fin (Fol Co IsPath)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)

theorem contact_lt_raw {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s t y u : ℝ} (h1 : f s = g t)
    (h2 : f y = g u) : s < y ↔ t < u := by
  rw [← not_le, ← not_le, contact_le_raw hf hg hfg h2 h1]

/-- If one line runs in the other one near a contact, then they have a common piece near the contact. -/
theorem run_of_range {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {s t : ℝ} (hst : f s = g t)
    (hm : ∀ p q x y, f x = g p → f y = g q → p < q → x < y) (h : ∀ᶠ r in 𝓝 t, g r ∈ range f) {A B : Set ℝ} (hA : A ∈ 𝓝 s)
    (hB : B ∈ 𝓝 t) : ∃ s' ∈ A, ∃ t' ∈ B, Co g f t' s' := by
  let R := Function.invFun f ∘ g
  have hR : ∀ r, g r ∈ range f → f (R r) = g r := fun r hr => Function.invFun_eq hr
  have hRt : R t = s := hf.inj ((hR t ⟨s, hst⟩).trans hst.symm)
  have hRc : ContinuousOn R {r | g r ∈ range f} := (N29_1.continuousOn_time hf).comp hg.cont.continuousOn fun r hr => hr
  have h1 : ContinuousAt R t := hRc.continuousAt h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((h.and hB).and (h1.eventually_mem (by rw [hRt]; exact hA)))
  have hI : Icc t (t + ε / 2) ⊆ {r | g r ∈ range f} := fun r hr => (hball r (by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2])).1.1
  have h2 := hball t (mem_ball_self hε)
  exact ⟨R t, h2.2, t, h2.1.2, t + ε / 2, by linarith, R, rfl, hRc.mono hI,
    fun p hp q hq hpq => hm p q _ _ (hR p (hI hp)) (hR q (hI hq)) hpq, fun r hr => hR r (hI hr)⟩

theorem Co.unmap {c e : ℝ → ℂ} {φ : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hi : InjOn φ V) {x y : ℝ} (hc : ContinuousAt c x)
    (he : ContinuousAt e y) (hx : c x ∈ V) (hy : e y ∈ V) (h : Co (φ ∘ c) (φ ∘ e) x y) : Co c e x y := by
  obtain ⟨u, hu, ω, rfl, hω⟩ := h
  have h1 : ContinuousWithinAt ω (Icc x u) x := hω.cont x ⟨le_rfl, hu.le⟩
  have h2 : ∀ᶠ r in 𝓝[Icc x u] x, c r ∈ V ∧ e (ω r) ∈ V :=
    ((hc.eventually_mem (hV.mem_nhds hx)).filter_mono nhdsWithin_le_nhds).and
      (h1.eventually (he.eventually_mem (hV.mem_nhds hy)))
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  set u' := min u (x + ε / 2) with hu'
  have hxu : x < u' := lt_min hu (by linarith)
  have hF := hω.mono' (le_refl x) (min_le_left u (x + ε / 2))
  refine ⟨u', hxu, ω, rfl, hF.cont, hF.mono, fun r hr => ?_⟩
  have h4 := h3 ⟨(by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2, min_le_right u (x + ε / 2)] : r ∈ ball x ε), hr.1, hr.2.trans (min_le_left _ _)⟩
  exact hi h4.2 h4.1 (hF.pos r hr)

variable {k : ℝ} {C : GateChart} {A v w : Passage} {τ σ : ℝ → ℝ} {s₀ s₁ t₀ t₁ : ℝ}

theorem gateArc_le {u u' : ℝ} (h : v.gateArc u) (h0 : 0 < u') (hu : u' ≤ u) : v.gateArc u' :=
  ⟨h0, hu.trans_lt h.2.1, h.2.2.1.mono (Icc_subset_Icc le_rfl hu), h.2.2.2.mono_left (Ioc_subset_Ioc le_rfl hu)⟩

theorem Rail.arc (R : Rail C A v τ s₀ s₁) {r : ℝ} (hr : r ∈ Ioc s₀ s₁) : v.gateArc (τ r) := by
  have h0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, R.lt.le⟩
  have h1 : s₁ ∈ Icc s₀ s₁ := ⟨R.lt.le, le_rfl⟩
  have hr' : r ∈ Icc s₀ s₁ := Ioc_subset_Icc_self hr
  exact gateArc_le R.gate (by rw [← R.zero]; exact R.mono h0 hr' hr.1) (R.mono.monotoneOn hr' h1 hr.2)

/-- The projected line and the gate line have a common piece after each time of the rail. -/
theorem Rail.co (R : Rail C A v τ s₀ s₁) {r : ℝ} (hr : r ∈ Ioo s₀ s₁) : Co A.pos (C.map ∘ v.pos) r (τ r) :=
  ⟨s₁, hr.2, τ, rfl, R.cont.mono (Icc_subset_Icc hr.1.le le_rfl), R.mono.mono (Icc_subset_Icc hr.1.le le_rfl),
    fun q hq => R.pos q ⟨hr.1.trans_le hq.1, hq.2⟩⟩

/-- The times of a rail take all values below a given one. -/
theorem Rail.surj (R : Rail C A v τ s₀ s₁) {s u : ℝ} (hs : s ∈ Ioo s₀ s₁) (h0 : 0 < u) (hu : u ≤ τ s) :
    ∃ r ∈ Ioc s₀ s, τ r = u := by
  have h1 : u ∈ Icc (τ s₀) (τ s) := ⟨by rw [R.zero]; exact h0.le, hu⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hs.1.le (R.cont.mono (Icc_subset_Icc le_rfl hs.2.le)) h1
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, hr.2⟩, he⟩
  rintro rfl
  rw [R.zero] at he; exact h0.ne he

/-- **The first contact of two gate lines before a given one.** -/
theorem first_contact {x y : ℝ} (hv : GoodLine v x) (hw : GoodLine w y) (hxy : x ≠ y) (ho : OneOrder v w) {p : ℝ × ℝ}
    (hp : p ∈ v.gateContacts w) :
    ∃ q ∈ v.gateContacts w, q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ ∀ q' ∈ v.gateContacts w, q.1 ≤ q'.1 := by
  have hc : ContinuousOn v.pos (Icc 0 p.1) := hv.cont.mono fun u hu => ⟨hu.1, hu.2.trans_lt hp.1.2.1⟩
  have hd : ContinuousOn w.pos (Icc 0 p.2) := hw.cont.mono fun u hu => ⟨hu.1, hu.2.trans_lt hp.2.1.2.1⟩
  set Q : Set (ℝ × ℝ) := {q ∈ Icc 0 p.1 ×ˢ Icc 0 p.2 | v.pos q.1 - w.pos q.2 = 0} with hQ
  have hQc : IsCompact Q := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => v.pos q.1 - w.pos q.2) (Icc 0 p.1 ×ˢ Icc 0 p.2) :=
      (hc.comp continuousOn_fst fun q hq => hq.1).sub (hd.comp continuousOn_snd fun q hq => hq.2)
    have hK : IsCompact (Icc 0 p.1 ×ˢ Icc 0 p.2) := isCompact_Icc.prod isCompact_Icc
    exact hK.of_isClosed_subset (h1.preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := (0 : ℂ))))
      fun q hq => hq.1
  have hpQ : p ∈ Q := ⟨⟨⟨hp.1.1.le, le_rfl⟩, ⟨hp.2.1.1.le, le_rfl⟩⟩, sub_eq_zero.2 hp.2.2⟩
  obtain ⟨q, hq, hmin⟩ := hQc.exists_isMinOn ⟨p, hpQ⟩ continuousOn_fst
  have he : v.pos q.1 = w.pos q.2 := sub_eq_zero.1 hq.2
  have iv : ∀ u, 0 < u → u ≤ p.1 → 0 < (v.pos u).im := fun u h0 h1 => hp.1.2.2.2 ⟨h0, h1⟩
  have iw : ∀ u, 0 < u → u ≤ p.2 → 0 < (w.pos u).im := fun u h0 h1 => hp.2.1.2.2.2 ⟨h0, h1⟩
  have q1 : 0 < q.1 := lt_of_le_of_ne hq.1.1.1 fun h => by
    rw [← h, hv.2.1] at he
    rcases hq.1.2.1.eq_or_lt with h2 | h2
    · rw [← h2, hw.2.1] at he; exact hxy (Complex.ofReal_injective he)
    · have := iw q.2 h2 hq.1.2.2
      rw [← he, Complex.ofReal_im] at this; exact lt_irrefl _ this
  have q2 : 0 < q.2 := lt_of_le_of_ne hq.1.2.1 fun h => by
    rw [← h, hw.2.1] at he
    have := iv q.1 q1 hq.1.1.2
    rw [he, Complex.ofReal_im] at this; exact lt_irrefl _ this
  refine ⟨q, ⟨gateArc_le hp.1 q1 hq.1.1.2, gateArc_le hp.2.1 q2 hq.1.2.2, he⟩, hq.1.1.2, hq.1.2.2, fun q' hq' => ?_⟩
  rcases le_total q'.1 p.1 with h | h
  · exact hmin ⟨⟨⟨hq'.1.1.le, h⟩, ⟨hq'.2.1.1.le, (ho q' hq' p hp).1 h⟩⟩, sub_eq_zero.2 hq'.2.2⟩
  · exact hq.1.1.2.trans h

/-- **A box gives a cell.** -/
theorem lawCell {k : ℝ} (hk : flowing k) : LawCell k := by
  rintro a b la lb hB hD s t hst δ - T hT ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, hord, hTg, hF, hgood, b1, b2, b3, b4, b5, b6,
    b7, b8, R₁, R₂, -⟩
  have ha : ProperLine a.pos := ⟨la.2.1, la.2.2.1, la.2.2.2.1, la.2.2.2.2⟩
  have hb : ProperLine b.pos := ⟨lb.2.1, lb.2.2.1, lb.2.2.2.1, lb.2.2.2.2⟩
  obtain ⟨hfine, hhe⟩ := hT g hTg
  have hhe' : g.height k = b.offset - a.offset := hhe
  have hsg : Side.sign .left * g.height k = a.offset - b.offset := by rw [hhe']; show -1 * _ = _; ring
  have G : GateFine k .left g H' := hfine .left hord (by rw [hsg]; exact hD)
  have hG1 := G.up
  have hG2 := G.low
  rw [hsg] at hG1 hG2
  have hs : s ∈ Ioo s₀ s₁ := ⟨b2, b3⟩
  have ht : t ∈ Ioo t₀ t₁ := ⟨b6, b7⟩
  have hs' : s ∈ Ioc s₀ s₁ := Ioo_subset_Ioc_self hs
  have ht' : t ∈ Ioc t₀ t₁ := Ioo_subset_Ioc_self ht
  have hVo : IsOpen (points C.cap) := C.cap.isOpen
  have epa : ∀ r, (a.project 0).pos r = Complex.exp (a.pos r) := fun r => add_zero _
  have epb : ∀ r, (b.project 0).pos r = Complex.exp (b.pos r) := fun r => add_zero _
  have hpe : (g.first k H').pos (τ s) = (g.second k H').pos (σ t) := by
    refine hgood.2.2.2.1 (R₁.cap s hs') (R₂.cap t ht') ?_
    rw [R₁.pos s hs', R₂.pos t ht', epa, epb, hst]
  have hp : (τ s, σ t) ∈ (g.first k H').gateContacts (g.second k H') := ⟨R₁.arc hs', R₂.arc ht', hpe⟩
  have hoo : 0 < Side.sign .left * g.height k := hord.2.2
  have hχ : 0 < chi k := chi_pos hk
  have hone : OneOrder (g.first k H') (g.second k H') := hF.order .left hord.2.1
    ((neg_neg_of_pos (mul_pos Real.pi_pos hχ)).trans_eq' (by ring) |>.trans hoo)
  -- no common pieces
  obtain ⟨N, hN, N', hN', hno⟩ := (hF.pos .left hord _ hp).2.2
  have pv : IsPath (g.first k H') := hF.line₁.isPath
  have pw : IsPath (g.second k H') := hF.line₂.isPath
  have cτ : ContinuousAt τ s := R₁.cont.continuousAt (Icc_mem_nhds b2 b3)
  have cσ : ContinuousAt σ t := R₂.cont.continuousAt (Icc_mem_nhds b6 b7)
  have hnoco : ∀ s' ∈ Ioo s₀ s₁ ∩ τ ⁻¹' N, ∀ t' ∈ Ioo t₀ t₁ ∩ σ ⁻¹' N', ¬ Co a.pos b.pos s' t' := by
    rintro s' ⟨hs1, hs2⟩ t' ⟨ht1, ht2⟩ hco
    have g1 := R₁.arc (Ioo_subset_Ioc_self hs1)
    have g2 := R₂.arc (Ioo_subset_Ioc_self ht1)
    have h1 : Co (C.map ∘ (g.first k H').pos) (C.map ∘ (g.second k H').pos) (τ s') (σ t') := by
      refine (R₁.co hs1).symm.trans (Co.trans ?_ (R₂.co ht1))
      have h2 := N29_12Fin.Co.exp hco
      have e1 : (a.project 0).pos = fun r => Complex.exp (a.pos r) := funext epa
      have e2 : (b.project 0).pos = fun r => Complex.exp (b.pos r) := funext epb
      rw [e1, e2]; exact h2
    have h2 := Co.unmap hVo hgood.2.2.2.1 (hF.line₁.cont.continuousAt (Ico_mem_nhds g1.1 g1.2.1))
      (hF.line₂.cont.continuousAt (Ico_mem_nhds g2.1 g2.2.1)) (R₁.cap _ (Ioo_subset_Ioc_self hs1))
      (R₂.cap _ (Ioo_subset_Ioc_self ht1)) h1
    exact hno _ hs2 _ ht2 ((N28_2Fin.sameOut_iff pv pw (by rw [hF.line₁.I]; exact ⟨g1.1, g1.2.1⟩)
      (by rw [hF.line₂.I]; exact ⟨g2.1, g2.2.1⟩)).2 h2)
  have nA : Ioo s₀ s₁ ∩ τ ⁻¹' N ∈ 𝓝 s := inter_mem (Ioo_mem_nhds b2 b3) (cτ hN)
  have nB : Ioo t₀ t₁ ∩ σ ⁻¹' N' ∈ 𝓝 t := inter_mem (Ioo_mem_nhds b6 b7) (cσ hN')
  refine ⟨(g.first k H').pos, (g.second k H').pos, (g.first k H').gateContacts (g.second k H'), points C.cap, C.map, s₀, s₁,
    t₀, t₁, τ, σ, ⟨hVo, hgood.2.2.1, hgood.2.2.2.1, b1, b2, b3, b4, b5, b6, b7, b8, R₁.cont, R₁.mono, R₂.cont, R₂.mono,
      fun r hr => ⟨R₁.cap r hr, (R₁.pos r hr).trans (epa r)⟩, fun r hr => ⟨R₂.cap r hr, (R₂.pos r hr).trans (epb r)⟩,
      fun r hr r' hr' => ⟨fun h => h.2.2, fun h => ⟨R₁.arc hr, R₂.arc hr', h⟩⟩, fun p hp => hp.2.2, hG1, ?_, G.blind₁ _ hp,
      G.blind₂ _ hp, ?_, ?_⟩⟩
  · obtain ⟨q, hq, q1, q2, hmin⟩ := first_contact hF.line₁ hF.line₂ hord.1.2.1 hone hp
    obtain ⟨r, hr, e1⟩ := R₁.surj hs hq.1.1 q1
    obtain ⟨r', hr', e2⟩ := R₂.surj ht hq.2.1.1 q2
    exact ⟨r, hr, r', hr', fun δ' hδ' => by rw [e1, e2]; exact hG2 q hq hmin δ' hδ'⟩
  · intro h
    simp only [not_not] at h
    obtain ⟨s', hs1, t', ht1, hco⟩ := run_of_range ha hb hst
      (fun p q x y h1 h2 hpq => (contact_lt_raw ha hb hB h1 h2).2 hpq) h nA nB
    exact hnoco s' hs1 t' ht1 hco.symm
  · intro h
    simp only [not_not] at h
    obtain ⟨t', ht1, s', hs1, hco⟩ := run_of_range hb ha hst.symm
      (fun p q x y h1 h2 hpq => (contact_lt_raw ha hb hB h1.symm h2.symm).1 hpq) h nB nA
    exact hnoco s' hs1 t' ht1 hco

end IGBlueprint.Lib.N52_1Fin
