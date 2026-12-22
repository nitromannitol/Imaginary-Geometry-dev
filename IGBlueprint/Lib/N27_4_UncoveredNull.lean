import IGBlueprint.Lib.N27_4_AngleClause
import IGBlueprint.Lib.N27_4_ClearNull
import IGBlueprint.Lib.N27_4_CoverDefs

/-! Almost surely every interior contact in the observation window is covered by a clear event
(Node 27.4, card 265). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut IGBlueprint.N27_4LandingBank
open QuantumZipper (H Hbar)
open InteractingSLE.LocalExt

/-- The open pocket chart misses the receiver, so the cut map does. -/
theorem cutMap_off_receiver {k b : ℝ} {e : Side} {p : Pocket} {A B Q : Stage} {r : ℝ≥0}
    (h : HeldPocket k b e p A B Q) (hr : 0 < r) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ y ∈ IGBlueprint.H, ∀ u : ℝ≥0, cutMap p Q r ℓ y ≠ A.η u := by
  intro y hy u he
  have hw : (ℓ : ℂ) * y ∈ IGBlueprint.H := by
    change 0 < ((ℓ : ℂ) * y).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hℓ hy
  obtain ⟨z, hz, -, hZ⟩ := zipChart_off_fillH h.gen h.cont h.zero h.life hr hw
  have hdil : dilation ℓ (pt y) = pt ((ℓ : ℂ) * y) := rfl
  have hP : cutMap p Q r ℓ y = value (p.chart (pt z)) := by
    unfold cutMap
    rw [hdil, hZ]
  have hbij : BijOn p.chart half (onSphere p.dom) := h.chord.2.2.2.2.1.1.1.1.2.2.1
  obtain ⟨w, hw', hwz⟩ := hbij.mapsTo (show pt z ∈ half from ⟨z, hz, rfl⟩)
  have hPw : cutMap p Q r ℓ y = w := by
    rw [hP, ← hwz]
    rfl
  obtain ⟨z₀, -, hcomp⟩ := h.chord.2.2.2.1
  rw [hcomp] at hw'
  have hoff := (connectedComponentIn_subset _ _ hw').2
  refine hoff ?_
  change pt w ∈ A.path.trace
  rw [← hPw, he, PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h.receiver.1),
    N19_2.trace_ofRaw]
  exact ⟨N4_5ZF.par u, N4_5ZF.raw_par h.receiver.1 u⟩

/-- The incoming clock at the cut, and the receiver is missed by the incoming curve up to the
rational time `r`. -/
def CutOkU {δ_col : ℝ} (k : ℝ) (e : Side) (g : GatePair) (p : CorridorNestSpec g δ_col)
    (Ψ : Fld p.obsWin → Curve × Curve) (sy : ℝ≥0) (f₀ : HField → ℂ → ℂ) (a₀ : HField → ℂ → ℝ)
    (c : Curve) (pk : Pocket) (r : ℚ) (h : HField) : Prop :=
  let Q := (heldPair k (e.sign * g.height k) e pk h).1
  ∃ T : ℝ≥0, (refIncoming k e g h).η sy = chartRead pk.chart Q T ∧ T < (r : ℝ).toNNReal ∧
    Q.η (r : ℝ).toNNReal ∈ QuantumZipper.H ∧
    ∀ t ∈ Ioc T (r : ℝ).toNNReal, ∀ z ∈ QuantumZipper.H, f₀ h z = chartRead pk.chart Q t →
      z ∉ (fun u => value ((Ψ (refVisible k e g p f₀ a₀ h)).1.run u)) '' Icc 0 1

theorem exists_cutOkU {k δ_col : ℝ} {e : Side} {g : GatePair} (hg : g.ordered k e)
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve} {sx sy : ℝ≥0}
    (hsx : 0 < sx) (hsy : 0 < sy) {E : Set HField} {f₀ : HField → ℂ → ℂ}
    {a₀ : HField → ℂ → ℝ} {c : Curve} {pk : Pocket} (hsp : SinglePocket e c pk) {h : HField}
    (hE : h ∈ E) (hG : FiberGood k e g p Ψ sx sy E f₀ a₀ h)
    (hh : HeldAt k (e.sign * g.height k) e c pk h) :
    ∃ r : ℚ, 0 < r ∧ CutOkU k e g p Ψ sy f₀ a₀ c pk r h := by
  have hs := hG.sample hE
  have hQ := heldPocket_of_heldAt hsp hh hs.receiver hs.incoming hG.held hG.inc
  obtain ⟨-, hx2, hx3, τx, hvx⟩ := hs.read_x hsx
  obtain ⟨-, hy2, -, τy, hvy⟩ := hs.read_y hsy
  have hout : ∀ z ∈ QuantumZipper.H, f₀ h z ∉ (refIncoming k e g h).track sy := fun z hz hm => by
    have h1 := hs.bij.mapsTo hz
    exact h1.2 (inter_subset_fillH ⟨h1.1, Or.inr hm⟩)
  obtain ⟨q, hqc, hqm, hq0, -, hqr⟩ := visible_clock hQ hvy hout
  have hxy : g.x ≠ g.y := fun hxy => by
    have h1 := hg.2.1
    rw [hxy, sub_self, mul_zero] at h1
    exact lt_irrefl _ h1
  set w := refVisible k e g p f₀ a₀ h with hw
  set K : Set ℂ := (fun u => value ((Ψ w).1.run u)) '' Icc 0 1 with hK
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn hvx.cont).isClosed
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hb0 : value ((Ψ w).2.run 0) = (g.y : ℂ) := by
    change value (Ψ w).2.start = _
    rw [hy2]
    rfl
  have ha0 : value ((Ψ w).1.run 0) = (g.x : ℂ) := by
    change value (Ψ w).1.start = _
    rw [hx2]
    rfl
  have hbK : value ((Ψ w).2.run 0) ∉ K := by
    rintro ⟨u, hu, he⟩
    change value ((Ψ w).1.run u) = value ((Ψ w).2.run 0) at he
    rw [hb0] at he
    rcases hu.1.eq_or_lt with h' | h'
    · rw [← h', ha0] at he
      exact hxy (Complex.ofReal_injective he)
    · have h1 : (0 : ℝ) < (value ((Ψ w).1.run u)).im := hvx.mem ⟨h', hu.2⟩
      rw [he, Complex.ofReal_im] at h1
      exact lt_irrefl _ h1
  have hnear : ∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ), value ((Ψ w).2.run u) ∉ K :=
    (hvy.cont 0 h0I).eventually_mem (hKc.isOpen_compl.mem_nhds hbK)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  set δ : ℝ := min (ε / 2) (1 / 2) with hδdef
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδK : ∀ u ∈ Icc (0 : ℝ) δ, value ((Ψ w).2.run u) ∉ K := fun u hu => by
    refine hball ⟨?_, hu.1, hu.2.trans hδ1.le⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact lt_of_le_of_lt (hu.2.trans (min_le_left _ _)) (half_lt_self hε)
  obtain ⟨r, hr, h1, h2, h3⟩ := exists_good_cut hQ.gen hQ.cont hQ.zero hQ.life hqc hqm hqr hvy.mem
    hs.bij.injOn ⟨hδ0, hδ1⟩ hδK
  exact ⟨r, hr, q 0, hq0, h1, h2, h3⟩

/-- On one fiber: a sample with the past of `h₀` up to the cut is uncovered only if its future lies
in a null set. -/
theorem uncovered_fiber_bad {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {sx sy : ℝ≥0} (hsx : 0 < sx) (hsy : 0 < sy) {E : Set HField} {f₀ : HField → ℂ → ℂ}
    {a₀ : HField → ℂ → ℝ}
    (atCut : ∀ h ∈ E, let w := refVisible k e g p f₀ a₀ h
      let A := refReceiver k e g h
      RefSample k e g p sx sy (f₀ h) (a₀ h) A (refIncoming k e g h) (Ψ w) →
      ∀ (Q : Stage) (P : ℂ → ℂ) (X : ℝ → ℝ) (φ : ℝ → ℝ≥0) (s₁ t₀ : ℝ),
        PocketCut e.opp.sign Q P (f₀ h) (fun v => value ((Ψ w).1.run v))
          (fun v => value ((Ψ w).2.run v)) X φ s₁ t₀ →
        ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo t₀ 1,
          value ((Ψ w).1.run s) = value ((Ψ w).2.run t) →
          value ((Ψ w).1.run s) ∈ points p.obsWin → DifferentiableOn ℂ P IGBlueprint.H →
          (∀ y ∈ IGBlueprint.H, ∀ u : ℝ≥0, P y ≠ A.η u) →
          ∃ i : LocalRecSpec p, h ∈ clearEvent k e g p Ψ f₀ a₀ i ∧
            (localRec_Robs Ψ i w).covers (boundaryPassage k g.α (Ψ w).1)
              (boundaryPassage k g.β (Ψ w).2) s t)
    {c : Curve} {pk : Pocket} (hsp : SinglePocket e c pk) {r : ℚ} (hr : 0 < r) {h₀ : HField}
    (hE₀ : h₀ ∈ E) (hG₀ : FiberGood k e g p Ψ sx sy E f₀ a₀ h₀)
    (hh₀ : HeldAt k (e.sign * g.height k) e c pk h₀)
    (hok : CutOkU k e g p Ψ sy f₀ a₀ c pk r h₀) :
    ∃ Bad : Set (Curve × HField),
      paired k (Word.one e.opp (cutPos e.opp (e.sign * g.height k / lam k - 2)
        (heldPair k (e.sign * g.height k) e pk h₀).1 (r : ℝ).toNNReal)
        (e.sign * g.height k / lam k - 2)) Bad = 0 ∧
      ∀ h ∈ uncovered k e g p Ψ E f₀ a₀, FiberGood k e g p Ψ sx sy E f₀ a₀ h →
        HeldAt k (e.sign * g.height k) e c pk h →
        cutPast e.opp (e.sign * g.height k / lam k - 2) (r : ℝ).toNNReal
            (heldPair k (e.sign * g.height k) e pk h) =
          cutPast e.opp (e.sign * g.height k / lam k - 2) (r : ℝ).toNNReal
            (heldPair k (e.sign * g.height k) e pk h₀) →
        cutFuture k (r : ℝ).toNNReal (heldPair k (e.sign * g.height k) e pk h) ∈ Bad := by
  obtain ⟨d, hd⟩ : ∃ d, d = e.sign * g.height k := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact hg.2.2
  have hxy : g.x ≠ g.y := fun h => by
    have h1 := hg.2.1
    rw [h, sub_self, mul_zero] at h1
    exact lt_irrefl _ h1
  obtain ⟨r', hr'⟩ : ∃ r', r' = (r : ℝ).toNNReal := ⟨_, rfl⟩
  have hr0 : 0 < r' := by rw [hr']; exact Real.toNNReal_pos.2 (by exact_mod_cast hr)
  obtain ⟨b, hb⟩ : ∃ b, b = d / lam k - 2 := ⟨_, rfl⟩
  have hs₀ := hG₀.sample hE₀
  have hQ₀ := heldPocket_of_heldAt hsp hh₀ hs₀.receiver hs₀.incoming hG₀.held hG₀.inc
  obtain ⟨T₀, hT₀, hTr, hrH, hmiss⟩ := hok
  simp only [← hd, ← hr'] at hh₀ hQ₀ hT₀ hTr hrH hmiss ⊢
  simp only [← hb] at hQ₀ ⊢
  set Q₀ : Stage := (heldPair k d e pk h₀).1 with hQ₀def
  obtain ⟨hℓ, -, -, -, -, -, -, -, -, -, -⟩ := cutMap_facts hQ₀ hr0 hrH
  set ℓ : ℝ := cutScale e.opp Q₀ b r' with hℓdef
  have hae : ∀ᵐ x ∂coupled k (Word.one e.opp e.opp.sign b),
      x.1.generated ∧ Continuous x.1.W ∧ x.1.W 0 = 0 ∧ x.1.life = ⊤ := by
    have hm : -2 < b := by rw [hb]; linarith [div_pos hd0 (N4_3.lam_pos hk.1)]
    have hray : e.opp.sign ∈ insert 0 e.opp.ray := by
      refine Or.inr ?_
      change 0 < e.opp.sign * e.opp.sign
      rw [sign_sq]
      exact one_pos
    exact ae_coupled_stage ⟨hk.1, hk.2.le⟩ (N23_1.legal_one_of_side hray hm)
  have hcut := ae_cut_stage hk.1 e.opp b hℓ hae
  rw [hℓdef, sign_mul_cutScale, ← hℓdef] at hcut
  refine ⟨_, ae_iff.1 hcut, fun h hunc hG hh hpast => fun hgood => ?_⟩
  have hE : h ∈ E := hunc.1
  -- the sample `h` has the past of `h₀`
  have hs := hG.sample hE
  have hQ := heldPocket_of_heldAt hsp hh hs.receiver hs.incoming
    (by rw [hd]; exact hG.held) (by rw [hd]; exact hG.inc)
  rw [← hb] at hQ
  set Q : Stage := (heldPair k d e pk h).1 with hQdef
  have hseg : Q₀.segment r' = Q.segment r' := (congrArg Prod.fst hpast).symm
  have hpos : cutPos e.opp b Q r' = cutPos e.opp b Q₀ r' := congrArg Prod.snd hpast
  have hchart := isReadChart_of_pocket hQ₀.chord hQ₀.first hQ₀.last hQ₀.receiver.2.2.2.2.2.1
  have hinj : ∀ {R : Stage}, N2_8.SimpleStage R → R.life = ⊤ → Function.Injective R.η :=
    fun hR hl s t hst => hR.1 (by rw [mem_setOf_eq, hl]; exact ENNReal.coe_lt_top)
      (by rw [mem_setOf_eq, hl]; exact ENNReal.coe_lt_top) hst
  have hbr₀ := branch_path_of_pocket hQ₀.chord hQ₀.first hQ₀.last hQ₀.receiver.2.2.2.2.2.1
    hQ₀.incoming.2.2.2.2.2.1 hQ₀.incoming.2.2.2.2.1 hQ₀.follows
  have hbr := branch_path_of_pocket hQ.chord hQ.first hQ.last hQ.receiver.2.2.2.2.2.1
    hQ.incoming.2.2.2.2.2.1 hQ.incoming.2.2.2.2.1 hQ.follows
  obtain ⟨T, hT, -⟩ := exists_chart_time hchart hQ.incoming.1 hQ.gen hQ.life hbr.1
    (hbr.2.symm.trans hQ.branch) sy
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := id hs₀.incoming
  obtain ⟨i1', i2', i3', i4', i5', i6', i7'⟩ := id hs.incoming
  obtain ⟨hagree, hTT, htrack, htip⟩ := cut_eq_of_first_read hchart i1 i2 i3 i4 i5 i6 i7 i1' i2' i3'
    i4' i5' i6' i7' hQ₀.gen hQ₀.cont hQ₀.zero hQ₀.life hQ.gen hQ.cont hQ.zero hQ.life
    (hinj hQ₀.simple hQ₀.life) (hinj hQ.simple hQ.life) hbr₀.1 hbr.1 (hbr₀.2.symm.trans hQ₀.branch)
    (hbr.2.symm.trans hQ.branch) hseg hTr.le hT₀ hT
  obtain ⟨hff, -, hY⟩ := hs₀.chart_eq hs hsx hsy hxy
    ((hG₀.held.trans (hd ▸ hh₀.held)).trans (hG.held.trans (hd ▸ hh.held)).symm) htrack htip
  have hℓQ : cutScale e.opp Q b r' = ℓ := by
    rw [cutScale_eq_cutPos, hpos, ← cutScale_eq_cutPos]
  obtain ⟨⟨c1, c2, c3, c4⟩, hpath⟩ := hgood
  have hcs : CutStage e.opp b Q r' (cutStageOf k e.opp b ℓ (cutFuture k r' (heldPair k d e pk h)).2) :=
    { gen := c1, cont := c2, zero := c3, life := c4
      path := by
        rw [hℓQ]
        exact hpath }
  have hrH' : Q.η r' ∈ IGBlueprint.H := by rw [← (hagree r' le_rfl).1]; exact hrH
  have hTr' : T < r' := by rw [← hTT]; exact hTr
  -- the uncovered contact
  obtain ⟨-, s, hs', t, ht, heq, hpts, hnot⟩ := hunc
  change value ((Ψ (refVisible k e g p f₀ a₀ h)).1.run s) =
    value ((Ψ (refVisible k e g p f₀ a₀ h)).2.run t) at heq
  change value ((Ψ (refVisible k e g p f₀ a₀ h)).1.run s) ∈ points p.obsWin at hpts
  have hmissh : ∀ τ ∈ Ioc T r', ∀ z ∈ QuantumZipper.H, f₀ h z = chartRead pk.chart Q τ →
      z ∉ (fun u => value ((Ψ (refVisible k e g p f₀ a₀ h)).1.run u)) '' Icc 0 1 := by
    intro τ hτ z hz he
    rw [← hTT] at hτ
    rw [← hY]
    refine hmiss τ hτ z hz ?_
    rw [hff hz, he]
    unfold chartRead
    rw [(hagree τ hτ.2).1]
  obtain ⟨-, -, -, τx, hvx⟩ := hs.read_x hsx
  obtain ⟨-, -, -, τy, hvy⟩ := hs.read_y hsy
  have hbh : BijOn (f₀ h) IGBlueprint.H
      (IGBlueprint.H \ insert 0 (refHull (refReceiver k e g h) (refIncoming k e g h) sx sy)) := by
    have h1 : IGBlueprint.H \
          insert 0 (refHull (refReceiver k e g h) (refIncoming k e g h) sx sy) =
        IGBlueprint.H \ refHull (refReceiver k e g h) (refIncoming k e g h) sx sy := by
      ext z
      constructor
      · exact fun h => ⟨h.1, fun h2 => h.2 (Or.inr h2)⟩
      · refine fun h => ⟨h.1, ?_⟩
        rintro (h2 | h2)
        · have h3 : (0 : ℝ) < z.im := h.1
          rw [h2] at h3
          exact lt_irrefl _ h3
        · exact h.2 h2
    rw [h1]
    exact hs.bij
  have hsubA : (refReceiver k e g h).track sx ⊆
      insert 0 (refHull (refReceiver k e g h) (refIncoming k e g h) sx sy) := by
    rintro _ ⟨v, hv, rfl⟩
    by_cases h0 : v = 0
    · refine Or.inl ?_
      rw [h0]
      exact hs.receiver.1.1.1
    · obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := hs.receiver
      exact Or.inr (inter_subset_fillH
        ⟨eta_mem_H_of_pos ha1 ha2 ha3 ha4 ha5 ha6 ha7 (pos_iff_ne_zero.2 h0), Or.inl ⟨v, hv, rfl⟩⟩)
  have hsubB : (refIncoming k e g h).track sy ⊆
      insert 0 (refHull (refReceiver k e g h) (refIncoming k e g h) sx sy) := by
    rintro _ ⟨v, hv, rfl⟩
    by_cases h0 : v = 0
    · refine Or.inl ?_
      rw [h0]
      exact hs.incoming.1.1.1
    · obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := hs.incoming
      exact Or.inr (inter_subset_fillH
        ⟨eta_mem_H_of_pos ha1 ha2 ha3 ha4 ha5 ha6 ha7 (pos_iff_ne_zero.2 h0), Or.inr ⟨v, hv, rfl⟩⟩)
  obtain ⟨q, -, hqm, hq0, hq1, hqr⟩ :=
    visible_clock hQ hvy fun z hz hm => (hbh.mapsTo hz).2 (hsubB hm)
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have htI : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hTq : T = q 0 :=
    injective_chartRead (isReadChart_of_pocket hQ.chord hQ.first hQ.last hQ.receiver.2.2.2.2.2.1)
      hQ.gen hQ.life (hinj hQ.simple hQ.life) (hT.symm.trans hq0)
  have haK : value ((Ψ (refVisible k e g p f₀ a₀ h)).2.run t) ∈
      (fun u => value ((Ψ (refVisible k e g p f₀ a₀ h)).1.run u)) '' Icc 0 1 :=
    ⟨s, Ioo_subset_Icc_self hs', heq⟩
  have hrt : r' < q t := by
    by_contra hle
    have h1 : q 0 < q t := hqm h0I (Ioc_subset_Icc_self htI) ht.1
    exact hmissh _ ⟨by rw [hTq]; exact h1, not_lt.1 hle⟩ _ (hvy.mem htI) (hqr _ htI) haK
  have hr1 : r' < q 1 :=
    lt_of_lt_of_le hrt (hqm.monotoneOn (Ioc_subset_Icc_self htI) h1I ht.2.le)
  obtain ⟨X, φ, s₁, t₀, hpc, ht₀, -, hback⟩ :=
    cutPocket_facts hQ hr0 hrH' hcs hs.diff hbh hsubA hsubB hvx hvy hT hq1 ⟨hTr', hr1⟩
  have htt : t₀ < t := by
    by_contra hle
    obtain ⟨τ, hτ, he⟩ := hback t ⟨ht.1, not_lt.1 hle⟩
    exact hmissh τ hτ _ (hvy.mem htI) he haK
  obtain ⟨hℓ', -, hPd, -⟩ := cutMap_facts hQ hr0 hrH'
  exact hnot (atCut h hE hs _ _ X φ s₁ t₀ hpc s hs' t ⟨htt, ht.2⟩ heq hpts hPd
    (cutMap_off_receiver hQ hr0 hℓ'))

/-- **Card 265.** Almost surely every interior contact in the observation window is covered. -/
theorem uncovered_null {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {t_L t_R : ℚ} {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {uL_of uR_of : HField → ℝ} (hc : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of)
    (hm : NullMeasurableSet (uncovered k e g p Ψ E f₀ a₀)
      ((refWordL k (e.sign * g.height k)).field k))
    (atCut : ∀ h ∈ E, let w := refVisible k e g p f₀ a₀ h
      let A := refReceiver k e g h
      RefSample k e g p (refTimeX e t_L t_R) (refTimeY e t_L t_R)
        (f₀ h) (a₀ h) A (refIncoming k e g h) (Ψ w) →
      ∀ (Q : Stage) (P : ℂ → ℂ) (X : ℝ → ℝ) (φ : ℝ → ℝ≥0) (s₁ t₀ : ℝ),
        PocketCut e.opp.sign Q P (f₀ h) (fun v => value ((Ψ w).1.run v))
          (fun v => value ((Ψ w).2.run v)) X φ s₁ t₀ →
        ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo t₀ 1,
          value ((Ψ w).1.run s) = value ((Ψ w).2.run t) →
          value ((Ψ w).1.run s) ∈ points p.obsWin → DifferentiableOn ℂ P IGBlueprint.H →
          (∀ y ∈ IGBlueprint.H, ∀ u : ℝ≥0, P y ≠ A.η u) →
          ∃ i : LocalRecSpec p, h ∈ clearEvent k e g p Ψ f₀ a₀ i ∧
            (localRec_Robs Ψ i w).covers (boundaryPassage k g.α (Ψ w).1)
              (boundaryPassage k g.β (Ψ w).2) s t) :
    ∀ᵐ h ∂(refWordL k (e.sign * g.height k)).field k, h ∉ uncovered k e g p Ψ E f₀ a₀ := by
  obtain ⟨hsx, hsy⟩ := refTimes_pos hc
  refine ae_notMem_of_cuts hk hg.2.2 e hm (ae_fiberGood hk hg hc (ae_cutAngles hg hc))
    (ok := CutOkU k e g p Ψ (refTimeY e t_L t_R) f₀ a₀)
    (fun c pk hsp h hh hG hheld => exists_cutOkU hg hsx hsy hsp hh.1 hG hheld)
    (fun c pk hsp r hr h₀ hh₀ hG₀ hheld₀ hok =>
      uncovered_fiber_bad hk hg hsx hsy atCut hsp hr hh₀.1 hG₀ hheld₀ hok)

end IGBlueprint.Lib.N27_4
