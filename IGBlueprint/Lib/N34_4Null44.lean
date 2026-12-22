import IGBlueprint.Lib.N34_4Transition44
import IGBlueprint.Lib.N34_4PolicyHist

/-!
Task 34.4, piece `null44`: for a fixed chart and a set of records of reference measure zero, the
sample with that chart reading is almost surely not clear. Conditioning on a rational cut of the
incoming line before the box reduces it to the reference law of one stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4
open IGBlueprint.Lib.N4_6
open InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N2_3KK
open QuantumZipper (H Hbar)

/-- A rational cut between the tip of the other line at the clock of the reference pair and the
box. -/
def CutOk44 (k : ℝ) (e : Side) (g : GatePair) (M : Set ℂ) (sy : ℝ≥0) (f₀ : HField → ℂ → ℂ)
    (_ : Curve) (pk : Pocket) (r : ℚ) (h : HField) : Prop :=
  let Q := (heldPair k (e.sign * g.height k) e pk h).1
  ∃ T : ℝ≥0, (refIncoming k e g h).η sy = chartRead pk.chart Q T ∧ T < (r : ℝ).toNNReal ∧
    Q.η (r : ℝ).toNNReal ∈ H ∧
    ∀ t ∈ Ioc T (r : ℝ).toNNReal, ∀ z ∈ H, f₀ h z = chartRead pk.chart Q t → z ∉ M

theorem exists_cutOk44 {k δ_col : ℝ} {e : Side} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {sx sy : ℝ≥0} (hsy : 0 < sy) {M : Set ℂ}
    (hM : IsClosed M) (hMH : M ⊆ H) {E : Set HField} {f₀ : HField → ℂ → ℂ}
    {a₀ : HField → ℂ → ℝ} {c : Curve} {pk : Pocket} (hsp : SinglePocket e c pk) {h : HField}
    (hE : h ∈ E) (hG : FiberGood k e g p Ψ sx sy E f₀ a₀ h)
    (hb : Tame44 (boundaryPassage k g.β (Ψ (refVisible k e g p f₀ a₀ h)).2))
    (hh : HeldAt k (e.sign * g.height k) e c pk h) :
    ∃ r : ℚ, 0 < r ∧ CutOk44 k e g M sy f₀ c pk r h := by
  have hs := hG.sample hE
  have hQ := heldPocket_of_heldAt hsp hh hs.receiver hs.incoming hG.held hG.inc
  obtain ⟨-, -, -, τy, hvy⟩ := hs.read_y hsy
  have hout : ∀ z ∈ QuantumZipper.H, f₀ h z ∉ (refIncoming k e g h).track sy := fun z hz hm => by
    have h1 := hs.bij.mapsTo hz
    exact h1.2 (inter_subset_fillH ⟨h1.1, Or.inr hm⟩)
  obtain ⟨q, hqc, hqm, hq0, -, hqr⟩ := visible_clock hQ hvy hout
  have h0 : (boundaryPassage k g.β (Ψ (refVisible k e g p f₀ a₀ h)).2).pos 0 ∉ M := fun hm => by
    have him : 0 < ((boundaryPassage k g.β (Ψ (refVisible k e g p f₀ a₀ h)).2).pos 0).im := hMH hm
    rw [hb.2.2.2] at him
    exact lt_irrefl _ him
  have hev : ∀ᶠ u in 𝓝[Ico (0 : ℝ) 1] 0,
      (boundaryPassage k g.β (Ψ (refVisible k e g p f₀ a₀ h)).2).pos u ∈ Mᶜ :=
    (hb.1 0 ⟨le_rfl, one_pos⟩).preimage_mem_nhdsWithin (hM.isOpen_compl.mem_nhds h0)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hδ : min (ε / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hε) one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one⟩
  have hδM : ∀ u ∈ Icc (0 : ℝ) (min (ε / 2) (1 / 2)),
      (boundaryPassage k g.β (Ψ (refVisible k e g p f₀ a₀ h)).2).pos u ∉ M := fun u hu =>
    hsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact (hu.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε),
      hu.1, hu.2.trans_lt hδ.2⟩
  obtain ⟨r, hr, h1, h2, h3⟩ := exists_good_cut hQ.gen hQ.cont hQ.zero hQ.life hqc hqm hqr hvy.mem
    hs.bij.injOn hδ hδM
  exact ⟨r, hr, q 0, hq0, h1, h2, h3⟩

private theorem cast_fld44 {U V : Window} (h : U = V) (x : Fld U) :
    cast (congrArg Fld h) x = h ▸ x := by
  subst h
  rfl

/-- On one fiber: a sample with the past of `h₀` up to the cut has its future in a null set, or it
is not in the bad set. -/
theorem fiber_bad44 {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k) (hg : g.ordered k e)
    {F : Policy44} (hf : Borel44 F) {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {sx sy : ℝ≥0} (hsx : 0 < sx) (hsy : 0 < sy) {E : Set HField}
    {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ} {M P : Set ℂ} (hM : IsCompact M)
    (hP : IsCompact P) (hMW : M ⊆ points p.obsWin) (i : ℕ) (uq q : ℚ) {φ : ℂ → ℂ}
    (hφm : Measurable φ) (hφc : ContinuousOn φ M) (hφi : InjOn φ M)
    {S : Set (Curve × Fld (hCap 2))} (hS : MeasurableSet S)
    (hS0 : localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)) S = 0)
    {c : Curve} {pk : Pocket} (hsp : SinglePocket e c pk) {r : ℚ} (hr : 0 < r) {h₀ : HField}
    (hE₀ : h₀ ∈ E) (hG₀ : FiberGood k e g p Ψ sx sy E f₀ a₀ h₀)
    (hh₀ : HeldAt k (e.sign * g.height k) e c pk h₀) (hok : CutOk44 k e g M sy f₀ c pk r h₀) :
    ∃ Bad : Set (Curve × HField),
      paired k (Word.one e.opp (cutPos e.opp (e.sign * g.height k / lam k - 2)
        (heldPair k (e.sign * g.height k) e pk h₀).1 (r : ℝ).toNNReal)
        (e.sign * g.height k / lam k - 2)) Bad = 0 ∧
      ∀ h ∈ E, (h ∈ clear44 k e g p Ψ f₀ a₀ M ∧ ∃ o ∈ S,
          vrel44 F φ e k g.β p.obsWin M P i uq q
            (boundaryPassage k g.α (Ψ (refVisible k e g p f₀ a₀ h)).1)
            (boundaryPassage k g.β (Ψ (refVisible k e g p f₀ a₀ h)).2)
            (refVisible k e g p f₀ a₀ h) o) →
        FiberGood k e g p Ψ sx sy E f₀ a₀ h → HeldAt k (e.sign * g.height k) e c pk h →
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
  simp only [← hd, ← hr'] at hh₀ hQ₀ hT₀ hTr hrH hmiss hS0 ⊢
  simp only [← hb] at hQ₀ hS0 ⊢
  set Q₀ : Stage := (heldPair k d e pk h₀).1 with hQ₀def
  obtain ⟨hℓ, hPc, hPd, -, -, -, hPi, -, -, -, -⟩ := cutMap_facts hQ₀ hr0 hrH
  set ℓ : ℝ := cutScale e.opp Q₀ b r' with hℓdef
  obtain ⟨Φ_q, Φm, f₁, g₁, V, mΦ_q, mΦm, mf₁, mg₁, hVo, hcont, hΦl, hΦd, hΦm, hf₁, hg₁, hV⟩ :=
    exists_fixed_read hPc hPd (hPi.mono subset_union_left) hs₀.diff hs₀.bij.injOn
  have h0M : ∀ z ∈ M, z ≠ 0 := fun z hz h => by
    have him : 0 < z.im := p.obsWin_sub_H (hMW hz)
    rw [h, Complex.zero_im] at him
    exact lt_irrefl _ him
  have hpt : Continuous pt := OnePoint.continuous_coe
  set A₀ : Set ℂ :=
    M ∩ pt ⁻¹' ((Ψ (refVisible k e g p f₀ a₀ h₀)).1.run '' Icc 0 (uq : ℝ)) with hA₀
  have hA : IsCompact A₀ :=
    hM.inter_right (((isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed).preimage hpt)
  obtain ⟨Fh, argh, hF, harg, hread⟩ := exists_hist_policy_F_arg
    (Word.one e.opp e.opp.sign b).left.length (Word.one e.opp e.opp.sign b).right.length hf i hM
    hP hA hφm hφc hφi mΦ_q mf₁ (g := g₁ ∘ Φm) (mg₁.comp mΦm) hVo hcont
  have hae : ∀ᵐ x ∂coupled k (Word.one e.opp e.opp.sign b), LandingGood k b e S Fh argh x := by
    subst hb
    exact ae_landingGood hk hd0 Fh argh hF harg hS hS0
  have hcut := ae_cut_stage hk.1 e.opp b hℓ hae
  rw [hℓdef, sign_mul_cutScale, ← hℓdef] at hcut
  refine ⟨_, ae_iff.1 hcut, fun h hE hN hG hh hpast hgood => ?_⟩
  obtain ⟨hcl, o, hoS, hv⟩ := hN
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
  have hPQ : cutMap pk Q r' ℓ = cutMap pk Q₀ r' ℓ :=
    cutMap_congr hQ.cont hQ₀.cont (fun s hs' => ((hagree s hs').2).symm) ℓ
  -- the stage after the cut
  obtain ⟨⟨⟨c1, c2, c3, c4⟩, ⟨βc, hsle⟩, hland⟩, hpath⟩ := hgood
  have hcs : CutStage e.opp b Q r' (cutStageOf k e.opp b ℓ (cutFuture k r' (heldPair k d e pk h)).2) :=
    { gen := c1, cont := c2, zero := c3, life := c4
      path := by
        rw [hℓQ]
        exact hpath }
  have himage : f₀ h₀ '' H = f₀ h '' H := hff.image_eq
  subst hb
  obtain ⟨τ, L, f, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ :=
    transition44 hk hg hd hsx hsy hs (F := F) (i := i) (uq := uq) (q := q) (o := o) hM hP hMW
      hcl.2 hv hQ
      (by
        rw [hd]
        exact shift_refVisible hs.diff hs.bij.injOn (fun z hz => (hs.bij.mapsTo hz).1) hs.lift.1)
      hr0 (by rw [← (hagree r' le_rfl).1]; exact hrH) hT (by rw [← hTT]; exact hTr)
      (fun t ht z hz he => by
        rw [← hTT] at ht
        refine hmiss t ht z hz ?_
        rw [hff hz, he]
        unfold chartRead
        rw [(hagree t ht.2).1])
      (hG.angles hE) hcs hsle (h_B := incField d e h) (Φ_q := Φ_q) (Φm := Φm)
      (g₁ := g₁) (V := V)
      (by rw [hℓQ, hPQ]; exact hΦl) (by rw [hℓQ, hPQ]; exact hΦd) (by rw [hℓQ, hPQ]; exact hΦm)
      (fun z hz => by rw [← hff hz]; exact hg₁ z hz)
      (by rw [hℓQ, hPQ, ← himage]; exact hV)
  rw [hℓQ] at l9
  obtain ⟨K, ⟨hKt, hKη⟩, -, hKc, hnot⟩ := hland τ l1
  have hKtrack : (histStage K).η '' Icc 0 (histTime K) =
      (cutStageOf k e.opp (d / lam k - 2) ℓ (cutFuture k r' (heldPair k d e pk h)).2).track τ := by
    rw [hKt]
    refine image_congr fun s hs' => ?_
    rw [hKη s, min_eq_left hs'.2]
  have hKtip : (histStage K).η (histTime K) =
      (cutStageOf k e.opp (d / lam k - 2) ℓ (cutFuture k r' (heldPair k d e pk h)).2).η τ := by
    rw [hKt, hKη τ, min_self]
  -- the past of the box, read with the compact part of the first line
  have hset : ∀ B : Set ℂ, M ∩ (A₀ ∪ B) =
      M ∩ (value '' ((Ψ (refVisible k e g p f₀ a₀ h)).1.run '' Icc 0 (uq : ℝ)) ∪ B) := by
    intro B
    ext z
    refine and_congr_right fun hz => or_congr_left ?_
    rw [hA₀, hY]
    constructor
    · exact fun h1 => ⟨pt z, h1.2, rfl⟩
    · rintro ⟨x, hx, hxz⟩
      refine ⟨hz, ?_⟩
      induction x using OnePoint.rec with
      | infty => exact absurd hxz.symm (h0M z hz)
      | coe y =>
        have hyz : y = z := hxz
        subst hyz
        exact hx
  obtain ⟨m1, m2, m3⟩ := hread K f L l10 (by rw [hKtrack, hset]; exact l11)
    (by rw [hKtrack, hKtip, hset]; exact l12) l4 l6
    (fun z hz => by
      obtain ⟨n2, n3⟩ := l7 z hz
      have hfH : f z ∈ H := p.obsWin_sub_H (hMW (l10 hz))
      rw [hKc, hf₁ _ hfH, hff hfH]
      exact ⟨n2, n3⟩) l8
  refine hnot L l2 l3 l4 l5 m1 m2 m3 ?_
  rw [l9, cast_fld44] at hoS
  exact hoS

/-- **Piece `null44`.** -/
theorem null44 : Null44 := by
  intro k δ_col e g hk hg F hf hFc p Ψ t_L t_R E f₀ a₀ uL_of uR_of I M P hM hP i uq q φ S hS hS0
  by_cases hMW : M ⊆ points p.obsWin
  swap
  · exact Eventually.of_forall fun h hcl => absurd hcl.1 hMW
  by_cases hφi : InjOn (ext44 M φ) M
  swap
  · refine Eventually.of_forall fun h _ o _ hv => hφi ?_
    obtain ⟨-, -, R, f, hR⟩ := hv
    exact hR.2.2.2.2.2.1
  have hMc : IsCompact M := by
    obtain ⟨u, v, ρ, -, rfl⟩ := hM
    exact isCompact_closedBall _ _
  have hPc : IsCompact P := by
    obtain ⟨u, v, ρ, -, rfl⟩ := hP
    exact isCompact_closedBall _ _
  have hres : (ext44 M φ) ∘ ((↑) : M → ℂ) = φ := funext fun z => dif_pos z.2
  have hφc : ContinuousOn (ext44 M φ) M := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (ext44 M φ ∘ ((↑) : M → ℂ))
    rw [hres]
    exact φ.continuous
  have hφm : Measurable (ext44 M φ) :=
    Measurable.dite φ.continuous.measurable measurable_const hMc.isClosed.measurableSet
  set Good := {h : HField | h ∈ E ∧ h ∈ clear44 k e g p Ψ f₀ a₀ M ∧ ∃ o ∈ S,
    vrel44 F (ext44 M φ) e k g.β p.obsWin M P i uq q
      (boundaryPassage k g.α (Ψ (refVisible k e g p f₀ a₀ h)).1)
      (boundaryPassage k g.β (Ψ (refVisible k e g p f₀ a₀ h)).2)
      (refVisible k e g p f₀ a₀ h) o} with hGood
  have hN : NullMeasurableSet Good ((refWordL k (e.sign * g.height k)).field k) := by
    obtain ⟨ok, obs, hok, hobs, hiff⟩ :=
      read44 k g.α g.β e hf hFc p.obsWin I.hΨ (M := M) (P := P) hM hP i uq q
    set B : Set (Fld p.obsWin) := {w | (φ, w) ∈ ok ∧ obs (φ, w) ∈ S} with hB
    have hpair : Measurable fun w : Fld p.obsWin => (φ, w) := measurable_const.prodMk measurable_id
    have hBm : MeasurableSet B := (hpair hok).inter ((hobs.comp hpair) hS)
    have h1 := (clear44_facts hk hg I).1 M hM
    have h2 : NullMeasurableSet (refVisible k e g p f₀ a₀ ⁻¹' B) (refLaw k e g E) :=
      I.hT.nullMeasurable hBm
    have h3 := (nullMeasurableSet_restrict I.hE.nullMeasurableSet).1 (h1.inter h2)
    refine (congrArg (fun C => NullMeasurableSet C
      ((refWordL k (e.sign * g.height k)).field k)) (Set.ext fun h => ?_)).mp h3
    constructor
    · rintro ⟨⟨hcl, hw⟩, hE⟩
      exact ⟨hE, hcl, _, hw.2, (hiff _ _ _).2 ⟨hw.1, rfl⟩⟩
    · rintro ⟨hE, hcl, o, ho, hv⟩
      obtain ⟨hw, he⟩ := (hiff _ _ _).1 hv
      exact ⟨⟨hcl, hw, by rw [he]; exact ho⟩, hE⟩
  have hsx : 0 < refTimeX e t_L t_R := (refTimes_pos I).1
  have hsy : 0 < refTimeY e t_L t_R := (refTimes_pos I).2
  have hang : ∀ᵐ h ∂refLaw k e g E, CutAngles k e g (f₀ h) (a₀ h)
      (refReceiver k e g h) (refIncoming k e g h) (Ψ (refVisible k e g p f₀ a₀ h)) :=
    (ae_refSample hg I.geom I.graph).mono fun h hs => cutAngles_of_refSample hs hsy
  have hmain := ae_notMem_of_cuts hk hg.2.2 e hN (ae_fiberGood hk hg I hang)
    (ok := CutOk44 k e g M (refTimeY e t_L t_R) f₀)
    (fun c pk hsp h hh hG hheld => by
      obtain ⟨o, -, hv⟩ := hh.2.2
      exact exists_cutOk44 hsy hMc.isClosed (hMW.trans p.obsWin_sub_H) hsp hh.1 hG hv.2.1 hheld)
    (fun c pk hsp r hr h₀ hh₀ hG₀ hheld₀ hcut => by
      obtain ⟨Bad, h1, h2⟩ := fiber_bad44 hk hg hf hsx hsy hMc hPc hMW i uq q hφm hφc hφi hS hS0
        hsp hr hh₀.1 hG₀ hheld₀ hcut
      exact ⟨Bad, h1, fun h hh hG hheld hpast => h2 h hh.1 hh.2 hG hheld hpast⟩)
  exact (ae_restrict_iff' I.hE).2 (hmain.mono fun h hh hE hcl o ho hv => hh ⟨hE, hcl, o, ho, hv⟩)

end IGBlueprint.Lib.N34_4
