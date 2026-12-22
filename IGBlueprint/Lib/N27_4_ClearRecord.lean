import IGBlueprint.Lib.N27_4StoppedRecord
import IGBlueprint.Lib.N27_4_AngleClause

/-! On the clear events the observed segment and field, together with the receiver, the tip and countably
many chart and angle values, avoid every set whose sections are null for the local reference
(Node 27.4). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (H Hbar)
open InteractingSLE.LocalExt

/-- The receiver, the tip of the incoming curve at the recording time, and the chart and angle values of
a local record at the points `z n`. -/
def recordOf {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (z : ℕ → ℂ) (w : Fld p.obsWin) :
    Curve × ℂ × (ℕ → ℂ × ℝ) :=
  ((Ψ w).1, value ((Ψ w).2.run (localRec_tRec Ψ j w)),
    fun n => (localRec_F Ψ j w (z n), localRec_arg Ψ j w (z n)))

theorem measurable_recordOf {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} (hΨ : Measurable Ψ) (j : LocalRecSpec p) (z : ℕ → ℂ) :
    Measurable (recordOf Ψ j z) := by
  obtain ⟨-, -, -, -, -, -, hF, harg, -⟩ := measurable_localRec_maps Ψ hΨ j
  obtain ⟨ht, -, -⟩ := measurable_localRec_times Ψ hΨ j
  exact (measurable_fst.comp hΨ).prodMk ((N1_1.measurable_value.comp
    (measurable_curve_run_uncurry.comp (ht.prodMk (measurable_snd.comp hΨ)))).prodMk
      (measurable_pi_iff.2 fun n => (hF (z n)).prodMk (harg (z n))))

private theorem cast_fld_record {U V : Window} (h : U = V) (x : Fld U) :
    cast (congrArg Fld h) x = h ▸ x := by
  subst h
  rfl

/-- The stage after the cut has the properties used at the landing, with the record of its past. -/
def LandingRecord {X : Type} (k b : ℝ) (e : Side) (S : Set (X × Curve × Fld (hCap 2)))
    (F : DrivingHist (Word.one e.opp e.opp.sign b).left.length
      (Word.one e.opp e.opp.sign b).right.length → ℂ → ℂ)
    (arg : DrivingHist (Word.one e.opp e.opp.sign b).left.length
      (Word.one e.opp e.opp.sign b).right.length → ℂ → ℝ)
    (J : DrivingHist (Word.one e.opp e.opp.sign b).left.length
      (Word.one e.opp e.opp.sign b).right.length → X) (x : Stage × HField) : Prop :=
  let w_q := Word.one e.opp e.opp.sign b
  let N := N6_3Nest.semiNest 1
  let castCap : Fld N.middle.inside → Fld (hCap 2) := fun u =>
    (show N.middle.inside = hCap 2 by change hCap (2 * 1) = hCap 2; norm_num) ▸ u
  (x.1.generated ∧ Continuous x.1.W ∧ x.1.W 0 = 0 ∧ x.1.life = ⊤) ∧
  (∃ β : ℝ≥0 → ℝ, IsIntegratedSLEPath k w_q.xL w_q.xR w_q.ρL w_q.ρR x.1.W
    (fun i => x.1.toDrive.left w_q i) (fun i => x.1.toDrive.right w_q i) β x.1.life) ∧
  ∀ τ : ℝ≥0, x.1.landingEnd w_q e.opp b τ →
    ∃ K : DrivingHist w_q.left.length w_q.right.length,
      (histTime K = τ ∧
        ∀ s, (N4_6HistoryRead.histStage K).η s = x.1.η (min s τ)) ∧
      N4_6HistoryRead.histPrefix K = x.1.segment τ ∧
      histChart K = N37_3.lchart x.1.toDrive.realDriver τ ∧
      ∀ L : Launch, L.word = x.1.reword w_q τ → L.word = Word.one e.opp 0 b → L.valid N →
        (Launch.mk (Word.one e.opp 0 b) id (fun _ => 0)).matchesOn N k L →
        EqOn (F K) (localCoord L.embed) (points N.middle.inside) →
        EqOn (arg K) L.arg (points N.middle.inside) →
        (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ Hbar ∧
          Tendsto (fun u => pt (F K u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
        (J K, L.segment N (x.1.liftedFuture τ),
          castCap (L.localField N k (x.1.active k x.2 τ))) ∉ S

theorem ae_landingRecord {X : Type} [MeasurableSpace X] {k d : ℝ} {e : Side} (hk : flowing k) (hd : 0 < d)
    (F : DrivingHist (Word.one e.opp e.opp.sign (d / lam k - 2)).left.length
      (Word.one e.opp e.opp.sign (d / lam k - 2)).right.length → ℂ → ℂ)
    (arg : DrivingHist (Word.one e.opp e.opp.sign (d / lam k - 2)).left.length
      (Word.one e.opp e.opp.sign (d / lam k - 2)).right.length → ℂ → ℝ)
    (hF : Measurable fun x : DrivingHist _ _ × ℂ => F x.1 x.2)
    (harg : Measurable fun x : DrivingHist _ _ × ℂ => arg x.1 x.2)
    (J : DrivingHist (Word.one e.opp e.opp.sign (d / lam k - 2)).left.length
      (Word.one e.opp e.opp.sign (d / lam k - 2)).right.length → X) (hJ : Measurable J)
    {S : Set (X × Curve × Fld (hCap 2))} (hS : MeasurableSet S)
    (hS0 : ∀ i : X, localReference k (Word.one e.opp 0 (d / lam k - 2)) (Prod.mk i ⁻¹' S) = 0) :
    ∀ᵐ x ∂coupled k (Word.one e.opp e.opp.sign (d / lam k - 2)),
      LandingRecord k (d / lam k - 2) e S F arg J x := by
  have hm : -2 < d / lam k - 2 := by linarith [div_pos hd (N4_3.lam_pos hk.1)]
  have hray : e.opp.sign ∈ insert 0 e.opp.ray := by
    refine Or.inr ?_
    change 0 < e.opp.sign * e.opp.sign
    rw [sign_sq]
    exact one_pos
  have hleg : (Word.one e.opp e.opp.sign (d / lam k - 2)).legal := N23_1.legal_one_of_side hray hm
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  filter_upwards [ae_coupled_stage hko hleg, N4_6BankSample.ae_bank_stage hko
    (N5_2.ready_of_legal hleg), (ae_boundary_receiving_record hk hd F arg hF harg J hJ hS hS0).2] with x h1 h2 h3
  exact ⟨h1, h2.2.2.2.2.2, h3⟩

/-- On one fiber: a sample with the past of `h₀` up to the cut has its future in a null set, or its
record together with the observed segment and field avoids `S`. -/
theorem fiber_record {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k) (hg : g.ordered k e)
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p}
    {sx sy : ℝ≥0} (hsx : 0 < sx) (hsy : 0 < sy) {E : Set HField} {f₀ : HField → ℂ → ℂ}
    {a₀ : HField → ℂ → ℝ} (z : ℕ → ℂ)
    {S : Set ((Curve × ℂ × (ℕ → ℂ × ℝ)) × Curve × Fld (hCap 2))} (hS : MeasurableSet S)
    (hS0 : ∀ i, localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2))
      (Prod.mk i ⁻¹' S) = 0)
    {c : Curve} {pk : Pocket} (hsp : SinglePocket e c pk) {r : ℚ} (hr : 0 < r) {h₀ : HField}
    (hE₀ : h₀ ∈ E) (hG₀ : FiberGood k e g p Ψ sx sy E f₀ a₀ h₀)
    (hh₀ : HeldAt k (e.sign * g.height k) e c pk h₀) (hok : CutOk k e g j sy f₀ c pk r h₀) :
    ∃ Bad : Set (Curve × HField),
      paired k (Word.one e.opp (cutPos e.opp (e.sign * g.height k / lam k - 2)
        (heldPair k (e.sign * g.height k) e pk h₀).1 (r : ℝ).toNNReal)
        (e.sign * g.height k / lam k - 2)) Bad = 0 ∧
      ∀ h ∈ E, h ∈ clearEvent k e g p Ψ f₀ a₀ j →
        FiberGood k e g p Ψ sx sy E f₀ a₀ h → HeldAt k (e.sign * g.height k) e c pk h →
        cutPast e.opp (e.sign * g.height k / lam k - 2) (r : ℝ).toNNReal
            (heldPair k (e.sign * g.height k) e pk h) =
          cutPast e.opp (e.sign * g.height k / lam k - 2) (r : ℝ).toNNReal
            (heldPair k (e.sign * g.height k) e pk h₀) →
        cutFuture k (r : ℝ).toNNReal (heldPair k (e.sign * g.height k) e pk h) ∈ Bad ∨
          (recordOf Ψ j z (refVisible k e g p f₀ a₀ h),
            localRec_segObs Ψ e k j (refVisible k e g p f₀ a₀ h)) ∉ S := by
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
  obtain ⟨F, arg, hF, harg, hread⟩ := exists_hist_localRec_F_arg
    (Word.one e.opp e.opp.sign b).left.length (Word.one e.opp e.opp.sign b).right.length j mΦ_q mΦm
    mf₁ mg₁ hVo hcont (Ψ (refVisible k e g p f₀ a₀ h₀)).1
  obtain ⟨J, hJ, hJe⟩ : ∃ J : DrivingHist (Word.one e.opp e.opp.sign b).left.length
      (Word.one e.opp e.opp.sign b).right.length → Curve × ℂ × (ℕ → ℂ × ℝ), Measurable J ∧
      ∀ K, J K = ((Ψ (refVisible k e g p f₀ a₀ h₀)).1,
        g₁ (Φm ((N4_6HistoryRead.histStage K).η (histTime K))),
        fun n => (histPull j (Ψ (refVisible k e g p f₀ a₀ h₀)).1 g₁ Φm V K (z n),
          histArg j (Ψ (refVisible k e g p f₀ a₀ h₀)).1 g₁ Φm V K (z n))) :=
    ⟨_, measurable_const.prodMk ((measurable_histTip_point mΦm mg₁).prodMk
      (measurable_pi_iff.2 fun n => (measurable_histPull _ _ j _ hVo mΦm mg₁ hcont (z n)).prodMk
        (measurable_histArg _ _ j _ hVo mΦm mg₁ hcont (z n)))), fun _ => rfl⟩
  have hae : ∀ᵐ x ∂coupled k (Word.one e.opp e.opp.sign b), LandingRecord k b e S F arg J x := by
    subst hb
    exact ae_landingRecord hk hd0 F arg hF harg J hJ hS hS0
  have hcut := ae_cut_stage hk.1 e.opp b hℓ hae
  rw [hℓdef, sign_mul_cutScale, ← hℓdef] at hcut
  refine ⟨_, ae_iff.1 hcut, fun h hE hcl hG hh hpast => or_iff_not_imp_left.2 fun hgood' => ?_⟩
  have hgood := Classical.not_not.1 hgood'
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
  obtain ⟨τ, L, l1, l2, l3, l4, l5, l6, l7, l8, -, l10, l11, l12⟩ :=
    clear_cap_landing hk hg hd hsx hsy hs hcl.1 hcl.2.2 hcl.2.1 hQ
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
  rw [hℓQ] at l10
  obtain ⟨K, ⟨hKt, hKη⟩, -, hKc, hnot⟩ := hland τ l1
  have hKtrack : (N4_6HistoryRead.histStage K).track (histTime K) =
      (cutStageOf k e.opp (d / lam k - 2) ℓ (cutFuture k r' (heldPair k d e pk h)).2).track τ := by
    rw [hKt]
    refine image_congr fun s hs' => ?_
    rw [hKη s, min_eq_left hs'.2]
  have hKtip : (N4_6HistoryRead.histStage K).η (histTime K) =
      (cutStageOf k e.opp (d / lam k - 2) ℓ (cutFuture k r' (heldPair k d e pk h)).2).η τ := by
    rw [hKt, hKη τ, min_self]
  have hpre : localRec_Kpre Ψ j (refVisible k e g p f₀ a₀ h) = rotMobiusDiskToH j.D (pythUnit j.u) ''
      (rotCompactBase j.D (pythUnit j.u) ∩
        (value '' ((Ψ (refVisible k e g p f₀ a₀ h₀)).1.run '' Icc 0 1) ∪
          (g₁ ∘ Φm) '' (V ∩ (N4_6HistoryRead.histStage K).track (histTime K)))) := by
    rw [hKtrack, hY]
    exact l11
  have hend : value ((Ψ (refVisible k e g p f₀ a₀ h)).2.run
      (localRec_tRec Ψ j (refVisible k e g p f₀ a₀ h))) =
      g₁ (Φm ((N4_6HistoryRead.histStage K).η (histTime K))) := by
    rw [hKtip]
    exact l12
  obtain ⟨m1, m2, m3⟩ := hread K Ψ (refVisible k e g p f₀ a₀ h) L hpre hend l4 l6
    (fun z hz => by
      obtain ⟨n1, n2, n3⟩ := l7 z hz
      rw [hKc, hf₁ _ n1, hff n1]
      exact ⟨n2, n3⟩) l8
  have hJK : J K = recordOf Ψ j z (refVisible k e g p f₀ a₀ h) := by
    rw [hJe]
    exact Prod.ext hY (Prod.ext hend.symm (funext fun n => Prod.ext
      (histPull_eq Ψ j _ g₁ Φm V K _ hpre hend (z n))
      (histArg_eq Ψ j _ g₁ Φm V K _ hpre hend (z n))))
  intro hSmem
  refine hnot L l2 l3 l4 l5 m1 m2 m3 ?_
  rw [l10, cast_fld_record] at hSmem
  rw [hJK]
  exact hSmem

def ClearRecordTest {δ : ℝ} (k : ℝ) (e : Side) (g : GatePair)
    (p : CorridorNestSpec g δ) (Ψ : Fld p.obsWin → Curve × Curve)
    (E : Set HField) (f₀ : HField → ℂ → ℂ) (a₀ : HField → ℂ → ℝ) : Prop :=
  ∀ (j : LocalRecSpec p) (z : ℕ → ℂ)
    (S : Set ((Curve × ℂ × (ℕ → ℂ × ℝ)) × Curve × Fld (hCap 2))),
    MeasurableSet S →
    (∀ i, localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2))
      (Prod.mk i ⁻¹' S) = 0) →
    ∀ᵐ h ∂refLaw k e g E, h ∈ clearEvent k e g p Ψ f₀ a₀ j →
      let w := refVisible k e g p f₀ a₀ h
      let i := ((Ψ w).1, value ((Ψ w).2.run (localRec_tRec Ψ j w)),
        fun n => (localRec_F Ψ j w (z n), localRec_arg Ψ j w (z n)))
      (i, localRec_segObs Ψ e k j w) ∉ S

/-- The record version of H4, as soon as the angle clause holds for every cut. -/
theorem clearRecordTest_of_angles {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {t_L t_R : ℚ} {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {uL_of uR_of : HField → ℝ} (hc : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of)
    (hang : ∀ᵐ h ∂refLaw k e g E, CutAngles k e g (f₀ h) (a₀ h)
      (refReceiver k e g h) (refIncoming k e g h) (Ψ (refVisible k e g p f₀ a₀ h))) :
    ClearRecordTest k e g p Ψ E f₀ a₀ := by
  intro j z S hS hS0
  obtain ⟨hsx, hsy⟩ := refTimes_pos hc
  have hN := nullMeasurableSet_clear_inter hg hc j (((measurable_recordOf hc.hΨ j z).prodMk
    (measurable_localRec_segObs (k := k) (e := e) Ψ hc.hΨ j)) hS)
  have hmain := ae_notMem_of_cuts hk hg.2.2 e hN (ae_fiberGood hk hg hc hang)
    (ok := CutOk k e g j (refTimeY e t_L t_R) f₀)
    (fun c pk hsp h hh hG hheld => exists_cutOk hsy hsp hh.1 hG hh.2.1.2.2 hheld)
    (fun c pk hsp r hr h₀ hh₀ hG₀ hheld₀ hok => by
      obtain ⟨Bad, h1, h2⟩ := fiber_record hk hg hsx hsy z hS hS0 hsp hr hh₀.1 hG₀ hheld₀ hok
      exact ⟨Bad, h1, fun h hh hG hheld hpast =>
        (h2 h hh.1 hh.2.1 hG hheld hpast).resolve_right fun hx => hx hh.2.2⟩)
  exact (ae_restrict_iff' hc.hE).2 (hmain.mono fun h hh hE hcl hSm => hh ⟨hE, hcl, hSm⟩)

/-- On every clear event the record, the observed segment and the field avoid every set whose sections
are null for the local reference. -/
theorem clearRecordTest_of_inputs {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {t_L t_R : ℚ} {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {uL_of uR_of : HField → ℝ} (hc : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of) :
    ClearRecordTest k e g p Ψ E f₀ a₀ :=
  clearRecordTest_of_angles hk hg hc (ae_cutAngles hg hc)

end IGBlueprint.Lib.N27_4
