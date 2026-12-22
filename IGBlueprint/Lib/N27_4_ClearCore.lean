import IGBlueprint.Lib.N27_4_RefSample
import IGBlueprint.Lib.N27_4_VisibleClock
import IGBlueprint.Lib.N27_4_CutPocket
import IGBlueprint.Lib.N27_4_CutVisible
import IGBlueprint.Lib.N27_4_Transition
import IGBlueprint.Lib.N27_4_CutRead
import IGBlueprint.Lib.N27_4_HistIdentity
import IGBlueprint.Lib.N27_4_FixedRead
import IGBlueprint.Lib.N27_4ClearMeas

/-! One sample of the reference pair with a clear cap, cut at one time (Node 27.4, H4). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (H Hbar)

/-- The angle clause of every cut of one sample (H3d). -/
def CutAngles (k : ℝ) (e : Side) (g : GatePair) (f : ℂ → ℂ) (α : ℂ → ℝ) (A B : Stage)
    (Y : Curve × Curve) : Prop :=
  ∀ (pk : Pocket) (Q : Stage), HeldPocket k (e.sign * g.height k / lam k - 2) e pk A B Q →
    ∀ (r : ℝ≥0) (Qc : Stage), 0 < r → Q.η r ∈ H →
      CutStage e.opp (e.sign * g.height k / lam k - 2) Q r Qc →
      ∀ (X : ℝ → ℝ) (φ : ℝ → ℝ≥0) (s₁ t₀ : ℝ),
        let ℓ := cutScale e.opp Q (e.sign * g.height k / lam k - 2) r
        N27_4HeldCut.PocketCut e.opp.sign Qc (cutMap pk Q r ℓ) f (fun u => value (Y.1.run u))
          (fun u => value (Y.2.run u)) X φ s₁ t₀ →
        0 < t₀ → cutMap pk Q r ℓ '' H ⊆ f '' H →
        f (value (Y.2.run t₀)) = chartRead pk.chart Q r →
        N27_4HeldCut.CutAngle Qc (cutMap pk Q r ℓ) f (cutArg pk Q r ℓ) α
          (fun u => value (Y.2.run u)) φ t₀ (boundaryPassage k g.β Y.2).arg

/-- Every reference sample satisfies the angle clause (H3d). -/
theorem cutAngles_of_refSample {δ_col k : ℝ} {e : Side} {g : GatePair}
    {p : CorridorNestSpec g δ_col} {sx sy : ℝ≥0} {f : ℂ → ℂ} {α : ℂ → ℝ} {A B : Stage}
    {Y : Curve × Curve} (hs : RefSample k e g p sx sy f α A B Y) (hsy : 0 < sy) :
    CutAngles k e g f α A B Y := by
  intro pk Q hQ r Qc hr hrH _ X φ s₁ t₀ ℓ hcut ht₀ hsub _
  exact cutAngle_of_refSample hs hsy hQ hr hrH hcut ht₀ hsub

/-- The observed segment and field of a clear cap are those of a landing of the stage after the cut,
and the past of the cap is read on this stage. -/
theorem clear_cap_landing {k d δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) (hd : d = e.sign * g.height k) {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin} {sx sy : ℝ≥0}
    (hsx : 0 < sx) (hsy : 0 < sy) {f : ℂ → ℂ} {α : ℂ → ℝ} {A B : Stage}
    (hs : RefSample k e g p sx sy f α A B (Ψ w)) (hw : w ∈ localRec_Bobs Ψ e j)
    (hside : CapSide Ψ j w) (hclear : CapClear f A (localRec_F Ψ j w)) {pk : Pocket} {Q : Stage}
    (hQ : HeldPocket k (d / lam k - 2) e pk A B Q) {h_B : HField}
    (hwe : shift w (g.β * chi k) = coordField p.obsWin f α (chi k) h_B) {r T : ℝ≥0} (hr : 0 < r)
    (hrH : Q.η r ∈ H) (hT : B.η sy = chartRead pk.chart Q T) (hTr : T < r)
    (hmiss : ∀ t ∈ Ioc T r, ∀ z ∈ H, f z = chartRead pk.chart Q t →
      z ∉ Metric.closedBall j.D.center (j.D.rad : ℝ))
    (hang : CutAngles k e g f α A B (Ψ w)) {Qc : Stage}
    (hc : CutStage e.opp (d / lam k - 2) Q r Qc) {Bc : ℝ≥0 → ℝ}
    (hsle : IsIntegratedSLEPath k (Word.one e.opp e.opp.sign (d / lam k - 2)).xL
      (Word.one e.opp e.opp.sign (d / lam k - 2)).xR (Word.one e.opp e.opp.sign (d / lam k - 2)).ρL
      (Word.one e.opp e.opp.sign (d / lam k - 2)).ρR Qc.W
      (fun i => Qc.toDrive.left (Word.one e.opp e.opp.sign (d / lam k - 2)) i)
      (fun i => Qc.toDrive.right (Word.one e.opp e.opp.sign (d / lam k - 2)) i) Bc Qc.life)
    {Φ_q Φm g₁ : ℂ → ℂ} {V : Set ℂ}
    (hΦl : ∀ z ∈ H, Φ_q (cutMap pk Q r (cutScale e.opp Q (d / lam k - 2) r) z) = z)
    (hΦd : DifferentiableOn ℂ Φ_q (cutMap pk Q r (cutScale e.opp Q (d / lam k - 2) r) '' H))
    (hΦm : ∀ z ∈ Hbar, Φm z = cutMap pk Q r (cutScale e.opp Q (d / lam k - 2) r) z)
    (hg₁ : ∀ z ∈ H, g₁ (f z) = z)
    (hV : ∀ z ∈ Hbar, z ∈ V ↔ cutMap pk Q r (cutScale e.opp Q (d / lam k - 2) r) z ∈ f '' H) :
    let w_q := Word.one e.opp e.opp.sign (d / lam k - 2)
    let N := N6_3Nest.semiNest 1
    let h_q := cutField (cutScale e.opp Q (d / lam k - 2) r) (Q.active k (pk.inPocket k h_B) r)
    ∃ (τ : ℝ≥0) (L : Launch),
      Qc.landingEnd w_q e.opp (d / lam k - 2) τ ∧ L.word = Qc.reword w_q τ ∧
      L.word = Word.one e.opp 0 (d / lam k - 2) ∧ L.valid N ∧
      (Launch.mk (Word.one e.opp 0 (d / lam k - 2)) id (fun _ => 0)).matchesOn N k L ∧
      DifferentiableOn ℂ (localCoord L.embed) (Metric.ball 0 4) ∧
      (∀ z ∈ halfDisk 4, localRec_F Ψ j w z ∈ H ∧
        Φ_q (f (localRec_F Ψ j w z)) ∈ (N37_3.lchart Qc.toDrive.realDriver τ).dom ∧
        localCoord L.embed z =
          (N37_3.lchart Qc.toDrive.realDriver τ).1 (Φ_q (f (localRec_F Ψ j w z)))) ∧
      (∀ z ∈ halfDisk 2, L.arg z = vertDerivArgLift (deriv (localCoord L.embed)) z) ∧
      CapReads k e Ψ j w ∧
      localRec_segObs Ψ e k j w = (L.segment N (Qc.liftedFuture τ),
        cast (congrArg Fld (show N.middle.inside = hCap 2 by
          change hCap (2 * 1) = hCap 2
          norm_num)) (L.localField N k (Qc.active k h_q τ))) ∧
      localRec_Kpre Ψ j w = rotMobiusDiskToH j.D (pythUnit j.u) ''
        (rotCompactBase j.D (pythUnit j.u) ∩
          (value '' ((Ψ w).1.run '' Icc 0 1) ∪ (g₁ ∘ Φm) '' (V ∩ Qc.track τ))) ∧
      value ((Ψ w).2.run (localRec_tRec Ψ j w)) = g₁ (Φm (Qc.η τ)) := by
  intro w_q N h_q
  obtain ⟨hx1, hx2, hx3, τx, hvx⟩ := hs.read_x hsx
  obtain ⟨hy1, hy2, hy3, τy, hvy⟩ := hs.read_y hsy
  have hHO : ∀ {c : Curve}, MapsTo c.run (Ioc 0 1) half → ∀ u ∈ Ioc (0 : ℝ) 1, c.run u ≠ pole := by
    intro c hc' u hu he
    obtain ⟨z, -, hz⟩ := hc' hu
    exact OnePoint.coe_ne_infty z (hz.trans he)
  have hfx : ∀ u ∈ Icc (0 : ℝ) 1, (Ψ w).1.run u ≠ pole := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      change (Ψ w).1.start ≠ pole
      rw [hx2]
      exact OnePoint.coe_ne_infty _
    · exact hHO hx3 u ⟨h, hu.2⟩
  have hfy : ∀ u ∈ Icc (0 : ℝ) 1, (Ψ w).2.run u ≠ pole := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      change (Ψ w).2.start ≠ pole
      rw [hy2]
      exact OnePoint.coe_ne_infty _
    · exact hHO hy3 u ⟨h, hu.2⟩
  have hfx' : ∀ u ∈ Ico (0 : ℝ) 1, (Ψ w).1.run u ≠ pole := fun u hu => hfx u ⟨hu.1, hu.2.le⟩
  have hfy' : ∀ u ∈ Ico (0 : ℝ) 1, (Ψ w).2.run u ≠ pole := fun u hu => hfy u ⟨hu.1, hu.2.le⟩
  obtain ⟨hqt, ht1, -, -, -, -, -, -, -, -, -, -, -, hFb⟩ :=
    localRec_times_of_Bobs (k := k) hw hx1 hy1 hfx' hfy'
  have hrad : 0 < (j.D.rad : ℝ) := j.hDv.1
  have ht0 : 0 < localRec_tRec Ψ j w := j.hq_inc.1.trans hqt
  have htI : localRec_tRec Ψ j w ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht1.le⟩
  have htip : value ((Ψ w).2.run (localRec_tRec Ψ j w)) ∈
      Metric.closedBall j.D.center (j.D.rad : ℝ) := by
    have h1 : dist (value ((Ψ w).2.run (localRec_tRec Ψ j w))) j.D.center < (j.D.rad : ℝ) * 3 / 4 :=
      hw.2.2.2.2.2.2.2.2.1
    rw [Metric.mem_closedBall]
    linarith
  -- the corridor chart misses both stopped curves
  have hbh : BijOn f IGBlueprint.H (IGBlueprint.H \ insert 0 (refHull A B sx sy)) := by
    have h1 : IGBlueprint.H \ insert 0 (refHull A B sx sy) = IGBlueprint.H \ refHull A B sx sy := by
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
  have hsubA : A.track sx ⊆ insert 0 (refHull A B sx sy) := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h0 : t = 0
    · refine Or.inl ?_
      rw [h0]
      exact hs.receiver.1.1.1
    · obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := hs.receiver
      exact Or.inr (inter_subset_fillH
        ⟨eta_mem_H_of_pos ha1 ha2 ha3 ha4 ha5 ha6 ha7 (pos_iff_ne_zero.2 h0), Or.inl ⟨t, ht, rfl⟩⟩)
  have hsubB : B.track sy ⊆ insert 0 (refHull A B sx sy) := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h0 : t = 0
    · refine Or.inl ?_
      rw [h0]
      exact hs.incoming.1.1.1
    · obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := hs.incoming
      exact Or.inr (inter_subset_fillH
        ⟨eta_mem_H_of_pos ha1 ha2 ha3 ha4 ha5 ha6 ha7 (pos_iff_ne_zero.2 h0), Or.inr ⟨t, ht, rfl⟩⟩)
  -- the visible incoming curve on the clock of the pocket
  obtain ⟨q, -, hqm, hq0, hq1, hqr⟩ :=
    visible_clock hQ hvy fun z hz h => (hbh.mapsTo hz).2 (hsubB h)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hQinj : Function.Injective Q.η := fun s t hst =>
    hQ.simple.1 (by rw [mem_setOf_eq, hQ.life]; exact ENNReal.coe_lt_top)
      (by rw [mem_setOf_eq, hQ.life]; exact ENNReal.coe_lt_top) hst
  have hTq : T = q 0 :=
    injective_chartRead (isReadChart_of_pocket hQ.chord hQ.first hQ.last hQ.receiver.2.2.2.2.2.1)
      hQ.gen hQ.life hQinj (hT.symm.trans hq0)
  have hr1 : r < q 1 := by
    by_contra hle
    have h1 : q 0 < q (localRec_tRec Ψ j w) := hqm h0I (Ioc_subset_Icc_self htI) ht0
    have h2 : q (localRec_tRec Ψ j w) ≤ q 1 :=
      hqm.monotoneOn (Ioc_subset_Icc_self htI) h1I ht1.le
    exact hmiss _ ⟨by rw [hTq]; exact h1, h2.trans (not_lt.1 hle)⟩ _ (hvy.mem htI) (hqr _ htI) htip
  obtain ⟨X, φ, s₁, t₀, hcut, ht₀, hft₀, hback⟩ :=
    cutPocket_facts hQ hr hrH hc hs.diff hbh hsubA hsubB hvx hvy hT hq1 ⟨hTr, hr1⟩
  have hpast : ∀ u ∈ Ioc (0 : ℝ) t₀,
      value ((Ψ w).2.run u) ∉ Metric.closedBall j.D.center (j.D.rad : ℝ) := fun u hu => by
    obtain ⟨t, ht, he⟩ := hback u hu
    exact hmiss t ht _ (hvy.mem ⟨hu.1, hu.2.trans ht₀.2.le⟩) he
  have hpast' : ∀ u ∈ Icc (0 : ℝ) t₀,
      value ((Ψ w).2.run u) ∉ Metric.closedBall j.D.center (j.D.rad : ℝ) := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      exact fun hx => (not_lt_of_ge (Metric.mem_closedBall.1 hx)) hside.2.2
    · exact hpast u ⟨h, hu.2⟩
  have htt : localRec_tRec Ψ j w ∈ Ioo t₀ 1 := by
    refine ⟨?_, ht1⟩
    by_contra hle
    exact hpast _ ⟨ht0, not_lt.1 hle⟩ htip
  obtain ⟨-, -, hPd, hPl, hPH, hPo, hPi, -, -, hPA, -⟩ := cutMap_facts hQ hr hrH
  have hang' := hang pk Q (by rw [← hd]; exact hQ) r Qc hr hrH (by rw [← hd]; exact hc) X φ s₁ t₀
  rw [← hd] at hang'
  have hℓ : 0 < cutScale e.opp Q (d / lam k - 2) r := (cutMap_facts hQ hr hrH).1
  obtain ⟨τ, L, hτ, hland, hw1, hw2, hval, hwall, harg0, hL4, hLF, hLarg, hRv, hseg⟩ :=
    localRec_landing_and_transition (h_q := h_q) (Φ_q := Φ_q) hk hg hd hw hside hwe
      (fun U ψ θ hm1 _ hd1 hi1 hθ => coordField_cut hQ.chord hQ.gen hQ.cont hQ.zero hQ.life hr hℓ
        h_B U ψ θ hm1 hd1 hi1 hθ)
      hPo (by rintro _ ⟨z, hz, rfl⟩; exact hPH hz) hΦd
      ⟨by rintro _ ⟨z, hz, rfl⟩; rw [hΦl z hz]; exact hz,
        by
          rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
          rw [hΦl z hz, hΦl z' hz'] at h
          rw [h],
        fun z hz => ⟨_, ⟨z, hz, rfl⟩, hΦl z hz⟩⟩
      (fun z hz => ⟨⟨z, hz, rfl⟩, hΦl z hz⟩) hPd hPl hs.diff hs.bij.injOn
      (fun z hz => (hs.bij.mapsTo hz).1) hs.lift (fun _ _ => rfl) hcut hpast hPA hclear hsle hx1 hy1
      (hx3.mono_left Ioo_subset_Ioc_self) (hy3.mono_left Ioo_subset_Ioc_self)
      (im_run_zero_of_start hy2) hfx' hfy' (hang' hcut ht₀.1
        (cutMap_image_subset_of_cut hQ hr hrH hT hTr.le hs.bij hcut) hft₀)
  have hkpre := kpre_eq_of_cut (g := g₁) (Φ := Φm) (V := V) hcut htt hpast' hfx hfy' hg₁
    (fun t => hΦm _ (hcut.η_mem t)) (fun t => hV _ (hcut.η_mem t))
  rw [← hτ] at hkpre
  have hN : N.valid := N6_3Nest.semiNest_valid one_pos
  refine ⟨τ, L, hland, hw1, hw2, hval, matchesOn_id_of_normal hN hw2 hval hwall harg0, hL4,
    fun z hz => ⟨?_, hLF z hz⟩, hLarg, hRv, hseg, hkpre.1, hkpre.2⟩
  -- the cap lies in the disk, which lies in the half plane
  have h1 := Metric.mem_closedBall.1 (hFb hz)
  have h2 : |(localRec_F Ψ j w z).im - j.D.center.im| ≤ dist (localRec_F Ψ j w z) j.D.center := by
    rw [dist_eq_norm, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have h3 : (j.D.rad : ℝ) < j.D.center.im := j.hDv.2.2.1
  have h4 := (abs_le.1 (h2.trans h1)).1
  change 0 < (localRec_F Ψ j w z).im
  linarith

end IGBlueprint.Lib.N27_4
