import IGBlueprint.Lib.N34_4PhysicalTests
import IGBlueprint.Lib.N34_4SlotTransition
import IGBlueprint.Lib.N34_4SlotSupply
import IGBlueprint.Lib.N27_4_ClearNull
import IGBlueprint.Lib.N8_4SmallFirst

/-!
The slot record of a sample whose cut lies before the box is read on the stage after the cut
(task 34.4, deterministic part of `null44`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4
open IGBlueprint.N27_4HeldCut
open InteractingSLE.LocalExt
open QuantumZipper (H Hbar)

/-- On the box, the past of the incoming line up to a time after the cut is read on the stage
after the cut. -/
theorem box_past_eq_of_cut {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ}
    {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ} (h : PocketCut σ Q P f a b X φ s₁ t₀) {M : Set ℂ} {T : ℝ}
    (ht : T ∈ Ioo t₀ 1) (hpast : ∀ u ∈ Icc (0 : ℝ) t₀, b u ∉ M) {g Φ : ℂ → ℂ} {V : Set ℂ}
    (hg : ∀ z ∈ H, g (f z) = z) (hΦ : ∀ t, Φ (Q.η t) = P (Q.η t))
    (hV : ∀ t, Q.η t ∈ V ↔ P (Q.η t) ∈ f '' H) :
    M ∩ b '' Icc 0 T = M ∩ (g ∘ Φ) '' (V ∩ Q.track (φ T)) ∧ (g ∘ Φ) (Q.η (φ T)) = b T := by
  have ht0 : 0 ≤ t₀ := h.t_mem.1
  have hread : ∀ u ∈ Ioo t₀ 1, g (Φ (Q.η (φ u))) = b u := fun u hu => by
    have h1 : f (b u) = P (Q.η (φ u)) := h.φ_eq u hu
    rw [hΦ, ← h1]
    exact hg _ (h.b_H u ⟨ht0.trans_lt hu.1, hu.2⟩)
  refine ⟨Set.ext fun z => and_congr_right fun hz => ⟨?_, ?_⟩, hread T ht⟩
  · rintro ⟨u, hu, rfl⟩
    have hut : t₀ < u := by
      by_contra hle
      exact hpast u ⟨hu.1, not_lt.1 hle⟩ hz
    have huI : u ∈ Ioo t₀ 1 := ⟨hut, hu.2.trans_lt ht.2⟩
    refine ⟨Q.η (φ u), ⟨(hV _).2 ⟨b u, h.b_H u ⟨ht0.trans_lt hut, huI.2⟩, h.φ_eq u huI⟩,
      φ u, ⟨zero_le, ?_⟩, rfl⟩, hread u huI⟩
    exact h.φ_mono.monotoneOn ⟨hut.le, huI.2⟩ ⟨ht.1.le, ht.2⟩ hu.2
  · rintro ⟨_, ⟨hζV, t, htI, rfl⟩, he⟩
    obtain ⟨y, hyH, hy⟩ := (hV t).1 hζV
    have hyz : y = z := by
      rw [← he, ← hg y hyH, hy]
      change g (P (Q.η t)) = g (Φ (Q.η t))
      rw [hΦ]
    subst hyz
    have hφc : ContinuousOn φ (Icc t₀ T) := h.φ_cont.mono (Icc_subset_Ico_right ht.2)
    obtain ⟨u, hu, hut⟩ := intermediate_value_Icc ht.1.le hφc
      (show t ∈ Icc (φ t₀) (φ T) from ⟨by rw [h.φ_zero]; exact zero_le, htI.2⟩)
    rcases hu.1.eq_or_lt with h0 | h0
    · -- the cut point itself lies before the cut
      exfalso
      have ht00 : t = 0 := by rw [← hut, ← h0, h.φ_zero]
      have hη0 : Q.η 0 = ((0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_zero]
        exact h.gen.1.1
      rw [ht00, hη0] at hy
      obtain ⟨v, hv, hvy⟩ := h.P_past 0 (by rw [mul_zero]; exact zero_le_one) y hyH hy.symm
      refine hpast v ⟨hv.1.le, hv.2⟩ ?_
      rw [hvy]
      exact hz
    · have huI : u ∈ Ioo t₀ 1 := ⟨h0, hu.2.trans_lt ht.2⟩
      refine ⟨u, ⟨ht0.trans hu.1, hu.2⟩, ?_⟩
      rw [← hread u huI, hut]
      exact he

/-- The slot record of a sample whose cut lies before the box is read on the stage after the
cut. -/
theorem transition44 {k d δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) (hd : d = e.sign * g.height k) {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {sx sy : ℝ≥0}
    (hsx : 0 < sx) (hsy : 0 < sy) {f₀ : ℂ → ℂ} {α : ℂ → ℝ} {A B : Stage}
    (hs : RefSample k e g p sx sy f₀ α A B (Ψ w)) {F : Policy44} {M P : Set ℂ}
    (hM : IsCompact M) (hP : IsCompact P) (hMW : M ⊆ points p.obsWin)
    (hclear : ∀ t : ℝ≥0, A.η t ∈ f₀ '' interior M →
      A.η t ∈ f₀ '' ((boundaryPassage k g.α (Ψ w).1).pos '' Icc 0 1))
    {φ : ℂ → ℂ} {i : ℕ} {uq q : ℚ} {o : Curve × Fld (hCap 2)}
    (hv : vrel44 F φ e k g.β p.obsWin M P i uq q (boundaryPassage k g.α (Ψ w).1)
      (boundaryPassage k g.β (Ψ w).2) w o) {pk : Pocket} {Q : Stage}
    (hQ : HeldPocket k (d / lam k - 2) e pk A B Q) {h_B : HField}
    (hwe : shift w (g.β * chi k) = coordField p.obsWin f₀ α (chi k) h_B) {r T : ℝ≥0} (hr : 0 < r)
    (hrH : Q.η r ∈ H) (hT : B.η sy = chartRead pk.chart Q T) (hTr : T < r)
    (hmiss : ∀ t ∈ Ioc T r, ∀ z ∈ H, f₀ z = chartRead pk.chart Q t → z ∉ M)
    (hang : CutAngles k e g f₀ α A B (Ψ w)) {Qc : Stage}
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
    (hg₁ : ∀ z ∈ H, g₁ (f₀ z) = z)
    (hV : ∀ z ∈ Hbar, z ∈ V ↔ cutMap pk Q r (cutScale e.opp Q (d / lam k - 2) r) z ∈ f₀ '' H) :
    let w_q := Word.one e.opp e.opp.sign (d / lam k - 2)
    let N := N6_3Nest.semiNest 1
    let h_q := cutField (cutScale e.opp Q (d / lam k - 2) r) (Q.active k (pk.inPocket k h_B) r)
    ∃ (τ : ℝ≥0) (L : Launch) (f : ℂ → ℂ),
      Qc.landingEnd w_q e.opp (d / lam k - 2) τ ∧ L.word = Qc.reword w_q τ ∧
      L.word = Word.one e.opp 0 (d / lam k - 2) ∧ L.valid N ∧
      (Launch.mk (Word.one e.opp 0 (d / lam k - 2)) id (fun _ => 0)).matchesOn N k L ∧
      DifferentiableOn ℂ (localCoord L.embed) (Metric.ball 0 4) ∧
      (∀ z ∈ halfDisk 4,
        Φ_q (f₀ (f z)) ∈ (N37_3.lchart Qc.toDrive.realDriver τ).dom ∧
          localCoord L.embed z = (N37_3.lchart Qc.toDrive.realDriver τ).1 (Φ_q (f₀ (f z)))) ∧
      (∀ z ∈ halfDisk 2, L.arg z = vertDerivArgLift (deriv (localCoord L.embed)) z) ∧
      o = (L.segment N (Qc.liftedFuture τ),
        cast (congrArg Fld (show N.middle.inside = hCap 2 by
          change hCap (2 * 1) = hCap 2
          norm_num)) (L.localField N k (Qc.active k h_q τ))) ∧
      MapsTo f (halfDisk 4) M ∧
      IsClosed (M ∩ (value '' ((Ψ w).1.run '' Icc 0 (uq : ℝ)) ∪ (g₁ ∘ Φm) '' (V ∩ Qc.track τ))) ∧
      EqOn (φ ∘ f) (F i
        (φ '' (M ∩ (value '' ((Ψ w).1.run '' Icc 0 (uq : ℝ)) ∪ (g₁ ∘ Φm) '' (V ∩ Qc.track τ)))
          ∩ P) (φ ((g₁ ∘ Φm) (Qc.η τ)))) (halfDisk 4) := by
  intro w_q N h_q
  have hd0 : 0 < d := by rw [hd]; exact hg.2.2
  obtain ⟨hTa, hTb, R, f, hR, hold, hqi, hgap, -, -, -, -, -, hE, hfc, hfi, hfd, hfm, hopp, hray,
    hdis, hEq, ho⟩ := hv
  set a : Passage := boundaryPassage k g.α (Ψ w).1 with ha_def
  set b : Passage := boundaryPassage k g.β (Ψ w).2 with hb_def
  -- the far time of the record
  have hinc := hR.2.2.2.2.1
  have hfin : R.finish < 1 := hR.2.2.2.1.2.1
  have hinc1 : R.incoming < 1 := hinc.2.trans hfin
  have htailM : b.pos R.incoming ∈ M := by
    obtain ⟨z, hz, hzb⟩ := hR.2.2.2.2.2.2.2.2.2.1 R.incoming ⟨le_rfl, hinc.2⟩
    have hz2 : z ∈ closure (halfDisk 2) := by
      have h1 : z ∈ Metric.ball (0 : ℂ) 2 ∩ closure IGBlueprint.H :=
        ⟨Metric.ball_subset_ball one_le_two hz.2, hz.1⟩
      have h2 := Metric.isOpen_ball.inter_closure h1
      rw [inter_comm] at h2
      exact h2
    have hz4 : z ∈ closure (halfDisk 4) :=
      closure_mono (inter_subset_inter_right _ (Metric.ball_subset_ball (by norm_num))) hz2
    rw [← hzb, ← hE hz2]
    exact interior_subset (hfm hz4)
  have hF : SlotCap f M (Ψ w).1 (Ψ w).2 R.old R.incoming :=
    slotCap_of_data (a := a) (b := b) (uq := (uq : ℝ)) (fun _ => rfl) (fun _ => rfl) hR hM hE hfc
      hfi hfd (hfm.mono_right interior_subset) hopp hray hdis
  -- the sample
  obtain ⟨hx1, hx2, hx3, τx, hvx⟩ := hs.read_x hsx
  obtain ⟨hy1, hy2, hy3, τy, hvy⟩ := hs.read_y hsy
  have hbh : BijOn f₀ IGBlueprint.H (IGBlueprint.H \ insert 0 (refHull A B sx sy)) := by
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
  obtain ⟨cl, -, hclm, hcl0, hcl1, hclr⟩ :=
    visible_clock hQ hvy fun z hz h => (hbh.mapsTo hz).2 (hsubB h)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hQinj : Function.Injective Q.η := fun s t hst =>
    hQ.simple.1 (by rw [mem_setOf_eq, hQ.life]; exact ENNReal.coe_lt_top)
      (by rw [mem_setOf_eq, hQ.life]; exact ENNReal.coe_lt_top) hst
  have hTq : T = cl 0 :=
    injective_chartRead (isReadChart_of_pocket hQ.chord hQ.first hQ.last hQ.receiver.2.2.2.2.2.1)
      hQ.gen hQ.life hQinj (hT.symm.trans hcl0)
  have htI : R.incoming ∈ Ioc (0 : ℝ) 1 := ⟨hinc.1, hinc1.le⟩
  have hr1 : r < cl 1 := by
    by_contra hle
    have h1 : cl 0 < cl R.incoming := hclm h0I (Ioc_subset_Icc_self htI) hinc.1
    have h2 : cl R.incoming ≤ cl 1 := hclm.monotoneOn (Ioc_subset_Icc_self htI) h1I hinc1.le
    exact hmiss _ ⟨by rw [hTq]; exact h1, h2.trans (not_lt.1 hle)⟩ _ (hvy.mem htI)
      (hclr _ htI) htailM
  have hAc : Continuous A.η := N8_4.continuous_eta_of_generated hs.receiver.1
  have hAi : Function.Injective A.η := by
    obtain ⟨ha1, ha2, ha3, ha4, ha5, -, -⟩ := hs.receiver
    exact eta_injective_of_simple ha1 ha2 ha3 ha4 ha5
  obtain ⟨X, ψ, s₁, t₀, hcut, ht₀, hft₀, hback⟩ :=
    cutPocket_facts hQ hr hrH hc hs.diff hbh hsubA hsubB hvx hvy hT hcl1 ⟨hTr, hr1⟩
  have hpast : ∀ u ∈ Ioc (0 : ℝ) t₀, value ((Ψ w).2.run u) ∉ M := fun u hu => by
    obtain ⟨t, ht, he⟩ := hback u hu
    exact hmiss t ht _ (hvy.mem ⟨hu.1, hu.2.trans ht₀.2.le⟩) he
  have h0M : (0 : ℂ) ∉ M := fun h => by
    have him : (0 : ℝ) < (0 : ℂ).im := p.obsWin_sub_H (hMW h)
    exact lt_irrefl _ him
  have hpast' : ∀ u ∈ Icc (0 : ℝ) t₀, value ((Ψ w).2.run u) ∉ M := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      intro hm
      have him : (0 : ℝ) < (b.pos 0).im := p.obsWin_sub_H (hMW hm)
      rw [hTb.2.2.2] at him
      exact lt_irrefl _ him
    · exact hpast u ⟨h, hu.2⟩
  have htt : R.incoming ∈ Ioo t₀ 1 := by
    refine ⟨?_, hinc1⟩
    by_contra hle
    exact hpast _ ⟨hinc.1, not_lt.1 hle⟩ htailM
  obtain ⟨hℓ, -, hPd, hPl, hPH, hPo, hPi, -, -, hPA, -⟩ := cutMap_facts hQ hr hrH
  have hang' := hang pk Q (by rw [← hd]; exact hQ) r Qc hr hrH (by rw [← hd]; exact hc) X ψ s₁ t₀
  rw [← hd] at hang'
  obtain ⟨L, hland, hw1, hw2, hval, hmatch, hdiff, hread, harg, hseg⟩ :=
    slot_transition (k := k) (d := d) (β := g.β) (θ := g.α) (θ' := g.β) (e := e)
      (W₀ := p.obsWin) (M := M) (c₁ := (Ψ w).1) (c₂ := (Ψ w).2) (F := f) (R := R) (w := w)
      (uq := (uq : ℝ)) (q := (q : ℝ)) (Rcv := A) (f₀ := f₀) (Q_q := Qc)
      (P := cutMap pk Q r (cutScale e.opp Q (d / lam k - 2) r)) (Φ_q := Φ_q)
      (Φ_qInv := cutMap pk Q r (cutScale e.opp Q (d / lam k - 2) r))
      (α_q := cutArg pk Q r (cutScale e.opp Q (d / lam k - 2) r)) (h_q := h_q)
      (U_q := cutMap pk Q r (cutScale e.opp Q (d / lam k - 2) r) '' H) (a₀ := α) (h_B := h_B)
      (B_q := Bc) (X := X) (φ_y := ψ) (s₁ := s₁) (t₀ := t₀)
      hk hd0 hF hR hE hMW p.obsWin_sub_H hfm hqi hgap hopp
      (hdis.mono_right subset_union_left) hTa.2.2.1 hAc hAi hclear hcut hpast hPA hsle hwe
      (fun U ψ θ hm1 _ hd1 hi1 hθ => coordField_cut hQ.chord hQ.gen hQ.cont hQ.zero hQ.life hr hℓ
        h_B U ψ θ hm1 hd1 hi1 hθ)
      (by rintro _ ⟨z, hz, rfl⟩; exact hPH hz) hΦd
      (fun z hz => ⟨⟨z, hz, rfl⟩, hΦl z hz⟩) hPd hPl hs.diff hs.bij.injOn
      (fun z hz => (hs.bij.mapsTo hz).1) hs.lift (fun _ _ => rfl)
      (hang' hcut ht₀.1 (cutMap_image_subset_of_cut hQ hr hrH hT hTr.le hs.bij hcut) hft₀)
  obtain ⟨hbox, htip⟩ := box_past_eq_of_cut (M := M) (g := g₁) (Φ := Φm) (V := V) hcut htt hpast'
    hg₁ (fun t => hΦm _ (hcut.η_mem t)) (fun t => hV _ (hcut.η_mem t))
  have hset : M ∩ (value '' ((Ψ w).1.run '' Icc 0 (uq : ℝ)) ∪
        (g₁ ∘ Φm) '' (V ∩ Qc.track (ψ R.incoming))) =
      M ∩ (a.pos '' Icc 0 (uq : ℝ) ∪ b.pos '' Icc 0 R.incoming) := by
    have h1 : value '' ((Ψ w).1.run '' Icc 0 (uq : ℝ)) = a.pos '' Icc 0 (uq : ℝ) := by
      rw [image_image]
      rfl
    have h2 : M ∩ b.pos '' Icc 0 R.incoming =
        M ∩ (g₁ ∘ Φm) '' (V ∩ Qc.track (ψ R.incoming)) := hbox
    rw [h1, inter_union_distrib_left, inter_union_distrib_left, h2]
  have htip' : (g₁ ∘ Φm) (Qc.η (ψ R.incoming)) = b.pos R.incoming := htip
  refine ⟨ψ R.incoming, L, f, hland, hw1, hw2, hval, hmatch, hdiff, hread, harg,
    ho.trans hseg, ?_, ?_, ?_⟩
  · exact fun z hz => interior_subset (hfm (subset_closure hz))
  · have hpt : Continuous pt := OnePoint.continuous_coe
    have hA : M ∩ value '' ((Ψ w).1.run '' Icc 0 (uq : ℝ)) =
        M ∩ pt ⁻¹' ((Ψ w).1.run '' Icc 0 (uq : ℝ)) := by
      ext z
      refine and_congr_right fun hz => ?_
      constructor
      · rintro ⟨x, hx, hxz⟩
        induction x using OnePoint.rec with
        | infty =>
          refine absurd ?_ h0M
          have hz0 : (0 : ℂ) = z := hxz
          rw [hz0]
          exact hz
        | coe y =>
          have hyz : y = z := hxz
          subst hyz
          exact hx
      · exact fun h => ⟨pt z, h, rfl⟩
    rw [inter_union_distrib_left, hA]
    refine (hM.isClosed.inter (((isCompact_Icc.image
      (N17_2Window.continuous_run _)).isClosed).preimage hpt)).union ?_
    have h2 : M ∩ (g₁ ∘ Φm) '' (V ∩ Qc.track (ψ R.incoming)) = M ∩ b.pos '' Icc 0 R.incoming :=
      hbox.symm
    rw [h2]
    exact (hM.inter_right (isCompact_Icc.image_of_continuousOn
      (hTb.1.mono (Icc_subset_Ico_right hinc1))).isClosed).isClosed
  · rw [hset, htip']
    exact hEq

end IGBlueprint.Lib.N34_4
