import IGBlueprint.Lib.S2_N11_4ProtectedStroke
import IGBlueprint.Lib.S2_N11_4ProtectedDepart
import IGBlueprint.Lib.N9_4FinStat
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N13_1FinFrame
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.S2_N11_4TransitionW
import IGBlueprint.Lib.S2_N11_4Repaired

section
/-! The protected strokes of 11.4, where the set of records may be asked to hold a given measurable set of
records of chords of the test.  The proof is the
one of `strokes_of`. -/

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Rec

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke

noncomputable section

theorem strokes_of_rec {k : ℝ} (hk : ordinary k) {J₀ J₁ : Junction} {d₀ : ChordData} (hd₀ : d₀.good)
    (hl₀ : d₀.w.legal) (hbot : J₀.e = .bottom) {c : Side → Curve} {D₀ D₁ : ℝ} {r₀ r₁ : Side → ℝ}
    {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} (S : ChordAt k J₀ J₁ d₀ c D₀ D₁ r₀ r₁ ρ N₀ B₀)
    {X Y : Tube} {N : ℕ} {B δ H : ℝ}
    (hF : BoxOK (box₀ J₀) N H) (hG : BoxOK (box₁ J₁) N H) (hX : Narrower (box₀ J₀) X N) (hY : Narrower (box₁ J₁) Y N)
    (A : Comparison 1) (hA : departureW (box₀ J₀) A r₀ N B δ H) (hAd : A.before.d = dz J₀ d₀ D₀)
    (hopen : ∀ cr ∈ (box₀ J₀).K, (narrowBox (box₀ J₀) X).openRoute A r₀ δ cr)
    (alt₂ : Key → ChordData)
    (harr : ∀ y : ArrChord, y.OK J₁ .free r₁ N₀ B₀ → ∃ A₂ : Comparison 2,
      arrivalW (box₁ J₁) A₂ r₁ N B δ H ∧ A₂.before.d = y.zoomed J₁ .free ∧
        A₂.alt.d = alt₂ (y.key J₁ .free) ∧ Y.room A₂.alt.d r₁ δ)
    (C : MidChord → Comparison 3) (Rm : Kernel ((ℝ × ℝ) × Key) Curve)
    (rdm physm : ((ℝ × ℝ) × Key) × Curve → Curve) (Kpm : Set (((ℝ × ℝ) × Key) × Curve))
    (M : MidFacts k J₀ J₁ r₀ r₁ ρ N₀ B₀ N B δ C Rm rdm physm Kpm)
    {Pc : Measure Curve} (hPc : d₀.law k = Pc) {E E' : Set Curve} {Rc : Curve → Curve} (mE : MeasurableSet E)
    (up : ReadUp k J₀ J₁ d₀ c D₀ D₁ Pc E Rc) (down : ReadDown k J₀ J₁ d₀ c D₀ D₁ X Y Pc E E' Rc)
    (Rec' : Set Curve) (mRec' : MeasurableSet Rec') (hRec' : ∀ r ∈ Rec', ∃ x ∈ E, Rc x = r) :
    ∃ (T : Stroke 3) (g : Curve × Curve → Curve) (Rec : Set Curve),
      Rec' ⊆ Rec ∧ T.ValidW (box₀ J₀) (box₁ J₁) k r₀ r₁ N B δ H ∧
      (narrowStroke T Y).ValidW (narrowBox (box₀ J₀) X) (narrowBox (box₁ J₁) Y) k r₀ r₁ N B δ H ∧
      Measurable g ∧ MeasurableSet Rec ∧ MeasurableSet {q : Curve × Curve | q.1 ∈ (box₀ J₀).K ∧ g q ∈ Rec} ∧
      (∀ q, g q = (zoomEnd J₀.e (-(h₀ J₀ D₀)) q.1).join (physm (((D₀, D₁), c, q.1), q.2))) ∧
      T.d = dz J₀ d₀ D₀ ∧ (∀ cr, T.R cr = Rm ((D₀, D₁), c, cr)) ∧
      (narrowStroke T Y).Supported (narrowBox (box₀ J₀) X) (narrowBox (box₁ J₁) Y) k r₀ r₁ δ
        {q : Curve × Curve | q.1 ∈ (box₀ J₀).K ∧ g q ∈ Rec} ∧
      (∀ S : Set Curve, MeasurableSet S → (narrowStroke T Y).law (narrowBox (box₀ J₀) X) k
        ({q : Curve × Curve | q.1 ∈ (box₀ J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' S) ≤ Pc (E' ∩ Rc ⁻¹' S)) ∧
      (∀ S : Set Curve, MeasurableSet S → Pc (E ∩ Rc ⁻¹' S) ≤
        T.law (box₀ J₀) k ({q : Curve × Curve | q.1 ∈ (box₀ J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' S)) := by
  have := M.fin
  set F := box₀ J₀ with hFd
  set G := box₁ J₁ with hGd
  have hE : F.box.valid := hF.1.1
  have hEG : G.box.valid := hG.1.1
  set d := dz J₀ d₀ D₀ with hd
  have dgood : d.good := S.depart.good
  have : IsProbabilityMeasure (d.law k) := law_prob hk dgood
  have : IsProbabilityMeasure (A.before.d.law k) := by rw [hAd]; infer_instance
  have dlaw : d.law k = Pc.map (zoomEnd J₀.e (h₀ J₀ D₀)) := by
    rw [← hPc]; exact zoom_law' hk hd₀ _ _
  have mF : MeasurableSet {c : Curve | F.front c} := (front_arcsR hF.1).meas
  have mW : Measurable F.box.toW := N11_3Fin.meas_toW hE
  have mFr : Measurable F.box.fromW := N11_3Fin.meas_fromW hE
  have mcr : Measurable F.box.crossing := N11_3Fin.meas_crossing hE
  have mstart : MeasurableSet F.startEvent := mF.preimage mW
  have hfr : ((A.before.d.law k).restrict F.startEvent).map F.box.toW = fr k J₀ d₀ D₀ := by
    rw [hAd]; rfl
  -- the middle
  set zc : Curve → (ℝ × ℝ) × Key := fun cr => ((D₀, D₁), c, cr) with hzc
  have mzc : Measurable zc := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  set ι : Curve → Curve := zoomEnd J₀.e (-(h₀ J₀ D₀)) with hι
  have mι : Measurable ι := meas_zoom _ _
  set x : Curve → MidChord := xm k J₀ d₀ c D₀ D₁ with hx
  have xrec : ∀ u, (x u).record J₀ .free = zc (F.box.crossing u) := by
    intro u
    show ((D₀, D₁), c, F.box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u))) = _
    rw [zoom_neg_cancel]
  set cmp : Curve → Comparison 3 := fun u => if SFinite ((C (x u)).law k false) then C (x u) else noCmp 3 with hcmp
  have hsf : ∀ u, SFinite ((cmp u).law k false) := by
    intro u
    by_cases h : SFinite ((C (x u)).law k false)
    · simp only [hcmp, if_pos h]; exact h
    · simp only [hcmp, if_neg h, noCmp_law]; infer_instance
  set rd : Curve × Curve → Curve := fun q => rdm (zc (F.box.crossing q.1), q.2) with hrd
  have mrd : Measurable rd :=
    M.meas_rd.comp ((mzc.comp (mcr.comp measurable_fst)).prodMk measurable_snd)
  set h1 := h₁ J₁ D₁ with hh1
  set zo : Curve → Curve := zoomEnd J₁.e h1 with hzo
  have mzo : Measurable zo := meas_zoom _ _
  set tail : Curve × Curve → Curve := fun q => (zo q.2).after ((zo q.2).through G.box.v) with htail
  have mtail : Measurable tail := (N11_3Fin.meas_rest mzo (v_closed hEG)).comp measurable_snd
  set Kp : Set (Curve × Curve) := {q | (zc (F.box.crossing q.1), q.2) ∈ Kpm} with hKpd
  have mKp : MeasurableSet Kp :=
    M.meas_Kp.preimage ((mzc.comp (mcr.comp measurable_fst)).prodMk measurable_snd)
  set Rs : Kernel Curve Curve := Rm.comap zc mzc with hRs
  obtain ⟨Sa, mSa, hSa⟩ := S.arc
  set ph : Curve → Curve → Curve := fun u r => physm (zc (F.box.crossing u), r) with hph
  set far : Curve → Curve → Comparison 2 := fun u r =>
    if h : ArrChord.OK J₁ .free (ya k J₀ J₁ d₀ c D₀ D₁ u (ph u r)) r₁ N₀ B₀ then Classical.choose (harr _ h)
    else Classical.choice inferInstance
    with hfar
  set Dref : Curve → Curve → ChordData := fun cr r =>
    alt₂ (fun s => J₁.nearArc (J₁.deep D₁) (c s), J₁.nearSlit h1 (physm (zc cr, r))) with hDref
  set Eg : Set Curve := {c | G.outer.follows c} with hEg
  have mEg : MeasurableSet Eg := N11_3Fin.meas_follows hG.1.2.2.1
  -- the departure splitting
  have h0 : d.launch ∉ F.box.w := by
    have e : d.launch = pt 0 := S.depart.launch.trans (by rw [hbot]; rfl)
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pt_notMem_half (z := 0) rfl (hE.2.2 ⟨z, hz, h⟩)
  have hg : d.goal ∉ F.box.w := by
    have e : d.goal = pole := S.depart.goal.trans (by rw [hbot]; rfl)
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pole_notMem_half (hE.2.2 ⟨z, hz, h⟩)
  have hfm : ∀ L : Kernel Curve Curve, IsFiniteKernel L → splitW F d k = fr k J₀ d₀ D₀ ⊗ₘ L →
      ∀ᵐ u ∂fr k J₀ d₀ D₀, L u = (gateData k d F.box.w u).law k ∧ (gateData k d F.box.w u).good ∧
        (gateData k d F.box.w u).w.legal := by
    intro L hL hsplit
    have := first_markov hk dgood (show d.w.legal from hl₀) (F := F) hE (front_arcsR hF.1) h0 hg L hsplit
    exact this.mono fun u hu => ⟨hu.1, hu.2.1, hu.2.2.1⟩
  have : IsFiniteMeasure (splitW F d k) := by unfold splitW; infer_instance
  have : IsFiniteMeasure (fr k J₀ d₀ D₀) := by
    show IsFiniteMeasure (((d.law k).restrict F.startEvent).map F.box.toW)
    infer_instance
  have : Nonempty Curve := ⟨Curve.ofFun fun _ => pt 0⟩
  set L₀ := (splitW F d k).condKernel with hL₀
  have hsplit₀ : splitW F d k = fr k J₀ d₀ D₀ ⊗ₘ L₀ := by
    rw [show fr k J₀ d₀ D₀ = (splitW F d k).fst from (Measure.fst_map_prodMk mW mFr).symm]
    exact ((splitW F d k).disintegrate L₀).symm
  -- what holds after almost every departure
  have after : ∀ᵐ u ∂fr k J₀ d₀ D₀,
      (x u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ ∧ cmp u = C (x u) ∧ (x u).d = sd k J₀ d₀ D₀ u := by
    filter_upwards [S.middle] with u hu
    have ok : (x u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ := hu.1
    have : IsFiniteMeasure ((x u).d.law k) := by
      have := law_prob hk ok.good
      infer_instance
    have h : SFinite ((C (x u)).law k false) := by
      rw [M.law _ ok]; infer_instance
    exact ⟨ok, by simp only [hcmp, if_pos h], rfl⟩
  have hOkr : ∀ᵐ u ∂fr k J₀ d₀ D₀, ∀ᵐ r ∂(C (x u)).law k false,
      ArrChord.OK J₁ .free (ya k J₀ J₁ d₀ c D₀ D₁ u (ph u r)) r₁ N₀ B₀ ∧
      J₁.nearSlit h1 ((ι u).join (ph u r)) = J₁.nearSlit h1 (ph u r) := by
    filter_upwards [after, S.arrive] with u ⟨ok, _, ed⟩ ⟨Ok, mOk, hOk, hOku⟩
    have mKu : MeasurableSet {m | (u, m) ∈ Kp} := measurable_prodMk_left mKp
    have mrdu : Measurable fun m => rd (u, m) := mrd.comp measurable_prodMk_left
    have e0 : (C (x u)).law k false =
        (((x u).d.law k).restrict {m | (u, m) ∈ Kp}).map (fun m => rd (u, m)) := by
      rw [M.law _ ok, xrec]; rfl
    have mS : MeasurableSet {r | ph u r ∈ Ok} :=
      mOk.preimage (M.meas_phys.comp (measurable_const.prodMk measurable_id))
    have hin : ∀ᵐ r ∂(C (x u)).law k false, ph u r ∈ Ok := by
      rw [e0]
      refine (ae_map_iff (p := fun r => ph u r ∈ Ok) mrdu.aemeasurable mS).2 ?_
      have h1 := M.ae _ ok
      rw [ed] at h1 ⊢
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae hOku, ae_restrict_mem mKu] with m h2 h3 hm
      have hm' : ((x u).record J₀ .free, m) ∈ Kpm := by rw [xrec]; exact hm
      have q1 := h2 hm'
      have q2 := M.pre _ ok m hm'
      rw [xrec] at q1 q2
      exact h3 _ q1 q2
    exact hin.mono fun r hr => (hOk _ hr).2
  obtain ⟨T, hT, Td, Tdep, TDref, Tmrec, Trest, Tkeep, TE, Tcmp, TR⟩ :=
    stroke_of_data (n := 3) F G k r₀ r₁ N B δ H hE A hA cmp hsf Rs (sd k J₀ d₀ D₀) ι mι rd tail mrd mtail Kp mKp
      far Dref Eg mEg
      (by
        rw [hfr]
        filter_upwards [after] with u ⟨ok, e, ed⟩
        rw [e]
        refine ⟨M.valid _ ok, ?_, ?_⟩
        · rw [M.ref _ ok, xrec]; rfl
        · rw [M.law _ ok, xrec, ed]; rfl)
      (by
        intro L hL hsplit
        rw [hfr]
        rw [hAd] at hsplit
        refine (hfm L hL hsplit).mono fun u hu => ?_
        rw [hu.1]
        exact (zoom_law' hk hu.2.1 J₀.e (-(h₀ J₀ D₀))).symm)
      (by
        rw [hfr]
        filter_upwards [after, S.middle, hOkr, hfm L₀ inferInstance hsplit₀] with u ⟨ok, ecmp, ed⟩ hS hOku hgate
        intro Lf hLf hsplit
        rw [ecmp] at hsplit ⊢
        have sdgood : (sd k J₀ d₀ D₀ u).good := ok.good
        have sdlegal : (sd k J₀ d₀ D₀ u).w.legal := hgate.2.2
        have mKu : MeasurableSet {m | (u, m) ∈ Kp} := measurable_prodMk_left mKp
        have mrdu : Measurable fun m => rd (u, m) := mrd.comp measurable_prodMk_left
        have e0 : (C (x u)).law k false =
            (((sd k J₀ d₀ D₀ u).law k).restrict {m | (u, m) ∈ Kp}).map (fun m => rd (u, m)) := by
          rw [M.law _ ok, xrec, ← ed]; rfl
        have hfs : ∀ᵐ r ∂(C (x u)).law k false,
            (Lf r).restrict Eg = G.outer.complete (gateData k (g₁ k J₀ J₁ d₀ D₀ D₁ u) G.box.v
              (zoomEnd J₁.e h1 (ph u r))) k := by
          rw [e0]
          refine far_step hk sdgood sdlegal J₁.e h1 (v_closed hEG)
            (fun q hq => by
              obtain ⟨z, ⟨hz, -⟩, h⟩ := hq
              exact hEG.2.2 ⟨z, hz, h⟩)
            hS.2.2.1 hS.2.2.2 hS.2.1 (fun m => rd (u, m)) (ph u) mrdu
            (M.meas_phys.comp (measurable_const.prodMk measurable_id)) mKu
            ((x u).Arc J₀ J₁ .free) (fun m hm => ⟨hm.simple, hm.finish, hm.first⟩) ?_ ?_ ?_ hG.1.2.2.1 Lf ?_
          · intro m hm
            have := M.pre _ ok m (by rw [xrec]; exact hm)
            rw [xrec] at this
            exact this
          · have h1' := M.ae _ ok
            rw [ed] at h1'
            refine h1'.mono fun m h2 hm => ?_
            have := h2 (by rw [xrec]; exact hm)
            rw [xrec] at this
            exact this
          · intro m c' hm hp
            have := M.stop _ ok m c' hm hp
            rw [xrec] at this
            exact this
          · exact hsplit.trans (by rw [e0])
        have hfar_u : ∀ᵐ r ∂(C (x u)).law k false,
            (ArrChord.OK J₁ .free (ya k J₀ J₁ d₀ c D₀ D₁ u (ph u r)) r₁ N₀ B₀ ∧
              J₁.nearSlit h1 ((ι u).join (ph u r)) = J₁.nearSlit h1 (ph u r)) ∧ (Lf r).restrict Eg = G.outer.complete
              (zoomData J₁.e h1 (dA k J₀ J₁ d₀ D₀ D₁ u (ph u r))) k := by
          filter_upwards [hOku, hfs] with r h1' h2
          refine ⟨h1', ?_⟩
          rw [show zoomData J₁.e h1 (dA k J₀ J₁ d₀ D₀ D₁ u (ph u r)) = gateData k (g₁ k J₀ J₁ d₀ D₀ D₁ u) G.box.v
            (zoomEnd J₁.e h1 (ph u r)) from zoomData_cancel _ _ _]
          exact h2
        refine hfar_u.mono fun r hr => ?_
        obtain ⟨hin, hlaw⟩ := hr
        have spec := Classical.choose_spec (harr _ hin.1)
        have efar : far u r = Classical.choose (harr _ hin.1) := by
          simp only [hfar, dif_pos hin.1]
        rw [efar]
        refine ⟨spec.1, ?_, ?_⟩
        · rw [spec.2.2.1]
          show alt₂ (fun s => J₁.nearArc (J₁.deep D₁) (c s), J₁.nearSlit h1 _) = _
          exact congrArg (fun q => alt₂ (fun s => J₁.nearArc (J₁.deep D₁) (c s), q)) hin.2
        · rw [spec.2.1]; exact hlaw)
  -- the stroke carries the chord
  obtain ⟨Gr, hGr⟩ : ∃ f : Curve × Curve → Curve, ∀ q, f q = (ι q.1).join (physm (zc q.1, q.2)) :=
    ⟨_, fun _ => rfl⟩
  have mGr : Measurable Gr := by
    rw [funext hGr]
    exact CurveMeas.measurable_join.comp ((mι.comp measurable_fst).prodMk
      (M.meas_phys.comp ((mzc.comp measurable_fst).prodMk measurable_snd)))
  have mK : MeasurableSet F.K := hF.1.2.2.2.2.2.2.1.1
  set zoom₀ : Curve → Curve := zoomEnd J₀.e (h₀ J₀ D₀) with hz0
  have mz0 : Measurable zoom₀ := meas_zoom _ _
  have mmrec : Measurable fun q : Curve × Curve => T.mrec q.1 q.2 := by
    rw [Tmrec]; exact mrd.comp (measurable_fst.prodMk (mι.comp measurable_snd))
  have mcrm : Measurable fun q : Curve × Curve => (F.box.crossing q.1, T.mrec q.1 q.2) :=
    (mcr.comp measurable_fst).prodMk mmrec
  obtain ⟨qx, hqx⟩ : ∃ f : Curve → Curve × Curve, ∀ y, f y = (F.box.crossing (F.box.toW (zoom₀ y)),
      T.mrec (F.box.toW (zoom₀ y)) (F.box.fromW (zoom₀ y))) := ⟨_, fun _ => rfl⟩
  have mqx : Measurable qx := by
    have h1 := mW.comp mz0
    have h2 := mFr.comp mz0
    have h3 := (mcr.comp h1).prodMk (mmrec.comp (h1.prodMk h2))
    rw [funext hqx]
    exact h3
  obtain ⟨Rt, hRt⟩ : ∃ f : Curve → Curve, ∀ y, f y = Gr (qx y) := ⟨_, fun _ => rfl⟩
  have mRt : Measurable Rt := by
    rw [funext hRt]
    exact mGr.comp mqx
  have : IsFiniteMeasure Pc := by rw [← hPc]; have := law_prob hk hd₀ ; infer_instance
  obtain ⟨E₁, hE₁⟩ : ∃ S : Set Curve, S = E \ toMeasurable Pc {y | y ∈ E ∧ Rt y ≠ Rc y} := ⟨_, rfl⟩
  have mE₁ : MeasurableSet E₁ := by
    rw [hE₁]
    exact mE.diff (measurableSet_toMeasurable _ _)
  have hE₁R : ∀ y ∈ E₁, y ∈ E ∧ Rc y = Rt y := fun y hy => by
    rw [hE₁] at hy
    refine ⟨hy.1, ?_⟩
    by_contra h
    exact hy.2 (subset_toMeasurable _ _ ⟨hy.1, Ne.symm h⟩)
  obtain ⟨Rec₁, mRec₁, hRec₁, hRec₁0⟩ := fibre_rec Pc mRt mE₁
  obtain ⟨Rec, hRecdef⟩ : ∃ S : Set Curve, S = Rec₁ ∪ Rec' := ⟨_, rfl⟩
  have hsub : Rec' ⊆ Rec := fun r h => by rw [hRecdef]; exact Or.inr h
  have mRec : MeasurableSet Rec := by rw [hRecdef]; exact mRec₁.union mRec'
  have hRec : ∀ r ∈ Rec, ∃ x ∈ E, Rc x = r := by
    intro r hr
    rw [hRecdef] at hr
    rcases hr with h | h
    · obtain ⟨x', hx', hxR⟩ := hRec₁ r h
      exact ⟨x', (hE₁R x' hx').1, by rw [(hE₁R x' hx').2, hxR]⟩
    · exact hRec' r h
  have hRec0 : Pc (E₁ ∩ Rt ⁻¹' Recᶜ) = 0 :=
    measure_mono_null (t := E₁ ∩ Rt ⁻¹' Rec₁ᶜ)
      (fun y hy => ⟨hy.1, fun h => hy.2 (by rw [hRecdef]; exact Or.inl h)⟩) hRec₁0
  set W : Set (Curve × Curve) := {q | q.1 ∈ F.K ∧ Gr q ∈ Rec} with hW
  have mW' : MeasurableSet W := (mK.preimage measurable_fst).inter (mRec.preimage mGr)
  have mZ : ∀ Sm : Set Curve, MeasurableSet Sm → MeasurableSet (W ∩ Gr ⁻¹' Sm) :=
    fun Sm mS => mW'.inter (mS.preimage mGr)
  -- transfer of almost-every statements to the protected chord
  have transferW : ∀ {P : Curve → Prop}, (∀ᵐ w ∂(d.law k).restrict F.startEvent, P w) →
      ∀ᵐ x ∂Pc, zoom₀ x ∈ F.startEvent → P (zoom₀ x) := by
    intro P h
    rw [ae_restrict_iff' mstart, dlaw] at h
    exact ae_of_ae_map mz0.aemeasurable h
  have mpair : Measurable fun w => (F.box.toW w, F.box.fromW w) := mW.prodMk mFr
  have mι2 : Measurable fun q : Curve × Curve => (q.1, ι q.2) :=
    measurable_fst.prodMk (mι.comp measurable_snd)
  have mphu : Measurable fun q : Curve × Curve => (q.1, ph q.1 (rd q)) :=
    measurable_fst.prodMk (M.meas_phys.comp ((mzc.comp (mcr.comp measurable_fst)).prodMk mrd))
  set Qk : Curve × Curve → Prop := fun q => q ∈ Kp → (q.1, ph q.1 (rd q)) ∈ Sa with hQk
  have mQk : MeasurableSet {q | Qk q} := by
    have : {q | Qk q} = Kpᶜ ∪ (fun q => (q.1, ph q.1 (rd q))) ⁻¹' Sa := by
      ext q
      exact imp_iff_not_or
    rw [this]
    exact mKp.compl.union (mSa.preimage mphu)
  have hQfr : ∀ᵐ w ∂(d.law k).restrict F.startEvent, Qk (F.box.toW w, ι (F.box.fromW w)) := by
    have h1 : ∀ᵐ q ∂fr k J₀ d₀ D₀ ⊗ₘ L₀, Qk (q.1, ι q.2) := by
      refine (Measure.ae_compProd_iff (mQk.preimage mι2)).2 ?_
      filter_upwards [hfm L₀ inferInstance hsplit₀, after, hSa] with u hu ⟨ok, _, ed⟩ hSu
      have el : (L₀ u).map ι = (sd k J₀ d₀ D₀ u).law k := by
        rw [hu.1]; exact (zoom_law' hk hu.2.1 J₀.e (-(h₀ J₀ D₀))).symm
      have h2 : ∀ᵐ μ ∂(sd k J₀ d₀ D₀ u).law k, Qk (u, μ) := by
        have h3 := M.ae _ ok
        rw [ed] at h3
        filter_upwards [h3] with μ h4 hμ
        have hμ' : ((x u).record J₀ .free, μ) ∈ Kpm := by rw [xrec]; exact hμ
        have q1 := h4 hμ'
        have q2 := M.pre _ ok μ hμ'
        rw [xrec] at q1 q2
        exact (hSu _).2 q1
      rw [← el] at h2
      exact ae_of_ae_map mι.aemeasurable h2
    rw [← hsplit₀] at h1
    exact ae_of_ae_map mpair.aemeasurable h1
  have hQx := transferW (P := fun w => Qk (F.box.toW w, ι (F.box.fromW w))) hQfr
  have hokx : ∀ᵐ x ∂Pc, zoom₀ x ∈ F.startEvent →
      (xm k J₀ d₀ c D₀ D₁ (F.box.toW (zoom₀ x))).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ := by
    refine transferW (P := fun w => (x (F.box.toW w)).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀) ?_
    exact ae_of_ae_map mW.aemeasurable (after.mono fun u hu => hu.1)
  have hSx : ∀ᵐ x ∂Pc, zoom₀ x ∈ F.startEvent → ∀ m,
      ((F.box.toW (zoom₀ x), m) ∈ Sa ↔
        (xm k J₀ d₀ c D₀ D₁ (F.box.toW (zoom₀ x))).Arc J₀ J₁ .free m) := by
    refine transferW (P := fun w => ∀ m, ((F.box.toW w, m) ∈ Sa ↔ (x (F.box.toW w)).Arc J₀ J₁ .free m)) ?_
    exact ae_of_ae_map mW.aemeasurable hSa
  -- the laws of the stroke and of the narrowed stroke
  have key : ∀ (T' : Stroke 3) (F' : BoxData) (Z : Set (Curve × Curve)), MeasurableSet Z →
      T'.d = T.d → T'.mrec = T.mrec → F'.box = F.box → MeasurableSet F'.startEvent → MeasurableSet T'.good →
      T'.law F' k Z = Pc {x | zoom₀ x ∈ F'.startEvent ∧
        (F.box.toW (zoom₀ x), F.box.fromW (zoom₀ x)) ∈ T'.good ∧
        (F.box.crossing (F.box.toW (zoom₀ x)), T.mrec (F.box.toW (zoom₀ x)) (F.box.fromW (zoom₀ x))) ∈ Z} := by
    intro T' F' Z mZ e1 e2 e3 m1 m2
    unfold Stroke.law
    rw [e1, e2, e3, Td, Measure.map_apply mcrm mZ, Measure.restrict_apply (mZ.preimage mcrm),
      Measure.map_apply mpair ((mZ.preimage mcrm).inter m2), Measure.restrict_apply' m1]
    rw [hAd, dlaw]
    refine (zoomEquiv J₀.e (h₀ J₀ D₀)).map_apply _ |>.trans ?_
    congr 1
    ext y
    exact ⟨fun h => ⟨h.2, h.1.2, h.1.1⟩, fun h => ⟨⟨h.2.2, h.2.1⟩, h.1⟩⟩
  have mgood : MeasurableSet T.good := by
    have e : T.good = T.keep ∩ (fun p => ((p.1, T.mrec p.1 p.2), T.rest p.1 p.2)) ⁻¹'
        {q : (Curve × Curve) × Curve | q.2 ∈ T.E q.1} := rfl
    rw [e]
    exact hT.meas_keep.inter (hT.meas_E.preimage ((measurable_fst.prodMk hT.meas_rec).prodMk hT.meas_rest))
  have mYf : MeasurableSet {c : Curve | Y.follows c} := N11_3Fin.meas_follows hY.valid
  have mgoodY : MeasurableSet (narrowStroke T Y).good := by
    have e : (narrowStroke T Y).good = T.good ∩ (fun p => T.rest p.1 p.2) ⁻¹' {c | Y.follows c} := by
      ext p
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [e]
    exact mgood.inter (mYf.preimage hT.meas_rest)
  have mstart' : MeasurableSet (narrowBox F X).startEvent :=
    (front_arcsR (valid_narrow hF.1 hX)).meas.preimage mW
  have memgood : ∀ u ff, (u, ff) ∈ T.good ↔
      (u, ι ff) ∈ Kp ∧ (zo (ι ff)).after ((zo (ι ff)).through G.box.v) ∈ Eg := by
    intro u ff
    show (u, ff) ∈ T.keep ∧ T.rest u ff ∈ T.E (u, T.mrec u ff) ↔ _
    rw [Tkeep, Trest, TE]
    rfl
  have memgoodY : ∀ u ff, (u, ff) ∈ (narrowStroke T Y).good ↔
      (u, ι ff) ∈ Kp ∧ (zo (ι ff)).after ((zo (ι ff)).through G.box.v) ∈ Eg ∧
        Y.follows ((zo (ι ff)).after ((zo (ι ff)).through G.box.v)) := by
    intro u ff
    have e : (u, ff) ∈ (narrowStroke T Y).good ↔ (u, ff) ∈ T.good ∧ Y.follows (T.rest u ff) :=
      ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [e, memgood, Trest]
    exact and_assoc
  refine ⟨T, Gr, Rec, hsub, hT, validW_narrow hk hT hF.1 hX hY, mGr, mRec, mW', hGr, Td.trans hAd,
    fun cr => by rw [TR]; rfl, ⟨fun z hz => ?_, ?_⟩, fun Sm mS => ?_, fun Sm mS => ?_⟩
  · show (narrowBox F X).openRoute T.dep r₀ δ z.1
    rw [Tdep]
    exact hopen z.1 hz.1
  · have hle : (narrowStroke T Y).front (narrowBox F X) k ≤ fr k J₀ d₀ D₀ := by
      have e : (narrowStroke T Y).front (narrowBox F X) k =
          ((d.law k).restrict (narrowBox F X).startEvent).map F.box.toW := by
        show ((T.d.law k).restrict (narrowBox F X).startEvent).map F.box.toW = _
        rw [Td, hAd]
      rw [e]
      exact Measure.map_mono (Measure.restrict_mono
        (fun w hw => front_narrow hX hw) le_rfl) mW
    refine ae_mono hle ?_
    filter_upwards [after, hOkr] with u ⟨_, ecmp, _⟩ hOku
    have e : (narrowStroke T Y).cmp u = C (x u) := by
      show T.cmp u = _
      rw [Tcmp]; exact ecmp
    rw [e]
    filter_upwards [hOku] with r hr _
    have spec := Classical.choose_spec (harr _ hr.1)
    have eD : (Classical.choose (harr _ hr.1)).alt.d = Dref (F.box.crossing u) r := by
      rw [spec.2.2.1]
      exact congrArg (fun q => alt₂ (fun s => J₁.nearArc (J₁.deep D₁) (c s), q)) hr.2
    have := spec.2.2.2
    rw [eD] at this
    show Y.room (T.Dref (F.box.crossing u) r) r₁ δ
    rw [TDref]
    exact this
  · rw [key (narrowStroke T Y) (narrowBox F X) _ (mZ Sm mS) rfl rfl rfl mstart' mgoodY]
    refine measure_mono_ae ?_
    filter_upwards [down, hokx, hQx, hSx] with y h1 h2 h3 h4 hy
    obtain ⟨hw, hg', hZ'⟩ := hy
    have hwF : zoom₀ y ∈ F.startEvent := front_narrow hX hw
    set u := F.box.toW (zoom₀ y) with hu
    have ok : (x u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ := h2 hwF
    obtain ⟨hk1, htl, htlY⟩ := (memgoodY _ _).1 hg'
    set μ := ι (F.box.fromW (zoom₀ y)) with hμ
    have hArc : (x u).Arc J₀ J₁ .free (ph u (rd (u, μ))) := (h4 hwF _).1 (h3 hwF hk1)
    have hpre : (ph u (rd (u, μ))).Prefix μ := by
      have := M.pre _ ok μ (by rw [xrec]; exact hk1)
      rw [xrec] at this
      exact this
    have hG0 : Rt y = Gr (F.box.crossing u, T.mrec u (F.box.fromW (zoom₀ y))) := by rw [hRt, hqx]
    have hG : Rt y = (ι (F.box.crossing u)).join (ph u (rd (u, μ))) := by
      rw [hG0, hGr]
      show (ι (F.box.crossing u)).join (physm (zc (F.box.crossing u), T.mrec u (F.box.fromW (zoom₀ y)))) = _
      rw [Tmrec]
    have hr : Rt y ∈ Sm ∩ Rec := by
      rw [hG0]
      exact ⟨hZ'.2, hZ'.1.2⟩
    obtain ⟨x', hx', hxR⟩ := hRec _ hr.2
    obtain ⟨hE', hR⟩ := h1 hw _ hArc hpre htl htlY ⟨x', hx', by rw [hxR, hG]⟩
    refine ⟨hE', ?_⟩
    show Rc y ∈ Sm
    rw [hR, ← hG]
    exact hr.1

  · rw [key T F _ (mZ Sm mS) rfl rfl rfl mstart mgood]
    have hup : ∀ᵐ y ∂Pc, y ∈ E → Rt y = Rc y ∧ zoom₀ y ∈ F.startEvent ∧
        (F.box.toW (zoom₀ y), F.box.fromW (zoom₀ y)) ∈ T.good ∧ (qx y).1 ∈ F.K := by
      filter_upwards [up, hokx] with y h1 h2 hyE
      obtain ⟨hw, m, hArc, hpre, htl, hR⟩ := h1 hyE
      set u := F.box.toW (zoom₀ y) with hu
      have ok : (x u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ := h2 hw
      have a1 := M.arc _ ok m hArc
      have a2 := M.stop _ ok m _ hArc hpre
      rw [xrec] at a1 a2
      refine ⟨?_, hw, (memgood _ _).2 ⟨a2.1, htl⟩, by rw [hqx]; exact hw.2.2.1⟩
      have e2 : rdm (zc (F.box.crossing u), ι (F.box.fromW (zoom₀ y))) = rdm (zc (F.box.crossing u), m) := a2.2
      have e1 : (ι (F.box.crossing u)).join m = Rc y := hR.symm
      have e3 : T.mrec u (F.box.fromW (zoom₀ y)) = rdm (zc (F.box.crossing u), ι (F.box.fromW (zoom₀ y))) := by
        rw [Tmrec]
      rw [hRt, hGr, hqx]
      show (ι (F.box.crossing u)).join (physm (zc (F.box.crossing u), T.mrec u (F.box.fromW (zoom₀ y)))) = Rc y
      rw [e3, e2]
      show (ι (F.box.crossing u)).join (physm (zc (F.box.crossing u), rdm (zc (F.box.crossing u), m))) = Rc y
      rw [a1.2, e1]
    have hnull : Pc (toMeasurable Pc {y | y ∈ E ∧ Rt y ≠ Rc y}) = 0 := by
      rw [measure_toMeasurable]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hup] with y hy h
      exact h.2 (hy h.1).1
    have h1 : ∀ᵐ y ∂Pc, y ∈ E → y ∈ E₁ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy hyE
      rw [hE₁]
      exact ⟨hyE, hy⟩
    refine measure_mono_ae ?_
    filter_upwards [hup, h1, measure_eq_zero_iff_ae_notMem.1 hRec0] with y h2 h3 h4 hy
    obtain ⟨hyE, hyS⟩ := hy
    obtain ⟨e, hw, hg, hK⟩ := h2 hyE
    have hr : Rt y ∈ Rec := by
      by_contra h
      exact h4 ⟨h3 hyE, h⟩
    have hm : Rt y ∈ Sm := by rw [e]; exact hyS
    rw [hqx] at hK
    rw [hRt, hqx] at hm hr
    exact ⟨hw, hg, ⟨hK, hr⟩, hm⟩

end

end IGBlueprint.R11w.Rec
end

section
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4.R

open IGBlueprint

/-- `N11_3W` with `boxValid` in place of `BoxData.valid`. -/
def N11_3WR : Prop :=
  ∀ (k δ B H : ℝ), ordinary k → 0 < δ → 0 < B → 0 < H →
    ∀ (N : ℕ) (r : Side → ℝ), (∀ s, -2 < r s) → ∀ (F : BoxData), N11_4R.boxValid F N H →
    F.fixed.launch ∉ F.box.w →
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧
      arrivalsW F k r N B δ H p M ∧ departuresW F k r N B δ H p M

/-- **The single transition.** The constant depends on the two boxes and the bounds, not on the
data of the stroke, hence not on the strip level or the unobserved ends. -/
theorem single_transitionW (h11_1 : N11_1W) (h11_3 : N11_3WR) (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H)
    (N n : ℕ) (r r' : Side → ℝ) (hr : ∀ s, -2 < r s) (hr' : ∀ s, -2 < r' s) (F G : BoxData) (hF : N11_4R.boxValid F N H)
    (hG : N11_4R.boxValid G N H) (hq : F.fixed.launch ∈ F.box.F '' {z ∈ EndBox.frame | 2 < z.re})
    (hqG : G.fixed.launch ∈ G.box.F '' {z ∈ EndBox.frame | 2 < z.re}) :
    ∃ M : ℝ, 0 < M ∧ ∀ T : Stroke n, T.ValidW F G k r r' N B δ H →
      IsFiniteMeasure (T.reference F k) ∧
      T.law F k ≤ ENNReal.ofReal M • T.reference F k ∧
      ∀ Z : Set (Curve × Curve), MeasurableSet Z → T.Supported F G k r r' δ Z →
        (T.reference F k).restrict Z ≤ ENNReal.ofReal M • T.law F k := by
  obtain ⟨p₁, M₁, hp₁, hM₁, _, hdep⟩ :=
    h11_3 k δ B H hk hd hB hH N r hr F hF (launch_notMem_w hF.1 hq)
  obtain ⟨p₃, M₃, hp₃, hM₃, harr, _⟩ :=
    h11_3 k δ B H hk hd hB hH N r' hr' G hG (launch_notMem_w hG.1 hqG)
  obtain ⟨g₃, ok₃, harr₁, _⟩ := harr
  obtain ⟨M₂, g₂, ok₂, _, hM₂, hcmp, _⟩ := h11_1 k δ B hk hd hB n N
  set c : ℝ := Real.exp M₁ * Real.exp M₂ * Real.exp M₃ with hc
  have hc0 : 0 < c := by positivity
  refine ⟨max c (c / (p₁ * p₃)), lt_max_of_lt_left hc0, fun T hT => ?_⟩
  obtain ⟨hfin, hup, hlo⟩ := front_boundsW T F k hF.1 hdep hT.dep hT.dom
  have := hfin
  have href : IsFiniteMeasure (T.reference F k) := by unfold Stroke.reference; infer_instance
  have hcr : Measurable F.box.crossing := N11_3Fin.meas_crossing hF.1
  -- the two other comparisons, at almost every front
  have mid : ∀ᵐ u ∂T.front F k, ∀ e : Curve → ℝ≥0∞, Measurable e →
      ∫⁻ m, e m ∂T.R (F.box.crossing u) ≤
          ENNReal.ofReal (Real.exp M₂) * ∫⁻ m, e m ∂(T.cmp u).law k false ∧
      ∫⁻ m, e m ∂(T.cmp u).law k false ≤
          ENNReal.ofReal (Real.exp M₂) * ∫⁻ m, e m ∂T.R (F.box.crossing u) := by
    filter_upwards [hT.mid] with u hu e he
    obtain ⟨hlog, _, _, hok, hbd⟩ := hcmp (T.cmp u) hu.1
    have b := lintegral_weight_bounds (M := M₂) hlog (hok.mono fun x hx => hbd x hx) e he
    rw [hu.2] at b
    refine ⟨b.1, ?_⟩
    have := mul_le_mul_right b.2 (ENNReal.ofReal (Real.exp M₂))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul] at this
  have tail : ∀ᵐ u ∂T.front F k, ∀ᵐ m ∂(T.cmp u).law k false,
      T.L₂ (u, m) (T.E (u, m)) ≤ ENNReal.ofReal (Real.exp M₃) ∧
      (G.outer.room (T.Dref (F.box.crossing u) m) r' δ →
        ENNReal.ofReal (Real.exp (-M₃) * p₃) ≤ T.L₂ (u, m) (T.E (u, m))) := by
    filter_upwards [hT.far] with u hu
    filter_upwards [hu] with m hm
    obtain ⟨harrival, halt, hres⟩ := hm
    obtain ⟨h1, h2, hlog, hok, hbd⟩ := harr₁ (T.far u m) harrival
    have e0 : T.L₂ (u, m) (T.E (u, m)) =
        G.outer.complete (T.far u m).before.d k univ := by
      rw [← hres, Measure.restrict_apply_univ]
    have b := lintegral_weight_bounds (M := M₃) hlog (hok.mono fun x hx => hbd x hx)
      (fun _ => 1) measurable_const
    rw [lintegral_one, lintegral_one, ← e0] at b
    refine ⟨b.1.trans (mul_le_of_le_one_right' h1), fun hroom => ?_⟩
    rw [← halt] at hroom
    refine le_trans ?_ b.2
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right ?_ _
    have hne : G.outer.complete (T.far u m).alt.d k univ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top h1
    calc ENNReal.ofReal p₃
        ≤ ENNReal.ofReal ((G.outer.complete (T.far u m).alt.d k).real univ) :=
          ENNReal.ofReal_le_ofReal (h2 hroom)
      _ = _ := ENNReal.ofReal_toReal hne
  have key : ∀ h : Curve × Curve → ℝ≥0∞, Measurable h →
      ∫⁻ z, h z ∂T.law F k ≤ ENNReal.ofReal c * ∫⁻ z, h z ∂T.reference F k ∧
      ((∀ z, h z ≠ 0 → F.openRoute T.dep r δ z.1) →
        (∀ᵐ u ∂T.front F k, ∀ᵐ m ∂(T.cmp u).law k false,
          h (F.box.crossing u, m) ≠ 0 → G.outer.room (T.Dref (F.box.crossing u) m) r' δ) →
        ∫⁻ z, h z ∂T.reference F k ≤ ENNReal.ofReal (c / (p₁ * p₃)) * ∫⁻ z, h z ∂T.law F k) := by
    intro h hh
    set Φ : Curve → ℝ≥0∞ := fun s => ∫⁻ m, h (s, m) ∂T.R s with hΦ
    have Φm : Measurable Φ := Measurable.lintegral_kernel_prod_right' (κ := T.R) hh
    have eref : ∫⁻ z, h z ∂T.reference F k = ∫⁻ s, Φ s ∂F.base k := by
      unfold Stroke.reference
      rw [Measure.lintegral_compProd hh]
    have hs : ∀ u : Curve, Measurable fun m => h (F.box.crossing u, m) := fun u =>
      hh.comp measurable_prodMk_left
    rw [lintegral_lawW T F G k hF.1 hT h hh, eref]
    constructor
    · have step : ∫⁻ u, ∫⁻ m, h (F.box.crossing u, m) * T.L₂ (u, m) (T.E (u, m))
          ∂(T.cmp u).law k false ∂T.front F k ≤
          ∫⁻ u, ENNReal.ofReal (Real.exp M₃) * (ENNReal.ofReal (Real.exp M₂) *
            Φ (F.box.crossing u)) ∂T.front F k := by
        refine lintegral_mono_ae ?_
        filter_upwards [mid, tail] with u hu ht
        refine le_trans (lintegral_mono_ae (g := fun m =>
          ENNReal.ofReal (Real.exp M₃) * h (F.box.crossing u, m)) (ht.mono fun m hm => ?_)) ?_
        · rw [mul_comm]
          exact mul_le_mul_left hm.1 _
        · rw [lintegral_const_mul _ (hs u)]
          exact mul_le_mul_right (hu _ (hs u)).2 _
      refine step.trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (mul_le_mul_right (hup Φ Φm) _) _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [hc]
      ring
    · intro hsupp hroom
      have hΦsupp : ∀ s, Φ s ≠ 0 → F.openRoute T.dep r δ s := by
        intro s hs0
        by_contra hcon
        apply hs0
        have : (fun m => h (s, m)) = 0 := by
          funext m
          by_contra hm
          exact hcon (hsupp (s, m) hm)
        show lintegral (T.R s) (fun m => h (s, m)) = 0
        rw [this]
        exact lintegral_zero
      set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-M₃) * p₃) with ha
      have step : ∫⁻ u, a * Φ (F.box.crossing u) ∂T.front F k ≤
          ENNReal.ofReal (Real.exp M₂) * ∫⁻ u, ∫⁻ m, h (F.box.crossing u, m) *
            T.L₂ (u, m) (T.E (u, m)) ∂(T.cmp u).law k false ∂T.front F k := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [mid, tail, hroom] with u hu ht hroomu
        refine (mul_le_mul_right (hu _ (hs u)).1 a).trans ?_
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [← lintegral_const_mul _ (hs u)]
        refine lintegral_mono_ae ((ht.and hroomu).mono fun m hm => ?_)
        by_cases h0 : h (F.box.crossing u, m) = 0
        · simp [h0]
        rw [mul_comm]
        exact mul_le_mul_right (hm.1.2 (hm.2 h0)) _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at step
      have low := (mul_le_mul_right (hlo Φ Φm hΦsupp) a).trans step
      set b : ℝ≥0∞ := ENNReal.ofReal (Real.exp M₁ * Real.exp M₃ / (p₁ * p₃)) with hb
      have e1 : b * (a * ENNReal.ofReal (Real.exp (-M₁)) * ENNReal.ofReal p₁) = 1 := by
        rw [ha, hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        congr 1
        rw [Real.exp_neg, Real.exp_neg]
        field_simp
      have := mul_le_mul_right low b
      have e2 : b * (a * (ENNReal.ofReal (Real.exp (-M₁)) * (ENNReal.ofReal p₁ *
          ∫⁻ s, Φ s ∂F.base k))) = ∫⁻ s, Φ s ∂F.base k := by
        rw [← mul_assoc (ENNReal.ofReal (Real.exp (-M₁))), ← mul_assoc a,
          ← mul_assoc a (ENNReal.ofReal (Real.exp (-M₁))), ← mul_assoc b, e1, one_mul]
      rw [e2, ← mul_assoc, hb, ← ENNReal.ofReal_mul (by positivity)] at this
      refine this.trans (le_of_eq ?_)
      congr 2
      rw [hc]
      ring
  refine ⟨href, ?_, fun Z hZ hZr => ?_⟩
  · refine Measure.le_iff.2 fun S hS => ?_
    have := (key (S.indicator 1) (measurable_one.indicator hS)).1
    rw [lintegral_indicator_one hS, lintegral_indicator_one hS] at this
    rw [Measure.smul_apply, smul_eq_mul]
    exact this.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  · refine Measure.le_iff.2 fun S hS => ?_
    have := (key ((S ∩ Z).indicator 1) (measurable_one.indicator (hS.inter hZ))).2
      (fun z hz => hZr.1 z (mem_of_indicator_ne_zero hz).2)
      (hZr.2.mono fun u hu => hu.mono fun m hm h0 => hm (mem_of_indicator_ne_zero h0).2)
    rw [lintegral_indicator_one (hS.inter hZ), lintegral_indicator_one (hS.inter hZ)] at this
    rw [Measure.restrict_apply hS, Measure.smul_apply, smul_eq_mul]
    exact this.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      (measure_mono inter_subset_left))

def SingleW : Prop :=
  ∀ (k δ B H : ℝ), ordinary k → 0 < δ → 0 < B → 0 < H →
    ∀ (N n : ℕ) (r r' : Side → ℝ), (∀ s, -2 < r s) → (∀ s, -2 < r' s) → ∀ (F G : BoxData), N11_4R.boxValid F N H →
      N11_4R.boxValid G N H → F.fixed.launch ∈ F.box.F '' {z ∈ EndBox.frame | 2 < z.re} →
      G.fixed.launch ∈ G.box.F '' {z ∈ EndBox.frame | 2 < z.re} →
      ∃ M : ℝ, 0 < M ∧ ∀ T : Stroke n, T.ValidW F G k r r' N B δ H →
        IsFiniteMeasure (T.reference F k) ∧
        T.law F k ≤ ENNReal.ofReal M • T.reference F k ∧
        ∀ Z : Set (Curve × Curve), MeasurableSet Z → T.Supported F G k r r' δ Z →
          (T.reference F k).restrict Z ≤ ENNReal.ofReal M • T.law F k

theorem singleW (h11_1 : N11_1W) (h11_3 : N11_3WR) : SingleW :=
  fun k δ B H hk hd hB hH N n r r' hr hr' F G hF hG hq hqG =>
    single_transitionW h11_1 h11_3 k δ B H hk hd hB hH N n r r' hr hr' F G hF hG hq hqG

end IGBlueprint.Lib.N11_4.R
end
