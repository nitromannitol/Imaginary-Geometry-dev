import IGBlueprint.Lib.N28_2SeamPlane
import IGBlueprint.Lib.N25_6FullRawRestart
import IGBlueprint.Lib.N25_6ProperRetained
import IGBlueprint.Lib.N22_1AbsoluteExitUnique
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N25_1EntranceAligned
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N29_1C

/-! Node 28.2, seam in a proper domain: the plane statement passes to every
compact exit law through the retained field near the exit window. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 LQGMetric InteractingSLE.GFF
open IGBlueprint.Lib.N27_5
open IGBlueprint.Lib.N25_6 (proper_retained_equiv)
open IGBlueprint.Lib.N25_1 (entrance_aligned_of_absolute_law)

private theorem plane_reduce_shift_int (r : ℝ) (H : PlaneField) (n : ℤ) :
    reduceField r (shift H ((n : ℝ) * r)) = reduceField r H :=
  Quot.sound ⟨-n, by
    rw [N25_2Pin.shift_shift]
    push_cast
    rw [show (n : ℝ) * r + -(n : ℝ) * r = 0 by ring, N25_2Pin.shift_zero]⟩

private theorem exitRay_planeCont {e : PlaneRay} (h : e ∈ N20_0.planeCont) (t : ℝ) :
    e.absolute t ∈ N20_0.planeCont :=
  ⟨⟨h.1.1.comp (continuous_const.min continuous_id),
    h.1.2.comp (continuous_const.min continuous_id)⟩,
    h.2.comp (continuous_const.min continuous_id)⟩

private theorem plane_addIndex_zero (e : PlaneRay) : e.addIndex 0 = e := by
  cases e
  simp [PlaneRay.addIndex]

/-- The logarithmic walk of one ray, stopped at its exit time from `V`. -/
def exitView (e : PlaneRay) (V : Window) (p : Seed) (j : ℤ) : Passage :=
  ⟨Iio (e.exitTime V), fun t => Complex.exp (deck j (e.tipLog t)) + 0, fun _ _ => 0,
    -(0 : ℝ) * p.σ - j * p.r⟩

/-- Every point before the exit from `V` is seen by the field `H`. -/
def ExitSeen (R : N27_5.Test) (p : Seed) (U V : Window) {A : Window} (H : Fld A)
    (e : PlaneRay) : Prop :=
  e.stoppedAt V → ∀ s < e.exitTime V, ∀ (j : ℤ) (ε : ℝ), 0 < ε →
    ∃ (D : Window) (l : Sheet), Listed D ∧ insideCompactly D U ∧ points D ⊆ points V ∧
      e.η s ∈ points D ∧ points D ⊆ Metric.ball (e.η s) ε ∧ l.z = 0 ∧ l.«over» D ∧
      l.log (e.η s) = deck j (e.tipLog s) ∧
      Visible R (l.field D p H) (exitView e V p j) s

theorem visible_mono {R : N27_5.Test} {D : Window} {H H' : Fld D} {a a' : Passage}
    {s : ℝ} (hI : a.I ⊆ a'.I) (hp : EqOn a.pos a'.pos a.I)
    (hH : shift H (-a.offset) = shift H' (-a'.offset))
    (h : Visible R H a s) : Visible R H' a' s := by
  obtain ⟨r, t, hr, ht, hsub, hmap, hinj, hvol⟩ := h
  have heq : EqOn a.pos a'.pos (Icc (r : ℝ) t) := hp.mono hsub
  have hpiece : a.piece r t = a'.piece r t := by
    unfold Passage.piece Curve.ofFun
    congr 2
    funext q
    apply propext
    have hu : ∀ u : unitInterval,
        pt (a.pos ((r : ℝ) + ((t : ℝ) - r) * u)) = pt (a'.pos ((r : ℝ) + ((t : ℝ) - r) * u)) := by
      intro u
      have hrt : (r : ℝ) ≤ t := (hr.trans ht).le
      have h0 := u.2.1
      have h1 := u.2.2
      rw [heq ⟨by nlinarith, by nlinarith⟩]
    exact ⟨fun hq u => (hq u).trans (hu u), fun hq u => (hq u).trans (hu u).symm⟩
  refine ⟨r, t, hr, ht, hsub.trans hI, hmap.congr heq, hinj.congr heq, ?_⟩
  rw [← hH, ← hpiece]
  exact hvol

theorem sheet_field_restrict {D A U : Window} (hDA : D ≤ A) (hAU : A ≤ U) (l : Sheet)
    (p : Seed) (h : Fld U) : l.field D p (restrictDist A h) = l.field D p h := by
  unfold Sheet.field
  rw [← restrictField_eq hAU, restrictField_trans hDA hAU]

theorem exitSeen_restrict {R : N27_5.Test} {p : Seed} {U V A : Window} (hVA : V ≤ A)
    (hAU : A ≤ U) (h : Fld U) {e : PlaneRay} (hs : ExitSeen R p U V (restrictDist A h) e) :
    ExitSeen R p U V h e := by
  intro hst s hsT j ε hε
  obtain ⟨D, l, hL, hin, hDV, hmem, hball, hz, hov, hlog, hvis⟩ := hs hst s hsT j ε hε
  have hDA : D ≤ A := fun z hz => hVA (hDV hz)
  rw [sheet_field_restrict hDA hAU] at hvis
  exact ⟨D, l, hL, hin, hDV, hmem, hball, hz, hov, hlog, hvis⟩

/-- The plane statement for one ray gives the statement for its exit from `V`. -/
theorem exitSeen_of_seen {R : N27_5.Test} {p : Seed} {U V A : Window}
    (h0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V)) (hVA : points V ⊆ points A)
    (hVU : points V ⊆ points U) (F : Fld ⊤) {e : PlaneRay} (he : N29_1.TipProps e)
    (hexp : ∀ u, Complex.exp (e.tipLog u) = e.η u)
    (hseen : ∀ s, Seen R p F e.sequence 0 s) :
    ExitSeen R p U V (restrictDist A F) (e.exitRay V) := by
  intro hst s hsT j ε hε
  set T := e.exitTime V with hT
  have hT' : (e.exitRay V).exitTime V = T := N29_1.exitTime_absolute he h0 hb
  rw [hT'] at hsT
  have hηe : ∀ u ≤ T, (e.exitRay V).η u = e.η u := by
    intro u hu
    change e.η (min T u) = e.η u
    rw [min_eq_right hu]
  have hout : e.η T ∉ points V := by
    have := hst.1
    rw [hT', hηe T le_rfl] at this
    exact this
  have hinV : ∀ u < T, e.η u ∈ points V := by
    intro u hu
    have := hst.2.1 u (by rw [hT']; exact hu)
    rwa [hηe u hu.le] at this
  have hlog : ∀ u ≤ T, (e.exitRay V).tipLog u = e.tipLog u :=
    fun u hu => N29_1.tipLog_absolute hu
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (V.isOpen.mem_nhds (hinV s hsT))
  obtain ⟨D, l, hL, _, hmem, hsmall, hz, hov, hmark, hvis⟩ :=
    hseen s j (min ε δ) (lt_min hε hδ)
  have hat : Ray.atPoint (⊤ : Window) 0 e.sequence s = e.η s := by
    have := N29_1.atPoint_sequence he 0 s
    rwa [plane_addIndex_zero] at this
  have hpath : ∀ u, Ray.logPath (⊤ : Window) e.sequence u = e.tipLog u := by
    intro u
    have := N29_1.logPath_sequence he 0 u
    rw [plane_addIndex_zero] at this
    rw [this]
    simp [deck]
  have har : around (⊤ : Window) 0 = ⊤ := by simp [around]
  rw [hat] at hmem hsmall
  have hDδ : points D ⊆ Metric.closedBall (e.η s) δ := fun z hz =>
    Metric.mem_closedBall.2 (le_of_lt ((Metric.mem_ball.1 (hsmall hz)).trans_le (min_le_right _ _)))
  have hDV : points D ⊆ points V := hDδ.trans hball
  have hcl : closure (points D) ⊆ Metric.closedBall (e.η s) δ :=
    closure_minimal hDδ Metric.isClosed_closedBall
  have hDU : insideCompactly D U :=
    ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl,
      hcl.trans (hball.trans hVU)⟩
  have hmark' : l.log (e.η s) = deck j (e.tipLog s) := by
    unfold Sheet.marked at hmark
    rw [hz, hat, har, hpath] at hmark
    exact hmark
  have hDA : D ≤ A := fun z hz => hVA (hDV hz)
  refine ⟨D, l, hL, hDU, hDV, by rw [hηe s hsT.le]; exact hmem, ?_, hz, hov, ?_, ?_⟩
  · intro z hz
    rw [hηe s hsT.le]
    exact Metric.ball_subset_ball (min_le_left _ _) (hsmall hz)
  · rw [hηe s hsT.le, hlog s hsT.le]
    exact hmark'
  rw [sheet_field_restrict hDA le_top]
  obtain ⟨r, t, hr, ht, hsub, hmap, hinj, hvol⟩ := hvis
  have hpos : ∀ u, (Passage.fromRay (⊤ : Window) 0 e.sequence p 0 j).pos u =
      Complex.exp (deck j (e.tipLog u)) + 0 := by
    intro u
    change Complex.exp (deck j (Ray.logPath (around (⊤ : Window) 0) e.sequence u)) + 0 = _
    rw [har, hpath]
  have htT : (t : ℝ) < T := by
    by_contra hcon
    have hmemT : T ∈ Icc (r : ℝ) t := ⟨(hr.trans hsT).le, not_lt.1 hcon⟩
    have hD := hmap hmemT
    rw [hpos, add_zero, N29_1.exp_deck, hexp] at hD
    exact hout (hDV hD)
  have hsubT : Icc (r : ℝ) t ⊆ Iio T := fun u hu => hu.2.trans_lt htT
  have heq : EqOn (Passage.fromRay (⊤ : Window) 0 e.sequence p 0 j).pos
      (exitView (e.exitRay V) V p j).pos (Icc (r : ℝ) t) := by
    intro u hu
    rw [hpos]
    change _ = Complex.exp (deck j ((e.exitRay V).tipLog u)) + 0
    rw [hlog u (hsubT hu).le]
  let a₀ : Passage := ⟨Icc (r : ℝ) t, (Passage.fromRay (⊤ : Window) 0 e.sequence p 0 j).pos,
    (Passage.fromRay (⊤ : Window) 0 e.sequence p 0 j).arg,
    (Passage.fromRay (⊤ : Window) 0 e.sequence p 0 j).offset⟩
  have h₀ : Visible R (l.field D p F) a₀ s :=
    ⟨r, t, hr, ht, Subset.rfl, hmap, hinj, hvol⟩
  refine visible_mono (a := a₀) (a' := exitView (e.exitRay V) V p j) ?_ heq rfl h₀
  intro u hu
  change u < (e.exitRay V).exitTime V
  rw [hT']
  exact hsubT hu

/-- Every compact exit law of a proper domain sees every point before the exit. -/
theorem exit_seen_ae {p : Seed} {R : N27_5.Test} (hp : p.good) (hk : p.q < 4)
    (hall : PlaneAll p R) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) {P : Measure (ExitPair U)} (hP : ExitPrescription p m V P) :
    ∀ᵐ x ∂P, ExitSeen R p U V x.2 x.1 := by
  obtain ⟨Ω, mΩ, W, hW, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hW
  letI : IsProbabilityMeasure P := hP.1.1
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0, subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U ≤ U)
  obtain ⟨S, hS, hMargS, hRet⟩ := proper_retained_equiv hh hU hV G hP
  obtain ⟨Q, hQ, F, hF, hRay, hCuts, hRed, hAnchor, hBanks, hData, _⟩ :=
    exists_absolute_entrance_raw_data p hp
  letI := hQ
  let T := Q.prod (Measure.count : Measure ℤ)
  let I := absoluteSampler p F
  let J := ENNReal.ofReal p.r • T.map I
  obtain ⟨hJoin, hMarg, hFin, hCan, hGiven⟩ :=
    absolute_law_from_entrance_data p hp hh.1 Q F hF hRay hCuts hRed hAnchor hBanks hData
  letI : SigmaFinite J := hFin
  have hI := measurable_absoluteSampler p hF
  have hJmap : (ENNReal.ofReal p.r • T).map I = J := Measure.map_smul _ hI.aemeasurable
  have hContI : ∀ x, (I x).1 ∈ N20_0.planeCont :=
    fun x => liftRay_cont (decodePlane_cont (x.1.1 0).1) _
  have hCont : ∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont := by
    rw [← hJmap]
    exact (ae_map_iff hI.aemeasurable (N20_0.measurableSet_planeCont.preimage measurable_fst)).2
      (ae_of_all _ hContI)
  let clip (x : PlaneRay × PlaneField) := (x.1.exitRay V, x.2)
  have hClip : AEMeasurable clip J :=
    (aemeasurable_exitRay measurable_fst hCont V).prodMk measurable_snd.aemeasurable
  have hClipEq : J.map clip = (ENNReal.ofReal p.r • T).map (clip ∘ I) := by
    rw [← hJmap, AEMeasurable.map_map_of_aemeasurable (hJmap.symm ▸ hClip) hI.aemeasurable]
  obtain ⟨hClipLaw, hClipMarg⟩ := absolute_exit_from_law p hp hV hh.1 Q F hF hMarg hCan hGiven
  have hSclip : S = J.map clip := absolute_exit_unique hh.1 hp hV hS (hClipEq.symm ▸ hClipLaw)
    hMargS (hClipEq.symm ▸ hClipMarg)
  let ret (x : PlaneRay × PlaneField) := (x.1, restrictDist G.A x.2)
  have hRetm : Measurable ret := measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hEq : (P.map (fun x => (x.1, restrictDist G.A x.2))) ≪
      (J.map (fun x => (x.1.exitRay V, restrictDist G.A x.2))) := by
    rw [hSclip, AEMeasurable.map_map_of_aemeasurable hRetm.aemeasurable hClip] at hRet
    exact hRet.2
  -- the plane statement on the joint entrance
  have hal := entrance_aligned_of_absolute_law p hp Q F hF hJoin hRed hGiven
  have hfst : (entrance p).map Prod.fst = p.rayLaw :=
    (N24_5.isEntrance hp).1.1
  have hgen : ∀ᵐ x ∂Q, (entranceJoin p x).1.generated := by
    have h' : ∀ᵐ f ∂p.rayLaw, f.generated :=
      (N21_3.rayLaw_planeLaw p hp).2.1.mono fun _ h => h.1
    rw [← hRay] at h'
    exact ae_of_ae_map (measurable_fst.comp (measurable_entranceJoin p)).aemeasurable h'
  have hlog : ∀ᵐ x ∂Q, N29_1.LogProps (entranceJoin p x).1 := by
    have h' := N29_1.ae_logProps hp hk
    rw [← hRay] at h'
    exact ae_of_ae_map (measurable_fst.comp (measurable_entranceJoin p)).aemeasurable h'
  have hr0 : 0 < p.r := N21_2.seed_r_pos hp
  have hplane : ∀ z : ℤ, ∀ᵐ x ∂Q, ∀ s, Seen R p (shift (F x) ((z : ℝ) * p.r))
      ((entranceJoin p x).1.addIndex z).sequence 0 s := by
    intro z
    have hlaw : HasLawOn Q (fun x => ((entranceJoin p x).1,
        reduceField p.r (moveField ⊤ 0 (0 * p.σ) (shift (F x) ((z : ℝ) * p.r))))) (entrance p) := by
      have heq : (fun x => ((entranceJoin p x).1,
          reduceField p.r (moveField ⊤ 0 (0 * p.σ) (shift (F x) ((z : ℝ) * p.r)))))
          =ᵐ[Q] entranceJoin p := by
        filter_upwards [hRed] with x hx
        rw [N29_1.moveField_plane_zero, zero_mul, N25_2Pin.shift_zero,
          plane_reduce_shift_int, hx]
        rfl
      exact ⟨(measurable_entranceJoin p).aemeasurable.congr heq.symm,
        (Measure.map_congr heq).trans hJoin⟩
    have hsp := seam_plane (R := R) hp hall Q 0 ⊤ rfl
      (fun x => shift (F x) ((z : ℝ) * p.r))
      (fun x => ((entranceJoin p x).1.addIndex z).sequence)
      (fun x => (entranceJoin p x).1) hlaw (by
        filter_upwards [hal, hgen] with x hx hg
        refine ⟨z, ?_, rfl⟩
        rw [N29_1.moveField_plane_zero, zero_mul, N25_2Pin.shift_zero]
        have hx0 : ((entranceJoin p x).1.addIndex 0).aligned p (F x) := by
          rwa [plane_addIndex_zero]
        have := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated hg 0).1 hx0 z
        rwa [zero_add] at this)
    filter_upwards [hsp, hlog] with x hx hl s
    refine hx s ?_
    have har : around (⊤ : Window) 0 = ⊤ := by simp [around]
    rw [har]
    exact N29_1.live_sequence hl.toTipProps z s
  let Φ (y : EntranceSample × ℤ) : Prop :=
    ExitSeen R p U V (restrictDist G.A (I y).2) ((I y).1.exitRay V)
  have hVU : points V ⊆ points U := subset_closure.trans hV.2.2.2
  have hVA : points V ⊆ points G.A := fun z hz => G.KA (subset_closure hz)
  have hΦ : ∀ᵐ y ∂T, Φ y := by
    have h1 : ∀ᵐ x ∂Q, ∀ z : ℤ, Φ (x, z) := by
      filter_upwards [ae_all_iff.2 hplane, hlog] with x hx hl z
      refine exitSeen_of_seen hV.1 (hV.2.2.1.isBounded.subset subset_closure) hVA hVU
        (shift (F x) ((z : ℝ) * p.r)) (e := (entranceJoin p x).1.addIndex z)
        (N29_1.tipProps_addIndex hl.toTipProps z) ?_ (hx z)
      intro u
      rw [N29_1.tipLog_addIndex, N29_1.exp_deck, N29_1.addIndex_η]
      exact N29_1.exp_tipLog (hl.tip u) (hl.ne u)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := Q)
      (ν := (Measure.count : Measure ℤ))).ae h1] with y hy
    exact hy y.2
  -- transfer through a probability version of the sampler
  have hTne : NeZero T := ⟨by
    intro h0
    have h1 := congrArg (fun μ : Measure (EntranceSample × ℤ) => μ (univ ×ˢ {0})) h0
    simp [T, Measure.prod_prod] at h1⟩
  letI := hTne
  let T' := T.toFinite
  haveI : NeZero T := ⟨fun h => by
    have h' := congrArg (fun μ : Measure (EntranceSample × ℤ) =>
      μ (univ ×ˢ ({0} : Set ℤ))) h
    simp [T, Measure.prod_prod] at h'⟩
  haveI : IsProbabilityMeasure T' := inferInstanceAs (IsProbabilityMeasure T.toFinite)
  letI : ∀ n : ℕ, MeasurableSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : StandardBorelSpace (PlaneCode × DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ, StandardBorelSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : StandardBorelSpace EntranceSequence :=
    @StandardBorelSpace.pi_countable ℕ inferInstance (fun _ => PlaneCode × DiskField)
      (fun _ => inferInstance) (fun _ => StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _ => (default, 0)⟩
  letI : StandardBorelSpace EntranceSample := StandardBorelSpace.prod
  letI : StandardBorelSpace (EntranceSample × ℤ) := StandardBorelSpace.prod
  letI : StandardBorelSpace (PlaneCode × Fld G.A) := StandardBorelSpace.prod
  haveI : MeasurableEq (PlaneCode × Fld G.A) := by
    letI := upgradeStandardBorel (PlaneCode × Fld G.A)
    infer_instance
  let f (y : EntranceSample × ℤ) : PlaneCode × Fld G.A :=
    (encodePlane ((N20_0.planeContinuous (I y).1).exitRay V), restrictDist G.A (I y).2)
  have hf : Measurable f :=
    (measurable_encodePlane.comp ((measurable_exitRay_version V).comp
      (measurable_fst.comp hI))).prodMk
      ((measurable_restrictDist G.A).comp (measurable_snd.comp hI))
  have hdec : ∀ y, decodePlane (f y).1 = (I y).1.exitRay V := by
    intro y
    change decodePlane (encodePlane ((N20_0.planeContinuous (I y).1).exitRay V)) = _
    rw [show N20_0.planeContinuous (I y).1 = (I y).1 from if_pos (hContI y)]
    exact decodePlane_encode (exitRay_planeCont (hContI y) _)
  let Ψ (w : PlaneCode × Fld G.A) : Prop := ExitSeen R p U V w.2 (decodePlane w.1)
  have hΨ : ∀ᵐ y ∂T', Ψ (f y) := by
    filter_upwards [(toFinite_absolutelyContinuous T).ae_le hΦ] with y hy
    change ExitSeen R p U V (restrictDist G.A (I y).2) (decodePlane (f y).1)
    rw [hdec]
    exact hy
  have hΨf : ∀ᵐ w ∂T.map f, Ψ w :=
    ((absolutelyContinuous_toFinite T).map hf).ae_le (ae_map_pred_standard hf hΨ)
  -- back to the given exit law
  let E (w : PlaneRay × Fld G.A) : PlaneCode × Fld G.A := (encodePlane w.1, w.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  let g (x : PlaneRay × PlaneField) : PlaneRay × Fld G.A :=
    ((N20_0.planeContinuous x.1).exitRay V, restrictDist G.A x.2)
  have hg : Measurable g := ((measurable_exitRay_version V).comp measurable_fst).prodMk
    ((measurable_restrictDist G.A).comp measurable_snd)
  have hgJ : J.map (fun x => (x.1.exitRay V, restrictDist G.A x.2)) = J.map g := by
    refine Measure.map_congr ?_
    filter_upwards [hCont] with x hx
    change (x.1.exitRay V, _) = ((N20_0.planeContinuous x.1).exitRay V, _)
    rw [show N20_0.planeContinuous x.1 = x.1 from if_pos hx]
  have hac : (P.map (fun x => (x.1, restrictDist G.A x.2))).map E ≪ T.map f := by
    refine ((hgJ ▸ hEq).map hE).trans ?_
    rw [Measure.map_map hE hg, ← hJmap, Measure.map_map (hE.comp hg) hI, Measure.map_smul _
      ((hE.comp hg).comp hI).aemeasurable]
    exact Measure.smul_absolutelyContinuous
  have hfin := ae_of_ae_map hE.aemeasurable (hac.ae_le hΨf)
  have hPret : AEMeasurable (fun x : ExitPair U => (x.1, restrictDist G.A x.2)) P :=
    (measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)).aemeasurable
  filter_upwards [ae_of_ae_map hPret hfin, exit_continuous hP] with x hx hc
  have hx' : ExitSeen R p U V (restrictDist G.A x.2) x.1 := by
    change ExitSeen R p U V (restrictDist G.A x.2) (decodePlane (encodePlane x.1)) at hx
    rwa [decodePlane_encode hc] at hx
  exact exitSeen_restrict hVA G.A_U x.2 hx'

end IGBlueprint.Lib.N28_2
