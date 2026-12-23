import IGBlueprint.Lib.N80_5FinJnMkn4
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N80_5FinGrwNul

/-! # Node 80.5: `GrowthAnalytic`: the grown cut is an analytic relation

Taken over from the other group, `Line1.lean` (branch team/c3, commit b8ae7f21), section `Part_GrowthAnalytic`, lines 28377 to 28669, names and texts unchanged. The rest of
the section (lines 23324 to 28376) is in `Lib/N80_4MapAnalytic` already, in a stronger form (the stub starts anywhere in the region), and is imported. Changes:

* `ring_forward` is proved from `ring_forward'` of the tree; `ring_marked_pre` of the tree asks for `stub.start ∈ outer.region`, which is `zero_mem_region` (new).
* `continuousAt_value` is that of `N80_5FinJnMkn2`; `basicLine` and `GrowthAnalytic` are those of `N80_5FinGrwNul` (name space `QMeas`, same bodies).

`QMeas.growthAnalytic` has no hypotheses: `RayAnalytic` is `Piece.rayAnalytic` of `N80_5FinJnMkn4`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
open IGBlueprint.QMeas (basicLine GrowthAnalytic)
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

theorem ring_forward (x : AnnularCut) (hm : x.marked) :
    ∃ (f : Maps) (κ : GARing.Code), (x, f, κ) ∈ Gr ∧
      (∀ z ∈ ann (Real.exp (-x.modulus)), x.map (pt z) = f (clamp (kfun κ x.modulus z))) ∧
      UniformContinuousOn (kfun κ x.modulus) (ann (Real.exp (-x.modulus))) ∧
      Tendsto (fun n => f (clamp (kfun κ x.modulus (tipSeq x.modulus x.driver n)))) atTop
        (𝓝 x.stub.finish) ∧
      x.stub.start = pt 0 ∧ Disjoint x.stub.trace (cut ga gb x) := by
  obtain ⟨hgood, hfill, hfc, hs, hext, htip, -, ⟨e, he, hstub, -⟩, hfit⟩ := hm
  obtain ⟨f, κ, h1, h2, h3, h4, -, h5⟩ := ring_forward' x hgood hfill hfc hs hext htip hfit
  exact ⟨f, κ, h1, h2, h3, h4, by rw [hstub]; exact prefix_start e he _, h5⟩

/-- The region of good outer data contains `0`. -/
theorem zero_mem_region {x : AnnularCut} (h : x.outer.good) : pt 0 ∈ x.outer.region := by
  obtain ⟨f, hf, -⟩ := chart_data h
  have h1 : (region ga gb x).Nonempty := by
    rw [← image_disc (pole_mem_cut h) hf]
    exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (mem_ball_self (x := (0 : ℂ)) one_pos))⟩
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 h1)

/-! ### The data of the witness and the conditions on them -/

noncomputable def QCond {Yr : Type} (Qr : Set (AnnularCut × Yr)) (I J : AnnularCut) (s : ℝ) (A : Curve) (yR : Yr)
    (t0 T : ℝ) (G : RawCurve) (Φ : PhiC) (fI : Maps) (κI : GARing.Code) (fJ : Maps) (κJ : GARing.Code) : Prop :=
  J.outer = I.outer ∧ J.modulus = s ∧ I.time < J.time ∧ (J, yR) ∈ Qr ∧
  (I, fI, κI) ∈ Gr ∧ (J, fJ, κJ) ∈ Gr ∧ CondE J fJ κJ ∧ CondG I A J t0 T G fI κI ∧
  CondP I A J T Φ fI κI fJ κJ

abbrev Wit (Yr : Type) := Yr × ℝ × ℝ × RawCurve × PhiC × (Maps × GARing.Code) × (Maps × GARing.Code)

noncomputable def QSet {Yr : Type} (Qr : Set (AnnularCut × Yr)) :
    Set ((((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr) :=
  {p | QCond Qr p.1.1.1.1 p.1.2 p.1.1.1.2 p.1.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
    p.2.2.2.2.2.1 p.2.2.2.2.2.2.1.1 p.2.2.2.2.2.2.1.2 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2}

theorem measurableSet_QSet {Yr : Type} [MeasurableSpace Yr] {Qr : Set (AnnularCut × Yr)}
    (hQr : MeasurableSet Qr) : MeasurableSet (QSet Qr) := by
  have := maps_standard
  have := code_standard
  have mI : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.1.1.1.1 :=
    measurable_fst.fst.fst.fst
  have ms : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.1.1.1.2 :=
    measurable_fst.fst.fst.snd
  have mA : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.1.1.2 :=
    measurable_fst.fst.snd
  have mJ : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.1.2 :=
    measurable_fst.snd
  have myR : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.2.1 :=
    measurable_snd.fst
  have mt0 : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.2.2.1 :=
    measurable_snd.snd.fst
  have mT : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.2.2.2.1 :=
    measurable_snd.snd.snd.fst
  have mG : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.2.2.2.2.1 :=
    measurable_snd.snd.snd.snd.fst
  have mΦ : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr =>
      p.2.2.2.2.2.1 := measurable_snd.snd.snd.snd.snd.fst
  have mfg : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr =>
      p.2.2.2.2.2.2 := measurable_snd.snd.snd.snd.snd.snd
  have mfI := mfg.fst.fst
  have mκI := mfg.fst.snd
  have mfJ := mfg.snd.fst
  have mκJ := mfg.snd.snd
  have h1 := measurableSet_eq_fun (measurable_outer.comp mJ) (measurable_outer.comp mI)
  have h2 := measurableSet_eq_fun (measurable_gs.comp mJ) ms
  have h3 := measurableSet_lt (measurable_time.comp mI) (measurable_time.comp mJ)
  have h4 := (mJ.prodMk myR) hQr
  have h5 := (mI.prodMk (mfI.prodMk mκI)) measurableSet_Gr
  have h6 := (mJ.prodMk (mfJ.prodMk mκJ)) measurableSet_Gr
  have h7 := measurableSet_CondE mJ mfJ mκJ
  have h8 := measurableSet_CondG mI mA mJ mt0 mT mG mfI mκI
  have h9 := measurableSet_CondP mI mA mJ mT mΦ mfI mκI mfJ mκJ
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter (h8.inter h9)))))))

/-! ### Facts on a marked cut and a line -/

theorem logPoint_strip {I : AnnularCut} {f : Maps} {κ : GARing.Code}
    (hval : ∀ z ∈ ann (Real.exp (-I.modulus)), I.map (pt z) = f (clamp (kfun κ I.modulus z)))
    {w : ℂ} (hw : w ∈ strip I.modulus) : I.logPoint w = logCode f κ I.modulus w :=
  hval _ (exp_mem_ann hw)

theorem logCode_tendsto {I : AnnularCut} {f : Maps} {κ : GARing.Code}
    (hcont : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus)))))
    (hval : ∀ z ∈ ann (Real.exp (-I.modulus)), I.map (pt z) = f (clamp (kfun κ I.modulus z)))
    {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re < I.modulus) :
    Tendsto (fun m => logCode f κ I.modulus (shiftIn I.modulus w m)) atTop (𝓝 (I.logPoint w)) :=
  ((logPoint_facts I hcont).2 w h0 h1).congr fun m => logPoint_strip hval (shiftIn_mem h0 h1 m)

theorem line_points {I : AnnularCut} {A : Curve} (hs : 0 < I.modulus) (hA : basicLine I A) :
    ∀ q ∈ A.trace, q = pt (value q) ∧ 0 ≤ (value q).re ∧ (value q).re < I.modulus := by
  intro q hq
  rcases hA.2.2.2 hq with h | h
  · obtain ⟨z, hz, rfl⟩ := h
    have hz' : z.re ∈ Ioo 0 I.modulus := hz
    exact ⟨rfl, hz'.1.le, hz'.2⟩
  · obtain ⟨z, hz, rfl⟩ := h
    have hz' : z.re = 0 := hz
    have h1 : (value (pt z)).re = 0 := hz'
    exact ⟨rfl, h1.symm ▸ le_rfl, h1.symm ▸ hs⟩

theorem line_log_continuous {I : AnnularCut} {A : Curve}
    (hcont : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus))))) (hs : 0 < I.modulus)
    (hA : basicLine I A) : ContinuousOn (I.logPoint ∘ value) A.trace := by
  refine (logPoint_facts I hcont).1.comp (fun q hq => ?_) fun q hq =>
    ⟨(line_points hs hA q hq).2.1, (line_points hs hA q hq).2.2⟩
  have h := continuousAt_value (pt_ne (value q))
  rw [← (line_points hs hA q hq).1] at h
  exact h.continuousWithinAt

theorem run_mem_trace (A : Curve) {u : ℝ} (hu : u ∈ unitInterval) : A.run u ∈ A.trace :=
  ⟨u, hu, rfl⟩

/-- The raw curve of the image of the line up to the parameter `T`. -/
theorem map_part {A : Curve} {g : Sph → Sph} (hg : ContinuousOn g A.trace) {T : ℝ}
    (hT : T ∈ Ioo (0 : ℝ) 1) :
    ∃ G : RawCurve, (∀ u : unitInterval, G u = g (A.run (T * u))) ∧
      (A.part 0 T).map g = Curve.ofRaw G := by
  have hmem : ∀ u : unitInterval, T * (u : ℝ) ∈ unitInterval := fun u =>
    ⟨mul_nonneg hT.1.le u.2.1, mul_le_one₀ hT.2.le u.2.1 u.2.2⟩
  set p : RawCurve := IGBlueprint.Lib.CurveMeas.partOf A.rep 0 T with hpdef
  have hp : ∀ u : unitInterval, p u = A.run (T * (u : ℝ)) := by
    intro u
    rw [run_eq]
    show A.rep (IGBlueprint.Lib.CurveMeas.aff 0 T u) = A.rep (projIcc 0 1 _ (T * (u : ℝ)))
    unfold IGBlueprint.Lib.CurveMeas.aff
    rw [zero_add, sub_zero]
  have hpK : ∀ u, p u ∈ A.trace := fun u => by
    rw [hp]
    exact run_mem_trace A (hmem u)
  refine ⟨IGBlueprint.Lib.N17_2Chart.comp g p hg hpK, fun u => ?_, ?_⟩
  · rw [IGBlueprint.Lib.N17_2Chart.comp_apply, hp]
  · rw [IGBlueprint.Lib.CurveMeas.part_eq_partOf]
    exact IGBlueprint.Lib.N17_2Chart.map_ofRaw (isCompact_trace A) hpK hg

theorem finish_part (A : Curve) (a b : ℝ) : (A.part a b).finish = A.run b := by
  have h : ContinuousOn (fun s : ℝ => A.run (a + (b - a) * s)) unitInterval :=
    ((continuous_run A).comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  show (Curve.ofFun fun s => A.run (a + (b - a) * s)).finish = A.run b
  rw [finish_ofFun h]
  congr 1
  ring

theorem eq_of_denseSeq {G G' : RawCurve}
    (h : ∀ n : ℕ, G (denseSeq unitInterval n) = G' (denseSeq unitInterval n)) : G = G' := by
  have h1 : (G : unitInterval → Sph) = G' := by
    refine Continuous.ext_on (denseRange_denseSeq unitInterval) G.continuous G'.continuous ?_
    rintro _ ⟨n, rfl⟩
    exact h n
  exact DFunLike.coe_injective h1

theorem raw_standard : StandardBorelSpace RawCurve := by
  have : CompleteSpace Sph := complete_of_compact
  infer_instance

theorem phi_standard : StandardBorelSpace PhiC := by
  infer_instance

/-! ### The piece -/

theorem growthAnalytic (hR : RayAnalytic) : GrowthAnalytic := by
  obtain ⟨Yr, mYr, sYr, Qr, hQr, hR'⟩ := hR
  have := maps_standard
  have := code_standard
  have : CompleteSpace Sph := complete_of_compact
  have := raw_standard
  have := phi_standard
  refine ⟨Wit Yr, inferInstance, inferInstance, QSet Qr, measurableSet_QSet hQr, ?_⟩
  intro I J s A hI hA
  obtain ⟨fI, κI, hGI, hvalI, -, -, -, -⟩ := ring_forward I hI
  have hsI : 0 < I.modulus := hI.2.2.2.1
  have hcontI : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus)))) :=
    hI.2.2.2.2.1.2
  have hgc : ContinuousOn (I.logPoint ∘ value) A.trace := line_log_continuous hcontI hsI hA
  have hAstart : A.start = pt ((I.driver : ℂ) * Complex.I) := hA.2.1
  have hlim : ∀ q ∈ A.trace, Tendsto
      (fun m => logCode fI κI I.modulus (shiftIn I.modulus (value q) m)) atTop
      (𝓝 ((I.logPoint ∘ value) q)) := fun q hq =>
    logCode_tendsto hcontI hvalI (line_points hsI hA q hq).2.1 (line_points hsI hA q hq).2.2
  constructor
  · rintro ⟨hout, hJ, hmod, htime, hsp, T, hT, hstub, Φ, hΦc, hΦm, hend, htip, hfirst, hsecond⟩
    obtain ⟨fJ, κJ, hGJ, hvalJ, hucJ, htipJ, hstJ, hdisjJ⟩ := ring_forward J hJ
    have hsJ : 0 < J.modulus := hJ.2.2.2.1
    obtain ⟨yR, hyR⟩ := (hR' J hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2.1
      hJ.2.2.2.2.2.2.1 hJ.2.2.2.2.2.2.2.2).1 hJ.2.2.2.2.2.2.2.1
    obtain ⟨⟨t0, ht0, hpart⟩, hne⟩ := hsp
    obtain ⟨G, hG, hmap⟩ := map_part hgc hT
    set Φc : PhiC := ⟨fun p => Φ (wOf J.modulus p),
      hΦc.comp_continuous (continuous_wOf _) fun p => wOf_mem hsJ p⟩ with hΦcdef
    have h : ∀ p, Φc p = Φ (wOf J.modulus p) := fun p => rfl
    have hE : CondE J fJ κJ := ⟨hstJ, (disjoint_iff_far J).1 hdisjJ, (uc_iff hsJ).1 hucJ, htipJ,
      hJ.2.2.2.2.2.2.1⟩
    have hCG : CondG I A J t0 T G fI κI := by
      refine ⟨ht0, hpart, hne, hT, fun n => ?_, hstub.trans (congrArg _ hmap)⟩
      rw [hG]
      exact hlim _ (run_mem_trace A ⟨mul_nonneg hT.1.le (denseSeq unitInterval n).2.1,
        mul_le_one₀ hT.2.le (denseSeq unitInterval n).2.1 (denseSeq unitInterval n).2.2⟩)
    have hCP : CondP I A J T Φc fI κI fJ κJ := by
      refine ⟨(inside_iff hsJ hsI h hΦc).1 fun w hw => (hΦm w hw).1, fun i => ?_,
        (near_iff hsJ h _ _).1 hend, ?_, ?_, ?_⟩
      · have hw := wOf_mem hsJ (denseSeq Dom2 i)
        have h1 := hΦm _ hw
        rw [h, ← logPoint_strip hvalI h1.1, ← logPoint_strip hvalJ hw]
        exact h1.2
      · have h1 := htip
        rw [finish_part] at h1
        exact (near_iff hsJ h _ _).1 h1
      · have htr := (piece_traces I A hT.1.le hT.2.le hAstart).1
        rw [htr] at hfirst
        exact (seg_iff hsJ (sub_nonneg.1 hJ.2.2.2.2.2.2.1.1) h hΦc (dTwo_continuous _ _)
          (dTwo_zero (continuous_side1 I) (continuous_side2 A T)) (dTwo_le _ _)
          (dTwo_nonneg _ _)).1 hfirst
      · have htr := (piece_traces I A hT.1.le hT.2.le hAstart).2
        rw [htr] at hsecond
        have hab : J.force ≤ J.driver + fullTurn := by
          have := hJ.2.2.2.2.2.2.1.2
          linarith
        exact (seg_iff hsJ hab h hΦc (dTwo_continuous _ _)
          (dTwo_zero (continuous_side3 I) (continuous_side4 A T)) (dTwo_le _ _)
          (dTwo_nonneg _ _)).1 hsecond
    exact ⟨(yR, t0, T, G, Φc, (fI, κI), (fJ, κJ)),
      ⟨hout, hmod, htime, hyR, hGI, hGJ, hE, hCG, hCP⟩⟩
  · rintro ⟨⟨yR, t0, T, G, Φc, ⟨fI', κI'⟩, ⟨fJ, κJ⟩⟩, hq⟩
    obtain ⟨hout, hmod, htime, hyR, hGI', hGJ, hE, hCG, hCP⟩ :
        QCond Qr I J s A yR t0 T G Φc fI' κI' fJ κJ := hq
    have hfEq : fI' = fI := diskGood_unique hGI'.1 hGI'.2.1 hGI.2.1
    subst hfEq
    have hκEq : κI' = κI := annGood_unique hGI'.2.2 hGI.2.2
    subst hκEq
    obtain ⟨hst, hfar, huck, htipk, hforce⟩ := hE
    obtain ⟨ht0, hpart, hne, hT, hγ, hstub⟩ := hCG
    obtain ⟨hin, heq, hend, htip, hfirst, hsecond⟩ := hCP
    have hsJ : 0 < J.modulus := hGJ.2.2.pos
    have hgood : J.outer.good := hout ▸ hI.1
    obtain ⟨hfill, hfc, hs', hext, hlp, hfit, hvalJ⟩ := ring_marked_pre J fJ κJ hGJ hgood
      (hst ▸ zero_mem_region hgood)
      ((disjoint_iff_far J).2 hfar) ((uc_iff hsJ).2 huck) htipk
    have hray := (hR' J hgood hfill hfc hs' hext hlp hforce hfit).2 ⟨yR, hyR⟩
    have hJ : J.marked := ⟨hgood, hfill, hfc, hs', hext, hlp, hforce, hray, hfit⟩
    obtain ⟨G0, hG0, hmap⟩ := map_part hgc hT
    have hGeq : G = G0 := by
      refine eq_of_denseSeq fun n => ?_
      rw [hG0]
      exact tendsto_nhds_unique (hγ n) (hlim _ (run_mem_trace A
        ⟨mul_nonneg hT.1.le (denseSeq unitInterval n).2.1,
          mul_le_one₀ hT.2.le (denseSeq unitInterval n).2.1 (denseSeq unitInterval n).2.2⟩))
    set Φ : ℂ → ℂ := fun w => Φc (qOf J.modulus w) with hΦdef
    have hΦc : ContinuousOn Φ (strip J.modulus) :=
      Φc.continuous.comp_continuousOn (continuousOn_qOf hsJ)
    have h : ∀ p, Φc p = Φ (wOf J.modulus p) := fun p => by
      show Φc p = Φc (qOf J.modulus (wOf J.modulus p))
      rw [qOf_wOf hsJ]
    have hins : ∀ w ∈ strip J.modulus, Φ w ∈ strip I.modulus :=
      (inside_iff hsJ hsI h hΦc).2 hin
    have hcontJ : ContinuousOn J.map (closure (pt '' ann (Real.exp (-J.modulus)))) := hext.2
    have hsub : ∀ (K : AnnularCut), strip K.modulus ⊆ {w : ℂ | 0 ≤ w.re ∧ w.re < K.modulus} :=
      fun K w hw => ⟨le_of_lt hw.1, hw.2⟩
    have hlog : ∀ w ∈ strip J.modulus, I.logPoint (Φ w) = J.logPoint w := by
      intro w hw
      have c1 : Continuous fun p : Dom2 => I.logPoint (Φc p) := by
        refine ((logPoint_facts I hcontI).1.mono (hsub I)).comp_continuous Φc.continuous fun p => ?_
        rw [h]
        exact hins _ (wOf_mem hsJ p)
      have c2 : Continuous fun p : Dom2 => J.logPoint (wOf J.modulus p) :=
        ((logPoint_facts J hcontJ).1.mono (hsub J)).comp_continuous (continuous_wOf _)
          fun p => wOf_mem hsJ p
      have hall : (univ : Set Dom2) ⊆
          {p | I.logPoint (Φc p) = J.logPoint (wOf J.modulus p)} := by
        refine of_denseSeq isOpen_univ (isClosed_eq c1 c2) fun i _ => ?_
        have h1 : Φc (denseSeq Dom2 i) ∈ strip I.modulus := by
          rw [h]
          exact hins _ (wOf_mem hsJ _)
        show I.logPoint (Φc (denseSeq Dom2 i)) = J.logPoint (wOf J.modulus (denseSeq Dom2 i))
        rw [logPoint_strip hvalI h1, logPoint_strip hvalJ (wOf_mem hsJ _)]
        exact heq i
      have h2 : I.logPoint (Φc (qOf J.modulus w)) = J.logPoint (wOf J.modulus (qOf J.modulus w)) :=
        hall (mem_univ _)
      rwa [wOf_qOf hsJ hw] at h2
    have hgrown : I.grownAlong (A.part 0 T) J := by
      refine ⟨Φ, hΦc, fun w hw => ⟨hins w hw, hlog w hw⟩, (near_iff hsJ h _ _).2 hend, ?_, ?_, ?_⟩
      · rw [finish_part]
        exact (near_iff hsJ h _ _).2 htip
      · rw [(piece_traces I A hT.1.le hT.2.le hAstart).1]
        exact (seg_iff hsJ (sub_nonneg.1 hforce.1) h hΦc (dTwo_continuous _ _)
          (dTwo_zero (continuous_side1 I) (continuous_side2 A T)) (dTwo_le _ _)
          (dTwo_nonneg _ _)).2 hfirst
      · rw [(piece_traces I A hT.1.le hT.2.le hAstart).2]
        have hab : J.force ≤ J.driver + fullTurn := by
          have := hforce.2
          linarith
        exact (seg_iff hsJ hab h hΦc (dTwo_continuous _ _)
          (dTwo_zero (continuous_side3 I) (continuous_side4 A T)) (dTwo_le _ _)
          (dTwo_nonneg _ _)).2 hsecond
    refine ⟨hout, hJ, hmod, htime, ⟨⟨t0, ht0, hpart⟩, hne⟩, T, hT, ?_, hgrown⟩
    rw [hstub, hGeq, ← hmap]

end IGBlueprint.Piece

/-- **On a marked cut, "`J` is the cut grown along `A` to level `s`" is an analytic relation.** -/
theorem IGBlueprint.QMeas.growthAnalytic : IGBlueprint.QMeas.GrowthAnalytic :=
  IGBlueprint.Piece.growthAnalytic IGBlueprint.Piece.rayAnalytic
