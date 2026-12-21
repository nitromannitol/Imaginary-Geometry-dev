import IGBlueprint.Lib.N28_2AbsoluteExitSourceGeometry
import IGBlueprint.Lib.N28_2ActualAbsoluteRecordBank
import IGBlueprint.Lib.N28_2EntranceFixedRecordTests
import IGBlueprint.Lib.N28_2RecordDeck

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal N25Bank
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 N20_0 N29_1 PlaneTurn

/-- At a proper compact-exit record the actual local path-field
observation satisfies every preselected full-reference test. The
real correction is the one from the absolute stopped driver, and
the cap and its entire field support lie in the retained seam.
No absolute graph hypothesis on the conic law is introduced. -/
theorem ae_proper_record_field_and_pair_tests {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good)
    {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    (hUnique : ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S')
    (s : ℝ) (Z : ExteriorRecord→ℂ) (hZ : Measurable Z) (hZim : ∀ a,8<(Z a).im)
    (x : ℝ) (label : ExteriorRecord→Side×ℚ) (hlabel : Measurable label)
    {D : Set ExteriorRecord} (hD : MeasurableSet D)
    (hReady : ∀ a∈D,let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 x ∧
      o.word=Word.one (label a).1 ((label a).2:ℝ) p.ρ ∧ o.word.ready)
    (C : ExteriorRecord→Fld (hCap (2*1))→Prop)
    (B : ExteriorRecord→Side×ℚ→Curve×Fld (hCap (2*1))→Prop)
    (hEnt : ∀ᵐ ω∂entrance p,
      let a := ω.1.record p.ρ s
      a∈D → let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      C a (o.anchored p (ω.1.rechart p s ω.2)) ∧
      B a (label a) (o.cut (ω.1.inward s),o.anchored p (ω.1.rechart p s ω.2))) :
    ∀ᵐ y∂J,
      let a := y.1.record p.ρ s
      let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      let O := before (-y.1.U s) (-y.1.V s) p.ρ (Z a) 1 x
      s≤y.1.exitTime V → a∈D →
      MapsTo (localCoord (y.1.inv s)∘O.f) (points (hCap (2*1))) (points G.A) →
      C a (recordCapRead p y.1 s O (restrictDist G.A y.2)) ∧
      (s+(o.time (y.1.inward s):ℝ)≤y.1.exitTime V →
      1≤‖o.inv ((y.1.inward s).tip (o.time (y.1.inward s)))‖ →
      B a (label a) (o.cut (y.1.inward s),recordCapRead p y.1 s O (restrictDist G.A y.2))) := by
  obtain ⟨Q,hQ,F,hF,hJoin,hRed,hS,hField,hCarrier⟩ := proper_entrance_retained_carrier hh hp hU hV G hJ hUnique
  letI := hQ
  let T := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
  let I := absoluteSampler p F
  let L := fun y=>((I y).1.exitRay V,(I y).2)
  let S := T.map L
  obtain ⟨hRay,hExt⟩ := absolute_exit_source_geometry hp hV hF hJoin hS
  have hEntQ := ae_of_ae_map (measurable_entranceJoin p).aemeasurable (hJoin.symm ▸ hEnt)
  let N := fun a : MarkedHistory=>(planeContinuous a.2).record p.ρ s
  have hN : Measurable N := measurable_record_of_cont (measurable_planeContinuous.comp measurable_snd)
    (fun a=>planeContinuous_cont a.2) measurable_const p.ρ
  let Z' := Z∘N
  let D' := N ⁻¹' D
  have hD' : MeasurableSet D' := hN hD
  have hNrec (e : PlaneRay) (he : e∈planeCont) : N (s,e.absolute s)=e.record p.ρ s := by
    have hc : e.absolute s∈planeCont :=
      ⟨⟨he.1.1.comp (continuous_const.min continuous_id),he.1.2.comp (continuous_const.min continuous_id)⟩,
        he.2.comp (continuous_const.min continuous_id)⟩
    simp only [N,planeContinuous,if_pos hc,absolute_record]
  have hReadyS : ∀ᵐ y∂S,s≤y.1.exitTime V → (s,y.1.absolute s)∈D' →
      let O := before (-y.1.U s) (-y.1.V s) p.ρ (Z' (s,y.1.absolute s)) 1 x
      O.valid ∧ O.unforced ∧ O.interval=N29_2.unmarkedAnchorInterval 1 x := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hRay] with y hy hs hd
    let a := y.1.record p.ρ s
    have hNa := hNrec y.1 hy.1
    have ha : a∈D := by change N (s,y.1.absolute s)∈D at hd; rwa [hNa] at hd
    obtain ⟨hv,hu,hi,_,_⟩ := hReady a ha
    have hW : -y.1.U s=y.1.w s-2*Real.pi*(y.1.index s:ℝ) := by
      have h := index_spec y.1 s
      unfold PlaneRay.w fullTurn at *
      linarith
    have hV' : -y.1.V s=y.1.v s-2*Real.pi*(y.1.index s:ℝ) := by unfold PlaneRay.V PlaneRay.v;linarith
    obtain ⟨_,_,hWord,hValid,hUn,_⟩ := opening_deck (p:=p) (y.1.w s) (y.1.v s) (Z a) 1 x
      (y.1.index s) one_pos (by simpa using hZim a)
    rw [←hW,←hV'] at hWord hValid hUn
    change let O := before (-y.1.U s) (-y.1.V s) p.ρ (Z (N (s,y.1.absolute s))) 1 x;_
    rw [hNa]
    refine ⟨hValid.2 hv,hUn.2 hu,?_⟩
    unfold Opening.interval at hi ⊢
    rw [hWord]
    exact hi
  have hAbs := ae_absolute_exit_record_bank hp hS hRay hExt s Z' (hZ.comp hN) (fun a=>hZim (N a)) x hD' hReadyS
  have hI := measurable_absoluteSampler p hF
  have hc : ∀ᵐ y∂T,(I y).1∈planeCont := ae_of_all _ fun y=>liftRay_cont (decodePlane_cont (y.1.1 0).1) y.2
  have hLm : AEMeasurable L T := (aemeasurable_exitRay (measurable_fst.comp hI) hc V).prodMk
    (measurable_snd.comp hI).aemeasurable
  have hAc : Q.prod (Measure.count : Measure ℤ)≪T :=
    Measure.absolutelyContinuous_smul (ENNReal.ofReal_ne_zero_iff.2 (seed_r_pos hp))
  let E := fun y : Fld G.A×PlaneCode=>
    let e := decodePlane y.2
    let a := e.record p.ρ s
    let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
    let O := before (-e.U s) (-e.V s) p.ρ (Z a) 1 x
    s≤e.exitTime V → a∈D → MapsTo (localCoord (e.inv s)∘O.f) (points (hCap (2*1))) (points G.A) →
      C a (recordCapRead p e s O y.1) ∧
      (s+(o.time (e.inward s):ℝ)≤e.exitTime V →
      1≤‖o.inv ((e.inward s).tip (o.time (e.inward s)))‖ →
      B a (label a) (o.cut (e.inward s),recordCapRead p e s O y.1))
  have hQGen : ∀ᵐ u∂Q,(entranceJoin p u).1.generated := by
    apply ae_of_ae_map (measurable_entranceJoin p).aemeasurable
    rw [hJoin]
    exact ae_of_ae_map measurable_fst.aemeasurable ((N24_5.map_fst_entrance hp).symm ▸
      (N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h=>h.1)
  have hGoodSource : ∀ᵐ y∂Q.prod (Measure.count : Measure ℤ),E (restrictDist G.A (I y).2,encodePlane ((I y).1.exitRay V)) := by
    filter_upwards [hAc.ae_le (ae_of_ae_map hLm hAbs),hAc.ae_le (ae_of_ae_map hLm
      (ae_of_ae_map measurable_fst.aemeasurable hRay)),Measure.quasiMeasurePreserving_fst.ae hEntQ,
      Measure.quasiMeasurePreserving_fst.ae hQGen,Measure.quasiMeasurePreserving_fst.ae hRed] with y hbank hc htest hgen hred
    let e := (entranceJoin p y.1).1
    let g := liftRay e y.2
    let H := (I y).2
    let T₀ := g.exitTime V
    let E₀ := g.absolute T₀
    have hg : g.generated := fun t=>liftRay_geometric (hgen t) y.2
    have hcG : g∈planeCont := liftRay_cont (decodePlane_cont (y.1.1 0).1) y.2
    have hhitG := generated_has_exit hg hV.1 (hV.2.2.1.isBounded.subset subset_closure)
    obtain ⟨hT₀,hstop⟩ := exitRay_stopped_of_hit hV.1 hcG.1.2 (hg 0).1 hhitG
    change E (restrictDist G.A H,encodePlane E₀)
    unfold E
    rw [decodePlane_encode hc.1]
    intro hs ha hmap
    change s≤E₀.exitTime V at hs
    have hs₀ : s≤T₀ := hT₀ ▸ hs
    obtain ⟨hRec,hInv,hTerm⟩ := record_chart_lift_clip p e y.2 hs₀
    let a := E₀.record p.ρ s
    let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
    let O := before (-E₀.U s) (-E₀.V s) p.ρ (Z a) 1 x
    have hO : o=before (E₀.w s) (E₀.v s) p.ρ (Z a) 1 x := rfl
    obtain ⟨hv,hu,hi,hWord,hready⟩ := hReady a ha
    have hBank : O.reads p.q (recordCapRead p E₀ s O H) := by
      have hNa := hNrec E₀ hc.1
      have h := hbank hs (by change N (s,E₀.absolute s)∈D;rw [hNa];exact ha)
      change let O' := before (-E₀.U s) (-E₀.V s) p.ρ (Z (N (s,E₀.absolute s))) 1 x;_ at h
      rw [hNa] at h
      exact h
    have hf : reciprocalDisk (E₀.trace s) s (E₀.inv s) := by
      have hg' := (hg s).2.2.2 s le_rfl
      have he : E₀.trace s=g.trace s := by rw [trace_absolute,min_eq_right hs₀]
      rw [he,show E₀.inv s=g.inv s by unfold PlaneRay.inv;rw [he]]
      exact hg'.2.1.1
    obtain ⟨hOi,hOw,hOv,hOu,hReadEq⟩ := absolute_recordCapRead (p:=p) hf one_pos (by simpa using hZim a) H
    have hF : O.f=o.f := by
      have hidx := index_spec E₀ s
      have hw : -E₀.U s=E₀.w s-2*Real.pi*(E₀.index s:ℝ) := by unfold PlaneRay.w fullTurn at *;linarith
      have hv' : -E₀.V s=E₀.v s-2*Real.pi*(E₀.index s:ℝ) := by unfold PlaneRay.V PlaneRay.v;linarith
      dsimp only [O]
      rw [hw,hv']
      exact (opening_deck (p:=p) (E₀.w s) (E₀.v s) (Z a) 1 x (E₀.index s) one_pos
        (by simpa using hZim a)).1
    let H₀ := shift H (-(E₀.index s:ℝ)*p.r)
    have hRead : o.reads p.q (recordCapRead p E₀ s o H₀) := by
      unfold Opening.reads at hBank ⊢
      have hInterval : O.interval=o.interval := by unfold Opening.interval;rw [hOw]
      rwa [hInterval,hOw,hReadEq] at hBank
    have hAnchor := recordCapRead_anchored hp hf one_pos (by simpa using hZim a) H₀ hv hRead
    have hRed₀ : reduceField p.r H₀=(entranceJoin p y.1).2 := by
      change reduceField p.r (shift (shift (F y.1) ((y.2:ℝ)*p.r)) (-(E₀.index s:ℝ)*p.r))=_
      rw [show -(E₀.index s:ℝ)*p.r=((-(E₀.index s):ℤ):ℝ)*p.r by push_cast;ring]
      calc
        reduceField p.r (shift (shift (F y.1) ((y.2:ℝ)*p.r)) (((-(E₀.index s):ℤ):ℝ)*p.r)) =
            reduceField p.r (shift (F y.1) ((y.2:ℝ)*p.r)) := (Quot.sound ⟨-(E₀.index s),rfl⟩).symm
        _ = reduceField p.r (F y.1) := (Quot.sound ⟨y.2,rfl⟩).symm
        _ = (entranceJoin p y.1).2 := hred
    have hRechart : E₀.rechart p s (reduceField p.r H₀)=e.rechart p s (entranceJoin p y.1).2 := by
      rw [hRed₀];unfold PlaneRay.rechart;rw [hInv,hTerm]
    have ht := htest (by rwa [hRec] at ha)
    -- The retained seam suffices because the entire physical cap is in it.
    have hGeo := reciprocal_opening_bank_chart (e:=E₀) (s:=s) (w:=-E₀.U s) (v:=-E₀.V s)
      (ρ:=p.ρ) (z:=Z a) (R:=1) (x:=x)
    have hChartGeom : BankChartHyp[E₀.outside s,2*1,localCoord (E₀.inv s)∘O.f] := by
      have hG := (hg s)
      have htraceG : IsCompact (g.trace s) := by
        have h := N21_3.isCompact_closure_trace ⟨hcG.1.2,hG.1⟩ s
        rwa [(N21_3.isClosed_trace g s hG.1 hG.2.2.1).closure_eq] at h
      exact hGeo (by rw [show E₀.trace s=g.trace s by rw [trace_absolute,min_eq_right hs₀]];exact htraceG)
        hf one_pos (by simpa using hZim a)
    have hfg : DifferentiableOn ℂ (localCoord (E₀.inv s)∘O.f) (points (hCap (2*1))) := by
      rw [(N26_2.isOpen_halfDisk _).interior_eq];exact hChartGeom.2.1
    have hfi : InjOn (localCoord (E₀.inv s)∘O.f) (points (hCap (2*1))) := by
      rw [(N26_2.isOpen_halfDisk _).interior_eq];exact hChartGeom.2.2.1
    have hfm : MapsTo (localCoord (E₀.inv s)∘O.f) (points (hCap (2*1))) (E₀.exterior s) := by
      obtain ⟨_,_,hm⟩ := opening_chart (-E₀.U s) (-E₀.V s) p.ρ (Z a) 1 x one_pos (by simpa using hZim a)
      have he : MapsTo (localCoord (E₀.inv s)) (points punctured) (E₀.exterior s) := by
        rw [points_punctured,←exterior_eq hf];exact fun u hu=>⟨u,hu,rfl⟩
      exact he.comp hm
    have hb : ContinuousOn (fun u=>O.correction p.q p.b u-E₀.chartTerm p s ((localCoord (E₀.inv s)∘O.f) u))
        (points (hCap (2*1))) :=
      ((continuousOn_correction (-E₀.U s) (-E₀.V s) p.ρ (Z a) 1 x one_pos (by simpa using hZim a) p.q p.b).mono
        (fun u hu=>Metric.mem_ball_zero_iff.2 ((mem_of_points_hCap hu).2.trans (by norm_num)))).sub
        ((continuousOn_chartTerm hf p).comp hfg.continuousOn hfm)
    have hR := recordCapRead_restrict le_top H hfg hfi hmap hb
    rw [←restrictField_eq (le_top : G.A≤⊤),hR,hReadEq,hAnchor,hRechart]
    refine ⟨?_,?_⟩
    · exact hRec.symm ▸ ht.1
    · intro hcap hhit
      have hCut := (record_cut_from_clipped_hit (e:=g) (s:=s) (T:=T₀) (o:=o) hs₀
        (hT₀ ▸ hcap) hhit).2
      rw [liftRay_inward] at hCut
      rw [hCut]
      exact hRec.symm ▸ ht.2
  have hProper := hCarrier E hGoodSource
  filter_upwards [hProper,exit_continuous hJ] with y hy hc
  change E (restrictDist G.A y.2,encodePlane y.1) at hy
  unfold E at hy
  rwa [decodePlane_encode hc] at hy

/-- The original paired-record interface follows from the common
field-and-pair transfer. -/
theorem ae_proper_record_tests_of_entrance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good)
    {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    (hUnique : ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S')
    (s : ℝ) (Z : ExteriorRecord→ℂ) (hZ : Measurable Z) (hZim : ∀ a,8<(Z a).im)
    (x : ℝ) (label : ExteriorRecord→Side×ℚ) (hlabel : Measurable label)
    {D : Set ExteriorRecord} (hD : MeasurableSet D)
    (hReady : ∀ a∈D,let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 x ∧
      o.word=Word.one (label a).1 ((label a).2:ℝ) p.ρ ∧ o.word.ready)
    (B : ExteriorRecord→Side×ℚ→Curve×Fld (hCap (2*1))→Prop)
    (hEnt : ∀ᵐ ω∂entrance p,
      let a := ω.1.record p.ρ s
      a∈D → let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      B a (label a) (o.cut (ω.1.inward s),o.anchored p (ω.1.rechart p s ω.2))) :
    ∀ᵐ y∂J,
      let a := y.1.record p.ρ s
      let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      let O := before (-y.1.U s) (-y.1.V s) p.ρ (Z a) 1 x
      s≤y.1.exitTime V → a∈D →
      s+(o.time (y.1.inward s):ℝ)≤y.1.exitTime V →
      1≤‖o.inv ((y.1.inward s).tip (o.time (y.1.inward s)))‖ →
      MapsTo (localCoord (y.1.inv s)∘O.f) (points (hCap (2*1))) (points G.A) →
      B a (label a) (o.cut (y.1.inward s),recordCapRead p y.1 s O (restrictDist G.A y.2)) := by
  have hEnt' := hEnt.mono fun ω hω hd=>⟨True.intro,hω hd⟩
  have h := ae_proper_record_field_and_pair_tests hh hp hU hV G hJ hUnique s Z hZ hZim x label hlabel hD hReady
    (fun _ _=>True) B hEnt'
  filter_upwards [h] with y hy hs hd hcap hhit hmap
  exact (hy hs hd hmap).2 hcap hhit

/-- Fixed, possibly non-Borel, full-reference tests retain their
original interface. Jointly Borel record-dependent tests can use the
same core with the stronger entrance fiber assertion. -/
theorem ae_proper_fixed_record_tests {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good)
    {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    (hUnique : ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S')
    (s : ℝ) (Z : ExteriorRecord→ℂ) (hZ : Measurable Z) (hZim : ∀ a,8<(Z a).im)
    (x : ℝ) (label : ExteriorRecord→Side×ℚ) (hlabel : Measurable label)
    {D : Set ExteriorRecord} (hD : MeasurableSet D)
    (hReady : ∀ a∈D,let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 x ∧
      o.word=Word.one (label a).1 ((label a).2:ℝ) p.ρ ∧ o.word.ready)
    (B : Side×ℚ→Curve×Fld (hCap (2*1))→Prop)
    (hB : ∀ i,(Word.one i.1 (i.2:ℝ) p.ρ).ready →
      ∀ᵐ y∂(paired p.q (Word.one i.1 (i.2:ℝ) p.ρ)).map (fun y=>
        (y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2)),B i y) :
    ∀ᵐ y∂J,
      let a := y.1.record p.ρ s
      let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      let O := before (-y.1.U s) (-y.1.V s) p.ρ (Z a) 1 x
      s≤y.1.exitTime V → a∈D →
      s+(o.time (y.1.inward s):ℝ)≤y.1.exitTime V →
      1≤‖o.inv ((y.1.inward s).tip (o.time (y.1.inward s)))‖ →
      MapsTo (localCoord (y.1.inv s)∘O.f) (points (hCap (2*1))) (points G.A) →
      B (label a) (o.cut (y.1.inward s),recordCapRead p y.1 s O (restrictDist G.A y.2)) := by
  have hτ : RecordStop p.rayLaw PlaneRay.past (fun _=>s) := by
    rw [←N24_5.map_fst_entrance hp]
    exact N21_3.recordStop_const (entrance p) s
  have hEnt := ae_entrance_fixed_record_tests hp hτ Z hZ hZim x label hlabel hD hReady B hB
  exact ae_proper_record_tests_of_entrance hh hp hU hV G hJ hUnique s Z hZ hZim x label hlabel hD hReady
    (fun _=>B) hEnt

/-- A frozen physical list transformed through the stopped record
can now enter the Borel test without any uniform-in-list conull
claim. The original entrance fiber is used before the proper seam
transfer. -/
theorem ae_proper_varying_record_tests {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good)
    {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    (hUnique : ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S')
    (s : ℝ) (Z : ExteriorRecord→ℂ) (hZ : Measurable Z) (hZim : ∀ a,8<(Z a).im)
    (x : ℝ) (label : ExteriorRecord→Side×ℚ) (hlabel : Measurable label)
    {D : Set ExteriorRecord} (hD : MeasurableSet D)
    (hReady : ∀ a∈D,let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 x ∧
      o.word=Word.one (label a).1 ((label a).2:ℝ) p.ρ ∧ o.word.ready)
    (B : Set (ExteriorRecord×(Curve×Fld (hCap (2*1))))) (hB : MeasurableSet B)
    (hFull : ∀ᵐ a∂(entrance p).map (fun ω=>ω.1.record p.ρ s),a∈D →
      ∀ᵐ y∂(paired p.q (Word.one (label a).1 ((label a).2:ℝ) p.ρ)).map (fun y=>
        (y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2)),(a,y)∈B) :
    ∀ᵐ y∂J,
      let a := y.1.record p.ρ s
      let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      let O := before (-y.1.U s) (-y.1.V s) p.ρ (Z a) 1 x
      s≤y.1.exitTime V → a∈D →
      s+(o.time (y.1.inward s):ℝ)≤y.1.exitTime V →
      1≤‖o.inv ((y.1.inward s).tip (o.time (y.1.inward s)))‖ →
      MapsTo (localCoord (y.1.inv s)∘O.f) (points (hCap (2*1))) (points G.A) →
      (a,(o.cut (y.1.inward s),recordCapRead p y.1 s O (restrictDist G.A y.2)))∈B := by
  have hτ : RecordStop p.rayLaw PlaneRay.past (fun _=>s) := by
    rw [←N24_5.map_fst_entrance hp]
    exact N21_3.recordStop_const (entrance p) s
  have hReady' : ∀ᵐ a∂(entrance p).map (fun ω=>ω.1.record p.ρ s),a∈D →
      let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 x ∧
      o.word=Word.one (label a).1 ((label a).2:ℝ) p.ρ := ae_of_all _ fun a ha=>
    let h:=hReady a ha;⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  obtain ⟨T,hT,hLaw⟩ := entrance_variable_record_law hp hτ Z hZ hZim x label hlabel hD hReady'
  exact ae_proper_record_tests_of_entrance hh hp hU hV G hJ hUnique s Z hZ hZim x label hlabel hD hReady
    (fun a _ y=>(a,y)∈B) (hLaw.2 B hB hFull)

end IGBlueprint.Lib.N28_2
