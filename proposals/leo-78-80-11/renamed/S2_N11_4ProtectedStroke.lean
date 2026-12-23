import IGBlueprint.Lib.S2_N11_4Protected
import IGBlueprint.Lib.S2_N11_4Stroke
import IGBlueprint.Lib.S2_N11_4StrokeFirst
import IGBlueprint.Lib.S2_N11_4StrokeSecond
import IGBlueprint.Lib.S2_N11_4StrokeZoom
import IGBlueprint.Lib.S2_N11_4Mono
import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N6_5Dilate
import IGBlueprint.Lib.N67_1FinImg
import IGBlueprint.Lib.N26_3FinStop
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N15_1RetF

/-!
# The protected stroke of 11.4

`ProtectedStrokeStmt` (the last open piece of the comparison with the middle reference) from the three
statements of the shared frames (departure, arrival, middle) and from named statements on the paper's
chords: the protected chord drawn as a stroke. The two Markov steps, the composition of the zooms, the
uniform constants and the set of records are proved here.
-/

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4ProtectedStroke

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate

noncomputable section

/-! ### Zooms -/

theorem zoom_apply (e : End) (d : ℝ) (c : Curve) :
    zoomEnd e d c = c.map (dilation (Real.exp (-(e.sign * d)))) := rfl

theorem cont_zoom (e : End) (d : ℝ) : Continuous (dilation (Real.exp (-(e.sign * d)))) :=
  N17_2Rev.continuous_dilation (Real.exp_pos _)

theorem meas_zoom (e : End) (d : ℝ) : Measurable fun c : Curve => zoomEnd e d c :=
  N26_3Fin.measurable_mapCurve (cont_zoom e d)

theorem curve_map_id (c : Curve) : c.map id = c := curve_ofFun_run c

theorem zoom_zoom (e : End) (a b : ℝ) (c : Curve) : zoomEnd e a (zoomEnd e b c) = zoomEnd e (b + a) c := by
  rw [zoom_apply, zoom_apply, zoom_apply, N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ
    (subset_univ _) (cont_zoom e b).continuousOn (mapsTo_univ _ _) (cont_zoom e a).continuousOn]
  congr 1
  funext z
  rw [Function.comp_apply, dil_dil, ← Real.exp_add]
  congr 2
  ring

theorem zoom_nil (e : End) (c : Curve) : zoomEnd e 0 c = c := by
  have h : dilation (Real.exp (-(e.sign * 0))) = id := by
    funext z
    rw [mul_zero, neg_zero, Real.exp_zero, dil_one, id]
  rw [zoom_apply, h, curve_map_id]

theorem zoom_neg_cancel (e : End) (h : ℝ) (c : Curve) : zoomEnd e h (zoomEnd e (-h) c) = c := by
  rw [zoom_zoom, neg_add_cancel, zoom_nil]

theorem zoom_cancel_neg (e : End) (h : ℝ) (c : Curve) : zoomEnd e (-h) (zoomEnd e h c) = c := by
  rw [zoom_zoom, add_neg_cancel, zoom_nil]

theorem zoomData_cancel (e : End) (h : ℝ) (d : ChordData) : zoomData e h (zoomData e (-h) d) = d := by
  have e1 : dilation (Real.exp (-(e.sign * h))) ∘ dilation (Real.exp (-(e.sign * -h))) ∘ d.f = d.f := by
    funext z
    have : Real.exp (-(e.sign * h)) * Real.exp (-(e.sign * -h)) = 1 := by
      rw [← Real.exp_add, show -(e.sign * h) + -(e.sign * -h) = 0 by ring, Real.exp_zero]
    simp only [Function.comp_apply]
    rw [dil_dil, this, dil_one]
  unfold zoomData
  dsimp only
  rw [e1]

theorem zoom_law' {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) (e : End) (h : ℝ) :
    (zoomData e h d).law k = (d.law k).map (zoomEnd e h) :=
  zoom_law hk hd (Real.exp_pos _)

theorem inj_zoom (e : End) (h : ℝ) : Function.Injective (dilation (Real.exp (-(e.sign * h)))) := by
  intro a b hab
  have := congrArg (dilation (Real.exp (-(e.sign * h)))⁻¹) hab
  rwa [dil_dil, dil_dil, inv_mul_cancel₀ (Real.exp_pos _).ne', dil_one, dil_one] at this

theorem simple_zoom (e : End) (h : ℝ) {c : Curve} (hc : c.Simple) : (zoomEnd e h c).Simple :=
  N67_1Fin.simple_map hc (cont_zoom e h) (inj_zoom e h)

theorem prefix_zoom (e : End) (h : ℝ) {a c : Curve} (p : a.Prefix c) : (zoomEnd e h a).Prefix (zoomEnd e h c) := by
  rw [zoom_apply, zoom_apply]
  have hc := N1_2.continuousOn_run c
  rw [← curve_ofFun_run c] at p
  obtain ⟨s, hs, rfl⟩ := (N11_1FinFin.prefix_iff hc).1 p
  rw [N11_1FinFin.map_upTo hs.1 (hc.mono (Icc_subset_Icc_right hs.2)) (cont_zoom e h).continuousOn]
  exact (N11_1FinFin.prefix_iff ((cont_zoom e h).comp_continuousOn hc)).2 ⟨s, hs, rfl⟩

/-- A zoom is a change of coordinates on curves. -/
def zoomEquiv (e : End) (h : ℝ) : Curve ≃ᵐ Curve :=
  { toFun := zoomEnd e h
    invFun := zoomEnd e (-h)
    left_inv := zoom_cancel_neg e h
    right_inv := zoom_neg_cancel e h
    measurable_toFun := meas_zoom e h
    measurable_invFun := meas_zoom e (-h) }

theorem uses_zoom {A : ArcLabel} {e : End} {h : ℝ} {x : Curve} (hx : Middle x) (hf : A.fits e h false x) :
    ∃ c, Uses A e c :=
  ⟨zoomEnd e h x, N6_5.halfChord_map_dilation hx.1 (Real.exp_pos _),
    simple_zoom e h hx.2.1, hf⟩

/-! ### Curves -/

theorem through_eq_of_first {a c : Curve} (h : a.Prefix c) (hs : a.Simple) {E : Set Sph} (hE : IsClosed E)
    (hf : a.finish ∈ E) (h1 : a.trace ∩ E ⊆ {a.finish}) : c.through E = a := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [← N7_4.through_part_eq_of_hits c hE ht.1 ht.2 ⟨1, ⟨zero_le_one, le_rfl⟩, hf⟩]
  generalize c.part 0 t = a at hs hf h1 ⊢
  obtain ⟨x, hx, b1, b2, e⟩ := seg_through (run_cont a) I0 I1 hE
  simp only [sub_zero, one_mul, zero_add] at b1 b2 e
  rw [← seg_run a] at e
  have x1 : x = 1 := by
    by_contra hne
    have hlt : x < 1 := lt_of_le_of_ne hx.2 hne
    have hmem : a.run x ∈ a.trace := ⟨x, hx, rfl⟩
    exact hne (hs hx ⟨zero_le_one, le_rfl⟩ (h1 ⟨hmem, b2 hlt⟩))
  rw [e, x1, ← seg_run a]

theorem join_through_after (c : Curve) {Z : Set Sph} (hZ : IsClosed Z) :
    (c.through Z).join (c.after (c.through Z)) = c := by
  have key : ∀ F : ℝ → Sph, ContinuousOn F unitInterval →
      ((seg F 0 1).through Z).join ((seg F 0 1).after ((seg F 0 1).through Z)) = seg F 0 1 := by
    intro F hF
    obtain ⟨x, hx, -, -, e⟩ := seg_through hF I0 I1 hZ
    rw [e, seg_after hF I0 I1 hx]
    exact seg_join hF I0 I1 hx rfl
  have := key c.run (run_cont c)
  rwa [← seg_run c] at this

/-! ### Measures -/

/-- A Markov splitting survives the restriction to a set which the continuation does not leave. -/
theorem restrict_split {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [IsFiniteMeasure μ] (a : α → β) (b : α → γ) (ha : Measurable a) (hb : Measurable b)
    (M : Kernel β γ) [IsFiniteKernel M] (hsplit : μ.map (fun x => (a x, b x)) = μ.map a ⊗ₘ M)
    {P : Set α} (hP : MeasurableSet P) (j : β × γ → α) (hj : Measurable j)
    (hja : ∀ᵐ x ∂μ, j (a x, b x) = x) (hstay : ∀ᵐ x ∂μ, x ∈ P → ∀ᵐ y ∂M (a x), j (a x, y) ∈ P) :
    (μ.restrict P).map (fun x => (a x, b x)) = (μ.restrict P).map a ⊗ₘ M := by
  set S : Set β := {v | M v (Prod.mk v ⁻¹' (j ⁻¹' P)ᶜ) = 0} with hS
  have mS : MeasurableSet S :=
    (Kernel.measurable_kernel_prodMk_left (κ := M) (hP.preimage hj).compl) (measurableSet_singleton 0)
  have mab : Measurable fun x => (a x, b x) := ha.prodMk hb
  have e1 : ∀ᵐ x ∂μ, x ∈ P → a x ∈ S := by
    filter_upwards [hstay] with x h hx
    have := ae_iff.1 (h hx)
    exact this
  have e2 : ∀ᵐ x ∂μ, a x ∈ S → x ∈ P := by
    have mT : MeasurableSet ((S ×ˢ univ) ∩ (j ⁻¹' P)ᶜ) := (mS.prod .univ).inter (hP.preimage hj).compl
    have z : (μ.map a ⊗ₘ M) ((S ×ˢ univ) ∩ (j ⁻¹' P)ᶜ) = 0 := by
      rw [Measure.compProd_apply mT]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun v => ?_)
      by_cases hv : v ∈ S
      · exact measure_mono_null (fun y hy => hy.2) hv
      · have : Prod.mk v ⁻¹' ((S ×ˢ univ) ∩ (j ⁻¹' P)ᶜ) = ∅ := by
          ext y
          simp [hv]
        simp [this]
    rw [← hsplit, Measure.map_apply mab mT] at z
    have z' := measure_eq_zero_iff_ae_notMem.1 z
    filter_upwards [z', hja] with x h1 h2 h3
    by_contra h4
    refine h1 ⟨⟨h3, mem_univ _⟩, ?_⟩
    show j (a x, b x) ∉ P
    rwa [h2]
  have eP : μ.restrict P = μ.restrict (a ⁻¹' S) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [e1, e2] with x h1 h2
    exact propext ⟨h1, h2⟩
  have r1 : (μ.restrict (a ⁻¹' S)).map (fun x => (a x, b x)) =
      (μ.map (fun x => (a x, b x))).restrict (S ×ˢ univ) := by
    rw [Measure.restrict_map mab (mS.prod .univ)]
    congr 2
    ext x
    simp
  rw [eP, r1, hsplit, ← compProd_restrict_fst _ _ mS, Measure.restrict_map ha mS]

theorem law_follows {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) (hl : d.w.legal) {T : Tube}
    (hT : T.valid) : (d.law k).restrict {c | T.follows c} = T.complete d k := by
  have hw : d.w.ready := hd.1
  have hfm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hd.2.1.2 (N11_3Fin.ae_trace_half hk hw)
  have hQ : MeasurableSet {c : Curve | T.follows c} := N11_3Fin.meas_follows hT
  show ((chordal k d.w).map fun c => c.map d.f).restrict {c | T.follows c} = _
  unfold Tube.complete inChart
  rw [Measure.restrict_map_of_aemeasurable hfm hQ]
  congr 1
  refine Measure.restrict_congr_set ?_
  filter_upwards [N19_2.ae_finish_legal hk.1 hl] with c hc
  exact propext ⟨fun h => ⟨hc, h⟩, And.right⟩

/-! ### The second Markov step -/

/-- The paper's gate step behind a recorded arc. `rdf` records the arc, `physf` reads it back, `K` is the set
of chords at which there is a record; the law of the tail after the record is, inside the tube `T`, the
completed law of `T` in the domain after the arc. -/
theorem far_step {k : ℝ} (hk : ordinary k) {sd : ChordData} (hsd : sd.good) (hsl : sd.w.legal) (e : End) (h : ℝ)
    {Z : Set Sph} (hZc : IsClosed Z) (hZh : Z ⊆ half) (hlaunch : (zoomData e h sd).launch ∉ Z)
    (hgoal : (zoomData e h sd).goal ∉ Z) (hgood : (zoomData e h sd).good)
    (rdf physf : Curve → Curve) (mr : Measurable rdf) (mp : Measurable physf) {K : Set Curve}
    (mK : MeasurableSet K) (Arc : Curve → Prop)
    (harc : ∀ m, Arc m → m.Simple ∧ (zoomEnd e h m).finish ∈ Z ∧
      (zoomEnd e h m).trace ∩ Z ⊆ {(zoomEnd e h m).finish})
    (hpre : ∀ m ∈ K, (physf (rdf m)).Prefix m) (hae : ∀ᵐ m ∂sd.law k, m ∈ K → Arc (physf (rdf m)))
    (hstop : ∀ m c, Arc m → m.Prefix c → c ∈ K ∧ rdf c = rdf m) {T : Tube} (hT : T.valid)
    (L : Kernel Curve Curve) [IsFiniteKernel L]
    (hsplit : ((sd.law k).restrict K).map (fun c => (rdf c, (zoomEnd e h c).after ((zoomEnd e h c).through Z))) =
      ((sd.law k).restrict K).map rdf ⊗ₘ L) :
    ∀ᵐ r ∂((sd.law k).restrict K).map rdf,
      (L r).restrict {c | T.follows c} =
        T.complete (gateData k (zoomData e h sd) Z (zoomEnd e h (physf r))) k := by
  set g := zoomData e h sd with hg
  set zo := zoomEnd e h with hzo
  set unz := zoomEnd e (-h) with hunz
  have mzo : Measurable zo := meas_zoom _ _
  have munz : Measurable unz := meas_zoom _ _
  have cz : ∀ c, unz (zo c) = c := zoom_cancel_neg e h
  have zc : ∀ c, zo (unz c) = c := zoom_neg_cancel e h
  have gl : g.law k = (sd.law k).map zo := zoom_law' hk hsd e h
  have : IsProbabilityMeasure (sd.law k) := law_prob hk hsd
  have : IsProbabilityMeasure (g.law k) := law_prob hk hgood
  obtain ⟨M, hM, hG, hMae⟩ := N11_4Gate.gate_markov k hk g hgood hgood.1 Z hZc hZh hlaunch hgoal
  set a : Curve → Curve := fun c => c.through Z with haa
  set b : Curve → Curve := fun c => c.after (c.through Z) with hbb
  have ma : Measurable a := N37_3.measurable_through hZc
  have mb : Measurable b := N11_3Fin.meas_rest measurable_id hZc
  set Q : Set Curve := {c | (c.through Z).finish ∈ Z ∧ c.through Z ≠ c} with hQ
  set μg := (g.law k).restrict Q with hμg
  have hGsplit : μg.map (fun c => (a c, b c)) = μg.map a ⊗ₘ M := by
    have mA : MeasurableSet {u : Curve | u.finish ∈ Z} := meas_finish hZc
    exact hG {u | u.finish ∈ Z} mA (fun u hu => hu)
  -- the gate law at almost every first part
  set good : Curve → Prop := fun v =>
    M v = (gateData k g Z v).law k ∧ (gateData k g Z v).good ∧ (gateData k g Z v).w.legal ∧
      (gateData k g Z v).launch = v.finish with hgoodd
  have hMgood : ∀ᵐ v ∂μg.map a, good v := hMae.mono fun v hv => ⟨hv.1, hv.2.1, hv.2.2.1 hsl, hv.2.2.2.2.1⟩
  have hMx : ∀ᵐ x ∂μg, good (a x) := ae_of_ae_map ma.aemeasurable hMgood
  set P : Set Curve := unz ⁻¹' K with hPd
  have mP : MeasurableSet P := mK.preimage munz
  -- the recorded arc is the first part
  have harcae : ∀ᵐ c ∂g.law k, c ∈ P → Arc (physf (rdf (unz c))) := by
    rw [gl]
    refine (zoomEquiv e h).measurableEmbedding.ae_map_iff.2 ?_
    filter_upwards [hae] with m hm hP
    show Arc (physf (rdf (unz (zo m))))
    rw [cz]
    refine hm ?_
    have : unz (zo m) ∈ K := hP
    rwa [cz] at this
  have hfirstpart : ∀ x, x ∈ P → Arc (physf (rdf (unz x))) → a x = zo (physf (rdf (unz x))) := by
    intro x hx hA
    have p0 := prefix_zoom e h (hpre _ hx)
    rw [← hzo, zc] at p0
    have q := harc _ hA
    exact through_eq_of_first p0 (simple_zoom e h q.1) hZc q.2.1 q.2.2
  have hgoalx : ∀ᵐ x ∂g.law k, x.finish = g.goal :=
    (N11_3Fin.ae_ends hk hgood (show g.w.legal from hsl)).mono fun x hx => hx.2
  have hPQ : ∀ᵐ x ∂g.law k, x ∈ P → x ∈ Q := by
    filter_upwards [harcae, hgoalx] with x h1 h2 hx
    have e1 := hfirstpart x hx (h1 hx)
    have q := harc _ (h1 hx)
    have f1 : (a x).finish ∈ Z := by rw [e1]; exact q.2.1
    refine ⟨f1, fun e2 => ?_⟩
    have : x.finish ∈ Z := by
      have e3 : a x = x := e2
      rwa [e3] at f1
    rw [h2] at this
    exact hgoal this
  have eμ : μg.restrict P = (g.law k).restrict P := by
    rw [hμg, Measure.restrict_restrict mP]
    refine Measure.restrict_congr_set ?_
    filter_upwards [hPQ] with x hx
    exact propext ⟨And.left, fun h => ⟨h, hx h⟩⟩
  have hsp := restrict_split μg a b ma mb M hGsplit mP (fun p => p.1.join p.2) CurveMeas.measurable_join
    (Eventually.of_forall fun x => join_through_after x hZc)
    (by
      have h1 : ∀ᵐ x ∂μg, x ∈ P → Arc (physf (rdf (unz x))) := ae_restrict_of_ae harcae
      filter_upwards [h1, hMx] with x hx hM' hxP
      have e1 := hfirstpart x hxP (hx hxP)
      obtain ⟨m1, m2, m3, m4⟩ := hM'
      rw [m1]
      filter_upwards [N11_3Fin.ae_ends hk m2 m3] with y hy
      have pj : (a x).Prefix ((a x).join y) := N10_9Fin.prefix_join (by rw [hy.1, m4])
      have p2 := prefix_zoom e (-h) pj
      rw [← hunz, e1, cz] at p2
      have := (hstop _ _ (hx hxP) p2).1
      rw [← e1] at this
      exact this)
  -- the split on the chords of `sd`
  set ν := (sd.law k).restrict K with hν
  have eν : (g.law k).restrict P = ν.map zo := by
    rw [gl, Measure.restrict_map mzo mP]
    congr 2
    ext c
    show unz (zo c) ∈ K ↔ c ∈ K
    rw [cz]
  rw [eμ, eν] at hsp
  have mab : Measurable fun c => (a c, b c) := ma.prodMk mb
  rw [Measure.map_map mab mzo, Measure.map_map ma mzo] at hsp
  have hrec : ∀ᵐ c ∂ν, rdf c = rdf (unz (a (zo c))) ∧ zo (physf (rdf (unz (a (zo c))))) = a (zo c) := by
    have h1 : ∀ᵐ c ∂ν, c ∈ K → Arc (physf (rdf c)) := ae_restrict_of_ae hae
    filter_upwards [h1, ae_restrict_mem mK] with c hc hcK
    have hA := hc hcK
    have hx : zo c ∈ P := by
      show unz (zo c) ∈ K
      rwa [cz]
    have e1 := hfirstpart (zo c) hx (by rwa [cz])
    rw [cz] at e1
    have e2 : unz (a (zo c)) = physf (rdf c) := by rw [e1, cz]
    have e3 := (hstop _ _ hA (hpre c hcK)).2
    rw [e2, ← e3]
    exact ⟨rfl, e1.symm⟩
  have mph : Measurable fun r => zo (physf r) := mzo.comp mp
  have hinv : ∀ᵐ v ∂ν.map (fun c => a (zo c)), zo (physf (rdf (unz v))) = v := by
    have mS : MeasurableSet {v | zo (physf (rdf (unz v))) = v} :=
      measurableSet_eq_fun (mph.comp (mr.comp munz)) measurable_id
    exact (ae_map_iff (p := fun v => zo (physf (rdf (unz v))) = v) (ma.comp mzo).aemeasurable mS).2
      (hrec.mono fun c hc => hc.2)
  have key := N11_4.record_markov ν (fun c => a (zo c)) (fun c => b (zo c)) (ma.comp mzo) (mb.comp mzo) M hsp
    (fun v => rdf (unz v)) (fun r => zo (physf r)) (mr.comp munz) mph hinv rdf (fun c => b (zo c))
    (hrec.mono fun c hc => hc.1) (Eventually.of_forall fun _ => rfl) L hsplit
  -- the gate law at the recorded arc
  have hback : ∀ᵐ r ∂ν.map rdf, good (zo (physf r)) := by
    set G := (toMeasurable (μg.map a) {v | ¬ good v})ᶜ with hGd
    have mG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
    have hGgood : ∀ v ∈ G, good v := fun v hv => by
      by_contra hn
      exact hv (subset_toMeasurable _ _ hn)
    have hGae : ∀ᵐ v ∂μg.map a, v ∈ G := by
      refine compl_mem_ae_iff.2 ?_ |> fun h => h
      rw [measure_toMeasurable]
      exact ae_iff.1 hMgood
    have hle : ν.map (fun c => a (zo c)) ≤ μg.map a := by
      have : ν.map (fun c => a (zo c)) = (μg.restrict P).map a := by
        rw [eμ, eν, Measure.map_map ma mzo]; rfl
      rw [this]
      exact Measure.map_mono Measure.restrict_le_self ma
    have h1 : ∀ᵐ c ∂ν, a (zo c) ∈ G :=
      ae_of_ae_map (ma.comp mzo).aemeasurable (ae_mono hle hGae)
    have h2 : ∀ᵐ c ∂ν, zo (physf (rdf c)) ∈ G := by
      filter_upwards [h1, hrec] with c hc e0
      have : zo (physf (rdf c)) = a (zo c) := by rw [← e0.2, ← e0.1]
      rwa [this]
    have h3 : ∀ᵐ r ∂ν.map rdf, zo (physf r) ∈ G :=
      (ae_map_iff (p := fun r => zo (physf r) ∈ G) mr.aemeasurable (mG.preimage mph)).2 h2
    exact h3.mono fun r hr => hGgood _ hr
  filter_upwards [key, hback] with r h1 h2
  rw [h1, h2.1]
  exact law_follows hk h2.2.1 h2.2.2.1 hT

/-! ### The named statements on the paper's chords -/

section

variable (k : ℝ) (J₀ J₁ : Junction) (d₀ : ChordData) (c : Side → Curve) (D₀ D₁ : ℝ)

abbrev box₀ : BoxData := (J₀.box .free).F
abbrev box₁ : BoxData := (J₁.box .free).F
def h₀ : ℝ := D₀ + (J₀.box .free).off
def h₁ : ℝ := D₁ + (J₁.box .free).off

/-- The departure coordinates. -/
def dz : ChordData := zoomData J₀.e (h₀ J₀ D₀) d₀

/-- The law of the path up to the first hit of `w` of the first box. -/
def fr : Measure Curve := (((dz J₀ d₀ D₀).law k).restrict (box₀ J₀).startEvent).map (box₀ J₀).box.toW

/-- The domain after the departure `u`, in the coordinates of the chords. -/
def sd (u : Curve) : ChordData :=
  zoomData J₀.e (-(h₀ J₀ D₀)) (gateData k (dz J₀ d₀ D₀) (box₀ J₀).box.w u)

/-- The middle chord after `u`. -/
def xm (u : Curve) : MidChord := ⟨D₀, D₁, sd k J₀ d₀ D₀ u, c, zoomEnd J₀.e (-(h₀ J₀ D₀)) u⟩

/-- The arrival coordinates of the domain after `u`. -/
def g₁ (u : Curve) : ChordData := zoomData J₁.e (h₁ J₁ D₁) (sd k J₀ d₀ D₀ u)

/-- The domain after the middle `m`, in the coordinates of the chords. -/
def dA (u m : Curve) : ChordData :=
  zoomData J₁.e (-(h₁ J₁ D₁))
    (gateData k (g₁ k J₀ J₁ d₀ D₀ D₁ u) (box₁ J₁).box.v (zoomEnd J₁.e (h₁ J₁ D₁) m))

/-- The arrival chord after `u` and `m`. -/
def ya (u m : Curve) : ArrChord :=
  ⟨D₁, dA k J₀ J₁ d₀ D₀ D₁ u m, c, (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).join m⟩

/-- NAMED STATEMENTS on the chords of one pair of junctions at the heights `D₀`, `D₁`: the departure chord is
admissible; after almost every departure the middle chord is admissible; and the arrival chord after almost
every recorded arc is admissible, on a measurable set of pairs. -/
structure ChordAt (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop where
  depart : DepChord.OK J₀ .free ⟨D₀, d₀, c⟩ r₀ N₀ B₀
  middle : ∀ᵐ u ∂fr k J₀ d₀ D₀,
    (xm k J₀ d₀ c D₀ D₁ u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ ∧ (g₁ k J₀ J₁ d₀ D₀ D₁ u).good ∧
      (g₁ k J₀ J₁ d₀ D₀ D₁ u).launch ∉ (box₁ J₁).box.v ∧ (g₁ k J₀ J₁ d₀ D₀ D₁ u).goal ∉ (box₁ J₁).box.v
  arrive : ∀ᵐ u ∂fr k J₀ d₀ D₀, ∃ Ok : Set Curve, MeasurableSet Ok ∧
    (∀ m ∈ Ok, (xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .free m ∧
      ArrChord.OK J₁ .free (ya k J₀ J₁ d₀ c D₀ D₁ u m) r₁ N₀ B₀ ∧
      J₁.nearSlit (h₁ J₁ D₁) ((zoomEnd J₀.e (-(h₀ J₀ D₀)) u).join m) = J₁.nearSlit (h₁ J₁ D₁) m) ∧
    ∀ᵐ μ ∂(sd k J₀ d₀ D₀ u).law k, ∀ m,
      (xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .free m → m.Prefix μ → m ∈ Ok
  /-- That a curve is an arc can be asked measurably in the departure and the curve together. -/
  arc : ∃ Sa : Set (Curve × Curve), MeasurableSet Sa ∧
    ∀ᵐ u ∂fr k J₀ d₀ D₀, ∀ m, ((u, m) ∈ Sa ↔ (xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .free m)

end

/-- The base chord of the protected word. -/
def base (k : ℝ) (p : Profile) : ChordData := ⟨p.protectedWord k, id⟩

theorem base_law (k : ℝ) (p : Profile) : (base k p).law k = p.reference k := by
  show (chordal k (p.protectedWord k)).map (fun c => c.map id) = _
  rw [funext curve_map_id]
  exact Measure.map_id

/-- NAMED STATEMENTS on the wall data and on the chords, for every pair of junctions. -/
def Pieces (k : ℝ) (p : Profile) : Prop :=
  (base k p).good ∧ (p.protectedWord k).legal ∧
  ∃ (c : Side → Curve) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ),
    (∀ s, -2 < r₀ s) ∧ (∀ s, -2 < r₁ s) ∧ (∀ s, Measurable (ρ s)) ∧
    ∀ᶠ L : ℝ in atTop, ∀ J₀ J₁ : Junction, MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L →
      ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ → p.clearEnds (D₀ - 40*L) → p.clearEnds (D₁ - 40*L) →
        ChordAt k J₀ J₁ (base k p) c D₀ D₁ r₀ r₁ ρ N₀ B₀

/-- The protected chord `x` read as a stroke: it goes through the first box, then along a recorded arc, then
along a tail which follows the broad tube of the second box. -/
def ReadUp (k : ℝ) (J₀ J₁ : Junction) (d₀ : ChordData) (c : Side → Curve) (D₀ D₁ : ℝ) (Pc : Measure Curve)
    (E : Set Curve) (R : Curve → Curve) : Prop :=
  ∀ᵐ x ∂Pc, x ∈ E →
    let w := zoomEnd J₀.e (h₀ J₀ D₀) x
    let u := (box₀ J₀).box.toW w
    let μ := zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.fromW w)
    let z := zoomEnd J₁.e (h₁ J₁ D₁) μ
    w ∈ (box₀ J₀).startEvent ∧ ∃ m, (xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .free m ∧ m.Prefix μ ∧
      (box₁ J₁).outer.follows (z.after (z.through (box₁ J₁).box.v)) ∧
      R x = (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m

/-- The converse reading: a chord drawn as such a stroke, with the longer tubes `X` and `Y`, passes the longer
test.  The record has to be that of a chord `x'` of the broad test `E`: the labels may refuse a stroke by
a test on the middle arc which the compact family does not know. -/
def ReadDown (k : ℝ) (J₀ J₁ : Junction) (d₀ : ChordData) (c : Side → Curve) (D₀ D₁ : ℝ) (X Y : Tube)
    (Pc : Measure Curve) (E E' : Set Curve) (R : Curve → Curve) : Prop :=
  ∀ᵐ x ∂Pc,
    let w := zoomEnd J₀.e (h₀ J₀ D₀) x
    let u := (box₀ J₀).box.toW w
    let μ := zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.fromW w)
    let z := zoomEnd J₁.e (h₁ J₁ D₁) μ
    w ∈ (narrowBox (box₀ J₀) X).startEvent → ∀ m, (xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .free m → m.Prefix μ →
      (box₁ J₁).outer.follows (z.after (z.through (box₁ J₁).box.v)) →
      Y.follows (z.after (z.through (box₁ J₁).box.v)) →
      (∃ x' ∈ E, R x' = (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m) →
      x ∈ E' ∧ R x = (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m

/-- NAMED STATEMENT: the chord test is measurable, and the two readings, for the copies whose labels are
those of the junctions. -/
def ReadPieces (k : ℝ) (p : Profile) : Prop :=
  ∀ (c : Side → Curve), ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A → ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
        MeasurableSet (C.mTest L D out false) ∧
        ReadUp k J₀ J₁ (base k p) c D₀ D₁ (p.reference k) (C.mTest L D out false) (C.middle L D out) ∧
        ReadDown k J₀ J₁ (base k p) c D₀ D₁ (J₀.A.mid J₀.i).longer (J₁.A.mid J₁.i).longer (p.reference k)
          (C.mTest L D out false) (C.mTest L D out true) (C.middle L D out)

/-! ### One member of the family -/

instance (n : ℕ) : Nonempty (Comparison n) :=
  ⟨⟨fun _ => ⟨default, id, fun _ => default⟩, ⟨∅, id⟩, ∅⟩⟩

/-- A comparison with no record. -/
def noCmp (n : ℕ) : Comparison n := ⟨fun _ => ⟨default, id, fun _ => default⟩, ⟨∅, id⟩, ∅⟩

theorem noCmp_law (n : ℕ) (k : ℝ) (t : Bool) : (noCmp n).law k t = 0 := by
  show (((noCmp n).A t).records k (noCmp n).S).restrict ∅ = 0
  exact Measure.restrict_empty

/-- What the middle statement gives at one level `k`. -/
structure MidFacts (k : ℝ) (J₀ J₁ : Junction) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ)
    (N : ℕ) (B δ : ℝ) (C : MidChord → Comparison 3) (R : Kernel ((ℝ × ℝ) × Key) Curve)
    (rd phys : ((ℝ × ℝ) × Key) × Curve → Curve) (Kp : Set (((ℝ × ℝ) × Key) × Curve)) : Prop where
  fin : IsFiniteKernel R
  meas_rd : Measurable rd
  meas_phys : Measurable phys
  meas_Kp : MeasurableSet Kp
  valid : ∀ x : MidChord, x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → Comparison.validW (C x) N B δ
  ref : ∀ x : MidChord, x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → (C x).law k true = R (x.record J₀ .free)
  law : ∀ x : MidChord, x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → (C x).law k false =
    ((x.d.law k).restrict {m | (x.record J₀ .free, m) ∈ Kp}).map (fun m => rd (x.record J₀ .free, m))
  arc : ∀ x : MidChord, x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → ∀ m, x.Arc J₀ J₁ .free m →
    (x.record J₀ .free, m) ∈ Kp ∧ phys (x.record J₀ .free, rd (x.record J₀ .free, m)) = m
  pre : ∀ x : MidChord, x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → ∀ m, (x.record J₀ .free, m) ∈ Kp →
    (phys (x.record J₀ .free, rd (x.record J₀ .free, m))).Prefix m
  ae : ∀ x : MidChord, x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → ∀ᵐ m ∂(x.d.law k),
    (x.record J₀ .free, m) ∈ Kp → x.Arc J₀ J₁ .free (phys (x.record J₀ .free, rd (x.record J₀ .free, m)))
  stop : ∀ x : MidChord, x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ → ∀ m c, x.Arc J₀ J₁ .free m → m.Prefix c →
    (x.record J₀ .free, c) ∈ Kp ∧ rd (x.record J₀ .free, c) = rd (x.record J₀ .free, m)

/-- A set of records, each of which is the record of some point of `E`, which holds the records of almost all
of `E`. -/
theorem fibre_rec (Pc : Measure Curve) [IsFiniteMeasure Pc] {R : Curve → Curve} (mR : Measurable R) {E : Set Curve}
    (mE : MeasurableSet E) : ∃ Rec : Set Curve, MeasurableSet Rec ∧ (∀ r ∈ Rec, ∃ x ∈ E, R x = r) ∧
      Pc (E ∩ R ⁻¹' Recᶜ) = 0 := by
  have : Nonempty Curve := ⟨default⟩
  have mp : Measurable fun x => (R x, x) := mR.prodMk measurable_id
  set ν : Measure (Curve × Curve) := Pc.map fun x => (R x, x) with hν
  have : IsFiniteMeasure ν := by rw [hν]; infer_instance
  set κ := ν.condKernel with hκ
  have dis : ν.fst ⊗ₘ κ = ν := ν.disintegrate κ
  set bad : Set (Curve × Curve) := {p | R p.2 ≠ p.1} with hbad
  have mbad : MeasurableSet bad := (measurableSet_eq_fun (mR.comp measurable_snd) measurable_fst).compl
  have ν0 : ν bad = 0 := by
    rw [hν, Measure.map_apply mp mbad]
    have : (fun x => (R x, x)) ⁻¹' bad = ∅ := by
      ext x
      simp [hbad]
    rw [this, measure_empty]
  have h0 : ∀ᵐ r ∂ν.fst, κ r (Prod.mk r ⁻¹' bad) = 0 := by
    rw [← dis, Measure.compProd_apply mbad] at ν0
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left mbad)).1 ν0
  set Rec : Set Curve := {r | κ r (Prod.mk r ⁻¹' bad) = 0 ∧ κ r E ≠ 0} with hRec
  have mRec : MeasurableSet Rec :=
    (measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left mbad) measurable_const).inter
      (measurableSet_eq_fun (κ.measurable_coe mE) measurable_const).compl
  refine ⟨Rec, mRec, fun r hr => ?_, ?_⟩
  · have : κ r (E \ Prod.mk r ⁻¹' bad) ≠ 0 := by
      rw [measure_diff_null hr.1]
      exact hr.2
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero this
    exact ⟨x, hx.1, not_not.1 hx.2⟩
  · have e : Pc (E ∩ R ⁻¹' Recᶜ) = ν (Recᶜ ×ˢ E) := by
      rw [hν, Measure.map_apply mp (mRec.compl.prod mE)]
      congr 1
      ext x
      exact and_comm
    rw [e, ← dis, Measure.compProd_apply_prod mRec.compl mE, lintegral_eq_zero_iff (κ.measurable_coe mE),
      Filter.EventuallyEq, ae_restrict_iff' mRec.compl]
    filter_upwards [h0] with r hr hn
    by_contra h
    exact hn ⟨hr, h⟩

theorem strokes_of {k : ℝ} (hk : ordinary k) {J₀ J₁ : Junction} {d₀ : ChordData} (hd₀ : d₀.good)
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
    (up : ReadUp k J₀ J₁ d₀ c D₀ D₁ Pc E Rc) (down : ReadDown k J₀ J₁ d₀ c D₀ D₁ X Y Pc E E' Rc) :
    ∃ (T : Stroke 3) (g : Curve × Curve → Curve) (Rec : Set Curve),
      T.ValidW (box₀ J₀) (box₁ J₁) k r₀ r₁ N B δ H ∧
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
  obtain ⟨Rec, mRec, hRec, hRec0⟩ := fibre_rec Pc mRt mE₁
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
  refine ⟨T, Gr, Rec, hT, validW_narrow hk hT hF.1 hX hY, mGr, mRec, mW', hGr, Td.trans hAd,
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
    obtain ⟨hE', hR⟩ := h1 hw _ hArc hpre htl htlY ⟨x', (hE₁R x' hx').1, by rw [(hE₁R x' hx').2, hxR, hG]⟩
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

theorem carried_of {k : ℝ} (hk : ordinary k) {J₀ J₁ : Junction} {d₀ : ChordData} (hd₀ : d₀.good)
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
    (up : ReadUp k J₀ J₁ d₀ c D₀ D₁ Pc E Rc) (down : ReadDown k J₀ J₁ d₀ c D₀ D₁ X Y Pc E E' Rc) :
    Carried Pc Rc E E' (box₀ J₀) (box₁ J₁) X Y k r₀ r₁ N 3 B δ H := by
  obtain ⟨T, g, Rec, hT, -, mg, -, mW, -, -, -, hsup, hup, hlow⟩ :=
    strokes_of hk hd₀ hl₀ hbot S hF hG hX hY A hA hAd hopen alt₂ harr C Rm rdm physm Kpm M hPc mE up down
  exact ⟨T, hT, fun Sm mS => ⟨_, mW.inter (mS.preimage mg),
    ⟨fun z hz => hsup.1 z hz.1, hsup.2.mono fun u hu => hu.mono fun m hm hz => hm hz.1⟩, hlow Sm mS, hup Sm mS⟩⟩

/-! ### The family -/

theorem boxValid_monoR {F : BoxData} {N N' : ℕ} {H H' : ℝ} (hN : N ≤ N') (hH : H ≤ H')
    (h : N11_4R.boxValid F N H) : N11_4R.boxValid F N' H' := by
  obtain ⟨a, b, c, d, e, f, rest⟩ := h
  have hb : band 0 H ⊆ band 0 H' := by
    intro p hp
    refine ⟨fun hh => hp.1 ?_, fun hl => hp.2 ?_⟩
    · exact hh.imp_right fun x => ⟨x.1, lt_of_le_of_lt (by linarith) x.2⟩
    · exact hl.imp_right fun x => ⟨x.1, lt_of_lt_of_le x.2 (by linarith)⟩
  exact ⟨a, b.trans hb, c, d.trans hN, e, f.trans hN, rest⟩

theorem clearEnds_mono {p : Profile} {D D' : ℝ} (h : D ≤ D') (hD : p.clearEnds D) : p.clearEnds D' :=
  ⟨lt_of_lt_of_le hD.1 h, fun s i => lt_of_lt_of_le (hD.2 s i) h⟩

/-- The protected stroke from the departure, arrival and middle statements of the frames and from the named
statements on the paper's chords. -/
theorem protected_stroke {k : ℝ} (hk : ordinary k) (p : Profile) (hdep : DepartureStmt) (harr : ArrivalLocalStmt)
    (hmid : MiddleStmt) (hP : Pieces k p) (hR : ReadPieces k p) : ProtectedStrokeStmt k p := by
  obtain ⟨hd₀, hl₀, c, r₀, r₁, ρ, N₀, B₀, hr₀, hr₁, hρ, hPL⟩ := hP
  filter_upwards [hPL, hR c, eventually_gt_atTop (0:ℝ)] with L hPL hR hL
  intro A hA
  choose Nm Hm δm σm midm edgem midKm edgeKm hm hc using hA.2.1
  let Idx : End → Type := fun e =>
    {q : Fin (A e).m × Fin (A e).w × Fin (A e).m × Fin 2 × Fin 2 //
      (A e).fits q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧ min (q.2.2.2.1 : ℕ) q.2.2.2.2 = 0 ∧
        ∃ c, Uses ((A e).mid q.1) e c}
  let J : (e : End) → Idx e → Junction := fun e q =>
    ⟨A e, p, e, L, Nm e, Hm e, δm e, σm e, midm e, edgem e, midKm e, edgeKm e, q.1.1, q.1.2.1, q.1.2.2.1,
      q.1.2.2.2.1, q.1.2.2.2.2⟩
  have Jok : ∀ e q, (J e q).OK := fun e q =>
    ⟨hL, hA.1 e, hm e, hc e, ⟨by show (q.1.2.2.2.1 : ℕ) ≤ 1; omega, by show (q.1.2.2.2.2 : ℕ) ≤ 1; omega, q.2.2.1⟩,
      q.2.1⟩
  let ι := Idx .bottom × Idx .top
  have ends : ∀ x : ι, MidChord.Ends (J .bottom x.1) (J .top x.2) := fun x =>
    ⟨Jok _ _, Jok _ _, rfl, rfl, show End.bottom ≠ End.top by decide⟩
  have hsh : ∀ e (q : Idx e), ∀ s, (J e q).e.wallValue ((J e q).p.wall s) ≠ 0 →
      ∃ c, Uses ((J e q).A.edge (J e q).h s) (J e q).e c := fun e q s hs =>
    hA.2.2 e _ _ _ _ _ q.2.1 s hs
  -- the three statements at every record
  have dep := fun x : ι => hdep (J .bottom x.1) (Jok _ _) .free trivial x.1.2.2.2 r₀ hr₀ N₀ B₀
  choose N1 B1 δ1 H1 hB1 hδ1 hH1 hF1 hdep1 using dep
  have arr := fun x : ι => harr (J .top x.2) (Jok _ _) .free trivial x.2.2.2.2 r₁ hr₁ N₀ B₀
  choose N2 B2 δ2 H2 hB2 hδ2 hH2 hF2 alt₂ place₂ _ harr2 using arr
  have md := fun x : ι => hmid (J .bottom x.1) (J .top x.2) (ends x) .free trivial trivial r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  choose N3 B3 δ3 hB3 hδ3 Cm alt₃ place₃ _ hker hval _ using md
  choose Dm1 hchord using fun x : ι => hPL (J .bottom x.1) (J .top x.2) (ends x) rfl rfl rfl rfl
  choose Dm2 hread using fun x : ι => hR A hA (J .bottom x.1) (J .top x.2) (ends x) rfl rfl rfl rfl rfl rfl
  -- uniform bounds
  set F : ι → BoxData := fun x => box₀ (J .bottom x.1) with hF
  set G : ι → BoxData := fun x => box₁ (J .top x.2) with hG
  set X : ι → Tube := fun x => ((A .bottom).mid x.1.1.1).longer with hX
  set Y : ι → Tube := fun x => ((A .top).mid x.2.1.1).longer with hY
  set N : ℕ := ∑ x, (N1 x + N2 x + N3 x + (X x).n + (Y x).n) with hN
  set B : ℝ := 1 + ∑ x, (B1 x + B2 x + B3 x) with hB
  set H : ℝ := 1 + ∑ x, (H1 x + H2 x) with hH
  set S : ℝ := ∑ x, ((δ1 x)⁻¹ + (δ2 x)⁻¹ + (δ3 x)⁻¹) with hS
  set D₀ : ℝ := 40*L + 1 + ∑ x, (max (Dm1 x) 0 + max (Dm2 x) 0) with hD₀
  have Nle : ∀ x, N1 x ≤ N ∧ N2 x ≤ N ∧ N3 x ≤ N ∧ (X x).n ≤ N ∧ (Y x).n ≤ N := by
    intro x
    have : N1 x + N2 x + N3 x + (X x).n + (Y x).n ≤ N :=
      Finset.single_le_sum (f := fun x => N1 x + N2 x + N3 x + (X x).n + (Y x).n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
    omega
  have Bpos : ∀ x, 0 ≤ B1 x + B2 x + B3 x := fun x => by
    have := hB1 x; have := hB2 x; have := hB3 x; positivity
  have Ble : ∀ x, B1 x ≤ B ∧ B2 x ≤ B ∧ B3 x ≤ B := by
    intro x
    have h := Finset.single_le_sum (f := fun x => B1 x + B2 x + B3 x) (fun y _ => Bpos y) (Finset.mem_univ x)
    have := hB1 x; have := hB2 x; have := hB3 x
    exact ⟨by linarith, by linarith, by linarith⟩
  have Hpos : ∀ x, 0 ≤ H1 x + H2 x := fun x => by
    have := hH1 x; have := hH2 x; positivity
  have Hle : ∀ x, H1 x ≤ H ∧ H2 x ≤ H := by
    intro x
    have h := Finset.single_le_sum (f := fun x => H1 x + H2 x) (fun y _ => Hpos y) (Finset.mem_univ x)
    have := hH1 x; have := hH2 x
    exact ⟨by linarith, by linarith⟩
  have Spos : ∀ x, 0 ≤ (δ1 x)⁻¹ + (δ2 x)⁻¹ + (δ3 x)⁻¹ := fun x => by
    have := hδ1 x; have := hδ2 x; have := hδ3 x; positivity
  have S0 : 0 ≤ S := Finset.sum_nonneg fun x _ => Spos x
  set δ : ℝ := (1 + S)⁻¹ with hδd
  have hδ : 0 < δ := by rw [hδd]; positivity
  have δle : ∀ x, δ ≤ δ1 x ∧ δ ≤ δ2 x ∧ δ ≤ δ3 x := by
    intro x
    have h := Finset.single_le_sum (f := fun x => (δ1 x)⁻¹ + (δ2 x)⁻¹ + (δ3 x)⁻¹) (fun y _ => Spos y)
      (Finset.mem_univ x)
    have key : ∀ d : ℝ, 0 < d → d⁻¹ ≤ 1 + S → δ ≤ d := fun d hd hle => by
      rw [hδd]
      exact inv_le_of_inv_le₀ hd hle
    have := inv_pos.2 (hδ1 x); have := inv_pos.2 (hδ2 x); have := inv_pos.2 (hδ3 x)
    exact ⟨key _ (hδ1 x) (by linarith), key _ (hδ2 x) (by linarith), key _ (hδ3 x) (by linarith)⟩
  have Dle : ∀ x, Dm1 x ≤ D₀ ∧ Dm2 x ≤ D₀ := by
    intro x
    have h := Finset.single_le_sum (f := fun x => max (Dm1 x) 0 + max (Dm2 x) 0)
      (fun y _ => add_nonneg (le_max_right _ _) (le_max_right _ _)) (Finset.mem_univ x)
    have := le_max_left (Dm1 x) 0; have := le_max_right (Dm1 x) 0
    have := le_max_left (Dm2 x) 0; have := le_max_right (Dm2 x) 0
    exact ⟨by linarith, by linarith⟩
  have Dbig : 40*L < D₀ := by
    have : 0 ≤ ∑ x, (max (Dm1 x) 0 + max (Dm2 x) 0) :=
      Finset.sum_nonneg fun y _ => add_nonneg (le_max_right _ _) (le_max_right _ _)
    linarith
  have boxes : ∀ x : ι, BoxOK (F x) N H ∧ BoxOK (G x) N H ∧ Narrower (F x) (X x) N ∧ Narrower (G x) (Y x) N := by
    intro x
    have fix : ∀ (D : BoxData), Inner D → D.fixed.launch ∈ D.box.F '' {z ∈ EndBox.frame | 2 < z.re} := by
      intro D hD
      obtain ⟨r, hr, hl, -⟩ := hD.fixed
      refine ⟨⟨r, 0⟩, ⟨?_, ?_⟩, hl.symm⟩
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · show (-4:ℝ) ≤ r; linarith [hr.1]
        · show r ≤ 5; linarith [hr.2]
        · show |(0:ℝ)| ≤ 4; norm_num
      · show (2:ℝ) < r; linarith [hr.1]
    have nar : ∀ e (q : Idx e), ((A e).mid q.1.1).longer.n ≤ N →
        Narrower (box₀ (J e q)) ((A e).mid q.1.1).longer N := by
      intro e q hn
      refine ⟨(((hA.1 e).1 q.1.1).2.2.2.2.2.2 rfl).1, hn, fun c hc => ?_⟩
      have e1 : (box₀ (J e q)).outer = ((A e).mid q.1.1).broad := ((hm e).midBox q.1.1).outer
      rw [e1]
      exact (hm e).narrower q.1.1 c hc
    refine ⟨⟨boxValid_monoR (Nle x).1 (Hle x).1 (hF1 x), fix _ ((hm _).midInner _)⟩,
      ⟨boxValid_monoR (Nle x).2.1 (Hle x).2 (hF2 x), fix _ ((hm _).midInner _)⟩,
      nar .bottom x.1 (Nle x).2.2.2.1, nar .top x.2 (Nle x).2.2.2.2⟩
  refine ⟨ι, inferInstance, F, G, X, Y, N, 3, B, δ, H, D₀, r₀, r₁, ?_, hδ, ?_, Dbig, hr₀, hr₁, boxes, ?_⟩
  · have : 0 ≤ ∑ x, (B1 x + B2 x + B3 x) := Finset.sum_nonneg fun y _ => Bpos y
    linarith
  · have : 0 ≤ ∑ x, (H1 x + H2 x) := Finset.sum_nonneg fun y _ => Hpos y
    linarith
  intro C hC D hD hclear out hne
  -- the record of the copy
  have rcd : ∀ e, ∃ q : Idx e, C.label out e = (A e).mid q.1.1 ∧
      ∃ D' : ℝ, D ≤ D' ∧ C.height L D out e = D' + (q.1.2.2.2.1 : ℕ) * L := by
    intro e
    obtain ⟨x, hx⟩ := hne
    obtain ⟨cu, hcu⟩ := uses_zoom hx.1 (hx.2 e)
    obtain ⟨h1, h2, h3⟩ := hC e
    set m := min (C.x e) (C.y e) with hm'
    have nn : 0 ≤ (m : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    cases out with
    | false =>
      have a2 : C.x e - m < 2 := by omega
      have b2 : C.y e - m < 2 := by omega
      refine ⟨⟨(C.i e, C.h e, C.j e, ⟨C.x e - m, a2⟩, ⟨C.y e - m, b2⟩), h3, ?_, cu, ?_⟩, rfl, D + m * L,
        by linarith, ?_⟩
      · show min (C.x e - m) (C.y e - m) = 0
        omega
      · exact hcu
      · show D + (C.x e : ℝ) * L = D + m * L + ((C.x e - m : ℕ) : ℝ) * L
        rw [Nat.cast_sub (by omega : m ≤ C.x e)]
        ring
    | true =>
      have a2 : C.y e - m < 2 := by omega
      have b2 : C.x e - m < 2 := by omega
      refine ⟨⟨(C.j e, C.h e, C.i e, ⟨C.y e - m, a2⟩, ⟨C.x e - m, b2⟩), ((hA.1 e).2.2 _ _ _ _ _).1 h3, ?_, cu, ?_⟩,
        rfl, D + m * L, by linarith, ?_⟩
      · show min (C.y e - m) (C.x e - m) = 0
        omega
      · exact hcu
      · show D + (C.y e : ℝ) * L = D + m * L + ((C.y e - m : ℕ) : ℝ) * L
        rw [Nat.cast_sub (by omega : m ≤ C.y e)]
        ring
  obtain ⟨qb, lb, Db, hDb, htb⟩ := rcd .bottom
  obtain ⟨qt, lt, Dt, hDt, htt⟩ := rcd .top
  set x : ι := (qb, qt) with hx
  refine ⟨x, ?_⟩
  have le_b : Dm1 x ≤ Db ∧ Dm2 x ≤ Db := ⟨(Dle x).1.trans (hD.trans hDb), (Dle x).2.trans (hD.trans hDb)⟩
  have le_t : Dm1 x ≤ Dt ∧ Dm2 x ≤ Dt := ⟨(Dle x).1.trans (hD.trans hDt), (Dle x).2.trans (hD.trans hDt)⟩
  have Sx := hchord x Db Dt le_b.1 le_t.1 (clearEnds_mono (by linarith) hclear)
    (clearEnds_mono (by linarith) hclear)
  obtain ⟨mE, up, down⟩ := hread x C hC D hclear out Db Dt le_b.2 le_t.2 lb lt htb htt
  obtain ⟨Ac, hAc, hAd, -, hopen⟩ := hdep1 x ⟨Db, base k p, c⟩ Sx.depart
  obtain ⟨Rm, rdm, physm, Kpm, m1, m2, m3, m4, mx⟩ := hker x k hk
  have M : MidFacts k (J .bottom x.1) (J .top x.2) r₀ r₁ ρ N₀ B₀ N B δ (Cm x) Rm rdm physm Kpm :=
    { fin := m1
      meas_rd := m2
      meas_phys := m3
      meas_Kp := m4
      valid := fun y hy => validW_mono (Nle x).2.2.1 (Ble x).2.2 (δle x).2.2 (hval x y hy).1
      ref := fun y hy => (mx y hy).1
      law := fun y hy => (mx y hy).2.1
      arc := fun y hy => (mx y hy).2.2.1
      pre := fun y hy => (mx y hy).2.2.2.1
      ae := fun y hy => (mx y hy).2.2.2.2.1
      stop := fun y hy => (mx y hy).2.2.2.2.2 }
  refine carried_of hk hd₀ hl₀ (show (J .bottom x.1).e = .bottom from rfl) Sx (boxes x).1 (boxes x).2.1
    (boxes x).2.2.1 (boxes x).2.2.2 Ac
    (departureW_mono (Nle x).1 (Ble x).1 hδ (δle x).1 (Hle x).1 hAc) hAd
    (fun cr hcr => openRoute_mono (δle x).1 (hopen rfl (hsh .bottom x.1) cr hcr))
    (alt₂ x) (fun y hy => ?_) (Cm x) Rm rdm physm Kpm M (base_law k p) mE up down
  obtain ⟨A₂, a1, a2, a3, a4, -⟩ := harr2 x y hy
  exact ⟨A₂, arrivalW_mono (Nle x).2.1 (Ble x).2.1 (δle x).2.1 (Hle x).2 a1, a2, a3,
    room_mono (δle x).2.1 (a4 rfl (hsh .top x.2))⟩

end

end IGBlueprint.Lib.N11_4ProtectedStroke
