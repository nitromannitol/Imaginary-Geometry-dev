import IGBlueprint.Lib.N9_4MirrorPass
import IGBlueprint.Lib.N7_4SideKernel
import IGBlueprint.Lib.N15_5LeftFree
import IGBlueprint.Lib.N14_1Det
import IGBlueprint.Lib.N9_4MirrorCouple

/-! # Mirroring the walk kernels of node 7.4 under `z ↦ -conj z` -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N9_4Mirror

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_4 InteractingSLE
open InteractingSLE.Sec7.FlowReflect (reflField measurable_reflField)
open IGBlueprint.Lib.N3_2 (wallChart fillChart fill_at fill_cont)

/-- A curve is free on side `s`. -/
structure FreeOn (s : Side) (c : Curve) : Prop where
  simple : c.Simple
  chord : halfChord c
  disj : Disjoint c.realTrace s.ray

theorem mirror_mirror_point (z : Sph) : mirror (mirror z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => change ((-conj (-conj z) : ℂ) : Sph) = (z : Sph); simp

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem sign_opp (s : Side) : s.opp.sign = -s.sign := by
  cases s <;> simp [Side.opp, Side.sign]

theorem disjoint_mirror {s : Side} {c : Curve} (h : Disjoint c.realTrace s.ray) :
    Disjoint (c.map mirror).realTrace s.opp.ray := by
  refine Set.disjoint_left.2 fun x hx hxs => ?_
  have hx' : -x ∈ c.realTrace := by
    change realPt (-x) ∈ c.trace
    have h1 : realPt x ∈ (c.map mirror).trace := hx
    rw [N15_5.trace_mirror] at h1
    obtain ⟨y, hy, he⟩ := h1
    have : y = realPt (-x) := by
      rw [← mirror_mirror_point y, he, N15_5.mirror_real]
    rwa [this] at hy
  have h2 : -x ∈ s.opp.opp.ray := N15_5.mirror_ray hxs
  rw [opp_opp] at h2
  exact Set.disjoint_left.1 h hx' h2

theorem FreeOn.mirror {s : Side} {c : Curve} (h : FreeOn s c) :
    FreeOn s.opp (c.map IGBlueprint.mirror) :=
  ⟨N15_5.mirror_simple h.simple, N15_5.mirror_halfChord h.chord, disjoint_mirror h.disj⟩

theorem FreeOn.spec {s : Side} {c : Curve} (h : FreeOn s c) :
    N9_8.ispec c s.sign (incident c s.sign) :=
  (incident_side_of_free h.simple h.chord h.disj).1

/-- The measurable wall chart of the mirrored curve is the mirrored wall chart. -/
theorem wallChart_mirror {s : Side} {c : Curve} (h : FreeOn s c) :
    EqOn (fillChart (wallChart s.opp (c.map mirror)))
      (mirror ∘ fillChart (wallChart s c) ∘ mirror) (closure half) := by
  intro z hz
  have h1 := (N3_2.wallChart_and_fit h.spec).1
  have h2 := (N3_2.wallChart_and_fit h.mirror.spec).1
  have h3 := N15_5.mirror_conjugate_chart h.spec h.mirror.spec
  change fillChart (wallChart s.opp (c.map mirror)) z =
    mirror (fillChart (wallChart s c) (mirror z))
  rw [h2 hz, h3 hz, h1 (mirror_closure_half hz)]
  rfl

theorem value_mirror_re (z : Sph) : (value (mirror z)).re = -(value z).re := by
  induction z using OnePoint.rec with
  | infty => change (0 : ℂ).re = -(0 : ℂ).re; simp
  | coe z => change (-conj z).re = -z.re; simp

theorem value_mirror_im (z : Sph) : (value (mirror z)).im = (value z).im := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => change (-conj z).im = z.im; simp

theorem mirror_ne_pole_iff (z : Sph) : mirror z ≠ pole ↔ z ≠ pole := by
  have h0 : mirror pole = pole := rfl
  constructor
  · intro h e; exact h (by rw [e, h0])
  · intro h e
    exact h (by rw [← mirror_mirror_point z, e, h0])

theorem wallRealCoord_mirror {s : Side} {M : Curve} (h : FreeOn s M) (a : ℝ) :
    wallRealCoord s.opp a (M.map mirror) = wallRealCoord s a M := by
  unfold wallRealCoord
  rw [wallChart_mirror h (N9_8.realPt_mem_closure_half _), Function.comp_apply,
    Function.comp_apply, N15_5.mirror_real, value_mirror_re]
  have e : -(s.opp.sign * a) = s.sign * a := by rw [sign_opp]; ring
  rw [e, sign_opp]; ring

theorem inSideCode_mirror {s : Side} {M : Curve} (h : FreeOn s M) (u : Wall) :
    inSideCode s.opp (u, M.map mirror) = inSideCode s (u, M) := by
  unfold inSideCode
  simp only [wallRealCoord_mirror h]

theorem passWordCode_opp (k : ℝ) (s : Side) (u : Wall) :
    passWordCode k s.opp u = (passWordCode k s u).swap := by
  unfold passWordCode
  cases s <;> simp [Side.opp, Side.sign, Side.select, Word.swap, Function.comp_def]

/-! ### The upward walk -/

/-- The mirrored pass curve carried by the mirrored chart. -/
theorem mapCurve_mirror_chart {F F' : C(N42_1ChartRead.K, Sph)} {f : SphereMap}
    (hf : ContinuousOn f (closure half)) (hfm : MapsTo f (closure half) (closure half))
    (hF : ∀ z : N42_1ChartRead.K, F z = f z)
    (hF' : ∀ z : N42_1ChartRead.K, F' z = mirror (f (mirror z))) {c : Curve}
    (hc : c.trace ⊆ closure half) :
    N42_1RecordOperations.mapCurve F' (c.map mirror) =
      (N42_1RecordOperations.mapCurve F c).map mirror := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hmc : ContinuousOn mirror (closure half) := continuous_mirror.continuousOn
  have hfm' : ContinuousOn (mirror ∘ f ∘ mirror) (closure half) :=
    continuous_mirror.comp_continuousOn (hf.comp hmc mirror_closure_half)
  have hcm : (c.map mirror).trace ⊆ closure half := by
    rw [N15_5.trace_mirror]
    exact (Set.image_mono hc).trans mirror_closure_half.image_subset
  rw [N42_1RecordOperations.mapCurve_eq hfm' hF' hcm,
    N42_1RecordOperations.mapCurve_eq hf hF hc,
    N17_2Chart.map_map hK hK hc hmc mirror_closure_half hfm',
    N17_2Chart.map_map hK hK hc hf hfm hmc]
  refine N17_2Chart.map_congr hc fun z _ => ?_
  simp only [Function.comp_apply, mirror_mirror_point]

theorem upWalkCode_formula {k : ℝ} (hk : ordinary k) (h73 : N7_3At k) {s : Side} {u : Wall}
    {M : Curve} (hv : (inSideCode s (u, M)).valid) :
    upWalkCode k hk.1 s (u, M) =
      ((passWord k s (inSideCode s (u, M))).field k).map fun h =>
        N42_1RecordOperations.mapCurve (wallChart s M)
          (upArcCode k s (inSideCode s (u, M), h)) := by
  unfold upWalkCode
  dsimp only
  generalize inSideCode s (u, M) = v at hv ⊢
  obtain ⟨-, hP, -⟩ := h73 s v hv
  have hw : passWordCode k s v = passWord k s v := passWordCode_eq k s hv
  have hL : (N5_3.exists_word_field_kernel k hk.1).choose (passWordCode k s v) =
      (passWord k s v).field k := by
    rw [hw]
    exact (N5_3.exists_word_field_kernel k hk.1).choose_spec.2 _ (passWord_ordered hv)
  rw [hL, if_pos hP]

private theorem measurable_mapCurve_right {α : Type*} [MeasurableSpace α] (F : _)
    {f : α → Curve} (hf : Measurable f) :
    Measurable (fun a => N42_1RecordOperations.mapCurve F (f a)) :=
  N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk hf)

theorem upWalkCode_mirror {k : ℝ} (hk : ordinary k) (h73 : N7_3At k) {s : Side} {u : Wall}
    {M : Curve} (hM : FreeOn s M) (hv : (inSideCode s (u, M)).valid) :
    upWalkCode k hk.1 s.opp (u, M.map mirror) =
      (upWalkCode k hk.1 s (u, M)).map (fun c => c.map mirror) := by
  have hi := inSideCode_mirror hM u
  have hv' : (inSideCode s.opp (u, M.map mirror)).valid := by rw [hi]; exact hv
  rw [upWalkCode_formula hk h73 hv', upWalkCode_formula hk h73 hv, hi]
  generalize inSideCode s (u, M) = v at hv ⊢
  obtain ⟨hsamp, hP, hgood, hfresh, -⟩ := h73 s v hv
  haveI := hP
  have hm : Measurable (fun h : HField =>
      N42_1RecordOperations.mapCurve (wallChart s M)
        (upArcCode k s (v, h))) :=
    measurable_mapCurve_right (wallChart s M)
      ((measurable_upArcCode s hsamp).comp measurable_prodMk_left)
  have hm' : Measurable (fun h : HField =>
      N42_1RecordOperations.mapCurve (wallChart s.opp (M.map mirror))
        (upArcCode k s.opp (v, h))) :=
    measurable_mapCurve_right (wallChart s.opp (M.map mirror))
      ((measurable_upArcCode s.opp hsamp).comp measurable_prodMk_left)
  have hfld : (passWord k s.opp (v)).field k =
      ((passWord k s (v)).field k).map reflField := by
    rw [passWord_opp]
    exact field_swap hk.1 (passWord_ordered hv)
  rw [hfld,
    Measure.map_map hm' measurable_reflField, Measure.map_map N15_5.measurable_map_mirror hm]
  refine Measure.map_congr ?_
  filter_upwards [upArcCode_mirror hk hsamp s (v) hv hfresh, hgood,
    upArcCode_eq_of_fresh (P := (passWord k s (v)).field k) (s := s) hk hsamp
      (F := upPass k s (v)) (fun _ => rfl) (fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => hv) hfresh] with h hr hg he
  have hc : (upArcCode k s (v, h)).trace ⊆ closure half := by
    have he' : upArcCode k s (v, h) =
        (upPass k s (v) h).arc := he
    rw [he']; exact hg.1.2.1.2.2
  simp only [Function.comp_apply, hr]
  refine mapCurve_mirror_chart (f := fillChart (wallChart s M)) (fill_cont _) ?_
    (fun z => (fill_at _ z.2).symm) (fun z => ?_) hc
  · have h1 := (N3_2.wallChart_and_fit hM.spec).1
    have hp := (incident_side_of_free hM.simple hM.chord hM.disj).2.1
    intro z hz
    rw [h1 hz]
    exact closure_minimal ((N14_1.onSphere_subset_half hp).trans subset_closure) isClosed_closure
      (by rw [← N6_6Branch.closed_image hp]; exact Set.mem_image_of_mem _ hz)
  · rw [← fill_at (wallChart s.opp (M.map mirror)) z.2]
    exact wallChart_mirror hM z.2

/-! ### The downward walk -/

theorem exposedCode_mirror {s : Side} {U : Curve} (hU : FreeOn s.opp U) (u : Wall) :
    exposedCode s.opp (u, U.map mirror) = exposedCode s (u, U) := by
  have hc : ∀ r : ℝ, wallChart s.opp.opp (U.map mirror)
      ⟨realPt (s.opp.sign * r), N9_8.realPt_mem_closure_half _⟩ =
      mirror (wallChart s.opp U ⟨realPt (s.sign * r), N9_8.realPt_mem_closure_half _⟩) := by
    intro r
    have h := wallChart_mirror hU (N9_8.realPt_mem_closure_half (s.opp.sign * r))
    rw [fill_at _ (N9_8.realPt_mem_closure_half _), Function.comp_apply, Function.comp_apply,
      N15_5.mirror_real] at h
    have e : -(s.opp.sign * r) = s.sign * r := by rw [sign_opp]; ring
    rw [e, fill_at _ (N9_8.realPt_mem_closure_half _)] at h
    exact h
  have ho : ∀ r : ℝ, origCode s.opp (U.map mirror) r ↔ origCode s U r := by
    intro r
    unfold origCode
    refine exists_congr fun m => forall_congr' fun q => imp_congr_right fun _ =>
      imp_congr_right fun _ => ?_
    simp only [hc]
    rw [mirror_ne_pole_iff, value_mirror_im, value_mirror_re, sign_opp s]
    ring_nf
  funext r
  unfold exposedCode
  simp only [hc, ho r, value_mirror_re, abs_neg]

theorem remCode_mirror {s : Side} {U : Curve} (hU : FreeOn s.opp U) (u : Wall) :
    remCode s.opp (u, U.map mirror) = remCode s (u, U) := by
  unfold remCode
  rw [exposedCode_mirror hU u]

/-- The incident chart of the mirrored curve. -/
theorem chart_mirror {s : Side} {c : Curve} (h : FreeOn s c) :
    EqOn (incident (c.map mirror) s.opp.sign).chart
      (mirror ∘ (incident c s.sign).chart ∘ mirror) (closure half) :=
  N15_5.mirror_conjugate_chart h.spec h.mirror.spec

theorem domain_mirror {s : Side} {c : Curve} (h : FreeOn s c) :
    closure (onSphere (incident (c.map mirror) s.opp.sign).dom) =
      mirror '' closure (onSphere (incident c s.sign).dom) := by
  rw [← (incident_inverse_free h.mirror.simple h.mirror.chord h.mirror.disj).2.1,
    ← (incident_inverse_free h.simple h.chord h.disj).2.1,
    Set.image_congr (chart_mirror h), Set.image_comp, Set.image_comp]
  congr 2
  refine Set.Subset.antisymm mirror_closure_half.image_subset fun z hz => ?_
  exact ⟨mirror z, mirror_closure_half hz, mirror_mirror_point z⟩

theorem pocketPullback_mirror {s : Side} {U C : Curve} (hU : FreeOn s.opp U)
    (hCs : C.Simple) (hC0 : C.start = pt 0) (hC1 : C.finish = pole)
    (hCsub : C.trace ⊆ closure (onSphere (incident U s.opp.sign).dom)) :
    pocketPullback s.opp (U.map mirror) (C.map mirror) =
      (pocketPullback s U C).map mirror := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hmc : ContinuousOn mirror (closure half) := continuous_mirror.continuousOn
  obtain ⟨hKD, himg, hgc, hgi, hgm, hgr, -, -⟩ := incident_inverse_free hU.simple hU.chord hU.disj
  obtain ⟨hKD', himg', hgc', hgi', hgm', hgr', -, -⟩ :=
    incident_inverse_free hU.mirror.simple hU.mirror.chord hU.mirror.disj
  have hCm : (C.map mirror).trace ⊆ closure (onSphere (incident (U.map mirror) s.opp.opp.sign).dom) := by
    rw [domain_mirror hU, N15_5.trace_mirror]; exact Set.image_mono hCsub
  have h1 := (pocketPullback_free hU.simple hU.chord hU.disj hCs hC0 hC1 hCsub).1
  have h2 := (pocketPullback_free (s := s.opp) (U := U.map mirror) (C := C.map mirror)
    hU.mirror.simple hU.mirror.chord hU.mirror.disj (N15_5.mirror_simple hCs)
    (by rw [N15_5.mirror_map_raw, N4_3Rep.start_ofRaw, N1_1.rawMap_apply, N7_1C.rep_zero]
        change mirror C.start = pt 0
        rw [hC0, N15_5.mirror_zero])
    (by rw [N15_5.mirror_map_raw, N4_3Rep.finish_ofRaw, N1_1.rawMap_apply, N7_1C.rep_one]
        change mirror C.finish = pole
        rw [hC1, N1_1.mirror_pole]) hCm).1
  rw [h1, h2]
  set g := InverseOn (incident U s.opp.sign).chart (closure half) with hg
  set g' := InverseOn (incident (U.map mirror) s.opp.opp.sign).chart (closure half) with hg'
  have hCcl : C.trace ⊆ closure (onSphere (incident U s.opp.sign).dom) := hCsub
  have hgg : EqOn (g' ∘ mirror) (mirror ∘ g) (closure (onSphere (incident U s.opp.sign).dom)) := by
    intro z hz
    have hz' : mirror z ∈ closure (onSphere (incident (U.map mirror) s.opp.opp.sign).dom) := by
      rw [domain_mirror hU]; exact Set.mem_image_of_mem _ hz
    have hpi := (incident_side_of_free hU.mirror.simple hU.mirror.chord
      hU.mirror.disj).2.1.2.2.2.2.1.2
    refine hpi (hgm' hz') (mirror_closure_half (hgm hz)) ?_
    change (incident (U.map mirror) s.opp.opp.sign).chart (g' (mirror z)) =
      (incident (U.map mirror) s.opp.opp.sign).chart (mirror (g z))
    rw [hgr' _ hz', chart_mirror hU (mirror_closure_half (hgm hz)), Function.comp_apply,
      Function.comp_apply, mirror_mirror_point, hgr z hz]
  have hmD : MapsTo mirror (closure (onSphere (incident U s.opp.sign).dom))
      (closure (onSphere (incident (U.map mirror) s.opp.opp.sign).dom)) := by
    intro z hz; rw [domain_mirror hU]; exact Set.mem_image_of_mem _ hz
  have hDcl : closure (onSphere (incident U s.opp.sign).dom) ⊆ closure half := by
    have hp := (incident_side_of_free hU.simple hU.chord hU.disj).2.1
    exact closure_minimal ((N14_1.onSphere_subset_half hp).trans subset_closure) isClosed_closure
  have hmcD : ContinuousOn mirror (closure (onSphere (incident U s.opp.sign).dom)) :=
    continuous_mirror.continuousOn
  rw [N17_2Chart.map_map hKD hKD' hCsub hmcD hmD hgc',
    N17_2Chart.map_map hKD hK hCsub hgc hgm hmc]
  exact N17_2Chart.map_congr hCsub hgg

end IGBlueprint.Lib.N9_4Mirror
