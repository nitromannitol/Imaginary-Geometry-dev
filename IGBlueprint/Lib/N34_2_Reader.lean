import IGBlueprint.Lib.N21_2ExteriorRechart
import IGBlueprint.Lib.N21_2PhysicalCut
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.S34InwardData

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_2 IGBlueprint.Lib.N21_3 LQGMetric

theorem points_deleted : points deletedPlane = ({0} : Set ℂ)ᶜ :=
  isClosed_singleton.isOpen_compl.interior_eq

/-- The physical coordinate of an exterior window, with its correction. -/
theorem ray_window_facts {e : PlaneRay} (he : e.generated) (p : Seed) (s : ℝ) (V : Window)
    (hV : points V ⊆ e.exterior s) :
    DifferentiableOn ℂ (e.jCoord s) (points V) ∧ InjOn (e.jCoord s) (points V) ∧
      MapsTo (e.jCoord s) (points V) (points punctured) ∧
      ContinuousOn (e.chartTerm p s) (points V) := by
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  refine ⟨(differentiableOn_jCoord hf).mono hV, ?_, ?_, ?_⟩
  · intro x hx y hy h
    rw [← chart_jCoord hf (hV hx), ← chart_jCoord hf (hV hy), h]
  · intro z hz
    rw [points_punctured_disk]
    exact jCoord_mem hf (hV hz)
  · have hQ := (extLog_Q_spec hf).1.continuousOn.mono hV
    have hL := (extLog_L_spec hf).1.continuousOn.mono hV
    unfold PlaneRay.chartTerm
    exact ((((Complex.continuous_im.comp_continuousOn hQ).const_mul p.a).sub
      ((Complex.continuous_im.comp_continuousOn hL).const_mul p.σ)).add
      ((Complex.continuous_re.comp_continuousOn hQ).const_mul p.b)).add_const _
      |>.sub continuousOn_const

/-- The reciprocal disk coordinate of a generated ray. -/
theorem ray_disk_facts {e : PlaneRay} (he : e.generated) (p : Seed) (s : ℝ) :
    DifferentiableOn ℂ (localCoord (e.inv s)) (points punctured) ∧
      InjOn (localCoord (e.inv s)) (points punctured) ∧
      MapsTo (localCoord (e.inv s)) (points punctured) (e.exterior s) ∧
      MapsTo (localCoord (e.inv s)) (points punctured) (points deletedPlane) ∧
      ContinuousOn (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) (points punctured) := by
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  have hfc := isConformalBijection_chart hf
  have hfd : DifferentiableOn ℂ (localCoord (e.inv s)) (points punctured) := by
    rw [points_punctured_disk]; exact hfc.1
  have hfi : InjOn (localCoord (e.inv s)) (points punctured) := by
    rw [points_punctured_disk]; exact hfc.2.injOn
  have hfm : MapsTo (localCoord (e.inv s)) (points punctured) (e.exterior s) := by
    rw [points_punctured_disk]; exact fun z hz => chart_mem_exterior hf hz
  refine ⟨hfd, hfi, hfm, ?_, ?_⟩
  · intro z hz
    rw [points_punctured_disk] at hz
    rw [points_deleted]
    exact chart_ne_zero hf (zero_mem_trace e s) hz
  · exact ((ray_window_facts he p s (physicalExterior e s)
      (points_physicalExterior he s).le).2.2.2.comp hfd.continuousOn
      (by rw [points_physicalExterior he s]; exact hfm)).neg

/-- Reading the reciprocal rechart of a field back in the physical coordinate
returns the restriction of the field. -/
theorem reader_inChart {p : Seed} (hr : 0 < p.r) {e : PlaneRay} (he : e.generated) (s : ℝ)
    {U V : Window} (hfU : MapsTo (localCoord (e.inv s)) (points punctured) (points U))
    (hVU : V ≤ U) (hV : points V ⊆ e.exterior s) (hne : (points U).Nonempty)
    (k : ModField U p.r) :
    reduceField p.r (pullAdd V (e.jCoord s) (e.chartTerm p s)
      (k.inChart punctured (localCoord (e.inv s))
        (fun z => -e.chartTerm p s (localCoord (e.inv s) z))).rep) = k.part V := by
  obtain ⟨hJd, hJi, hJm, hb⟩ := ray_window_facts he p s V hV
  obtain ⟨hfd, hfi, _, _, hcf⟩ := ray_disk_facts he p s
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N25_2Pin.exists_mass_one (V := punctured) (by
    rw [points_punctured_disk]
    refine ⟨1 / 2, mem_puncDisc ?_ (by norm_num)⟩
    rw [Metric.mem_ball, dist_zero_right]
    norm_num)
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N25_2Pin.exists_mass_one (V := U) hne
  set F : Fld punctured := pullAdd punctured (localCoord (e.inv s))
    (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) k.rep with hF
  have hrep : reduceField p.r (k.inChart punctured (localCoord (e.inv s))
      (fun z => -e.chartTerm p s (localCoord (e.inv s) z))).rep = reduceField p.r F :=
    (rep_spec_window hr hψ _).1
  obtain ⟨j, hj⟩ := reduce_eq_iff_window.mp hrep.symm
  have hcomp : pullAdd V (e.jCoord s) (e.chartTerm p s) F = restrictField V k.rep := by
    rw [hF, N4_6FieldCompose.pullAdd_comp hfd hfi hfU hcf hJd hJi hJm hb,
      ← pullAdd_id_restrict (U := U) (V := V) hVU]
    apply N4_6FieldRead.pullAdd_congr_on
    · intro z hz
      exact chart_jCoord hf (hV hz)
    · intro z hz
      change -e.chartTerm p s (localCoord (e.inv s) (e.jCoord s z)) + e.chartTerm p s z = 0
      rw [show localCoord (e.inv s) (e.jCoord s z) = z from chart_jCoord hf (hV hz)]
      ring
  rw [hj, pullAdd_shift_window hJd hJi hJm hb, hcomp]
  unfold ModField.part
  exact (Quot.sound ⟨j, rfl⟩).symm

/-- The random physical pullback of a punctured disk field. -/
theorem measurable_disk_pull {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {e : Ω → PlaneRay} (he : Measurable e) (hg : ∀ ω, (e ω).generated)
    (p : Seed) (s : ℝ) (V : Window) (hV : ∀ ω, points V ⊆ (e ω).exterior s) :
    Measurable (fun x : Ω × Fld punctured =>
      pullAdd V ((e x.1).jCoord s) ((e x.1).chartTerm p s) x.2) := by
  have hf (ω : Ω) := ((hg ω s).2.2.2 s le_rfl).2.1.1
  obtain ⟨I, hIm, hI, _⟩ := exists_measurable_recipInverse he hg s
  have hJ (ω : Ω) (z : ℂ) (hz : z ∈ points V) : (I (ω, z⁻¹) : ℂ) = (e ω).jCoord s z := by
    have hz' := hV ω hz
    have hw := jCoord_mem (hf ω) hz'
    have heq := recipChart_eq (hf ω) hw
    rw [chart_jCoord (hf ω) hz'] at heq
    have hh := hI ω ⟨(e ω).jCoord s z, hw.1⟩
    change I (ω, recipChart ((e ω).inv s) ((e ω).jCoord s z)) = ⟨_, hw.1⟩ at hh
    rw [heq] at hh
    exact congrArg Subtype.val hh
  let G (ω : Ω) (w : ℂ) := if w ∈ (puncDisc : Set ℂ) then (recipChart ((e ω).inv s) w)⁻¹ else 0
  have hGm (w : ℂ) : Measurable (fun ω => G ω w) := by
    by_cases hw : w ∈ (puncDisc : Set ℂ)
    · simp only [G, hw, if_true]
      exact (measurable_recipChart_of_generated he hg s hw.1).inv
    · simp only [G, hw, if_false]
      exact measurable_const
  have hG_eq (ω : Ω) {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) :
      G ω w = chart ((e ω).inv s) w := by
    change (if w ∈ (puncDisc : Set ℂ) then (recipChart ((e ω).inv s) w)⁻¹ else 0) = _
    rw [if_pos hw, recipChart_eq (hf ω) hw, inv_inv]
  let B (ω : Ω) (z : ℂ) : ℝ :=
    p.a * (extQ (e ω) s (I (ω, z⁻¹))).im - p.σ * (extL (e ω) s (I (ω, z⁻¹))).im +
      p.b * (extQ (e ω) s (I (ω, z⁻¹))).re + p.b * s - π * p.σ
  have hQm : Measurable (fun x : Ω × D => extQ (e x.1) s x.2) := by
    letI : LocallyCompactSpace D := Metric.isOpen_ball.locallyCompactSpace
    let f (ω : Ω) : C(D, ℂ) := ⟨fun w => extQ (e ω) s w, continuousOn_iff_continuous_restrict.1
      (differentiableOn_extDisc (hf ω) (extLog_Q_spec (hf ω)).1
        (extLog_Q_spec (hf ω)).2.1).continuousOn⟩
    have hm : Measurable f := ContinuousMap.measurable_iff_eval.2 fun w =>
      measurable_extQ_of_generated he hg s w.2
    exact continuous_eval.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hLm : Measurable (fun x : Ω × D => extL (e x.1) s x.2) := by
    letI : LocallyCompactSpace D := Metric.isOpen_ball.locallyCompactSpace
    let f (ω : Ω) : C(D, ℂ) := ⟨fun w => extL (e ω) s w, continuousOn_iff_continuous_restrict.1
      (differentiableOn_extDisc (hf ω) (extLog_L_spec (hf ω)).1
        (extLog_L_spec (hf ω)).2.1).continuousOn⟩
    have hm : Measurable f := ContinuousMap.measurable_iff_eval.2 fun w =>
      measurable_extL_of_generated he hg s w.2
    exact continuous_eval.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hBm : Measurable (fun x : Ω × ℂ => B x.1 x.2) := by
    have hj : Measurable (fun x : Ω × ℂ => (x.1, I (x.1, x.2⁻¹))) :=
      measurable_fst.prodMk (hIm.comp (measurable_fst.prodMk measurable_snd.inv))
    have hQ := hQm.comp hj
    have hL := hLm.comp hj
    exact ((((Complex.measurable_im.comp hQ).const_mul p.a).sub
      ((Complex.measurable_im.comp hL).const_mul p.σ)).add
      ((Complex.measurable_re.comp hQ).const_mul p.b)).add_const _ |>.sub_const _
  have hBeq (ω : Ω) : EqOn (B ω) ((e ω).chartTerm p s) (points V) := by
    intro z hz
    have hw := jCoord_mem (hf ω) (hV ω hz)
    simp only [B, hJ ω z hz, extQ, extL, extDisc_of_ne _ hw.2, chart_jCoord (hf ω) (hV ω hz),
      PlaneRay.chartTerm]
  have hfacts (ω : Ω) := ray_window_facts (hg ω) p s V (hV ω)
  have hBc (ω : Ω) : ContinuousOn (B ω) (points V) := (hfacts ω).2.2.2.congr (hBeq ω)
  have hleft (ω : Ω) (z : ℂ) (hz : z ∈ points V) : G ω ((e ω).jCoord s z) = z := by
    rw [hG_eq ω (jCoord_mem (hf ω) (hV ω hz)), chart_jCoord (hf ω) (hV ω hz)]
  have hdom (w : ℂ) : MeasurableSet {ω | w ∈ (e ω).jCoord s '' points V} := by
    by_cases hw : w ∈ (puncDisc : Set ℂ)
    · have hE : {ω | w ∈ (e ω).jCoord s '' points V} = {ω | G ω w ∈ points V} := by
        ext ω
        constructor
        · rintro ⟨z, hz, rfl⟩
          change G ω ((e ω).jCoord s z) ∈ points V
          rwa [hleft ω z hz]
        · intro h
          exact ⟨G ω w, h, by rw [hG_eq ω hw, jCoord_chart (hf ω) hw]⟩
      rw [hE]
      exact hGm w V.isOpen.measurableSet
    · have hE : {ω | w ∈ (e ω).jCoord s '' points V} = ∅ := by
        ext ω
        simp only [mem_empty_iff_false, iff_false]
        rintro ⟨z, hz, rfl⟩
        exact hw (jCoord_mem (hf ω) (hV ω hz))
      rw [hE]
      exact MeasurableSet.empty
  have hM := N4_6FieldRandom.measurable_pullAdd_family (U := punctured) (V := V)
    (fun ω => (hfacts ω).1) (fun ω => (hfacts ω).2.1) (fun ω => (hfacts ω).2.2.1) hBc hleft
    hdom hGm hBm
  have hEq : (fun x : Ω × Fld punctured =>
      pullAdd V ((e x.1).jCoord s) ((e x.1).chartTerm p s) x.2) =
      fun x => pullAdd V ((e x.1).jCoord s) (B x.1) x.2 := by
    funext x
    exact N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) (hBeq x.1).symm
  rw [hEq]
  exact hM

/-- The physical reader of a punctured disk class is measurable for every law
whose ray marginal is the ray law. -/
theorem aemeasurable_reader {p : Seed} (hp : p.good)
    {Q : Measure (PlaneRay × ModField punctured p.r)} (hQ : Q.map Prod.fst = p.rayLaw)
    (s : ℝ) (V : Window) (hV : ∀ e : PlaneRay, e.generated → points V ⊆ e.exterior s) :
    AEMeasurable (fun x : PlaneRay × ModField punctured p.r =>
      reduceField p.r (pullAdd V (x.1.jCoord s) (x.1.chartTerm p s) x.2.rep)) Q := by
  have hr := seed_r_pos hp
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N25_2Pin.exists_mass_one (V := punctured) (by
    rw [points_punctured_disk]
    refine ⟨1 / 2, mem_puncDisc ?_ (by norm_num)⟩
    rw [Metric.mem_ball, dist_zero_right]
    norm_num)
  obtain ⟨E, hSB, hNE, c, hc, heg, heq⟩ := exists_measurable_code_representative (p := p) hp
  letI : StandardBorelSpace E := hSB
  letI : Nonempty E := hNE
  let e (a : E) := decodePlane a.1
  have hem : Measurable e := measurable_decodePlane.comp measurable_subtype_coe
  have hR : Measurable (fun x : ModField punctured p.r => x.rep) := measurable_rep_window hr hψ
  have hred : Measurable (reduceField (U := V) p.r) := fun _ h => h
  have hm := hred.comp ((measurable_disk_pull (e := e) hem heg p s V
    (fun a => hV (e a) (heg a))).comp
      ((hc.comp measurable_fst).prodMk (hR.comp measurable_snd) :
        Measurable (fun x : PlaneRay × ModField punctured p.r => (c x.1, x.2.rep))))
  have heq' : ∀ᵐ x ∂Q, e (c x.1) = x.1 := by
    have h : ∀ᵐ a ∂Q.map Prod.fst, e (c a) = a := by rw [hQ]; exact heq
    exact ae_of_ae_map (f := Prod.fst) (p := fun a : PlaneRay => e (c a) = a)
      measurable_fst.aemeasurable h
  refine hm.aemeasurable.congr ?_
  filter_upwards [heq'] with x hx
  exact congrArg (fun a : PlaneRay =>
    reduceField p.r (pullAdd V (a.jCoord s) (a.chartTerm p s) x.2.rep)) hx

/-- The random reciprocal rechart of a whole plane field. -/
theorem measurable_rechart_pull {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {e : Ω → PlaneRay} (he : Measurable e) (hg : ∀ ω, (e ω).generated) (p : Seed) (s : ℝ) :
    Measurable (fun x : Ω × Fld ⊤ => pullAdd punctured (localCoord ((e x.1).inv s))
      (fun z => -(e x.1).chartTerm p s (localCoord ((e x.1).inv s) z)) x.2) := by
  have hf (ω : Ω) := ((hg ω s).2.2.2 s le_rfl).2.1.1
  obtain ⟨I, hIm, hI, hIS⟩ := exists_measurable_recipInverse he hg s
  have hmem (ω : Ω) (z : ℂ) (hz : z ∈ points punctured) : z ∈ (puncDisc : Set ℂ) := by
    rwa [points_punctured_disk] at hz
  have hfacts (ω : Ω) := ray_disk_facts (hg ω) p s
  have hF (ω : Ω) (z : ℂ) (hz : z ∈ points punctured) :
      localCoord ((e ω).inv s) z ∈ (e ω).exterior s := (hfacts ω).2.2.1 hz
  have hJ (ω : Ω) (w : ℂ) (hw : w ∈ (e ω).exterior s) : (I (ω, w⁻¹) : ℂ) = (e ω).jCoord s w := by
    have hz := jCoord_mem (hf ω) hw
    have heq := recipChart_eq (hf ω) hz
    rw [chart_jCoord (hf ω) hw] at heq
    have hh := hI ω ⟨(e ω).jCoord s w, hz.1⟩
    change I (ω, recipChart ((e ω).inv s) ((e ω).jCoord s w)) = ⟨_, hz.1⟩ at hh
    rw [heq] at hh
    exact congrArg Subtype.val hh
  let G (ω : Ω) (w : ℂ) : ℂ := (I (ω, w⁻¹) : ℂ)
  have hGm (w : ℂ) : Measurable (fun ω => G ω w) :=
    measurable_subtype_coe.comp (hIm.comp (measurable_id.prodMk measurable_const))
  have hleft (ω : Ω) (z : ℂ) (hz : z ∈ points punctured) :
      G ω (localCoord ((e ω).inv s) z) = z := by
    change (I (ω, (localCoord ((e ω).inv s) z)⁻¹) : ℂ) = z
    rw [hJ ω _ (hF ω z hz)]
    exact jCoord_chart (hf ω) (hmem ω z hz)
  have hQm : Measurable (fun x : Ω × D => extQ (e x.1) s x.2) := by
    letI : LocallyCompactSpace D := Metric.isOpen_ball.locallyCompactSpace
    let f (ω : Ω) : C(D, ℂ) := ⟨fun w => extQ (e ω) s w, continuousOn_iff_continuous_restrict.1
      (differentiableOn_extDisc (hf ω) (extLog_Q_spec (hf ω)).1
        (extLog_Q_spec (hf ω)).2.1).continuousOn⟩
    have hm : Measurable f := ContinuousMap.measurable_iff_eval.2 fun w =>
      measurable_extQ_of_generated he hg s w.2
    exact continuous_eval.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hLm : Measurable (fun x : Ω × D => extL (e x.1) s x.2) := by
    letI : LocallyCompactSpace D := Metric.isOpen_ball.locallyCompactSpace
    let f (ω : Ω) : C(D, ℂ) := ⟨fun w => extL (e ω) s w, continuousOn_iff_continuous_restrict.1
      (differentiableOn_extDisc (hf ω) (extLog_L_spec (hf ω)).1
        (extLog_L_spec (hf ω)).2.1).continuousOn⟩
    have hm : Measurable f := ContinuousMap.measurable_iff_eval.2 fun w =>
      measurable_extL_of_generated he hg s w.2
    exact continuous_eval.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  let B (ω : Ω) (z : ℂ) : ℝ :=
    if h : z ∈ D then
      -(p.a * (extQ (e ω) s z).im - p.σ * (extL (e ω) s z).im +
        p.b * (extQ (e ω) s z).re + p.b * s - π * p.σ)
    else 0
  have hBm : Measurable (fun x : Ω × ℂ => B x.1 x.2) := by
    have hs : MeasurableSet {x : Ω × ℂ | x.2 ∈ D} :=
      measurable_snd (Metric.isOpen_ball.measurableSet : MeasurableSet D)
    refine Measurable.dite (s := {x : Ω × ℂ | x.2 ∈ D})
      (f := fun x => -(p.a * (extQ (e x.1.1) s x.1.2).im - p.σ * (extL (e x.1.1) s x.1.2).im +
        p.b * (extQ (e x.1.1) s x.1.2).re + p.b * s - π * p.σ))
      (g := fun _ => 0) ?_ measurable_const hs
    have hj : Measurable (fun x : {x : Ω × ℂ | x.2 ∈ D} => (x.1.1, (⟨x.1.2, x.2⟩ : D))) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
    have hQ := hQm.comp hj
    have hL := hLm.comp hj
    exact (((((Complex.measurable_im.comp hQ).const_mul p.a).sub
      ((Complex.measurable_im.comp hL).const_mul p.σ)).add
      ((Complex.measurable_re.comp hQ).const_mul p.b)).add_const _ |>.sub_const _).neg
  have hBeq (ω : Ω) : EqOn (B ω)
      (fun z => -(e ω).chartTerm p s (localCoord ((e ω).inv s) z)) (points punctured) := by
    intro z hz
    have hzD := hmem ω z hz
    have hw := hF ω z hz
    have hj : (e ω).jCoord s (localCoord ((e ω).inv s) z) = z := jCoord_chart (hf ω) hzD
    have hc : chart ((e ω).inv s) z = localCoord ((e ω).inv s) z := by
      have h := chart_jCoord (hf ω) hw
      rwa [hj] at h
    simp only [B, extQ, extL, extDisc_of_ne _ hzD.2, hc, PlaneRay.chartTerm, hj]
    exact dif_pos hzD.1
  have hBc (ω : Ω) : ContinuousOn (B ω) (points punctured) :=
    (hfacts ω).2.2.2.2.congr (hBeq ω)
  have hdom (w : ℂ) : MeasurableSet {ω | w ∈ localCoord ((e ω).inv s) '' points punctured} := by
    have hE : {ω | w ∈ localCoord ((e ω).inv s) '' points punctured} =
        {ω | w ≠ 0 ∧ w⁻¹ ∈ recipChart ((e ω).inv s) '' D} := by
      ext ω
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hw := hF ω z hz
        have hzD := jCoord_mem (hf ω) hw
        refine ⟨?_, (e ω).jCoord s (localCoord ((e ω).inv s) z), hzD.1, ?_⟩
        · have := (hfacts ω).2.2.2.1 hz
          rwa [points_deleted] at this
        · rw [recipChart_eq (hf ω) hzD, chart_jCoord (hf ω) hw]
      · rintro ⟨hw0, u, hu, huw⟩
        have hu0 : u ≠ 0 := by
          rintro rfl
          rw [recipChart_zero (hf ω)] at huw
          exact hw0 (inv_eq_zero.1 huw.symm)
        have huD : u ∈ (puncDisc : Set ℂ) := ⟨hu, hu0⟩
        refine ⟨u, by rw [points_punctured_disk]; exact huD, ?_⟩
        have h := recipChart_eq (hf ω) huD
        rw [huw] at h
        exact (inv_injective h).symm
    rw [hE]
    have hm : Measurable (fun ω : Ω => (ω, w⁻¹)) := measurable_id.prodMk measurable_const
    exact (MeasurableSet.const _).inter (hm hIS)
  have hM := N4_6FieldRandom.measurable_pullAdd_family (U := ⊤) (V := punctured)
    (fun ω => (hfacts ω).1) (fun ω => (hfacts ω).2.1) (fun _ _ _ => trivial) hBc hleft
    hdom hGm hBm
  have hEq : (fun x : Ω × Fld ⊤ => pullAdd punctured (localCoord ((e x.1).inv s))
      (fun z => -(e x.1).chartTerm p s (localCoord ((e x.1).inv s) z)) x.2) =
      fun x => pullAdd punctured (localCoord ((e x.1).inv s)) (B x.1) x.2 := by
    funext x
    exact N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) (hBeq x.1).symm
  rw [hEq]
  exact hM

/-- The physical rechart into the punctured disk coordinate is measurable for
every law whose ray marginal is the ray law. -/
theorem aemeasurable_rechart {p : Seed} (hp : p.good)
    {Q : Measure (PlanePair p)} (hQ : Q.map Prod.fst = p.rayLaw) (s : ℝ) :
    AEMeasurable (fun x : PlanePair p => (x.1, x.1.rechart p s x.2)) Q := by
  have hr := seed_r_pos hp
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N25_2Pin.exists_mass_one (V := (⊤ : Window))
    ⟨0, trivial⟩
  obtain ⟨E, hSB, hNE, c, hc, heg, heq⟩ := exists_measurable_code_representative (p := p) hp
  letI : StandardBorelSpace E := hSB
  letI : Nonempty E := hNE
  let e (a : E) := decodePlane a.1
  have hem : Measurable e := measurable_decodePlane.comp measurable_subtype_coe
  have hR : Measurable (fun x : WPField p.r => x.rep) := measurable_rep_window hr hψ
  have hred : Measurable (reduceField (U := punctured) p.r) := fun _ h => h
  have hm := hred.comp ((measurable_rechart_pull (e := e) hem heg p s).comp
      ((hc.comp measurable_fst).prodMk (hR.comp measurable_snd) :
        Measurable (fun x : PlanePair p => (c x.1, x.2.rep))))
  have heq' : ∀ᵐ x ∂Q, e (c x.1) = x.1 := by
    have h : ∀ᵐ a ∂Q.map Prod.fst, e (c a) = a := by rw [hQ]; exact heq
    exact ae_of_ae_map (f := Prod.fst) (p := fun a : PlaneRay => e (c a) = a)
      measurable_fst.aemeasurable h
  refine measurable_fst.aemeasurable.prodMk (hm.aemeasurable.congr ?_)
  filter_upwards [heq'] with x hx
  exact congrArg (fun a : PlaneRay =>
    reduceField p.r (pullAdd punctured (localCoord (a.inv s))
      (fun z => -a.chartTerm p s (localCoord (a.inv s) z)) x.2.rep)) hx

end IGBlueprint.Lib.N34_2
