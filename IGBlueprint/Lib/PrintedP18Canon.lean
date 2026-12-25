import IGBlueprint.Lib.N30_2FinA1
import IGBlueprint.Lib.N30_5FinAsm

/-!
# A legal run in the plane on a standard space

`canonical_legal`: a legal run in the plane is moved to a space which is almost standard, and it stays legal
there. This is `N30_2FinA1.canonical_plane` for runs which may contain complete lines. The two rules for the
schedule (geometric, or with the earlier integers) are seen on the joint law of the rays and the schedule.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P18Canon
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_2FinA1

variable {n m : ℕ}

section Law

variable {U : Window} {z : Fin n → ℂ} {p : Seed}
  {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {γ : Ω → Fin n → Ray} {γ' : Ω' → Fin n → Ray} {s : Ω → Schedule n m} {s' : Ω' → Schedule n m}

/-- An event of the rays and the schedule passes to another pair with the same joint law. -/
theorem law_tr (hγ : AEMeasurable γ P) (hs : AEMeasurable s P) (hγ' : AEMeasurable γ' P')
    (hs' : AEMeasurable s' P') (he : P.map (fun x => (γ x, s x)) = P'.map fun y => (γ' y, s' y))
    {E : (Fin n → Ray) × Schedule n m → Prop} (hE : Measurable E) (h : ∀ᵐ x ∂P, E (γ x, s x)) :
    ∀ᵐ y ∂P', E (γ' y, s' y) := by
  have h1 := (ae_map_iff (hγ.prodMk hs) (measurableSet_setOfPred.2 hE)).2 h
  rw [he] at h1
  exact (ae_map_iff (hγ'.prodMk hs') (measurableSet_setOfPred.2 hE)).1 h1

/-- **A schedule adapted to the geometric records is seen on the joint law.** -/
theorem geo_of_law (hγ : AEMeasurable γ P) (hs : AEMeasurable s P) (hγ' : AEMeasurable γ' P')
    (hs' : AEMeasurable s' P') (he : P.map (fun x => (γ x, s x)) = P'.map fun y => (γ' y, s' y))
    (hr : ∀ᵐ x ∂P, ∀ i, Rg p (around U (z i)) (γ x i)) (hr' : ∀ᵐ y ∂P', ∀ i, Rg p (around U (z i)) (γ' y i))
    (ha : Schedule.adapted U z P γ s .geometric) : Schedule.adapted U z P' γ' s' .geometric := by
  refine ⟨hs', fun j => ?_⟩
  obtain ⟨h1, ⟨-, f, hf, hfe⟩, ⟨-, f', hf', hfe'⟩, h4⟩ := ha.2 j
  obtain ⟨F₀, hF₀, hF₀e⟩ := exists_old U z (m := m) j
  obtain ⟨N₀, hN₀, hN₀e⟩ := exists_now U z (m := m) j
  have hT := measurable_toGeo U z
  have hF : Measurable fun q => toGeo U z (F₀ q) := hT.comp hF₀
  have hN : Measurable fun q => toGeo U z (N₀ q) := hT.comp hN₀
  have hFe : ∀ g : Fin n → Ray, (∀ i, Rg p (around U (z i)) (g i)) → ∀ s : Schedule n m,
      toGeo U z (F₀ (g, s)) = Request.report U z g ((List.ofFn s).take j) .geometric := fun g h s => by
    rw [hF₀e g (gfam_of_rg h), report_geo h]
  have hNe : ∀ g : Fin n → Ray, (∀ i, Rg p (around U (z i)) (g i)) → ∀ (s : Schedule n m) (c : RayCut),
      toGeo U z (N₀ ((g, s), c)) = Request.report U z g (nowL s j c) .geometric := fun g h s c => by
    rw [hN₀e g (gfam_of_rg h), report_geo h]
  have hj : Measurable fun q : (Fin n → Ray) × Schedule n m => q.2 j :=
    (measurable_pi_apply j).comp measurable_snd
  have hq : Measurable fun q : (Fin n → Ray) × Schedule n m => (q.1, q.2 j) := measurable_fst.prodMk hj
  have hc : Measurable fun q : (Fin n → Ray) × Schedule n m => (q.2 j).atCut := measurable_atCut.comp hj
  have hNc : Measurable fun q : (Fin n → Ray) × Schedule n m => toGeo U z (N₀ (q, (q.2 j).atCut)) :=
    hN.comp (measurable_id.prodMk hc)
  refine ⟨?_, ⟨?_, f, hf, ?_⟩, ⟨?_, f', hf', ?_⟩, fun t => ?_⟩
  · have h5 := law_tr hγ hs hγ' hs' he ((meas_validM (U := U) (z := z)).comp hq) (by
      filter_upwards [hr, h1] with x h2 h3 using (validM_iff (q := (γ x, s x j)) (gfam_of_rg h2)).2 h3)
    filter_upwards [hr', h5] with y h2 h3 using (validM_iff (q := (γ' y, s' y j)) (gfam_of_rg h2)).1 h3
  · exact (hF.comp_aemeasurable (hγ'.prodMk hs')).congr (hr'.mono fun y hy => hFe _ hy _)
  · have h5 := law_tr hγ hs hγ' hs' he
      (E := fun q => f (toGeo U z (F₀ q)) = ((q.2 j).label, decide ((q.2 j).atCut = .seed)))
      (meas_eq (hf.comp hF) ((measurable_label.comp hj).prodMk (meas_flag hc))) (by
        filter_upwards [hr, hfe] with x h2 h3
        rw [hFe _ h2]; exact h3)
    filter_upwards [hr', h5] with y h2 h3
    rw [hFe _ h2] at h3; exact h3
  · exact (hNc.comp_aemeasurable (hγ'.prodMk hs')).congr (hr'.mono fun y hy => hNe _ hy _ _)
  · have h5 := law_tr hγ hs hγ' hs' he
      (E := fun q => f' (toGeo U z (N₀ (q, (q.2 j).atCut))) = (q.2 j).showMark)
      (meas_eq (hf'.comp hNc) ((measurable_snd.comp (measurable_snd.comp (comap_measurable
        fun r : Request n => (r.label, r.atCut, r.showMark)))).comp hj)) (by
        filter_upwards [hr, hfe'] with x h2 h3
        rw [hNe _ h2]; exact h3)
    filter_upwards [hr', h5] with y h2 h3
    rw [hNe _ h2] at h3; exact h3
  · obtain ⟨C, hC, hCe⟩ := known_iff.1 (h4 t)
    refine known_iff.2 ⟨C, hC, ?_⟩
    have h5 := law_tr hγ hs hγ' hs' he
      (E := fun q => TimeM U z t (q.1, q.2 j) ↔ toGeo U z (N₀ (q, .cut t)) ∈ C)
      (((meas_timeM (U := U) (z := z) t).comp hq).iff (measurableSet_setOfPred.1
        ((hN.comp (measurable_id.prodMk measurable_const)) hC))) (by
        filter_upwards [hr, hCe] with x h2 h3
        rw [hNe _ h2]; exact (timeM_iff (q := (γ x, s x j)) (gfam_of_rg h2)).trans h3)
    filter_upwards [hr', h5] with y h2 h3
    rw [hNe _ h2] at h3; exact (timeM_iff (q := (γ' y, s' y j)) (gfam_of_rg h2)).symm.trans h3

/-- **The rule with the earlier integers is seen on the joint law.** -/
theorem held_of_law (hγ : AEMeasurable γ P) (hs : AEMeasurable s P) (hγ' : AEMeasurable γ' P')
    (hs' : AEMeasurable s' P') (he : P.map (fun x => (γ x, s x)) = P'.map fun y => (γ' y, s' y))
    (hr : ∀ᵐ x ∂P, ∀ i, Rg p (around U (z i)) (γ x i)) (hr' : ∀ᵐ y ∂P', ∀ i, Rg p (around U (z i)) (γ' y i))
    (j : Fin m) (t : ℝ)
    (ha : Known P (observed fun x => (Request.report U z (γ x) ((List.ofFn (s x)).take j.val) .all,
        Request.report U z (γ x) [⟨(s x j).label, .cut t, false⟩] .geometric))
      {x | (s x j).atCut.byTime (around U (z (s x j).label)) (γ x (s x j).label) t}) :
    Known P' (observed fun x => (Request.report U z (γ' x) ((List.ofFn (s' x)).take j.val) .all,
        Request.report U z (γ' x) [⟨(s' x j).label, .cut t, false⟩] .geometric))
      {x | (s' x j).atCut.byTime (around U (z (s' x j).label)) (γ' x (s' x j).label) t} := by
  obtain ⟨F, hF, hFe⟩ := exists_old U z (m := m) j
  obtain ⟨S, hS, hSe⟩ := exists_state U z (n := n) 1
  have hT := measurable_toGeo U z
  have hj : Measurable fun q : (Fin n → Ray) × Schedule n m => q.2 j :=
    (measurable_pi_apply j).comp measurable_snd
  have hq : Measurable fun q : (Fin n → Ray) × Schedule n m => (q.1, q.2 j) := measurable_fst.prodMk hj
  have h1 : Measurable fun q : (Fin n → Ray) × Schedule n m =>
      toGeo U z (S (q.1, fun _ => ⟨(q.2 j).label, .cut t, true⟩)).1 := by
    refine hT.comp (measurable_fst.comp (hS.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => ?_))))
    exact measurable_mkReq.comp ((measurable_label.comp hj).prodMk measurable_const)
  have h1e : ∀ g : Fin n → Ray, (∀ i, Rg p (around U (z i)) (g i)) → ∀ s : Schedule n m,
      toGeo U z (S (g, fun _ => ⟨(s j).label, .cut t, true⟩)).1 =
        Request.report U z g [⟨(s j).label, .cut t, false⟩] .geometric := fun g h s => by
    have h2 : (S (g, fun _ => ⟨(s j).label, .cut t, true⟩)).1 =
        Request.report U z g (List.ofFn fun _ : Fin 1 => ⟨(s j).label, .cut t, true⟩) .all :=
      congrArg Prod.fst (hSe g (gfam_of_rg h) _)
    rw [h2, ← report_geo h]
    simp [Request.report, Request.shows, Request.index]
  obtain ⟨C, hC, hCe⟩ := known_iff.1 ha
  refine known_iff.2 ⟨C, hC, ?_⟩
  have h5 := law_tr hγ hs hγ' hs' he
    (E := fun q => TimeM U z t (q.1, q.2 j) ↔
      (F q, toGeo U z (S (q.1, fun _ => ⟨(q.2 j).label, .cut t, true⟩)).1) ∈ C)
    (((meas_timeM (U := U) (z := z) t).comp hq).iff (measurableSet_setOfPred.1 ((hF.prodMk h1) hC))) (by
      filter_upwards [hr, hCe] with x h2 h3
      rw [h1e _ h2, hFe _ (gfam_of_rg h2)]
      exact (timeM_iff (q := (γ x, s x j)) (gfam_of_rg h2)).trans h3)
  filter_upwards [hr', h5] with y h2 h3
  rw [h1e _ h2, hFe _ (gfam_of_rg h2)] at h3
  exact (timeM_iff (q := (γ' y, s' y j)) (gfam_of_rg h2)).symm.trans h3

end Law

variable {d : Survey n} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The run on another space, from its coordinates.** -/
theorem legal_of {r : SurveyRun d m Ω} (hl : r.legal P) {Ω' : Type} [mΩ' : MeasurableSpace Ω']
    {R : Ω → Ω'} (hR : Measurable R) (hstd : StdAe (P.map R)) (r' : SurveyRun d m Ω') (hh : Measurable r'.h)
    (hγ : Measurable r'.γ) (hs' : Measurable r'.s)
    (he : ∀ᵐ x ∂P, r'.h (R x) = r.h x ∧ r'.γ (R x) = r.γ x ∧ r'.s (R x) = r.s x)
    (hsam : ∀ i, RaySample d.b d.p (P.map R) (d.z i) (d.θ i) r'.h fun y => r'.γ y i) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (r' : SurveyRun d m Ω') (Ψ : Ω → Ω'),
      StdAe P' ∧ AEMeasurable Ψ P ∧ P.map Ψ = P' ∧ r'.legal P' ∧
      ∀ᵐ x ∂P, r'.h (Ψ x) = r.h x ∧ r'.γ (Ψ x) = r.γ x ∧ r'.s (Ψ x) = r.s x := by
  have hs := hl.1
  have hms : AEMeasurable r.s P := (N30_5Fin.adapted_of_legal hl).1
  obtain ⟨hγP, hrg⟩ := ae_rays hs
  obtain ⟨hp, hk, ho, hfit, hP, hhl, -, hind⟩ := hs
  have hs2 : d.samples (P.map R) r'.h r'.γ := by
    refine ⟨hp, hk, ho, hfit, (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 hP,
      ⟨hh.aemeasurable, ?_⟩, hsam, ?_⟩
    · rw [← hhl.2, Measure.map_map hh hR]
      exact Measure.map_congr (he.mono fun x hx => hx.1)
    · obtain ⟨K, hK, hK'⟩ := hind
      have h1 : (P.map R).map r'.h = P.map r.h := by
        rw [Measure.map_map hh hR]; exact Measure.map_congr (he.mono fun x hx => hx.1)
      refine ⟨K, (N9_4Fin.given_map hR hh hγ).2 ?_, by rw [h1]; exact hK'⟩
      exact N27_1Fin.given_congr (N25_1Fin.given_congr hK (he.mono fun x hx => hx.2.1.symm))
        (he.mono fun x hx => hx.1.symm)
  have hj : P.map (fun x => (r.γ x, r.s x)) = (P.map R).map fun y => (r'.γ y, r'.s y) := by
    rw [Measure.map_map (hγ.prodMk hs') hR]
    exact Measure.map_congr (he.mono fun x hx => (Prod.ext hx.2.1 hx.2.2).symm)
  have hrg' := (ae_rays hs2).2
  refine ⟨Ω', mΩ', P.map R, r', R, hstd, hR.aemeasurable, rfl, ⟨hs2, ?_⟩, he⟩
  rcases hl.2 with hg | hh2
  · exact Or.inl (geo_of_law hγP hms hγ.aemeasurable hs'.aemeasurable hj hrg hrg' hg)
  · refine Or.inr ⟨adapted_of_law hγP hms hγ.aemeasurable hs'.aemeasurable hj
      (hrg.mono fun x hx => gfam_of_rg hx) hh2.1, fun j t => ?_⟩
    exact held_of_law hγP hms hγ.aemeasurable hs'.aemeasurable hj hrg hrg' j t (hh2.2 j t)

/-- **A legal run in the plane on a standard space.** -/
theorem canonical_legal (hU : d.b = .plane d.p.r) (r : SurveyRun d m Ω) (hleg : r.legal P) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (r' : SurveyRun d m Ω') (Ψ : Ω → Ω'),
      StdAe P' ∧ AEMeasurable Ψ P ∧ P.map Ψ = P' ∧ r'.legal P' ∧
      ∀ᵐ x ∂P, r'.h (Ψ x) = r.h x ∧ r'.γ (Ψ x) = r.γ x ∧ r'.s (Ψ x) = r.s x := by
  have hs := hleg.1
  have ha := N30_5Fin.adapted_of_legal hleg
  obtain ⟨b, p, z, θ⟩ := d
  obtain rfl : b = .plane p.r := hU
  have hp : p.good := hs.1
  have hk : p.q < 4 := hs.2.1
  have hh : AEMeasurable (β := PlaneField) r.h P := hs.2.2.2.2.2.1.1
  have hsam := hs.2.2.2.2.2.2.1
  have hsam' : ∀ i, ∃ e : Ω → PlaneRay,
      HasLawOn P (fun x => (e x, reduceField p.r (moveField ⊤ (z i) (θ i * p.σ) (r.h x)))) (entrance p) ∧
      ∀ᵐ x ∂P, ∃ j : ℤ, ((e x).addIndex j).aligned p (moveField ⊤ (z i) (θ i * p.σ) (r.h x)) ∧
        r.γ x i = ((e x).addIndex j).sequence := fun i => by
    have h1 := (hsam i).2.2
    rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)] at h1
    exact h1
  choose e hlaw hal0 using hsam'
  have hem : ∀ i, AEMeasurable (e i) P := fun i => measurable_fst.comp_aemeasurable (hlaw i).1
  set R : Ω → PlaneField × (Fin n → PlaneRay) × Schedule n m := fun x =>
    (hh.mk r.h x, fun i => (hem i).mk (e i) x, ha.1.mk r.s x) with hRd
  have hR : Measurable R := hh.measurable_mk.prodMk
    ((measurable_pi_iff.2 fun i => (hem i).measurable_mk).prodMk ha.1.measurable_mk)
  have hRe : ∀ᵐ x ∂P, R x = (r.h x, fun i => e i x, r.s x) := by
    filter_upwards [hh.ae_eq_mk, ae_all_iff.2 fun i => (hem i).ae_eq_mk, ha.1.ae_eq_mk] with x h1 h2 h3
    exact Prod.ext h1.symm (Prod.ext (funext fun i => (h2 i).symm) h3.symm)
  -- the coordinates
  have hmv : ∀ i, Measurable fun g : PlaneField => moveField (U := ⊤) ⊤ (z i) (θ i * p.σ) g := fun i =>
    N28_2Fin.measurable_moveField fun w _ => trivial
  have hf : ∀ i, Measurable fun y : PlaneField × (Fin n → PlaneRay) × Schedule n m =>
      moveField (U := ⊤) ⊤ (z i) (θ i * p.σ) y.1 := fun i => (hmv i).comp measurable_fst
  have hr : ∀ i, Measurable fun y : PlaneField × (Fin n → PlaneRay) × Schedule n m => y.2.1 i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hm : ∀ i, Measurable fun y : PlaneField × (Fin n → PlaneRay) × Schedule n m =>
      (y.2.1 i, reduceField p.r (moveField (U := ⊤) ⊤ (z i) (θ i * p.σ) y.1)) := fun i =>
    (hr i).prodMk ((measurable_reduceField p.r).comp (hf i))
  have hl : ∀ i, (P.map R).map (fun y => (y.2.1 i, reduceField p.r (moveField (U := ⊤) ⊤ (z i) (θ i * p.σ) y.1))) =
      entrance p := fun i => by
    rw [← (hlaw i).2, Measure.map_map (hm i) hR]
    refine Measure.map_congr (hRe.mono fun x hx => ?_)
    show ((R x).2.1 i, reduceField p.r (moveField (U := ⊤) ⊤ (z i) (θ i * p.σ) (R x).1)) = _
    rw [hx]; rfl
  have hray : ∀ i, (P.map R).map (fun y => y.2.1 i) = p.rayLaw := fun i => by
    rw [← N24_5.Closed.map_fst_entrance hp, ← hl i, Measure.map_map measurable_fst (hm i)]; rfl
  have hae : ∀ (i : Fin n) {Q : PlaneRay → Prop}, (∀ᵐ a ∂p.rayLaw, Q a) → ∀ᵐ y ∂P.map R, Q (y.2.1 i) := by
    intro i Q hQ
    rw [← hray i] at hQ
    exact ae_of_ae_map (hr i).aemeasurable hQ
  have hN := N29_7Fin.ae_ray_nice hp hk
  have hgc : ∀ᵐ a ∂p.rayLaw, a.generated ∧ Continuous a.X := hN.mono fun a ha => ⟨ha.2.gen, ha.1.full.st.1.2.2⟩
  have hsel := fun i => N29_2.exists_measurable_alignedSequence (P := P.map R) hp
    (fun y : PlaneField × (Fin n → PlaneRay) × Schedule n m => y.2.1 i)
    (fun y => moveField (U := ⊤) ⊤ (z i) (θ i * p.σ) y.1) (hr i) (hf i)
    (hae i hgc)
  choose T hTm hT using hsel
  have hal : ∀ i, ∀ᵐ y ∂P.map R, ∃ j : ℤ,
      ((y.2.1 i).addIndex j).aligned p (moveField (U := ⊤) ⊤ (z i) (θ i * p.σ) y.1) ∧
      T i y = ((y.2.1 i).addIndex j).sequence := by
    intro i
    have h1 := N28_4Fin.ae_entrance_aligned hp
    rw [← hl i] at h1
    filter_upwards [ae_of_ae_map (hm i).aemeasurable h1, hT i, hae i hN] with y ⟨j, hj⟩ h3 h4
    obtain ⟨m, hm'⟩ := exists_turn_rep (N21_3Fin.r_pos hp) (moveField (U := ⊤) ⊤ (z i) (θ i * p.σ) y.1)
    have h5 := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated h4.2.gen 0).1 hj m
    rw [← hm'] at h5
    exact ⟨j + m, h5, h3 _ h5⟩
  have hstd : StdAe (P.map R) := by
    refine ((std_field ⊤).prod ((std_ray.pi (ι := Fin n)).prod std_schedule)).stdAe ?_
    filter_upwards [ae_all_iff.2 fun i => hae i hN] with y hy
    exact ⟨trivial, fun i => (hy i).1.full.st.1, fun _ => trivial⟩
  refine legal_of hleg hR hstd ⟨fun y => y.1, fun y i => T i y, fun y => y.2.2⟩ measurable_fst
    (measurable_pi_iff.2 hTm) (measurable_snd.comp measurable_snd) ?_ fun i => ?_
  · filter_upwards [ae_all_iff.2 hal0, hRe, ae_of_ae_map hR.aemeasurable (ae_all_iff.2 hT)] with x h1 h2 h3
    refine ⟨by rw [h2], funext fun i => ?_, by rw [h2]⟩
    obtain ⟨j, hj, hj'⟩ := h1 i
    have h4 := h3 i j
    rw [h2] at h4
    show T i (R x) = r.γ x i
    rw [h2, h4 hj, hj']
  · refine ⟨(hsam i).1, (hTm i).aemeasurable, ?_⟩
    rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)]
    exact ⟨fun y => y.2.1 i, ⟨(hm i).aemeasurable, hl i⟩, hal i⟩

end IGBlueprint.Lib.P18Canon
