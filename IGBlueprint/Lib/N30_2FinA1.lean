import IGBlueprint.Lib.N30_2FinA1Law
import IGBlueprint.Lib.N29_7FinStd

/-!
# Node 30.2, step A1: a run on a standard space

`canonical`: a run is moved to a space of fields, rays and schedules, which is almost standard. In the plane the
space carries the entrance rays, and the aligned lifts are chosen as a measurable function of ray and field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_2FinA1
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2FinG

/-! ### Codes -/

/-- The points of a set are coded in a standard Borel space. -/
def StdOn {A : Type} [MeasurableSpace A] (D : Set A) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (_ : StandardBorelSpace S) (c : A → S) (d : S → A),
    Measurable c ∧ Measurable d ∧ ∀ x ∈ D, d (c x) = x

section Codes

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

theorem StdOn.stdAe {D : Set A} (h : StdOn D) {P : Measure A} (hP : ∀ᵐ x ∂P, x ∈ D) : StdAe P := by
  obtain ⟨S, i, j, c, d, hc, hd, h⟩ := h
  exact ⟨S, i, j, c, d, hc, hd, hP.mono h⟩

theorem StdOn.univ [StandardBorelSpace A] : StdOn (univ : Set A) :=
  ⟨A, inferInstance, inferInstance, id, id, measurable_id, measurable_id, fun _ _ => rfl⟩

theorem StdOn.prod {D : Set A} {E : Set B} (h : StdOn D) (h' : StdOn E) : StdOn (D ×ˢ E) := by
  obtain ⟨S, _, _, c, d, hc, hd, h⟩ := h
  obtain ⟨S', _, _, c', d', hc', hd', h'⟩ := h'
  exact ⟨S × S', inferInstance, inferInstance, Prod.map c c', Prod.map d d', hc.prodMap hc', hd.prodMap hd',
    fun x hx => Prod.ext (h _ hx.1) (h' _ hx.2)⟩

theorem StdOn.pi {ι : Type} [Countable ι] {D : Set A} (h : StdOn D) : StdOn {f : ι → A | ∀ i, f i ∈ D} := by
  obtain ⟨S, _, _, c, d, hc, hd, h⟩ := h
  exact ⟨ι → S, inferInstance, inferInstance, fun f i => c (f i), fun f i => d (f i),
    measurable_pi_iff.2 fun i => hc.comp (measurable_pi_apply i),
    measurable_pi_iff.2 fun i => hd.comp (measurable_pi_apply i), fun f hf => funext fun i => h _ (hf i)⟩

theorem StdOn.of_code {D : Set A} {E : Set B} (h : StdOn E) {f : A → B} {g : B → A} (hf : Measurable f)
    (hg : Measurable g) (hE : ∀ x ∈ D, f x ∈ E) (hfg : ∀ x ∈ D, g (f x) = x) : StdOn D := by
  obtain ⟨S, i, j, c, d, hc, hd, h⟩ := h
  exact ⟨S, i, j, c ∘ f, g ∘ d, hc.comp hf, hg.comp hd, fun x hx => by
    show g (d (c (f x))) = x
    rw [h _ (hE x hx), hfg x hx]⟩

end Codes

theorem std_ray : StdOn Good :=
  ⟨RayPath, inferInstance, inferInstance, rayCode, rayDecode, measurable_rayCode, measurable_rayDecode,
    fun _ hx => rayDecode_rayCode hx⟩

theorem std_cut : StdOn (univ : Set RayCut) := by
  refine StdOn.of_code (B := Fin 3 × ℝ) StdOn.univ
    (f := fun c => (if c = .seed then 0 else if c = .full then 1 else 2, tcv c))
    (g := fun q => if q.1 = 0 then .seed else if q.1 = 1 then .full else .cut q.2) ?_ ?_ (fun _ _ => trivial) ?_
  · exact (Measurable.ite measurableSet_seed measurable_const
      (Measurable.ite measurableSet_fullCut measurable_const measurable_const)).prodMk measurable_tcv
  · exact Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_const
      (Measurable.ite (measurable_fst (measurableSet_singleton 1)) measurable_const
        (measurable_cutOf.comp measurable_snd))
  · intro c _
    cases c <;> simp [tcv]

variable {n m : ℕ}

theorem std_request : StdOn (univ : Set (Request n)) := by
  have h : StdOn ((univ : Set (Fin n)) ×ˢ (univ : Set RayCut) ×ˢ (univ : Set Bool)) :=
    StdOn.univ.prod (std_cut.prod StdOn.univ)
  refine h.of_code (f := fun r : Request n => (r.label, r.atCut, r.showMark)) (g := fun q => ⟨q.1, q.2.1, q.2.2⟩)
    (comap_measurable _) (measurable_comap_iff.2 measurable_id) (fun _ _ => ⟨trivial, trivial, trivial⟩)
    fun _ _ => rfl

theorem std_schedule : StdOn {s : Schedule n m | ∀ i, s i ∈ (univ : Set (Request n))} := std_request.pi

theorem std_field (U : Window) : StdOn (univ : Set (Fld U)) := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  exact StdOn.univ

/-! ### The transfer of a run -/

variable {d : Survey n} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The run on another space, from its coordinates.** -/
theorem canonical_of {r : SurveyRun d m Ω} (hs : d.samples P r.h r.γ)
    (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) (hc : r.compact P) {Ω' : Type} [mΩ' : MeasurableSpace Ω']
    {R : Ω → Ω'} (hR : Measurable R) (hstd : StdAe (P.map R)) (r' : SurveyRun d m Ω') (hh : Measurable r'.h)
    (hγ : Measurable r'.γ) (hs' : Measurable r'.s)
    (he : ∀ᵐ x ∂P, r'.h (R x) = r.h x ∧ r'.γ (R x) = r.γ x ∧ r'.s (R x) = r.s x)
    (hsam : ∀ i, RaySample d.b d.p (P.map R) (d.z i) (d.θ i) r'.h fun y => r'.γ y i) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (r' : SurveyRun d m Ω') (Ψ : Ω → Ω'),
      StdAe P' ∧ AEMeasurable Ψ P ∧ P.map Ψ = P' ∧ d.samples P' r'.h r'.γ ∧
      Schedule.adapted d.b.U d.z P' r'.γ r'.s .all ∧ r'.compact P' ∧
      ∀ᵐ x ∂P, r'.h (Ψ x) = r.h x ∧ r'.γ (Ψ x) = r.γ x ∧ r'.s (Ψ x) = r.s x := by
  obtain ⟨hγP, hrg⟩ := ae_rays hs
  obtain ⟨hp, hk, ho, hfit, hP, hhl, -, hind⟩ := hs
  refine ⟨Ω', mΩ', P.map R, r', R, hstd, hR.aemeasurable, rfl, ⟨hp, hk, ho, hfit,
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 hP, ⟨hh.aemeasurable, ?_⟩, hsam, ?_⟩, ?_, ?_, he⟩
  · rw [← hhl.2, Measure.map_map hh hR]
    exact Measure.map_congr (he.mono fun x hx => hx.1)
  · obtain ⟨K, hK, hK'⟩ := hind
    have h1 : (P.map R).map r'.h = P.map r.h := by
      rw [Measure.map_map hh hR]; exact Measure.map_congr (he.mono fun x hx => hx.1)
    refine ⟨K, (N9_4Fin.given_map hR hh hγ).2 ?_, by rw [h1]; exact hK'⟩
    exact N27_1Fin.given_congr (N25_1Fin.given_congr hK (he.mono fun x hx => hx.2.1.symm))
      (he.mono fun x hx => hx.1.symm)
  · refine adapted_of_law hγP ha.1 hγ.aemeasurable hs'.aemeasurable ?_ (hrg.mono fun x hx => gfam_of_rg hx) ha
    rw [Measure.map_map (hγ.prodMk hs') hR]
    exact Measure.map_congr (he.mono fun x hx => (Prod.ext hx.2.1 hx.2.2).symm)
  · have hm : MeasurableSet {s : Schedule n m | Schedule.noFull s} := by
      have : {s : Schedule n m | Schedule.noFull s} = ⋂ i, (fun s : Schedule n m => (s i).atCut) ⁻¹'
          {c | c = .full}ᶜ := by ext s; simp [Schedule.noFull]
      rw [this]
      exact MeasurableSet.iInter fun i => (measurable_atCut.comp (measurable_pi_apply i)) measurableSet_fullCut.compl
    refine (ae_map_iff hR.aemeasurable (hs' hm)).2 ?_
    filter_upwards [he, hc] with x h1 h2
    show Schedule.noFull (r'.s (R x))
    rw [h1.2.2]; exact h2

/-! ### Proper windows -/

theorem canonical_proper (hU : d.b.U ≠ ⊤) (r : SurveyRun d m Ω) (hs : d.samples P r.h r.γ)
    (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) (hc : r.compact P) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (r' : SurveyRun d m Ω') (Ψ : Ω → Ω'),
      StdAe P' ∧ AEMeasurable Ψ P ∧ P.map Ψ = P' ∧ d.samples P' r'.h r'.γ ∧
      Schedule.adapted d.b.U d.z P' r'.γ r'.s .all ∧ r'.compact P' ∧
      ∀ᵐ x ∂P, r'.h (Ψ x) = r.h x ∧ r'.γ (Ψ x) = r.γ x ∧ r'.s (Ψ x) = r.s x := by
  obtain ⟨hγ, hrg⟩ := ae_rays hs
  have hh : AEMeasurable r.h P := hs.2.2.2.2.2.1.1
  have hsam := hs.2.2.2.2.2.2.1
  set R : Ω → Fld d.b.U × (Fin n → Ray) × Schedule n m := fun x => (hh.mk r.h x, hγ.mk r.γ x, ha.1.mk r.s x) with hRd
  have hR : Measurable R := hh.measurable_mk.prodMk (hγ.measurable_mk.prodMk ha.1.measurable_mk)
  have hRe : ∀ᵐ x ∂P, R x = (r.h x, r.γ x, r.s x) := by
    filter_upwards [hh.ae_eq_mk, hγ.ae_eq_mk, ha.1.ae_eq_mk] with x h1 h2 h3
    exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)
  have hstd : StdAe (P.map R) := by
    refine ((std_field d.b.U).prod ((std_ray.pi (ι := ℕ)).pi (ι := Fin n) |>.prod std_schedule)).stdAe ?_
    refine (ae_map_iff hR.aemeasurable ?_).2 ?_
    · refine MeasurableSet.univ.prod (MeasurableSet.prod measurableSet_gfam ?_)
      simp
    · filter_upwards [hRe, hrg] with x h1 h2
      rw [h1]
      exact ⟨trivial, gfam_of_rg h2, fun _ => trivial⟩
  refine canonical_of hs ha hc hR hstd ⟨fun y => y.1, fun y => y.2.1, fun y => y.2.2⟩ measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    (hRe.mono fun x hx => by rw [hx]; exact ⟨rfl, rfl, rfl⟩) fun i => ?_
  obtain ⟨h1, h2, h3⟩ := hsam i
  rw [ite_eq_right hU] at h3
  refine ⟨h1, ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).aemeasurable, ?_⟩
  rw [ite_eq_right hU]
  have hm : Measurable fun y : Fld d.b.U × (Fin n → Ray) × Schedule n m =>
      (y.2.1 i, moveField (around d.b.U (d.z i)) (d.z i) (d.θ i * d.p.σ) y.1) :=
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
      ((N28_2Fin.measurable_moveField N28_2Fin.around_maps).comp measurable_fst)
  refine ⟨hm.aemeasurable, ?_⟩
  rw [← h3.2, Measure.map_map hm hR]
  refine Measure.map_congr (hRe.mono fun x hx => ?_)
  show (_, _) = _
  rw [hx]

/-! ### The plane -/

theorem canonical_plane (hU : d.b = .plane d.p.r) (r : SurveyRun d m Ω) (hs : d.samples P r.h r.γ)
    (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) (hc : r.compact P) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (r' : SurveyRun d m Ω') (Ψ : Ω → Ω'),
      StdAe P' ∧ AEMeasurable Ψ P ∧ P.map Ψ = P' ∧ d.samples P' r'.h r'.γ ∧
      Schedule.adapted d.b.U d.z P' r'.γ r'.s .all ∧ r'.compact P' ∧
      ∀ᵐ x ∂P, r'.h (Ψ x) = r.h x ∧ r'.γ (Ψ x) = r.γ x ∧ r'.s (Ψ x) = r.s x := by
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
  refine canonical_of hs ha hc hR hstd ⟨fun y => y.1, fun y i => T i y, fun y => y.2.2⟩ measurable_fst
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

/-- **Every run may be placed on a standard space.** -/
theorem canonical {n : ℕ} (d : Survey n) (m : ℕ) : N30_2Fin.Canonical d m := by
  intro Ω _ P r hs ha hc
  rcases bg_cases hs.2.2.2.1 with ⟨hU, -⟩ | ⟨-, hb⟩
  · exact canonical_proper hU r hs ha hc
  · exact canonical_plane hb r hs ha hc

end IGBlueprint.Lib.N30_2FinA1
