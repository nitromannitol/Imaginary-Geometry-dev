import IGBlueprint.Lib.N30_5FinMixDefs
import IGBlueprint.Lib.N30_5FinMkFix
import IGBlueprint.Lib.N30_5FinMk
import IGBlueprint.Lib.N30_5FinRan
import IGBlueprint.Lib.N30_4FinJoiI
import IGBlueprint.Lib.N29_7FinRec
import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N26_1FinBank

/-!
# The field in the plane, given one complete ray

`plane_given`: on a standard space, the field of two rays in the plane, shifted by the integer of the second ray, is given the
complete trace of the second ray a Gaussian field with zero boundary values off the trace plus a harmonic function read from the trace.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P8f
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_5Fin IGBlueprint.Lib.N30_5FinFam
  IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_4FinJoi

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### One complete request -/

/-- The schedule of one complete request. -/
def fullOne (l : Fin n) : Schedule n 1 := fun _ => ⟨l, .full, false⟩

/-- The schedule of one complete request is adapted. -/
theorem adapted_one [NeZero n] {d : Survey n} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} (hs : d.samples P h γ) (lbl : Fin n) :
    Schedule.adapted d.b.U d.z P γ (fun _ => fullOne lbl) .all := by
  obtain ⟨hγ, hrg⟩ := ae_rays hs
  let s : Schedule n 1 := fullOne lbl
  refine ⟨aemeasurable_const, fun k => ?_⟩
  obtain ⟨F, hF, hFe⟩ := exists_old d.b.U d.z (m := 1) k
  obtain ⟨N, hN, hNe⟩ := exists_now d.b.U d.z (m := 1) k
  have hold : AEMeasurable (fun x => Request.report d.b.U d.z (γ x) ((List.ofFn s).take k) .all) P :=
    (hF.comp_aemeasurable (hγ.prodMk aemeasurable_const)).congr (hrg.mono fun x hx => hFe _ (gfam_of_rg hx) s)
  have hnow : AEMeasurable (fun x => Request.report d.b.U d.z (γ x) (nowL s k .full) .all) P :=
    (hN.comp_aemeasurable ((hγ.prodMk aemeasurable_const).prodMk aemeasurable_const)).congr
      (hrg.mono fun x hx => hNe _ (gfam_of_rg hx) s _)
  refine ⟨ae_of_all _ fun x => trivial, ⟨hold, fun _ => (lbl, false), measurable_const, ae_of_all _ fun x => ?_⟩,
    ⟨hnow, fun _ => false, measurable_const, ae_of_all _ fun x => rfl⟩, fun t => ?_⟩
  · show _ = (lbl, decide (RayCut.full = .seed)); simp
  · refine N22_1Fin.known_iff.2 ⟨⋂ l, N30_5FinMk.seesExit d.b.U d.z k l, MeasurableSet.iInter fun l =>
      N30_5FinMk.measurableSet_seesExit _ _, hrg.mono fun x hx => ?_⟩
    rw [mem_iInter]
    have h1 : ∀ l, Request.report d.b.U d.z (γ x) ((List.ofFn s).take k ++ [⟨lbl, .cut t, true⟩]) .all ∈
        N30_5FinMk.seesExit d.b.U d.z k l ↔ N30_5FinMk.et d.b.U d.z (γ x) lbl l ≤ t := fun l =>
      N30_5FinMk.mem_seesExit hx _ _ t true k l (by simp [k.2.le])
    refine Iff.trans ?_ (forall_congr' h1).symm
    show ¬ Ray.live (around d.b.U (d.z lbl)) (γ x lbl) t ↔ _
    rw [N30_5FinHel.live_iff (hx _), not_lt]
    show (⨆ l, (Ray.endTime (around d.b.U (d.z lbl)) (γ x lbl) l : EReal)) ≤ t ↔ _
    rw [iSup_le_iff]
    exact forall_congr' fun l => EReal.coe_le_coe_iff

theorem origin_one (z : Fin n → ℂ) (g : Fin n → Ray) (l : Fin n) :
    Request.origin ⊤ z g (List.ofFn (fullOne l)) = Ray.indices (around ⊤ (z l)) (g l) 0 := by
  simp [Request.origin, fullOne, Request.index, RayCut.index, RayCut.baseTime, Ray.indices]

theorem record_one (z : Fin n → ℂ) (g : Fin n → Ray) (l : Fin n) :
    Schedule.record ⊤ z g (fullOne l) .all =
      [(l, .full, true, Ray.addIndex (g l) (-(Ray.indices (around ⊤ (z l)) (g l) 0)))] := by
  have h := origin_one z g l
  unfold Schedule.record Request.report
  simp only [h]
  simp [fullOne, Request.shows, RayCut.sample]

theorem outside_one (z : Fin n → ℂ) (g : Fin n → Ray) (l : Fin n) :
    points (Schedule.outside ⊤ z g (fullOne l)) =
      points ⊤ \ closure (⋃ i, (Ray.geometry ⊤ (z l) (g l) i).finiteTrace) := by
  have h1 : (⋃ i : Fin 1, (fullOne l i).seen ⊤ z g) = ⋃ i, (Ray.geometry ⊤ (z l) (g l) i).finiteTrace := by
    show (⋃ _ : Fin 1, Ray.rangeAt ⊤ (z l) (g l)) = _
    exact iUnion_const _
  unfold Schedule.outside Schedule.union
  rw [h1, sdiff_self_inter]
  exact N27_1Fin.points_win ((⊤ : Window).isOpen.sdiff isClosed_closure)

/-! ### One ray in the plane -/

theorem ae_nice {p : Seed} (hp : p.good) (hk : p.q < 4) {z : ℂ} {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray}
    (hs : RaySample (.plane p.r) p P z θ h γ) :
    ∀ᵐ x ∂P, ∃ a : PlaneRay, N28_4Fin.Nice a ∧ ∃ j : ℤ, γ x = (a.addIndex j).sequence := by
  have h1 := hs.2.2
  rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)] at h1
  obtain ⟨e, hl, hj⟩ := h1
  have hN := N29_7Fin.ae_ray_nice hp hk
  rw [← N24_5.Closed.map_fst_entrance hp, ← hl.2] at hN
  filter_upwards [ae_of_ae_map hl.1 (ae_of_ae_map measurable_fst.aemeasurable hN), hj] with x hx ⟨j, _, hj⟩
  exact ⟨e x, hx.1, j, hj⟩

variable {a a' : PlaneRay}

theorem geometry_seq (h : N28_4Fin.Nice a) (z : ℂ) (j : ℤ) (k : ℕ) :
    Ray.geometry ⊤ z (a.addIndex j).sequence k = (a.exitPath (exhauster ⊤ k)).map (translate z) := by
  show ((((a.addIndex j).exitRay (exhauster ⊤ k))).exitPath (exhauster (around ⊤ z) k)).map _ = _
  rw [around_top rfl, N26_3Fin.exitPath_sequence (h.leaves k) j]

/-- With its index at the first exit removed, the sequence does not depend on the turns. -/
theorem reduced_seq (h : N28_4Fin.Nice a) (z : ℂ) (j : ℤ) :
    Ray.addIndex (a.addIndex j).sequence (-(Ray.indices (around ⊤ z) (a.addIndex j).sequence 0)) =
      (a.addIndex (-(a.index (a.exitTime (exhauster ⊤ 0))))).sequence := by
  have h1 : Ray.indices (around ⊤ z) (a.addIndex j).sequence 0 = a.index (a.exitTime (exhauster ⊤ 0)) + j := by
    unfold Ray.indices
    rw [around_top rfl, h.endTime j 0, ← N26_1Fin.index_addIndex]
    refine N26_1Fin.index_congr ?_
    show (a.addIndex j).U (min (a.exitTime (exhauster ⊤ 0)) (a.exitTime (exhauster ⊤ 0))) = _
    rw [min_self]
  rw [h1]
  funext k
  show ((a.addIndex j).addIndex _).exitRay _ = _
  rw [N25_1Fin.addIndex_addIndex]
  show (a.addIndex _).exitRay _ = (a.addIndex _).exitRay _
  congr 2
  ring

theorem eq_of_geometry (h : N28_4Fin.Nice a) (h' : N28_4Fin.Nice a') (z : ℂ) (j j' : ℤ)
    (he : Ray.geometry ⊤ z (a.addIndex j).sequence = Ray.geometry ⊤ z (a'.addIndex j').sequence) : a = a' := by
  refine N29_7Fin.eq_of_exitPath h h' fun k => ?_
  have h1 := congrFun he k
  rw [geometry_seq h, geometry_seq h'] at h1
  rw [← N26_3Fin.translate_cancel z (a.exitPath _), h1, N26_3Fin.translate_cancel]

/-! ### The conditional law -/

theorem measurable_one (l : Fin n) :
    Measurable fun a : Ray => ([(l, RayCut.full, true, a)] : Reports n) := by
  have h : Measurable fun a : Ray => (List.ofFn fun _ : Fin 1 => ((l, RayCut.full, true, a) : Fin n × RayCut × Bool × Ray)) :=
    N25_1.measurable_list_ofFn fun _ => measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  simpa using h

/-- The second ray with its index at the first exit removed. -/
def redRay (z : Fin 2 → ℂ) (g : Fin 2 → Ray) : Ray := Ray.addIndex (g 1) (-(Ray.indices (around ⊤ (z 1)) (g 1) 0))

/-- The points off a trace. -/
def offTrace (y : OpenPath) : Set ℂ := points ⊤ \ closure (⋃ i, (y i).finiteTrace)

/-- The survey of two rays of one field in the plane. -/
def twoRays (κ : ℝ) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) : Survey 2 := ⟨.plane (period κ), Seed.flow κ 0 0, z, θ⟩

/-- The run which asks for the second ray only. -/
def oneRun (κ : ℝ) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) :
    SurveyRun (twoRays κ z θ) 1 Ω := ⟨h, γ, fun _ => fullOne 1⟩

section
variable {κ : ℝ} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

theorem two_samples (hk : flowing κ) (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    (twoRays κ z θ).samples P h γ := ⟨N27_1.flow_good' hk, hk.2, Or.inl rfl, hg⟩

theorem record_run (x : Ω) : (oneRun κ z θ h γ).R x = [(1, RayCut.full, true, redRay z (γ x))] := record_one z (γ x) 1

theorem complement_run (x : Ω) : points ((oneRun κ z θ h γ).complement x) = offTrace (Ray.geometry ⊤ (z 1) (γ x 1)) :=
  outside_one z (γ x) 1

theorem aem_record (hk : flowing κ) (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    AEMeasurable (oneRun κ z θ h γ).R P := by
  have hs := two_samples hk hg
  exact N30_2Rec.aemeasurable_record_all (U := ⊤) (z := z) (γ := γ) (s := fun _ => fullOne 1) (adapted_one hs 1)

theorem aem_reduced (hk : flowing κ) (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    AEMeasurable (fun x => redRay z (γ x)) P := by
  refine ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry 0)))).comp_aemeasurable
    (aem_record hk hg)).congr (ae_of_all _ fun x => ?_)
  show (entry ((oneRun κ z θ h γ).R x) 0).2.2.2 = redRay z (γ x)
  rw [record_run]; rfl

theorem aem_index (hk : flowing κ) (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    AEMeasurable (fun x => Ray.indices (around ⊤ (z 1)) (γ x 1) 0) P := by
  have hs := two_samples hk hg
  have h1 := (measurable_enM (⊤ : Window) z).comp_aemeasurable
    ((ae_rays hs).1.prodMk (aemeasurable_const (b := (⟨1, .full, true⟩ : Request 2))))
  refine ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable h1).congr
    ((ae_rays hs).2.mono fun x hx => ?_)
  show (enM ⊤ z (γ x, ⟨1, .full, true⟩)).2.2.2 = _
  rw [enM_eq (gfam_of_rg hx)]
  simp [en, Ray.indices, Request.index, RayCut.index, RayCut.baseTime]

theorem ae_second_nice (hk : flowing κ) (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    ∀ᵐ x ∂P, ∃ a : PlaneRay, N28_4Fin.Nice a ∧ ∃ j : ℤ, γ x 1 = (a.addIndex j).sequence := by
  have hs1 : RaySample (.plane (Seed.flow κ 0 0).r) (Seed.flow κ 0 0) P (z 1) (θ 1) h (fun x => γ x 1) := by
    rw [N26_1Fin.flow_r κ hk]; exact hg.2.2.2.1 1
  exact ae_nice (N27_1.flow_good' hk) hk.2 hs1

theorem aem_trace (hk : flowing κ) (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    AEMeasurable (fun x => Ray.geometry ⊤ (z 1) (γ x 1)) P :=
  N28_4Fin.aem_geometry (b := .plane (period κ)) (z := z 1) (θ := θ 1) (h := h) (γ := fun x => γ x 1) hk hg.1 hg.2.1
    hg.2.2.1 (hg.2.2.2.1 1)

theorem redRay_seq {a : PlaneRay} (ha : N28_4Fin.Nice a) {j : ℤ} {g : Fin 2 → Ray} (hj : g 1 = (a.addIndex j).sequence) :
    redRay z g = (a.addIndex (-(a.index (a.exitTime (exhauster ⊤ 0))))).sequence := by
  unfold redRay
  rw [hj]; exact reduced_seq ha (z 1) j

/-- The reduced ray is read from the trace. -/
theorem exists_reader (hP : StdAe P) (hk : flowing κ) (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    ∃ G : OpenPath → Ray, Measurable G ∧ ∀ᵐ x ∂P, redRay z (γ x) = G (Ray.geometry ⊤ (z 1) (γ x 1)) := by
  have hPr : IsProbabilityMeasure P := hg.2.1
  have hN := ae_second_nice hk hg
  exact N26_1Fin.inj_factor hP (aem_trace hk hg) (aem_reduced hk hg) (c := fun (a : Ray) (k : ℕ) => rayCode (a k))
    (d := fun (s : ℕ → RayPath) (k : ℕ) => rayDecode (s k))
    (measurable_pi_iff.2 fun k => measurable_rayCode.comp (measurable_pi_apply k))
    (measurable_pi_iff.2 fun k => measurable_rayDecode.comp (measurable_pi_apply k))
    (hN.mono fun x ⟨a, ha, j, hj⟩ => by
      funext k
      show rayDecode (rayCode (redRay z (γ x) k)) = redRay z (γ x) k
      rw [redRay_seq ha hj]
      exact rayDecode_rayCode ((rg_plane (p := Seed.flow κ 0 0) ha.full _).adm k).good)
    hN (by
      rintro x ⟨a, ha, j, hj⟩ y ⟨a', ha', j', hj'⟩ hxy
      have h3 : a = a' := eq_of_geometry ha ha' (z 1) j j' (by
        have h4 : Ray.geometry ⊤ (z 1) (γ x 1) = Ray.geometry ⊤ (z 1) (γ y 1) := hxy
        rwa [hj, hj'] at h4)
      show redRay z (γ x) = redRay z (γ y)
      rw [redRay_seq ha hj, redRay_seq ha' hj', h3])

/-- The trace is read from the record. -/
def traceOf (z : Fin 2 → ℂ) (l : Reports 2) : OpenPath := fun k =>
  (exitCurve (exhauster ⊤ k) ((entry l 0).2.2.2 k)).map (translate (z 1))

theorem measurable_traceOf (z : Fin 2 → ℂ) : Measurable (traceOf z) := measurable_pi_iff.2 fun k =>
  (N26_3Fin.measurable_mapCurve (N30_2Trace.continuous_translate _)).comp ((measurable_exitCurve _).comp
    ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry 0))))))

theorem starts_of_adm {p : Seed} {V : Window} {e : PlaneRay} (h : Adm p V e) (n : ℤ) : e.addIndex n ∈ N22_1Fin.Starts :=
  starts_of (N26_1Fin.good_addIndex h.good _) h.tendsto

theorem trace_record (hk : flowing κ) (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    ∀ᵐ x ∂P, Ray.geometry ⊤ (z 1) (γ x 1) = traceOf z ((oneRun κ z θ h γ).R x) := by
  filter_upwards [(ae_rays (two_samples hk hg)).2] with x hx
  funext k
  show ((γ x 1 k).exitPath (exhauster (around ⊤ (z 1)) k)).map (translate (z 1)) =
    (exitCurve (exhauster ⊤ k) ((entry ((oneRun κ z θ h γ).R x) 0).2.2.2 k)).map (translate (z 1))
  have h2 : (entry ((oneRun κ z θ h γ).R x) 0).2.2.2 = redRay z (γ x) := by rw [record_run]; rfl
  rw [h2, show redRay z (γ x) k = (γ x 1 k).addIndex (-(Ray.indices (around ⊤ (z 1)) (γ x 1) 0)) from rfl,
    exitCurve_eq _ (starts_of_adm ((hx 1).adm k) _), around_top rfl]
  rfl

/-- The other seed is off the trace. -/
theorem ae_seed_off (hk : flowing κ) (hz : z 0 ≠ z 1)
    (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    ∀ᵐ x ∂P, z 0 ∈ offTrace (Ray.geometry ⊤ (z 1) (γ x 1)) := by
  have hs := two_samples hk hg
  filter_upwards [N30_4FinJoi.ae_seeds (r := oneRun κ z θ h γ) hs, N30_5Fin.ae_plane hs rfl, (ae_rays hs).2] with x h1 h2 h3
  refine ⟨mem_univ _, fun hc => ?_⟩
  obtain ⟨a, ha, j, hj⟩ := h2 1
  have hj' : γ x 1 = (a.addIndex j).sequence := hj
  have h4 : Ray.escapes ⊤ (z 1) (γ x 1) := by rw [hj']; exact N30_5Fin.escapes_plane rfl (z 1) ha j
  exact h1 1 0 hz (N30_5Fin.range_closed (U := ⊤) (z := z 1) (g := γ x 1)
    (fun K hK hKc => N30_5Fin.range_local (h3 1) h4 hK hKc) ⟨mem_univ _, hc⟩)

theorem ae_outside_admissible (hk : flowing κ) (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (Schedule.outside ⊤ z (γ x) (fullOne 1)) := by
  have hrg := (ae_rays (two_samples hk hg)).2
  exact N25_1.ae_zbAdmissible_outside (s := fun _ : Ω => fullOne (1 : Fin 2)) (j₀ := 0) (N27_1.flow_good' hk) hg.1 hg.2.2.2.1
    (hrg.mono fun x hx i k => ⟨⟨⟨((hx i).adm k).good.1, ((hx i).adm k).good.2.1⟩, ((hx i).adm k).good.2.2⟩, ((hx i).adm k).tendsto⟩)
    (hrg.mono fun x hx i => (hx i).cons) (ae_of_all _ fun x => by simp [fullOne]) (ae_of_all _ fun x => trivial)

/-- The conditional law given the record. -/
theorem given_record (hk : flowing κ) (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    ∃ f : Reports 2 → PlaneField, Measurable f ∧
      (∀ᵐ x ∂P, HarmonicDist (f ((oneRun κ z θ h γ).R x)) (points ((oneRun κ z θ h γ).complement x))) ∧
      GreenGiven P (readSigma P (oneRun κ z θ h γ).R) (oneRun κ z θ h γ).field (fun x => f ((oneRun κ z θ h γ).R x))
        (fun x => points ((oneRun κ z θ h γ).complement x)) := by
  have hs := two_samples hk hg
  obtain ⟨M₀, hM⟩ := markedFull (N30_5Fin.markedOn (twoRays κ z θ) 1) P (oneRun κ z θ h γ) ⟨hs, adapted_one hs 1, Or.inl rfl⟩
  have hpos : (oneRun κ z θ h γ).positive = univ := eq_univ_of_forall fun x => ⟨0, by simp [oneRun, fullOne]⟩
  unfold SurveyRun.marked at hM
  simp only [hpos, Measure.restrict_univ] at hM
  obtain ⟨-, -, -, -, ⟨-, f, hf, hfe⟩, hH, hGG, -⟩ := hM
  refine ⟨f, hf, ?_, N26_1Fin.greenGiven_congr hGG (hfe.mono fun _ h => h.symm) (ae_of_all _ fun _ => rfl)⟩
  filter_upwards [hH, hfe] with x h1 h2
  exact (congrArg (fun T : PlaneField => HarmonicDist T (points ((oneRun κ z θ h γ).complement x))) h2).mpr h1

theorem field_run (hk : flowing κ) : (oneRun κ z θ h γ).field =
    fun x => shift (h x) (-(Ray.indices (around ⊤ (z 1)) (γ x 1) 0 : ℝ) * period κ) := by
  funext x
  show shift (h x) (-((Request.origin ⊤ z (γ x) (List.ofFn (fullOne 1)) : ℤ) : ℝ) * (Seed.flow κ 0 0).r) = _
  rw [origin_one, N26_1Fin.flow_r κ hk]

end

/-- **The field in the plane given one complete ray.** -/
theorem plane_given {κ : ℝ} (hk : flowing κ) (hP : StdAe P) {z : Fin 2 → ℂ} (hz : z 0 ≠ z 1) {θ : Fin 2 → ℝ}
    {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hg : RayFamily (.plane (period κ)) (Seed.flow κ 0 0) P z θ h γ) :
    let e := fun x => Ray.geometry ⊤ (z 1) (γ x 1)
    let n₂ := fun x => Ray.indices (around ⊤ (z 1)) (γ x 1) 0
    AEMeasurable e P ∧ AEMeasurable n₂ P ∧ (∀ᵐ x ∂P, z 0 ∈ offTrace (e x)) ∧
    (∀ᵐ y ∂P.map e, ∀ A : Window, points A = offTrace y → LQGMetric.ZBAdmissible A) ∧
    ∃ M : OpenPath → PlaneField, Measurable M ∧ (∀ᵐ y ∂P.map e, HarmonicDist (M y) (offTrace y)) ∧
      GreenGiven P (readSigma P e) (fun x => shift (h x) (-(n₂ x : ℝ) * period κ)) (fun x => M (e x)) (fun x => offTrace (e x)) := by
  intro e n₂
  have hPr : IsProbabilityMeasure P := hg.2.1
  have hem : AEMeasurable e P := aem_trace hk hg
  obtain ⟨G, hG, hGe⟩ := exists_reader hP hk hg
  have hRr : Measurable fun y : OpenPath => ([(1, RayCut.full, true, G y)] : Reports 2) := (measurable_one 1).comp hG
  have hRe : ∀ᵐ x ∂P, (oneRun κ z θ h γ).R x = [(1, RayCut.full, true, G (e x))] :=
    hGe.mono fun x hx => by rw [record_run, hx]
  have hsig : readSigma P (oneRun κ z θ h γ).R = readSigma P e :=
    le_antisymm (N42_1Fin.readSigma_mono_of hRr hRe) (N42_1Fin.readSigma_mono_of (measurable_traceOf z) (trace_record hk hg))
  refine ⟨hem, aem_index hk hg, ae_seed_off hk hz hg, ?_, ?_⟩
  · refine N26_1Fin.ae_push hP hem ?_
    filter_upwards [ae_outside_admissible hk hg] with x hx A hA
    have h2 : A = Schedule.outside ⊤ z (γ x) (fullOne 1) :=
      TopologicalSpace.Opens.ext (hA.trans (outside_one z (γ x) 1).symm)
    rw [h2]; exact hx
  · obtain ⟨f, hf, hH, hGG⟩ := given_record hk hg
    refine ⟨fun y => f [(1, RayCut.full, true, G y)], hf.comp hRr, N26_1Fin.ae_push hP hem ?_, ?_⟩
    · filter_upwards [hH, hRe] with x h1 h2
      rw [← h2, ← complement_run (κ := κ) (θ := θ) (h := h) x]; exact h1
    · rw [hsig, field_run hk] at hGG
      exact N26_1Fin.greenGiven_congr hGG (hRe.mono fun x hx => congrArg f hx) (ae_of_all _ fun x => complement_run x)

end IGBlueprint.Lib.P8f
