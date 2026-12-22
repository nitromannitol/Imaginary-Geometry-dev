import IGBlueprint.Lib.N27_3_StopProper
import IGBlueprint.Lib.N27_3_StopPlane

/-! Node 27.3, slit transfer: the opening tests at the disk stop, with a target set that may
depend on the stopped history. These are `stop_cut`, `stop_sample` and `stop_proper` of the two
imported files with the target taken in the product of the history and the read pair. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

section Plane

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1 LQGMetric
open IGBlueprint.Lib.N21_1Pair (points_diskWin)
open IGBlueprint.Lib.N21_2 (turnRadial)
open IGBlueprint.Lib.N22_1 (MarkedHistory markedObservation)
open IGBlueprint.Lib.N25_6 (RawDiskPair rawWindowRead absoluteDiskRead)

private theorem cis_split (a b : ℝ) : cis a = cis (a - b) * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_cis_one (u : ℝ) : ‖cis u‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I u

private theorem cis_ne (u : ℝ) : cis u ≠ 0 := fun h => by
  simpa [h] using norm_cis_one u

private theorem middle_sub_outer {N : Nest} (hN : N.valid) :
    points N.middle.inside ⊆ closure (points N.outer.inside) :=
  (N27_1.points_subset_of_within hN.2.2.2.2).trans subset_closure

private theorem middle_upper {N : Nest} (hN : N.valid) :
    points N.middle.inside ⊆ {z : ℂ | 0 < z.im} := by
  have hsub : points N.middle.inside ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz =>
    N25_6.cap_closure_Hbar hN.2.2.1 (middle_sub_outer hN hz)
  have := interior_maximal hsub N.middle.inside.isOpen
  rwa [Complex.interior_setOf_le_im] at this

/-- The fixed rotated chart is a conformal map of the middle window into the punctured disk. -/
private theorem rot_chart {o : Opening} {N : Nest} (hN : N.valid) (hu : o.usable N) (Δ : ℝ) :
    DifferentiableOn ℂ (fun v => cis Δ * o.f v) (points N.middle.inside) ∧
      InjOn (fun v => cis Δ * o.f v) (points N.middle.inside) ∧
      MapsTo (fun v => cis Δ * o.f v) (points N.middle.inside) (points punctured) := by
  have hz : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
  have hz0 : o.z ≠ 0 := fun h => by simp [h] at hz
  have hstar : ∀ v : ℂ, 0 < v.im → v - star o.z ≠ 0 := by
    intro v hv h
    have he := congrArg Complex.im h
    simp at he
    linarith
  refine ⟨fun v hv => ?_, fun a ha b hb hab => ?_, fun v hv => ?_⟩
  · have hv' : v - star o.z ≠ 0 := hstar v (middle_upper hN hv)
    have : DifferentiableAt ℂ (fun v => cis Δ * (o.poleImage * (v - o.z) / (v - star o.z))) v := by
      apply DifferentiableAt.const_mul
      exact DifferentiableAt.div (by fun_prop) (by fun_prop) hv'
    exact this.differentiableWithinAt
  · have hH : ∀ u ∈ points N.middle.inside, u ∈ QuantumZipper.Hbar := fun u hu' =>
      le_of_lt (show (0 : ℝ) < u.im from middle_upper hN hu')
    have hfab : o.f a = o.f b := mul_left_cancel₀ (cis_ne Δ) hab
    have h1 := ((N25_6.opening_closed_specs o hz).2.2.1 a (hH a ha)).2
    have h2 := ((N25_6.opening_closed_specs o hz).2.2.1 b (hH b hb)).2
    rw [← h1, ← h2, hfab]
  · have hv0 : 0 < v.im := middle_upper hN hv
    have hpole : ‖o.poleImage‖ = 1 := by
      unfold Opening.poleImage
      rw [norm_div, norm_mul, norm_cis_one, norm_star, one_mul, div_self (norm_ne_zero_iff.2 hz0)]
    have hlt : ‖v - o.z‖ < ‖v - star o.z‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) ?_
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [mul_pos hv0 hz]
    have hne : v ≠ o.z := fun h => by
      exact hu.2.2 (h ▸ middle_sub_outer hN hv)
    have hdpos : 0 < ‖v - star o.z‖ := norm_pos_iff.2 (hstar v hv0)
    have hnorm : ‖cis Δ * o.f v‖ = ‖v - o.z‖ / ‖v - star o.z‖ := by
      show ‖cis Δ * (o.poleImage * (v - o.z) / (v - star o.z))‖ = _
      rw [norm_mul, norm_cis_one, one_mul, norm_div, norm_mul, hpole, one_mul]
    rw [N24_1.points_punctured]
    refine ⟨?_, ?_⟩
    · show cis Δ * o.f v ∈ Metric.ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, hnorm, div_lt_one hdpos]
      exact hlt
    · intro h0
      have : ‖cis Δ * o.f v‖ = 0 := by rw [show cis Δ * o.f v = 0 from h0, norm_zero]
      rw [hnorm, div_eq_zero_iff] at this
      rcases this with h | h
      · exact hne (sub_eq_zero.1 (norm_eq_zero.1 h))
      · exact hdpos.ne' h

/-- The field read through one rotated chart is jointly measurable. -/
private theorem measurable_rot_field {Y : Type} [MeasurableSpace Y] {N : Nest} (hN : N.valid)
    {o0 : Opening} (hu0 : o0.usable N) (q b c0 θ0 : ℝ) {θ : MarkedHistory → ℝ}
    (hθ : Measurable θ) :
    Measurable fun z : MarkedHistory × Y × Fld punctured =>
      pullAdd N.middle.inside (fun v => cis (θ z.1 - θ0) * o0.f v)
        (fun v => o0.windowTerm N q b v + c0 * (θ z.1 - θ0)) z.2.2 := by
  have hcism : Continuous cis := by
    unfold cis
    fun_prop
  have hchart := N29_2.measurable_pullAdd_chartFamily (Ω := MarkedHistory) (U := punctured)
    (V := N.middle.inside) (fun y v => cis (θ y - θ0) * o0.f v)
    (fun y v => o0.windowTerm N q b v + c0 * (θ y - θ0))
    (fun y => (rot_chart hN hu0 (θ y - θ0)).1) (fun y => (rot_chart hN hu0 (θ y - θ0)).2.1)
    (fun y => (rot_chart hN hu0 (θ y - θ0)).2.2)
    (fun v _ => (hcism.measurable.comp (hθ.sub_const θ0)).mul_const _)
    (fun y => ((N25_6.continuousOn_windowTerm o0 N hu0 q b).mono
      (middle_sub_outer hN)).add continuousOn_const)
    (fun v _ => ((hθ.sub_const θ0).const_mul c0).const_add _)
  have hpair : Measurable fun z : MarkedHistory × Y × Fld punctured => (z.2.2, z.1) :=
    (measurable_snd.comp measurable_snd).prodMk measurable_fst
  exact Measurable.comp (g := fun p : Fld punctured × MarkedHistory =>
    pullAdd N.middle.inside (fun v => cis (θ p.2 - θ0) * o0.f v)
      (fun v => o0.windowTerm N q b v + c0 * (θ p.2 - θ0)) p.1)
    (f := fun z : MarkedHistory × Y × Fld punctured => (z.2.2, z.1)) hchart hpair

/-- The cut lemma at a recorded stopping time, with a target depending on the stopped history. -/
theorem hist_cut {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid)
    {T' : Set (MarkedHistory × (Curve × Fld N.middle.inside))} (hT' : MeasurableSet T')
    {Qh : MarkedHistory → Prop} (w : ℂ) (r x : ℝ)
    (hown : ∀ (c : MarkedHistory) (J : Measure (Curve × Fld N.middle.inside)),
      c.2 ∈ N20_0.planeCont → Qh c →
      (N27_1.CapOpening.opening (Seed.flow k 0 0).ρ ⟨w, r, x⟩ c).usable N →
      baseLaunch.matchesOn N k (N27_1.CapOpening.opening (Seed.flow k 0 0).ρ ⟨w, r, x⟩ c).model →
      (N27_1.CapOpening.opening (Seed.flow k 0 0).ρ ⟨w, r, x⟩ c).tested N k J →
      ∀ᵐ v ∂J, (c, v) ∈ T')
    {L : CircleWord → Measure DiskPair}
    (hL : DiskKernels (Seed.flow k 0 0).q (Seed.flow k 0 0).b (Seed.flow k 0 0).C L)
    {J : Measure (PlaneRay × PlaneField)} [SigmaFinite J]
    (hGeo : ∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont ∧ x.1.generated ∧
      Tendsto (pt ∘ x.1.η) atTop (𝓝 pole))
    (hRaw : N25_6.FullRawRestart (Seed.flow k 0 0) J L) (τ : PlaneRay → ℝ) (hrec : RecordStop (J.map Prod.fst) PlaneRay.absolute τ)
    :
    ∀ᵐ z ∂J, ∀ o : Opening, o = ⟨z.1.lifted (Seed.flow k 0 0).ρ (τ z.1), w, r, x⟩ →
      o.usable N → o.unforced → baseLaunch.matchesOn N k o.model →
      Qh (markedObservation τ z) →
      (markedObservation τ z,
        o.fromExit N (Seed.flow k 0 0) (τ z.1) ((z.1, z.2) : ExitPair ⊤)) ∈ T' := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N27_1.flow_good' hk
  have hq : 0 < p.q := hk.1
  by_cases hne : ∃ y : PlaneRay × PlaneField,
      (⟨y.1.lifted p.ρ (τ y.1), w, r, x⟩ : Opening).usable N
  swap
  · exact ae_of_all _ fun z o ho hu _ _ _ => (hne ⟨z, ho ▸ hu⟩).elim
  obtain ⟨y0, hu0⟩ := hne
  set o0 : Opening := ⟨y0.1.lifted p.ρ (τ y0.1), w, r, x⟩ with ho0
  set Tm : N27_1.CapOpening.Template := ⟨w, r, x⟩ with hTm
  set oy : MarkedHistory → Opening := fun y => N27_1.CapOpening.opening p.ρ Tm y with hoy
  set θ : MarkedHistory → ℝ := fun y => (oy y).a.w with hθ
  set θ0 : ℝ := o0.a.w with hθ0
  have hθm : Measurable θ :=
    N27_1.CapOpening.measurable_w p.ρ (fun _ => Tm) (ι := fun _ => 0)
  have hcism : Continuous cis := by
    unfold cis
    fun_prop
  obtain ⟨G, hGm, hG⟩ := exists_rot_toEdge o0 N
  set c0 := o0.a.strength p.q - chi p.q with hc0
  set F : MarkedHistory × RawDiskPair → Curve × Fld N.middle.inside := fun q =>
    (G (cis (θ0 - θ q.1), q.2.1),
      pullAdd N.middle.inside (fun v => cis (θ q.1 - θ0) * o0.f v)
        (fun v => o0.windowTerm N p.q p.b v + c0 * (θ q.1 - θ0)) q.2.2) with hF
  have hFm : Measurable F := by
    refine Measurable.prodMk ?_ ?_
    · exact hGm.comp ((hcism.measurable.comp (measurable_const.sub (hθm.comp measurable_fst))).prodMk
        (measurable_fst.comp measurable_snd))
    · exact measurable_rot_field (Y := Radial) hN hu0 p.q p.b c0 θ0 hθm
  set E : Set (MarkedHistory × RawDiskPair) := {q | (q.1, F q) ∉ T'} with hE
  have hEm : MeasurableSet E := ((measurable_fst.prodMk hFm) hT').compl
  set S : MarkedHistory → Prop := fun y => y.2 ∈ N20_0.planeCont ∧ (oy y).usable N ∧
    (oy y).unforced ∧ baseLaunch.matchesOn N k (oy y).model ∧ Qh y with hSd
  obtain ⟨hSF, K, hKm, hGiven, hKeq⟩ := hRaw τ hrec
  letI := hKm
  letI := hSF
  have hsub : punctured ≤ dWin := by
    change points punctured ⊆ points dWin
    rw [N24_1.points_punctured, points_diskWin]
    exact fun _ hz => hz.1
  have hrestr : Measurable (fun y : DiskPair => (y.1, restrictField punctured y.2)) :=
    measurable_fst.prodMk ((N2_3R.measurable_restrictField hsub).comp measurable_snd)
  have hS : ∀ᵐ z ∂J, S (markedObservation τ z) →
      K (markedObservation τ z) (Prod.mk (markedObservation τ z) ⁻¹' E) = 0 := by
    filter_upwards [hKeq, hGeo] with z hKz hg hSz
    set y := markedObservation τ z with hy
    set o := oy y with ho
    have ha : o.a = z.1.lifted p.ρ (τ z.1) := by
      have h1 : o.a = (z.1.absolute (τ z.1)).lifted p.ρ (τ z.1) := N27_1.CapOpening.opening_a hSz.1
      rw [h1]
      exact N27_1.ExitChainStep.lifted_absolute le_rfl
    have hu : o.usable N := hSz.2.1
    have hDS : DiskSurvival p.q p.b p.C o.a (L (z.1.lifted p.ρ (τ z.1))) := by
      rw [ha]
      exact N25_6.legal_disk_kernel_survival hq hL
        (N29_2.legal_lifted_of_generated hg.2.1 hp.2 (τ z.1))
    have hpaths := N25_6.survivor_tube_paths hq hu hDS
    have haeW := N25_6.aemeasurable_survivor_rawWindow hq hu hDS
    have hcal : o.calibration p.q p.b p.C = 0 :=
      N25_6.unforced_lifted_calibration hp ((hg.2.1 (τ z.1)).2.2.2 (τ z.1) le_rfl).1 ha hu.1 hSz.2.2.1
    have htested : o.tested N k ((L (z.1.lifted p.ρ (τ z.1))).map (o.toWindow N k p.b p.C)) :=
      (N25_6.interior_complete hk.1).1 o.a p.b p.C _ hDS o N rfl hu
    have hae := hown y _ hSz.1 hSz.2.2.2.2 hu hSz.2.2.2.1 htested
    have hW : (o.toWindow N k p.b p.C) = fun v : DiskPair =>
        rawWindowRead o N p.q p.b (v.1, restrictField punctured v.2) :=
      funext fun v => N25_6.toWindow_eq_raw (p := p) o N hu hcal v
    have haeR : AEMeasurable (o.toWindow N k p.b p.C) (L (z.1.lifted p.ρ (τ z.1))) := by
      rw [hW]
      exact haeW.comp_measurable hrestr
    have hae' := ae_of_ae_map haeR hae
    have hgood := ae_of_ae_map measurable_fst.aemeasurable hpaths
    have hfin : ∀ᵐ v ∂(L (z.1.lifted p.ρ (τ z.1))),
        (y, F (y, (v.1, restrictField punctured v.2))) ∈ T' := by
      filter_upwards [hae', hgood] with v hv hpv
      have htot : o.a.total = o0.a.total := rfl
      have hzz : o0.z = o.z := rfl
      obtain ⟨hfr, hwr⟩ := opening_rot hu hu0 hzz htot p.q p.b
      have hfirst : G (cis (θ0 - θ y), v.1) = o.toEdge N v.1 := by
        refine hG o (cis (θ0 - θ y)) hu (norm_cis_one _) hzz ?_ v.1 hpv
        show cis o0.a.w * star o0.z / o0.z = cis (θ0 - θ y) * (cis o.a.w * star o.z / o.z)
        have : cis θ0 = cis (θ0 - θ y) * cis o.a.w := cis_split θ0 (θ y)
        rw [show o0.a.w = θ0 from rfl, hzz, this]
        ring
      have hsecond : pullAdd N.middle.inside (fun v => cis (θ y - θ0) * o0.f v)
            (fun v => o0.windowTerm N p.q p.b v + c0 * (θ y - θ0)) (restrictField punctured v.2)
          = pullAdd N.middle.inside o.f (o.windowTerm N p.q p.b) (restrictField punctured v.2) := by
        refine N4_6FieldRead.pullAdd_congr_on _ (fun u _ => ?_) (fun u hu' => ?_)
        · exact (congrFun hfr u).symm
        · exact (hwr (middle_sub_outer hN hu')).symm
      have hread : F (y, (v.1, restrictField punctured v.2))
          = rawWindowRead o N p.q p.b (v.1, restrictField punctured v.2) :=
        Prod.ext hfirst hsecond
      rw [hread]
      rw [hW] at hv
      exact hv
    rw [hKz]
    rw [Measure.map_apply hrestr (measurable_prodMk_left hEm)]
    exact ae_iff.1 hfin
  have hcut := ae_of_fiber_zero hGiven hEm hS
  filter_upwards [hcut, hGeo] with z hz hg o ho hu hun hm hQ
  set y := markedObservation τ z with hy
  have hyc : y.2 ∈ N20_0.planeCont := N27_1.CodedAE.cont_absolute hg.1 (τ z.1)
  have hoya : (oy y).a = z.1.lifted p.ρ (τ z.1) := by
    have h1 : (oy y).a = (z.1.absolute (τ z.1)).lifted p.ρ (τ z.1) := N27_1.CapOpening.opening_a hyc
    rw [h1]
    exact N27_1.ExitChainStep.lifted_absolute le_rfl
  have hoyo : oy y = o := by
    rw [ho]
    show (⟨(oy y).a, w, r, x⟩ : Opening) = _
    rw [hoya]
  have hSz : S y := ⟨hyc, hoyo ▸ hu, hoyo ▸ hun, hoyo ▸ hm, hQ⟩
  have hFmem : (y, F (y, absoluteDiskRead p (τ z.1) z)) ∈ T' := by
    have h := hz hSz
    by_contra hc
    exact h hc
  -- the read of the own ray satisfies the path properties
  have hpr : Continuous (absoluteDiskRead p (τ z.1) z).1.tip ∧
      (∀ t, N20_1T.tipM t (absoluteDiskRead p (τ z.1) z).1.W = (absoluteDiskRead p (τ z.1) z).1.tip t) ∧
      (∀ t, (absoluteDiskRead p (τ z.1) z).1.tip t ∈ closure D) ∧
      (absoluteDiskRead p (τ z.1) z).1.tip 0 = o.f 0 ∧
      (∃ t, (absoluteDiskRead p (τ z.1) z).1.tip t ∉ o.f '' closure (points N.inner.inside)) := by
    have hread : (absoluteDiskRead p (τ z.1) z).1
        = turnRadial (2 * π * ((-(z.1.index (τ z.1)) : ℤ) : ℝ)) (z.1.inward (τ z.1)) := by
      show turnRadial (-(z.1.index (τ z.1) : ℝ) * fullTurn) (z.1.inward (τ z.1)) = _
      congr 1
      unfold fullTurn
      push_cast
      ring
    have htip := N25_6.turnRadial_tip_eq (z.1.inward (τ z.1)) (-(z.1.index (τ z.1)))
    obtain ⟨hcont, hmem, h0⟩ := N25_6.inward_tip_geometry hg.2.1 (τ z.1)
    have hW := (N27_1.MapBack.inward_good_at hg.2.1 (τ z.1)).1
    rw [hread]
    refine ⟨by rw [htip]; exact hcont, fun t => ?_, fun t => by rw [htip]; exact hmem t, ?_, ?_⟩
    · have hWc : Continuous (turnRadial (2 * π * ((-(z.1.index (τ z.1)) : ℤ) : ℝ)) (z.1.inward (τ z.1))).W := by
        show Continuous fun u => (z.1.inward (τ z.1)).W u + 2 * π * ((-(z.1.index (τ z.1)) : ℤ) : ℝ)
        exact hW.add continuous_const
      have hgen : diskGenerated (z.1.inward (τ z.1)).W t :=
        (((hg.2.1 ((τ z.1) + t)).2.2.2 (τ z.1) (by linarith [t.2])).2.2.2 t le_rfl).1
      have hgen' := (N20_0.diskGenerated_of_cis
        (fun u => N21_2.turnRadial_cis (z.1.inward (τ z.1)) (-(z.1.index (τ z.1))) u) t).2 hgen
      exact N20_1T.tipM_eq hWc hgen'
    · rw [htip, h0]
      have hz0 : o.z ≠ 0 := by
        have : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
        exact fun h => by simp [h] at this
      have hoa : o.a.w = -z.1.U (τ z.1) := by rw [ho]; rfl
      have hfo : o.f 0 = cis o.a.w := by
        have hs0 : star o.z ≠ 0 := star_ne_zero.2 hz0
        unfold Opening.f Opening.poleImage
        field_simp [hz0, hs0]
        ring
      rw [hfo, hoa]
    · have hzim : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
      have havoid := N25_6.opening_inner_image_avoids_target o N hN hzim hu.2.2
      have hlim := N25_6.inward_tip_tendsto_of_pole hg.2.1 hg.2.2 (τ z.1)
      have hopen := havoid.1.isClosed.isOpen_compl.mem_nhds havoid.2
      obtain ⟨t, ht⟩ := (hlim.eventually hopen).exists
      exact ⟨t, by rw [htip]; exact ht⟩
  have htot : o.a.total = o0.a.total := by rw [ho]; rfl
  have hzz : o0.z = o.z := by rw [ho]
  obtain ⟨hfr, hwr⟩ := opening_rot hu hu0 hzz htot p.q p.b
  have hθy : θ y = o.a.w := by
    show (oy y).a.w = o.a.w
    rw [hoyo]
  have hfirst : G (cis (θ0 - θ y), (absoluteDiskRead p (τ z.1) z).1)
      = o.toEdge N (absoluteDiskRead p (τ z.1) z).1 := by
    rw [hθy]
    refine hG o (cis (θ0 - o.a.w)) hu (norm_cis_one _) hzz ?_ _ hpr
    show cis o0.a.w * star o0.z / o0.z = cis (θ0 - o.a.w) * (cis o.a.w * star o.z / o.z)
    have : cis θ0 = cis (θ0 - o.a.w) * cis o.a.w := cis_split θ0 o.a.w
    rw [show o0.a.w = θ0 from rfl, hzz, this]
    ring
  have hsecond : pullAdd N.middle.inside (fun v => cis (θ y - θ0) * o0.f v)
        (fun v => o0.windowTerm N p.q p.b v + c0 * (θ y - θ0)) (absoluteDiskRead p (τ z.1) z).2
      = pullAdd N.middle.inside o.f (o.windowTerm N p.q p.b) (absoluteDiskRead p (τ z.1) z).2 := by
    rw [hθy]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun u _ => ?_) (fun u hu' => ?_)
    · exact (congrFun hfr u).symm
    · exact (hwr (middle_sub_outer hN hu')).symm
  have hread : F (y, absoluteDiskRead p (τ z.1) z)
      = rawWindowRead o N p.q p.b (absoluteDiskRead p (τ z.1) z) :=
    Prod.ext hfirst hsecond
  rw [N25_6.rawWindowRead_eq (p := p) hu hg.2.1 (τ z.1) z.2]
  rw [show (z.1, z.2) = z from rfl, ← hread]
  exact hFmem

/-- The history version of `stop_sample`. -/
theorem hist_sample {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid)
    {T' : Set (MarkedHistory × (Curve × Fld N.middle.inside))} (hT' : MeasurableSet T')
    {Qh : MarkedHistory → Prop} (w : ℂ) (r x : ℝ)
    (hown : ∀ (c : MarkedHistory) (J : Measure (Curve × Fld N.middle.inside)),
      c.2 ∈ N20_0.planeCont → Qh c →
      (N27_1.CapOpening.opening (Seed.flow k 0 0).ρ ⟨w, r, x⟩ c).usable N →
      baseLaunch.matchesOn N k (N27_1.CapOpening.opening (Seed.flow k 0 0).ρ ⟨w, r, x⟩ c).model →
      (N27_1.CapOpening.opening (Seed.flow k 0 0).ρ ⟨w, r, x⟩ c).tested N k J →
      ∀ᵐ v ∂J, (c, v) ∈ T')
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {e : Ω → PlaneRay} {H : Ω → PlaneField}
    {γ : Ω → Ray}
    (hlaw : HasLawOn P (fun x => (e x, reduceField (Seed.flow k 0 0).r (H x)))
      (entrance (Seed.flow k 0 0)))
    (halign : ∀ᵐ ω ∂P, ∃ i : ℤ, ((e ω).addIndex i).aligned (Seed.flow k 0 0) (H ω) ∧
      γ ω = ((e ω).addIndex i).sequence)
    {Kc : Set ℂ} (hKc : IsClosed Kc) (r₀ s₀ : ℝ) (j : ℕ) :
    ∀ᵐ ω ∂P, diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j) < Ray.endTime ⊤ (γ ω) j →
      ∀ o : Opening, o = ⟨(γ ω j).lifted (Seed.flow k 0 0).ρ
        (diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j)), w, r, x⟩ →
      o.usable N → o.unforced → baseLaunch.matchesOn N k o.model →
      MapsTo (localCoord ((γ ω j).inv (diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j))) ∘ o.f)
        (closure (points N.outer.inside)) (points (exhauster ⊤ j)) →
      Qh (diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j),
        (γ ω j).absolute (diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j))) →
      ((diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j),
          (γ ω j).absolute (diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j))),
        o.fromExit N (Seed.flow k 0 0) (diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j))
          ((γ ω j, H ω) : ExitPair ⊤)) ∈ T' := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N27_1.flow_good' hk
  have hV0 : (0 : ℂ) ∈ points (exhauster ⊤ j) := (N29_1.exhauster_top.1 j).1.1
  have hcut := plane_aligned hk (fun z => ∀ o : Opening,
      o = ⟨z.1.lifted p.ρ (diskStop Kc r₀ s₀ (exhauster ⊤ j) z.1), w, r, x⟩ →
      o.usable N → o.unforced → baseLaunch.matchesOn N k o.model →
      Qh (diskStop Kc r₀ s₀ (exhauster ⊤ j) z.1,
        z.1.absolute (diskStop Kc r₀ s₀ (exhauster ⊤ j) z.1)) →
      ((diskStop Kc r₀ s₀ (exhauster ⊤ j) z.1,
          z.1.absolute (diskStop Kc r₀ s₀ (exhauster ⊤ j) z.1)),
        o.fromExit N p (diskStop Kc r₀ s₀ (exhauster ⊤ j) z.1) ((z.1, z.2) : ExitPair ⊤)) ∈ T')
    (fun L hL J hSF hGeo hRaw => by
      letI := hSF
      exact hist_cut hk hN hT' w r x hown hL hGeo hRaw _
        (recordStop_disk hGeo hKc r₀ s₀ hV0)) hlaw
  filter_upwards [hcut, halign] with ω hω hal
  obtain ⟨hg, hc, hQ⟩ := hω
  obtain ⟨i, hai, hγ⟩ := hal
  set a := (e ω).addIndex i with ha
  have hag : a.generated := fun T => N22_1.liftRay_geometric (hg T) i
  have hac : a ∈ N20_0.planeCont := N22_1.liftRay_cont hc i
  have hex := N29_1.exhauster_top
  have hbd : Bornology.IsBounded (points (exhauster ⊤ j)) :=
    (hex.1 j).1.2.2.1.isBounded.subset subset_closure
  set t := a.exitTime (exhauster ⊤ j) with ht
  have hγj : γ ω j = a.absolute t := by
    rw [hγ]
    rfl
  have hend : Ray.endTime ⊤ (γ ω) j = t := by
    show (γ ω j).exitTime (exhauster ⊤ j) = t
    rw [hγ]
    exact ExitChainAE.exitTime_exitRay hag hV0 hbd
  intro hs o ho hu hun hm hmaps hq
  rw [hend] at hs
  set σ := diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j) with hσ
  have hσa : diskStop Kc r₀ s₀ (exhauster ⊤ j) a = σ := by
    have h1 : diskStop Kc r₀ s₀ (exhauster ⊤ j) (a.absolute t) < t := by
      rw [← hγj, ← hσ]
      exact hs
    rw [hσ, hγj]
    exact diskStop_of_absolute_lt hKc r₀ s₀ _ hac.1.2
      (bddBelow_exit_of_generated hag hV0) h1
  have hlift : (γ ω j).lifted p.ρ σ = a.lifted p.ρ σ := by
    rw [hγj]
    exact ExitChainStep.lifted_absolute hs.le
  rw [hlift] at ho
  have habs : (γ ω j).absolute σ = a.absolute σ := by
    rw [hγj, N22_1.absolute_absolute, min_eq_right hs.le]
  have hmem' := hQ i hai o (by rw [hσa]; exact ho) hu hun hm (by rw [hσa, ← habs]; exact hq)
  rw [hσa] at hmem'
  have hz : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
  have hzN : o.z ∉ closure (points N.inner.inside) := fun h => hu.2.2
    (closure_mono ((points_subset_of_within hN.2.2.2.1).trans
      (points_subset_of_within hN.2.2.2.2)) h)
  have h0 : (a.inward σ).tip 0 = cis o.a.w := by
    have h1 : o.a = a.lifted p.ρ σ := by rw [ho]
    rw [h1]
    exact CapExit.inward_tip_zero hag σ p.ρ
  have good := MapBack.inward_good_at hag σ
  have hmem : pt (o.inv ((a.inward σ).tip (o.exitClock N (a.inward σ)))) ∈ N.inner.edge.trace :=
    CapExit.exit_mem o hz N hN.1 good.2.1 good.2.2 good.1 h0 hzN
  have hinn : closure (points N.inner.inside) ⊆ closure (points N.outer.inside) :=
    closure_mono ((points_subset_of_within hN.2.2.2.1).trans
      (points_subset_of_within hN.2.2.2.2))
  have hmapsa : MapsTo (localCoord (a.inv σ) ∘ o.f) (closure (points N.inner.inside))
      (points (exhauster ⊤ j)) := by
    have h1 := hmaps.mono_left hinn
    rwa [hγj, StopAgree.inv_absolute hs.le] at h1
  have hc' : σ + (o.exitClock N (a.inward σ) : ℝ) ≤ t :=
    ExitChainStep.cap_exit_le_exitTime_of_le hag o hz N hN.1 hV0 hbd h0 hmapsa hs.le
  have h1 := StopAgree.fromExit_absolute (e := a) (T := t) o N p hs.le hmem hc' (H ω)
  rw [habs, hγj, h1]
  exact hmem'

end Plane

section Proper

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1
open IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N22_1 IGBlueprint.Lib.N21_2 IGBlueprint.Lib.N25_6
open QuantumZipper (Hbar)

local instance : BorelSpace Sph := ⟨rfl⟩

/-- The history version of `stop_proper`. -/
theorem hist_proper {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid) {U : Window} {m : ℂ → ℝ}
    (hU : properData U m)
    {T' : Set (MarkedHistory × (Curve × Fld N.middle.inside))} (hT' : MeasurableSet T')
    {Qh : MarkedHistory → Prop} (w : ℂ) (r x : ℝ)
    (hown : ∀ (c : MarkedHistory) (J : Measure (Curve × Fld N.middle.inside)),
      c.2 ∈ N20_0.planeCont → Qh c →
      (N27_1.CapOpening.opening (Seed.flow k 0 0).ρ ⟨w, r, x⟩ c).usable N →
      baseLaunch.matchesOn N k (N27_1.CapOpening.opening (Seed.flow k 0 0).ρ ⟨w, r, x⟩ c).model →
      (N27_1.CapOpening.opening (Seed.flow k 0 0).ρ ⟨w, r, x⟩ c).tested N k J →
      ∀ᵐ v ∂J, (c, v) ∈ T')
    {Kc : Set ℂ} (hKc : IsClosed Kc) (r₀ s₀ : ℝ) (j : ℕ) :
    ∀ᵐ y ∂maximal (Seed.flow k 0 0) U m,
      diskStop Kc r₀ s₀ (exhauster U j) (y.1 j) < Ray.endTime U y.1 j →
      ∀ o : Opening, o = ⟨(y.1 j).lifted (Seed.flow k 0 0).ρ
        (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j)), w, r, x⟩ →
      o.usable N → o.unforced → baseLaunch.matchesOn N k o.model →
      MapsTo (localCoord ((y.1 j).inv (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j))) ∘ o.f)
        (closure (points N.outer.inside)) (points (exhauster U j)) →
      Qh (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j),
        (y.1 j).absolute (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j))) →
      ((diskStop Kc r₀ s₀ (exhauster U j) (y.1 j),
          (y.1 j).absolute (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j))),
        o.fromExit N (Seed.flow k 0 0) (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j))
          ((y.1 j, y.2) : ExitPair U)) ∈ T' := by
  set p := Seed.flow k 0 0 with hpdef
  set T : CapOpening.Template := ⟨w, r, x⟩ with hTdef
  have hp : p.good := N25_6.ordinary_seed_good hk
  have h22 := N25_1.n22_1_hyp
  have hpq : p.q = k := rfl
  have hEx : Exhausts U (exhauster U) := N27_1.exhausts_exhauster h22 hp hU
  have hMax := N27_1.maximal_spec h22 hp hU
  set Pm := maximal p U m with hPm
  haveI : IsProbabilityMeasure Pm := hMax.1
  have hPres : ∀ i, ExitPrescription p m (exhauster U i) (exitJoint p m (exhauster U i) U) :=
    fun i => N27_1.exitJoint_spec h22 hp hU (hEx.1 i).1
  have hl : ∀ i, HasLawOn Pm (fun y => (y.1 i, y.2)) (exitJoint p m (exhauster U i) U) :=
    N27_1.hasLawOn_maximal h22 hp hU
  have hC : ∀ᵐ y ∂Pm, Ray.consistent (exhauster U) y.1 := hMax.2.1
  have hfacts : ∀ᵐ y ∂Pm, ∀ i, y.1 i ∈ N20_0.planeCont ∧ (y.1 i).stoppedAt (exhauster U i) ∧
      (y.1 i).admissibleTo (Ray.endTime U y.1 i) := by
    rw [ae_all_iff]
    intro i
    have h2 : ∀ᵐ z ∂Pm.map (fun y => (y.1 i, y.2)),
        z.1.stoppedAt (exhauster U i) ∧ z.1.admissibleTo (z.1.exitTime (exhauster U i)) := by
      rw [(hl i).2]
      exact (hPres i).2.1.mono fun z hz => ⟨hz.1, hz.2.1⟩
    filter_upwards [ae_of_ae_map (hl i).1 h2] with y hy
    exact ⟨N22_1.continuous_stopped_plane hy.1 hy.2, hy.1, hy.2⟩
  have hgen : ∀ᵐ y ∂Pm, ∀ i, ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧
      y.1 i = e.exitRay (exhauster U i) := by
    rw [ae_all_iff]
    intro i
    have hrep := candidateRep_exit hp hU (hEx.1 i).1
    have h2 := N27_1.RayMarginal.ae_marginal_generated hp hrep
    rw [← (hl i).2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hl i).1]
      at h2
    exact ae_of_ae_map (measurable_fst.comp_aemeasurable (hl i).1) h2
  have hop : ∀ a : PlaneRay, a ∈ N20_0.planeCont → ∀ t : ℝ,
      CapOpening.opening p.ρ T (t, a) = ⟨a.lifted p.ρ t, w, r, x⟩ := by
    intro a ha t
    change (⟨(CapOpening.opening p.ρ T (t, a)).a, w, r, x⟩ : Opening) = _
    rw [CapOpening.opening_a ha]
  by_cases hex : ∃ x' : ℝ × PlaneRay, (CapOpening.opening p.ρ T x').usable N
  swap
  · filter_upwards [hfacts] with y hy _ o ho hu
    refine absurd ⟨(diskStop Kc r₀ s₀ (exhauster U j) (y.1 j), y.1 j), ?_⟩ hex
    rw [hop _ (hy j).1, ← ho]
    exact hu
  obtain ⟨y0, hu0⟩ := hex
  have hz : 0 < w.im := by
    have h1 : 0 < r := hu0.1.2.1
    have h2 : 8 * r < w.im := hu0.1.2.2.1
    linarith
  have hzN : w ∉ closure (points N.inner.inside) := fun h => hu0.2.2
    (closure_mono ((points_subset_of_within hN.2.2.2.1).trans
      (points_subset_of_within hN.2.2.2.2)) h)
  have hrep : ∀ i, ExitPassive.CandidateRep p m (exhauster U i) U :=
    fun i => candidateRep_exit hp hU (hEx.1 i).1
  have hchain := chainStop_disk (P := (exitJoint p m (exhauster U (j + 1)) U).map Prod.fst)
    hKc r₀ s₀ (hEx.1 (j + 1)).1.1
    ((hEx.1 (j + 1)).1.2.2.1.isBounded.subset subset_closure)
    (N27_1.RayMarginal.ae_marginal_generated hp (hrep (j + 1)))
  obtain ⟨A, hAm, hAin, hAread⟩ := exists_template_read_stop hp hU hEx j hN T hu0 hchain.1
    hchain.2
  obtain ⟨c0⟩ : Nonempty (Curve × Fld N.middle.inside) := inferInstance
  set σ := diskStop Kc r₀ s₀ (exhauster U (j + 1)) with hσ
  have hτ : Measurable fun e : N24_5.Good => σ e.1 := measurable_diskStop hKc _ _ _
  set o := CapOpening.opening p.ρ T with ho
  set G : ExitPair U → Curve × Fld N.middle.inside :=
    fun z => readOn A o N p c0 (stopData σ z) z with hGdef
  set E := exitJoint p m (exhauster U (j + 1)) U with hE
  have hcontE : ∀ᵐ z ∂E, z.1 ∈ N20_0.planeCont :=
    (hPres (j + 1)).2.1.mono fun z hz => N22_1.continuous_stopped_plane hz.1 hz.2.1
  have hsdm : Measurable (CodedAE.sdMeas σ (U := U)) := CodedAE.measurable_sdMeas hτ
  have hG : AEMeasurable G E := by
    have hΦ : AEMeasurable (fun z : ExitPair U => (stopData σ z, id z)) E :=
      hsdm.aemeasurable.congr (hcontE.mono fun z hz => CodedAE.sdMeas_eq hz)
    exact (hAread c0).comp_aemeasurable hΦ
  set G' := hG.mk G with hG'def
  have hGG : ∀ᵐ z ∂E, z.1 ∈ N20_0.planeCont ∧ G z = G' z := hcontE.and hG.ae_eq_mk
  obtain ⟨Z, hZm, hZ, hZP⟩ : ∃ Z : Set (ExitPair U), MeasurableSet Z ∧ (∀ᵐ z ∂E, z ∈ Z) ∧
      ∀ z ∈ Z, z.1 ∈ N20_0.planeCont ∧ G z = G' z := by
    refine ⟨(toMeasurable E {z | ¬(z.1 ∈ N20_0.planeCont ∧ G z = G' z)})ᶜ,
      (measurableSet_toMeasurable _ _).compl, ?_, fun z hz => ?_⟩
    · exact measure_eq_zero_iff_ae_notMem.1 (by
        rw [measure_toMeasurable]; exact ae_iff.1 hGG)
    · by_contra h
      exact hz (subset_toMeasurable _ _ h)
  set R : MaxPair U → ℝ × PlaneRay := fun y => levelStop Kc r₀ s₀ U j y.1 with hRdef
  set ml : MaxPair U → ExitPair U := N25_6.maxLevelRead (j + 1) with hmldef
  have hmlm : Measurable ml := N25_6.measurable_maxLevelRead _
  set B := N25_6.beforeLevel (exhauster U j) with hBdef
  have hBm : MeasurableSet B := N25_6.measurableSet_beforeLevel _
  have hCont : ∀ᵐ y ∂Pm, ∀ i, y.1 i ∈ N20_0.planeCont := hfacts.mono fun y h i => (h i).1
  have hAd : ∀ᵐ y ∂Pm, ∀ i, (y.1 i).admissibleTo (Ray.endTime U y.1 i) :=
    hfacts.mono fun y h i => (h i).2.2
  have hcut := stop_cut_tests hp hU (N25_6.interior_complete hk.1) hEx hMax hPres hAd
    hCont hgen hKc r₀ s₀ hrep j
  obtain ⟨K, hKm, hK, htest⟩ := hcut
  haveI := hKm
  have hRm : AEMeasurable R Pm := hK.1
  have hexit : ∀ᵐ y ∂Pm, ∀ i, {u | (y.1 i).η u ∉ points (exhauster U i)}.Nonempty ∧
      BddBelow {u | (y.1 i).η u ∉ points (exhauster U i)} := by
    filter_upwards [hgen] with y hy i
    obtain ⟨e, he, -, h⟩ := hy i
    rw [h]
    exact exitSet_exitRay he (hEx.1 i).1.1
      ((hEx.1 i).1.2.2.1.isBounded.subset subset_closure)
  have hread : ∀ᵐ y ∂Pm, R y ∈ B →
      diskStop Kc r₀ s₀ (exhauster U j) (y.1 j) < Ray.endTime U y.1 j ∧
        stopData σ (ml y) = R y ∧ RadCap.Reg (R y) := by
    filter_upwards [hC, hfacts, hgen, hexit, hAd] with y hCy hfy hgy hxy hAy hyB
    have h₀ := levelStop_common hEx hCy hAy (fun i => (hfy i).1) (fun i => (hxy i).1)
      (fun i => (hxy i).2) hKc r₀ s₀ (n := j) (j := j) le_rfl
    have h₁ := levelStop_common hEx hCy hAy (fun i => (hfy i).1) (fun i => (hxy i).1)
      (fun i => (hxy i).2) hKc r₀ s₀ (n := j) (j := j + 1) (Nat.le_succ j)
    have hsT := h₀.1.1 hyB
    have h3 : levelStop Kc r₀ s₀ U (j + 1) y.1 = R y := h₁.2 hsT
    refine ⟨hsT, h3, ?_⟩
    obtain ⟨e, hg, hX, he⟩ := hgy j
    have hT : Ray.endTime U y.1 j = e.exitTime (exhauster U j) := by
      show (y.1 j).exitTime (exhauster U j) = _
      rw [he]
      exact ExitChainAE.exitTime_exitRay hg (hEx.1 j).1.1
        ((hEx.1 j).1.2.2.1.isBounded.subset subset_closure)
    refine ⟨e, hg, RadStop.good_cont (RadCap.good_of_generated hg hX), ?_⟩
    show (y.1 j).absolute (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j))
      = e.absolute (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j))
    have hle := hsT.le.trans_eq hT
    generalize diskStop Kc r₀ s₀ (exhauster U j) (y.1 j) = t at hle ⊢
    rw [he]
    show (e.absolute (e.exitTime (exhauster U j))).absolute t = _
    rw [N22_1.absolute_absolute, min_eq_right hle]
  have hRcont : ∀ᵐ y ∂Pm, (R y).2 ∈ N20_0.planeCont :=
    hfacts.mono fun y h => CodedAE.cont_absolute (h j).1 _
  have hqcont : ∀ᵐ q ∂Pm.map R, q.2 ∈ N20_0.planeCont :=
    (ae_map_iff hRm (N20_0.measurableSet_planeCont.preimage measurable_snd)).2 hRcont
  have hExact : ∀ᵐ q ∂Pm.map R, ∀ᵐ y ∂K q, R y = q := by
    have hCode := N25_6.given_concentrated_code hK N25_6.measurable_historyCode
    filter_upwards [hqcont, hCode, N25_6.given_full_ae hK hRcont] with q hq hC' hRc
    filter_upwards [hC', hRc] with y hy hrc
    have hh := congrArg N25_6.historyDecode hy
    rwa [N25_6.historyDecode_code hrc, N25_6.historyDecode_code hq] at hh
  have hfull : ∀ᵐ y ∂Pm, ml y ∈ Z ∧
      (R y ∈ B → stopData σ (ml y) = R y ∧ RadCap.Reg (R y)) := by
    have h1 : ∀ᵐ y ∂Pm, ml y ∈ Z :=
      ae_of_ae_map (hl (j + 1)).1 (by rw [(hl (j + 1)).2]; exact hZ)
    filter_upwards [h1, hread] with y hy h2
    exact ⟨hy, fun h => ⟨(h2 h).2.1, (h2 h).2.2⟩⟩
  have htest' : ∀ᵐ q ∂Pm.map R, q ∈ B → ∀ i : ℕ,
      N25_6.cutTested p (exhauster U (j + i)) q ((K q).map (N25_6.maxLevelRead (j + i))) := by
    refine (ae_restrict_iff' hBm).1 ?_
    rw [Measure.restrict_map_of_aemeasurable hRm hBm]
    exact htest
  set bad : Set ((ℝ × PlaneRay) × MaxPair U) := {z | (z.1, G' (ml z.2)) ∉ T'} with hbad
  have hbadm : MeasurableSet bad :=
    ((measurable_fst.prodMk ((hG.measurable_mk.comp hmlm).comp measurable_snd)) hT').compl
  set cond : ℝ × PlaneRay → Prop := fun q =>
    (o q).usable N ∧ (o q).unforced ∧ baseLaunch.matchesOn N k (o q).model ∧
      MapsTo (localCoord (q.2.inv q.1) ∘ (o q).f) (closure (points N.outer.inside))
        (points (exhauster U j)) ∧ Qh q with hcond
  have hKq : ∀ᵐ q ∂Pm.map R, q ∈ B → cond q → K q (Prod.mk q ⁻¹' bad) = 0 := by
    filter_upwards [htest', N25_6.given_full_ae hK hfull, hExact, hqcont]
      with q hq hfq hex hqc hqB hcq
    have hoq : o q = ⟨q.2.lifted p.ρ q.1, w, r, x⟩ := hop _ hqc _
    obtain ⟨y, hy1, hy2⟩ := (hfq.and hex).exists
    have hReg : RadCap.Reg q := by
      have := (hy1.2 (by rw [hy2]; exact hqB)).2
      rwa [hy2] at this
    have hqA : q ∈ A := hAin q hReg hcq.2.2.2.1
    have hsub : points (exhauster U j) ⊆ points (exhauster U (j + 1)) :=
      subset_closure.trans (hEx.1 j).2.2
    have htst := hq hqB 1 (o q) N (by rw [hoq]) hcq.1 hcq.2.1 (hcq.2.2.2.1.mono_right hsub)
    set μq := (K q).map (N25_6.maxLevelRead (U := U) (j + 1)) with hμq
    have : IsProbabilityMeasure μq :=
      (Measure.isProbabilityMeasure_map_iff hmlm.aemeasurable).2 inferInstance
    have hZq : ∀ᵐ z ∂μq, N25_6.historyCode (CodedAE.sdMeas σ z).1 = N25_6.historyCode q ∧
        z ∈ Z := by
      have hmset : MeasurableSet {z : ExitPair U |
          N25_6.historyCode (CodedAE.sdMeas σ z).1 = N25_6.historyCode q ∧ z ∈ Z} :=
        ((N25_6.measurable_historyCode.comp (measurable_fst.comp hsdm))
          (measurableSet_singleton _)).inter hZm
      refine (ae_map_iff hmlm.aemeasurable hmset).2 ?_
      filter_upwards [hfq, hex] with y hy hRy
      have hy' := (hy.2 (by rw [hRy]; exact hqB)).1
      refine ⟨?_, hy.1⟩
      rw [CodedAE.sdMeas_eq (hZP _ hy.1).1]
      show N25_6.historyCode (stopData σ (ml y)) = _
      rw [hy', hRy]
    have hgG : ∀ᵐ z ∂μq, (o q).fromExit N p q.1 z = G' z := by
      refine hZq.mono fun z hz' => ?_
      obtain ⟨hcode, hzZ⟩ := hz'
      have hzc := hZP z hzZ
      have hsd : stopData σ z = q := by
        rw [CodedAE.sdMeas_eq hzc.1] at hcode
        change N25_6.historyCode (stopData σ z) = N25_6.historyCode q at hcode
        have h1 : (stopData σ z).2 ∈ N20_0.planeCont := CodedAE.cont_absolute hzc.1 _
        have := congrArg N25_6.historyDecode hcode
        rwa [N25_6.historyDecode_code h1, N25_6.historyDecode_code hqc] at this
      rw [← hzc.2]
      show _ = readOn A o N p c0 (stopData σ z) z
      rw [hsd]
      unfold readOn
      rw [if_pos hqA]
    have hfm : AEMeasurable ((o q).fromExit N p q.1 : ExitPair U → _) μq :=
      hG.measurable_mk.aemeasurable.congr (hgG.mono fun _ h => h.symm)
    have h0 := hown q _ hqc hcq.2.2.2.2 hcq.1 hcq.2.2.1 (hpq ▸ htst)
    have h1 := ae_of_ae_map hfm h0
    have h2 : ∀ᵐ z ∂μq, (q, G' z) ∈ T' := by
      filter_upwards [h1, hgG] with z a b
      rwa [← b]
    exact ae_iff.1 (ae_of_ae_map hmlm.aemeasurable h2)
  have hfin : ∀ᵐ y ∂Pm, (R y ∈ B ∧ cond (R y)) → (R y, id y) ∉ bad :=
    ae_of_fiber_zero hK hbadm (S := fun q => q ∈ B ∧ cond q)
      (by filter_upwards [ae_of_ae_map hRm hKq] with y hy h; exact hy h.1 h.2)
  filter_upwards [hfin, hread, hfull, hC, hfacts, hgen, hexit, hAd]
    with y h1 h3 h4 hCy hfy hgy hxy hAdy hsT q hq husable hunforced hmatch hmaps hQy
  have hyB : R y ∈ B :=
    (levelStop_common hEx hCy hAdy (fun i => (hfy i).1) (fun i => (hxy i).1)
      (fun i => (hxy i).2) hKc r₀ s₀ (n := j) (j := j) le_rfl).1.2 hsT
  obtain ⟨-, hsd, hReg⟩ := h3 hyB
  set t := diskStop Kc r₀ s₀ (exhauster U j) (y.1 j) with ht
  have hR : R y = (t, (y.1 j).absolute t) := rfl
  have hoR : o (R y) = q := by
    rw [hR, hop _ (CodedAE.cont_absolute (hfy j).1 t), hq,
      ExitChainStep.lifted_absolute le_rfl]
  have hinv : (R y).2.inv (R y).1 = (y.1 j).inv t := by
    rw [hR]; exact StopAgree.inv_absolute le_rfl
  have hcR : cond (R y) := by
    show (o (R y)).usable N ∧ (o (R y)).unforced ∧ baseLaunch.matchesOn N k (o (R y)).model ∧
      MapsTo (localCoord ((R y).2.inv (R y).1) ∘ (o (R y)).f) (closure (points N.outer.inside))
        (points (exhauster U j)) ∧ Qh (R y)
    rw [hoR, hinv]
    exact ⟨husable, hunforced, hmatch, hmaps, by rw [hR]; exact hQy⟩
  have hAy : R y ∈ A := hAin _ hReg hcR.2.2.2.1
  have hG'T : (R y, G' (ml y)) ∈ T' := by
    by_contra h
    exact h1 ⟨hyB, hcR⟩ h
  have hval : G (ml y) = q.fromExit N p t (ml y) := by
    show readOn A o N p c0 (stopData σ (ml y)) (ml y) = _
    rw [hsd]
    unfold readOn
    rw [if_pos hAy, hoR, hR]
  rw [← (hZP _ h4.1).2, hval] at hG'T
  have hq0 : q.a = (y.1 j).lifted p.ρ t := by rw [hq]
  have hqz : q.z = w := by rw [hq]
  have hlev := fromExit_level hEx hCy (fun i => (hfy i).2.2) (hfy j).2.1 (hgy (j + 1)) hN q p
    (by rw [hqz]; exact hz) (by rw [hqz]; exact hzN) hsT hq0 hmaps y.2
  rw [← hlev]
  exact hG'T

end Proper

end IGBlueprint.Lib.N27_3
