import IGBlueprint.Lib.N27_3_DiskStop
import IGBlueprint.Lib.N27_3_OwnPlane

/-! Node 27.3, slit reading, plane background: the opening tests at the disk stop strictly
before the exit of level `j`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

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

/-- The cut lemma on the absolute law at a recorded stopping time. -/
theorem stop_cut {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid)
    {T' : Set (Curve × Fld N.middle.inside)} (hT' : MeasurableSet T')
    (hown : ∀ (o : Opening) (e : PlaneRay) (ρ s : ℝ)
      (J : Measure (Curve × Fld N.middle.inside)), -2 < ρ → o.a = e.lifted ρ s →
      o.usable N → baseLaunch.matchesOn N k o.model → o.tested N k J → ∀ᵐ y ∂J, y ∈ T')
    {L : CircleWord → Measure DiskPair}
    (hL : DiskKernels (Seed.flow k 0 0).q (Seed.flow k 0 0).b (Seed.flow k 0 0).C L)
    {J : Measure (PlaneRay × PlaneField)} [SigmaFinite J]
    (hGeo : ∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont ∧ x.1.generated ∧
      Tendsto (pt ∘ x.1.η) atTop (𝓝 pole))
    (hRaw : N25_6.FullRawRestart (Seed.flow k 0 0) J L) (τ : PlaneRay → ℝ) (hrec : RecordStop (J.map Prod.fst) PlaneRay.absolute τ)
    (w : ℂ) (r x : ℝ) :
    ∀ᵐ z ∂J, ∀ o : Opening, o = ⟨z.1.lifted (Seed.flow k 0 0).ρ (τ z.1), w, r, x⟩ →
      o.usable N → o.unforced → baseLaunch.matchesOn N k o.model →
      o.fromExit N (Seed.flow k 0 0) (τ z.1) ((z.1, z.2) : ExitPair ⊤) ∈ T' := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N27_1.flow_good' hk
  have hq : 0 < p.q := hk.1
  by_cases hne : ∃ y : PlaneRay × PlaneField,
      (⟨y.1.lifted p.ρ (τ y.1), w, r, x⟩ : Opening).usable N
  swap
  · exact ae_of_all _ fun z o ho hu _ _ => (hne ⟨z, ho ▸ hu⟩).elim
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
  set E : Set (MarkedHistory × RawDiskPair) := {q | F q ∉ T'} with hE
  have hEm : MeasurableSet E := (hFm hT').compl
  set S : MarkedHistory → Prop := fun y => y.2 ∈ N20_0.planeCont ∧ (oy y).usable N ∧
    (oy y).unforced ∧ baseLaunch.matchesOn N k (oy y).model with hSd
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
    have hae := hown o z.1 p.ρ (τ z.1) _ hp.2 ha hu hSz.2.2.2 htested
    have hW : (o.toWindow N k p.b p.C) = fun v : DiskPair =>
        rawWindowRead o N p.q p.b (v.1, restrictField punctured v.2) :=
      funext fun v => N25_6.toWindow_eq_raw (p := p) o N hu hcal v
    have haeR : AEMeasurable (o.toWindow N k p.b p.C) (L (z.1.lifted p.ρ (τ z.1))) := by
      rw [hW]
      exact haeW.comp_measurable hrestr
    have hae' := ae_of_ae_map haeR hae
    have hgood := ae_of_ae_map measurable_fst.aemeasurable hpaths
    have hfin : ∀ᵐ v ∂(L (z.1.lifted p.ρ (τ z.1))),
        F (y, (v.1, restrictField punctured v.2)) ∈ T' := by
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
  filter_upwards [hcut, hGeo] with z hz hg o ho hu hun hm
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
  have hSz : S y := ⟨hyc, hoyo ▸ hu, hoyo ▸ hun, hoyo ▸ hm⟩
  have hFmem : F (y, absoluteDiskRead p (τ z.1) z) ∈ T' := by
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

/-- Below the cut time the disk stop of a ray and of its stopped ray agree. -/
theorem diskStop_of_absolute_lt {K : Set ℂ} (hK : IsClosed K) (r s : ℝ) (V : Window)
    {a : PlaneRay} (hc : Continuous a.η) (hb : BddBelow {u | a.η u ∉ points V}) {t : ℝ}
    (h : diskStop K r s V (a.absolute t) < t) :
    diskStop K r s V a = diskStop K r s V (a.absolute t) := by
  set S : PlaneRay → Set ℝ := fun b =>
    insert s {u | b.η u ∉ points V ∨ (r ≤ u ∧ b.η u ∈ K)} with hS
  have hcl : ∀ b : PlaneRay, Continuous b.η → IsClosed (S b) := by
    intro b hbc
    have h1 : IsClosed ({u | b.η u ∉ points V} ∪ {u | r ≤ u ∧ b.η u ∈ K}) :=
      (V.isOpen.isClosed_compl.preimage hbc).union
        ((isClosed_Ici (a := r)).inter (hK.preimage hbc))
    have h2 := (isClosed_singleton (x := s)).union h1
    rwa [← insert_eq] at h2
  have hη : ∀ u ≤ t, (a.absolute t).η u = a.η u := fun u hu => by
    show a.η (min t u) = a.η u
    rw [min_eq_right hu]
  have hac : Continuous (a.absolute t).η := by
    have : (a.absolute t).η = fun u => a.η (min t u) := rfl
    rw [this]
    exact hc.comp (continuous_const.min continuous_id)
  have hiff : ∀ u ≤ t, (u ∈ S (a.absolute t) ↔ u ∈ S a) := by
    intro u hu
    simp only [hS, mem_insert_iff, mem_setOf_eq, hη u hu]
  have hba : BddBelow (S a) :=
    BddBelow.insert s (hb.union (⟨r, fun v hv => hv.1⟩ : BddBelow {v | r ≤ v ∧ a.η v ∈ K}))
  have hbt : BddBelow (S (a.absolute t)) := by
    obtain ⟨c, hcb⟩ := hba
    refine ⟨min c t, fun u hu => ?_⟩
    rcases le_or_gt u t with h' | h'
    · exact (min_le_left _ _).trans (hcb ((hiff u h').1 hu))
    · exact (min_le_right _ _).trans h'.le
  have hm : sInf (S (a.absolute t)) ∈ S (a.absolute t) :=
    (hcl _ hac).csInf_mem (insert_nonempty _ _) hbt
  have hm' : sInf (S a) ∈ S a := (hcl _ hc).csInf_mem (insert_nonempty _ _) hba
  change sInf (S (a.absolute t)) < t at h
  change sInf (S a) = sInf (S (a.absolute t))
  have h1 : sInf (S a) ≤ sInf (S (a.absolute t)) := csInf_le hba ((hiff _ h.le).1 hm)
  exact le_antisymm h1 (csInf_le hbt ((hiff _ (h1.trans h.le)).2 hm'))

/-- A generated plane ray stays in a window about the origin at early times. -/
theorem bddBelow_exit_of_generated {e : PlaneRay} (hg : e.generated) {V : Window}
    (hV0 : 0 ∈ points V) : BddBelow {u | e.η u ∉ points V} := by
  obtain ⟨c, hc⟩ := eventually_atBot.1 ((hg 0).1.eventually (V.isOpen.mem_nhds hV0))
  exact ⟨c, fun t ht => le_of_not_ge fun h => ht (hc t h)⟩

/-- The disk stop is recorded for an absolute law of generated plane rays. -/
theorem recordStop_disk {J : Measure (PlaneRay × PlaneField)}
    (hGeo : ∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont ∧ x.1.generated ∧
      Tendsto (pt ∘ x.1.η) atTop (𝓝 pole))
    {K : Set ℂ} (hK : IsClosed K) (r s : ℝ) {V : Window} (hV0 : 0 ∈ points V) :
    RecordStop (J.map Prod.fst) PlaneRay.absolute (diskStop K r s V) := by
  have hbb : MeasurableSet {e : N24_5.Good | BddBelow {u | e.1.η u ∉ points V}} := by
    have hEc : IsClosed (points V)ᶜ := V.isOpen.isClosed_compl
    have he : {e : N24_5.Good | BddBelow {u | e.1.η u ∉ points V}}
        = (Subtype.val : N24_5.Good → PlaneRay) ⁻¹'
          ⋃ c : ℕ, ⋂ n : ℕ, (N29_2Seq.hits (points V)ᶜ (-(c : ℝ) - n) (-c))ᶜ := by
      ext e
      exact N29_2Seq.bddBelow_iff (e := e.1) (K := (points V)ᶜ)
    rw [he]
    simp only [preimage_iUnion, preimage_iInter, preimage_compl]
    exact MeasurableSet.iUnion fun c => MeasurableSet.iInter fun n =>
      (N29_2Seq.measurableSet_val_hits hEc _ _).compl
  have hae : ∀ᵐ a ∂J.map Prod.fst,
      a ∈ N24_5.Good ∧ BddBelow {u | a.η u ∉ points V} := by
    have hm := MeasurableSet.subtype_image N24_5.measurableSet_good hbb
    refine ((ae_map_iff measurable_fst.aemeasurable hm).2 (hGeo.mono fun x hx => ?_)).mono ?_
    · exact ⟨⟨x.1, ⟨hx.1.1.1, hx.1.1.2, hx.1.2⟩⟩,
        bddBelow_exit_of_generated hx.2.1 hV0, rfl⟩
    · rintro a ⟨e, he, rfl⟩
      exact ⟨e.2, he⟩
  have hchain : RadStop.ChainStop (J.map Prod.fst) (diskStop K r s V) :=
    RadStop.chainStop_of_galm (measurable_diskStop hK r s V)
      (hae.mono fun a ha => ⟨ha.1, galm_diskStop hK ha.1.2.1 ha.2⟩)
  exact hchain.recordStop (hae.mono fun _ ha => ha.1)

/-- **The opening tests at the disk stop, plane background.** -/
theorem stop_sample {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid)
    {T' : Set (Curve × Fld N.middle.inside)} (hT' : MeasurableSet T')
    (hown : ∀ (o : Opening) (e : PlaneRay) (ρ s : ℝ)
      (J : Measure (Curve × Fld N.middle.inside)), -2 < ρ → o.a = e.lifted ρ s →
      o.usable N → baseLaunch.matchesOn N k o.model → o.tested N k J → ∀ᵐ y ∂J, y ∈ T')
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {e : Ω → PlaneRay} {H : Ω → PlaneField}
    {γ : Ω → Ray}
    (hlaw : HasLawOn P (fun x => (e x, reduceField (Seed.flow k 0 0).r (H x)))
      (entrance (Seed.flow k 0 0)))
    (halign : ∀ᵐ ω ∂P, ∃ i : ℤ, ((e ω).addIndex i).aligned (Seed.flow k 0 0) (H ω) ∧
      γ ω = ((e ω).addIndex i).sequence)
    {Kc : Set ℂ} (hKc : IsClosed Kc) (r₀ s₀ : ℝ) (j : ℕ) (w : ℂ) (r x : ℝ) :
    ∀ᵐ ω ∂P, diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j) < Ray.endTime ⊤ (γ ω) j →
      ∀ o : Opening, o = ⟨(γ ω j).lifted (Seed.flow k 0 0).ρ
        (diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j)), w, r, x⟩ →
      o.usable N → o.unforced → baseLaunch.matchesOn N k o.model →
      MapsTo (localCoord ((γ ω j).inv (diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j))) ∘ o.f)
        (closure (points N.outer.inside)) (points (exhauster ⊤ j)) →
      o.fromExit N (Seed.flow k 0 0) (diskStop Kc r₀ s₀ (exhauster ⊤ j) (γ ω j))
        ((γ ω j, H ω) : ExitPair ⊤) ∈ T' := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N27_1.flow_good' hk
  have hV0 : (0 : ℂ) ∈ points (exhauster ⊤ j) := (N29_1.exhauster_top.1 j).1.1
  have hcut := plane_aligned hk (fun z => ∀ o : Opening,
      o = ⟨z.1.lifted p.ρ (diskStop Kc r₀ s₀ (exhauster ⊤ j) z.1), w, r, x⟩ →
      o.usable N → o.unforced → baseLaunch.matchesOn N k o.model →
      o.fromExit N p (diskStop Kc r₀ s₀ (exhauster ⊤ j) z.1) ((z.1, z.2) : ExitPair ⊤) ∈ T')
    (fun L hL J hSF hGeo hRaw => by
      letI := hSF
      exact stop_cut hk hN hT' hown hL hGeo hRaw _
        (recordStop_disk hGeo hKc r₀ s₀ hV0) w r x) hlaw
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
  intro hs o ho hu hun hm hmaps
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
  have hmem' := hQ i hai o (by rw [hσa]; exact ho) hu hun hm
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
  rw [hγj, h1]
  exact hmem'

end IGBlueprint.Lib.N27_3
