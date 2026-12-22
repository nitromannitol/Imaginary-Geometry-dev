import IGBlueprint.Lib.N27_3_CutRead
import IGBlueprint.Lib.N27_3_OwnCore
import IGBlueprint.Lib.N27_3_OwnProper
import IGBlueprint.Lib.N25_6ProperInterior
import IGBlueprint.Lib.N25_6InteriorComplete
import IGBlueprint.Lib.N25_6ProperSeed
import IGBlueprint.Lib.N27_1CapOpening
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N29_2OpeningChoice
import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N25_6OpeningBranches
import IGBlueprint.Lib.N25_6BranchAgreement
import IGBlueprint.Lib.N25_6OpeningTube
import IGBlueprint.Lib.N25_6OpeningFirstHit
import IGBlueprint.Lib.N25_6RawWindowRead
import IGBlueprint.Lib.N25_6InwardGeometry
import IGBlueprint.Lib.N25_6Calibration
import IGBlueprint.Lib.N25_6SurvivorPath
import IGBlueprint.Lib.N25_6AbsoluteKernelTurn
import IGBlueprint.Lib.N25_1EntranceAligned
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N22_1LiftGeometry
import IGBlueprint.Lib.N27_1ExitChainAE
import IGBlueprint.Lib.N27_1ExitChainStep
import IGBlueprint.Lib.N27_1CapExit
import IGBlueprint.Lib.N27_1MapBack
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_1CodedAE
import IGBlueprint.Lib.N27_1History

/-! Node 27.3, `ownTests`: the plane background. The absolute entrance law is cut at the
own stop, the field is read through one fixed rotated cap, and the clause for every sample
follows from the law of the entrance pair. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib LQGMetric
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

private theorem argOf_rot {x Δ : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (x + Δ) (cis Δ * z) := by
  refine ⟨mul_ne_zero (cis_ne Δ) h.1, ?_⟩
  have hc : cis (x + Δ) = cis Δ * cis x := by
    rw [cis_split (x + Δ) x, add_sub_cancel_left]
  rw [norm_mul, norm_cis_one, one_mul, hc]
  conv_lhs => rw [h.2]
  ring

/-- Two usable openings with the same point and the same total weight differ by a rotation,
both in the chart and in the window correction. -/
theorem opening_rot {o o0 : Opening} {N : Nest} (hu : o.usable N) (hu0 : o0.usable N)
    (hz : o0.z = o.z) (htot : o.a.total = o0.a.total) (q b : ℝ) :
    o.f = (fun v => cis (o.a.w - o0.a.w) * o0.f v) ∧
      EqOn (o.windowTerm N q b)
        (fun v => o0.windowTerm N q b v + (o0.a.strength q - chi q) * (o.a.w - o0.a.w))
        (closure (points N.outer.inside)) := by
  set Δ := o.a.w - o0.a.w with hΔ
  have hf : o.f = fun v => cis Δ * o0.f v := by
    funext v
    unfold Opening.f Opening.poleImage
    rw [hz, cis_split o.a.w o0.a.w, ← hΔ]
    ring
  refine ⟨hf, fun v hv => ?_⟩
  have hN := hu.2.1
  have hK := N25_6.opening_sameBranch_specs o0 N hu0
  obtain ⟨⟨h1c, h1z, h1a⟩, ⟨h2c, h2z, h2a⟩⟩ := hK
  have hb1 : EqOn (Opening.sameBranch N o.f o.a.w)
      (fun v => Opening.sameBranch N o0.f o0.a.w v + Δ) (closure (points N.outer.inside)) := by
    refine N25_6.sameBranch_eq_of_candidate hN (h1c.add continuousOn_const) ?_ fun z hz' => ?_
    · show Opening.sameBranch N o0.f o0.a.w 0 + Δ = o.a.w
      rw [h1z, hΔ]; ring
    · rw [hf]
      exact argOf_rot (h1a z hz')
  have hd : deriv o.f = fun v => cis Δ * deriv o0.f v := by
    rw [hf]
    funext v
    exact deriv_const_mul_field _
  have hb2 : EqOn (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2))
      (fun v => Opening.sameBranch N (deriv o0.f) (o0.a.w + π / 2) v + Δ)
      (closure (points N.outer.inside)) := by
    refine N25_6.sameBranch_eq_of_candidate hN (h2c.add continuousOn_const) ?_ fun z hz' => ?_
    · show Opening.sameBranch N (deriv o0.f) (o0.a.w + π / 2) 0 + Δ = o.a.w + π / 2
      rw [h2z, hΔ]; ring
    · rw [hd]
      exact argOf_rot (h2a z hz')
  have hs : o.a.strength q = o0.a.strength q := by
    unfold CircleWord.strength
    rw [htot]
  have hn : ‖o.f v‖ = ‖o0.f v‖ := by
    rw [hf, norm_mul, norm_cis_one, one_mul]
  show o.a.strength q * Opening.sameBranch N o.f o.a.w v + b * Real.log ‖o.f v‖
      - chi q * Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) v = _
  rw [hb1 hv, hb2 hv, hn, hs]
  show _ = o0.a.strength q * Opening.sameBranch N o0.f o0.a.w v + b * Real.log ‖o0.f v‖
      - chi q * Opening.sameBranch N (deriv o0.f) (o0.a.w + π / 2) v
      + (o0.a.strength q - chi q) * Δ
  ring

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

/-- **The cut lemma on the absolute law.** Every full core of the tested laws is hit by the
own cap read at a fixed own time. -/
theorem plane_cut {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid)
    {T' : Set (Curve × Fld N.middle.inside)} (hT' : MeasurableSet T')
    (hown : ∀ (o : Opening) (e : PlaneRay) (ρ s : ℝ)
      (J : Measure (Curve × Fld N.middle.inside)), -2 < ρ → o.a = e.lifted ρ s →
      o.usable N → (ρ = 0 ∨ baseLaunch.matchesOn N k o.model) →
      o.tested N k J → ∀ᵐ y ∂J, y ∈ T')
    {L : CircleWord → Measure DiskPair}
    (hL : DiskKernels (Seed.flow k 0 0).q (Seed.flow k 0 0).b (Seed.flow k 0 0).C L)
    {J : Measure (PlaneRay × PlaneField)} [SigmaFinite J]
    (hGeo : ∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont ∧ x.1.generated ∧
      Tendsto (pt ∘ x.1.η) atTop (𝓝 pole))
    (hRaw : N25_6.FullRawRestart (Seed.flow k 0 0) J L) (s : ℝ) (w : ℂ) (r x : ℝ) :
    ∀ᵐ z ∂J, ∀ o : Opening, o = ⟨z.1.lifted (Seed.flow k 0 0).ρ s, w, r, x⟩ →
      o.usable N → o.unforced →
      ((Seed.flow k 0 0).ρ = 0 ∨ baseLaunch.matchesOn N k o.model) →
      o.fromExit N (Seed.flow k 0 0) s ((z.1, z.2) : ExitPair ⊤) ∈ T' := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N27_1.flow_good' hk
  have hq : 0 < p.q := hk.1
  by_cases hne : ∃ y : PlaneRay × PlaneField,
      (⟨y.1.lifted p.ρ s, w, r, x⟩ : Opening).usable N
  swap
  · exact ae_of_all _ fun z o ho hu _ _ => (hne ⟨z, ho ▸ hu⟩).elim
  obtain ⟨y0, hu0⟩ := hne
  set o0 : Opening := ⟨y0.1.lifted p.ρ s, w, r, x⟩ with ho0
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
    (oy y).unforced ∧ (p.ρ = 0 ∨ baseLaunch.matchesOn N k (oy y).model) with hSd
  have hrec : RecordStop (J.map Prod.fst) PlaneRay.absolute (fun _ => s) :=
    ⟨aemeasurable_const, fun t => ⟨{_ω | s ≤ t}, MeasurableSet.const (s ≤ t),
      ae_of_all _ fun _ => Iff.rfl⟩⟩
  obtain ⟨hSF, K, hKm, hGiven, hKeq⟩ := hRaw (fun _ => s) hrec
  letI := hKm
  letI := hSF
  have hsub : punctured ≤ dWin := by
    change points punctured ⊆ points dWin
    rw [N24_1.points_punctured, points_diskWin]
    exact fun _ hz => hz.1
  have hrestr : Measurable (fun y : DiskPair => (y.1, restrictField punctured y.2)) :=
    measurable_fst.prodMk ((N2_3R.measurable_restrictField hsub).comp measurable_snd)
  have hS : ∀ᵐ z ∂J, S (markedObservation (fun _ => s) z) →
      K (markedObservation (fun _ => s) z) (Prod.mk (markedObservation (fun _ => s) z) ⁻¹' E) = 0 := by
    filter_upwards [hKeq, hGeo] with z hKz hg hSz
    set y := markedObservation (fun _ => s) z with hy
    set o := oy y with ho
    have ha : o.a = z.1.lifted p.ρ s := by
      have h1 : o.a = (z.1.absolute s).lifted p.ρ s := N27_1.CapOpening.opening_a hSz.1
      rw [h1]
      exact N27_1.ExitChainStep.lifted_absolute le_rfl
    have hu : o.usable N := hSz.2.1
    have hDS : DiskSurvival p.q p.b p.C o.a (L (z.1.lifted p.ρ s)) := by
      rw [ha]
      exact N25_6.legal_disk_kernel_survival hq hL
        (N29_2.legal_lifted_of_generated hg.2.1 hp.2 s)
    have hpaths := N25_6.survivor_tube_paths hq hu hDS
    have haeW := N25_6.aemeasurable_survivor_rawWindow hq hu hDS
    have hcal : o.calibration p.q p.b p.C = 0 :=
      N25_6.unforced_lifted_calibration hp ((hg.2.1 s).2.2.2 s le_rfl).1 ha hu.1 hSz.2.2.1
    have htested : o.tested N k ((L (z.1.lifted p.ρ s)).map (o.toWindow N k p.b p.C)) :=
      (N25_6.interior_complete hk.1).1 o.a p.b p.C _ hDS o N rfl hu
    have hae := hown o z.1 p.ρ s _ hp.2 ha hu hSz.2.2.2 htested
    have hW : (o.toWindow N k p.b p.C) = fun v : DiskPair =>
        rawWindowRead o N p.q p.b (v.1, restrictField punctured v.2) :=
      funext fun v => N25_6.toWindow_eq_raw (p := p) o N hu hcal v
    have haeR : AEMeasurable (o.toWindow N k p.b p.C) (L (z.1.lifted p.ρ s)) := by
      rw [hW]
      exact haeW.comp_measurable hrestr
    have hae' := ae_of_ae_map haeR hae
    have hgood := ae_of_ae_map measurable_fst.aemeasurable hpaths
    have hfin : ∀ᵐ v ∂(L (z.1.lifted p.ρ s)),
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
  set y := markedObservation (fun _ => s) z with hy
  have hyc : y.2 ∈ N20_0.planeCont := N27_1.CodedAE.cont_absolute hg.1 s
  have hoya : (oy y).a = z.1.lifted p.ρ s := by
    have h1 : (oy y).a = (z.1.absolute s).lifted p.ρ s := N27_1.CapOpening.opening_a hyc
    rw [h1]
    exact N27_1.ExitChainStep.lifted_absolute le_rfl
  have hoyo : oy y = o := by
    rw [ho]
    show (⟨(oy y).a, w, r, x⟩ : Opening) = _
    rw [hoya]
  have hSz : S y := ⟨hyc, hoyo ▸ hu, hoyo ▸ hun, hoyo ▸ hm⟩
  have hFmem : F (y, absoluteDiskRead p s z) ∈ T' := by
    have h := hz hSz
    by_contra hc
    exact h hc
  -- the read of the own ray satisfies the path properties
  have hpr : Continuous (absoluteDiskRead p s z).1.tip ∧
      (∀ t, N20_1T.tipM t (absoluteDiskRead p s z).1.W = (absoluteDiskRead p s z).1.tip t) ∧
      (∀ t, (absoluteDiskRead p s z).1.tip t ∈ closure D) ∧
      (absoluteDiskRead p s z).1.tip 0 = o.f 0 ∧
      (∃ t, (absoluteDiskRead p s z).1.tip t ∉ o.f '' closure (points N.inner.inside)) := by
    have hread : (absoluteDiskRead p s z).1
        = turnRadial (2 * π * ((-(z.1.index s) : ℤ) : ℝ)) (z.1.inward s) := by
      show turnRadial (-(z.1.index s : ℝ) * fullTurn) (z.1.inward s) = _
      congr 1
      unfold fullTurn
      push_cast
      ring
    have htip := N25_6.turnRadial_tip_eq (z.1.inward s) (-(z.1.index s))
    obtain ⟨hcont, hmem, h0⟩ := N25_6.inward_tip_geometry hg.2.1 s
    have hW := (N27_1.MapBack.inward_good_at hg.2.1 s).1
    rw [hread]
    refine ⟨by rw [htip]; exact hcont, fun t => ?_, fun t => by rw [htip]; exact hmem t, ?_, ?_⟩
    · have hWc : Continuous (turnRadial (2 * π * ((-(z.1.index s) : ℤ) : ℝ)) (z.1.inward s)).W := by
        show Continuous fun u => (z.1.inward s).W u + 2 * π * ((-(z.1.index s) : ℤ) : ℝ)
        exact hW.add continuous_const
      have hgen : diskGenerated (z.1.inward s).W t :=
        (((hg.2.1 (s + t)).2.2.2 s (by linarith [t.2])).2.2.2 t le_rfl).1
      have hgen' := (N20_0.diskGenerated_of_cis
        (fun u => N21_2.turnRadial_cis (z.1.inward s) (-(z.1.index s)) u) t).2 hgen
      exact N20_1T.tipM_eq hWc hgen'
    · rw [htip, h0]
      have hz0 : o.z ≠ 0 := by
        have : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
        exact fun h => by simp [h] at this
      have hoa : o.a.w = -z.1.U s := by rw [ho]; rfl
      have hfo : o.f 0 = cis o.a.w := by
        have hs0 : star o.z ≠ 0 := star_ne_zero.2 hz0
        unfold Opening.f Opening.poleImage
        field_simp [hz0, hs0]
        ring
      rw [hfo, hoa]
    · have hzim : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
      have havoid := N25_6.opening_inner_image_avoids_target o N hN hzim hu.2.2
      have hlim := N25_6.inward_tip_tendsto_of_pole hg.2.1 hg.2.2 s
      have hopen := havoid.1.isClosed.isOpen_compl.mem_nhds havoid.2
      obtain ⟨t, ht⟩ := (hlim.eventually hopen).exists
      exact ⟨t, by rw [htip]; exact ht⟩
  have htot : o.a.total = o0.a.total := by rw [ho]; rfl
  have hzz : o0.z = o.z := by rw [ho]
  obtain ⟨hfr, hwr⟩ := opening_rot hu hu0 hzz htot p.q p.b
  have hθy : θ y = o.a.w := by
    show (oy y).a.w = o.a.w
    rw [hoyo]
  have hfirst : G (cis (θ0 - θ y), (absoluteDiskRead p s z).1)
      = o.toEdge N (absoluteDiskRead p s z).1 := by
    rw [hθy]
    refine hG o (cis (θ0 - o.a.w)) hu (norm_cis_one _) hzz ?_ _ hpr
    show cis o0.a.w * star o0.z / o0.z = cis (θ0 - o.a.w) * (cis o.a.w * star o.z / o.z)
    have : cis θ0 = cis (θ0 - o.a.w) * cis o.a.w := cis_split θ0 o.a.w
    rw [show o0.a.w = θ0 from rfl, hzz, this]
    ring
  have hsecond : pullAdd N.middle.inside (fun v => cis (θ y - θ0) * o0.f v)
        (fun v => o0.windowTerm N p.q p.b v + c0 * (θ y - θ0)) (absoluteDiskRead p s z).2
      = pullAdd N.middle.inside o.f (o.windowTerm N p.q p.b) (absoluteDiskRead p s z).2 := by
    rw [hθy]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun u _ => ?_) (fun u hu' => ?_)
    · exact (congrFun hfr u).symm
    · exact (hwr (middle_sub_outer hN hu')).symm
  have hread : F (y, absoluteDiskRead p s z)
      = rawWindowRead o N p.q p.b (absoluteDiskRead p s z) :=
    Prod.ext hfirst hsecond
  rw [N25_6.rawWindowRead_eq (p := p) hu hg.2.1 s z.2]
  rw [show (z.1, z.2) = z from rfl, ← hread]
  exact hFmem

/-- **From the entrance law to the samples.** A property holding almost everywhere for every
absolute law of the entrance construction holds at the aligned lift of every plane sample. -/
theorem plane_aligned {k : ℝ} (hk : flowing k) (Qx : PlaneRay × PlaneField → Prop)
    (hQx : ∀ L : CircleWord → Measure DiskPair,
      DiskKernels (Seed.flow k 0 0).q (Seed.flow k 0 0).b (Seed.flow k 0 0).C L →
      ∀ (J : Measure (PlaneRay × PlaneField)), SigmaFinite J →
      (∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont ∧ x.1.generated ∧ Tendsto (pt ∘ x.1.η) atTop (𝓝 pole)) →
      N25_6.FullRawRestart (Seed.flow k 0 0) J L → ∀ᵐ z ∂J, Qx z)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {e : Ω → PlaneRay} {H : Ω → PlaneField}
    (hlaw : HasLawOn P (fun x => (e x, reduceField (Seed.flow k 0 0).r (H x)))
      (entrance (Seed.flow k 0 0))) :
    ∀ᵐ ω ∂P, (e ω).generated ∧ e ω ∈ N20_0.planeCont ∧
      ∀ i : ℤ, ((e ω).addIndex i).aligned (Seed.flow k 0 0) (H ω) → Qx ((e ω).addIndex i, H ω) := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N27_1.flow_good' hk
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨Ω0, mΩ0, W, hW, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ0
  letI := hW
  obtain ⟨Q, hQ, F, hF, hRay, hCuts, hRed, hAnchor, hBanks, hData, L, hL, hRaw⟩ :=
    N22_1.exists_absolute_entrance_raw_data p hp
  letI := hQ
  set T := Q.prod (Measure.count : Measure ℤ) with hT
  set I := N22_1.absoluteSampler p F with hIdef
  set J := ENNReal.ofReal p.r • T.map I with hJdef
  obtain ⟨hJoin, hMarg, hFin, hCan, hGiven⟩ :=
    N22_1.absolute_law_from_entrance_data p hp hh.1 Q F hF hRay hCuts hRed hAnchor hBanks hData
  letI : SigmaFinite J := hFin
  have hI : Measurable I := N22_1.measurable_absoluteSampler p hF
  have hJmap : (ENNReal.ofReal p.r • T).map I = J := Measure.map_smul _ hI.aemeasurable
  have hCont : ∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont := by
    rw [← hJmap]
    exact (ae_map_iff hI.aemeasurable (N20_0.measurableSet_planeCont.preimage measurable_fst)).2
      (ae_of_all _ fun x => N22_1.liftRay_cont (N21_2.decodePlane_cont (x.1.1 0).1) _)
  have hGeo : ∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont ∧ x.1.generated ∧
      Tendsto (pt ∘ x.1.η) atTop (𝓝 pole) := by
    filter_upwards [hCont, hCan, N25_6.absolute_sampler_ae_pole p hp hF hRay] with x hc hg he
    exact ⟨hc, fun t => (hg t).1, he⟩
  have hFull := N25_6.full_raw_restart_of_entrance p hp hF hRay hL hRaw hCan
  have hQJ : ∀ᵐ z ∂J, Qx z := hQx L hL J hFin hGeo hFull
  have hAl := N25_1.entrance_aligned_of_absolute_law p hp Q F hF hJoin hRed hGiven
  -- entrance-almost-every goodness
  have hent : ∀ᵐ q ∂entrance p, q.1.generated ∧ q.1 ∈ N20_0.planeCont := by
    have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
      (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
    have hX : ∀ᵐ q ∂entrance p, Continuous q.1.X :=
      ae_of_ae_map measurable_fst.aemeasurable
        (((N24_5.isEntrance hp).1.1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1).mono
          fun _ h => h.2.1)
    filter_upwards [hgen, hX] with q hg hx
    exact ⟨hg, ⟨N24_5.continuous_U_of_generated hg, N24_5.continuous_η_of_generated hg⟩, hx⟩
  set bad := toMeasurable (entrance p) {q | ¬ (q.1.generated ∧ q.1 ∈ N20_0.planeCont)} with hbad
  set G' : Set (PlaneRay × WPField p.r) := badᶜ with hG'
  have hG'm : MeasurableSet G' := (measurableSet_toMeasurable _ _).compl
  have hG'good : ∀ q ∈ G', q.1.generated ∧ q.1 ∈ N20_0.planeCont := by
    intro q hq
    by_contra hc
    exact hq (subset_toMeasurable (entrance p) _ hc)
  have hG'ae : ∀ᵐ q ∂entrance p, q ∈ G' := by
    have h0 : entrance p bad = 0 := by
      rw [hbad, measure_toMeasurable]
      exact ae_iff.1 hent
    rw [ae_iff]
    simpa only [hG', mem_compl_iff, not_not, setOf_mem_eq] using h0
  obtain ⟨J', hJ', hJ'al⟩ := N29_2.exists_measurable_alignedIndex_on_generated hp
  set Jx : PlaneRay × WPField p.r → ℤ := fun q =>
    if h : q ∈ G' then J' (⟨q.1, (hG'good q h).1⟩, q.2.rep) else 0 with hJx
  have hJxm : Measurable Jx := by
    refine Measurable.dite (s := G') (f := fun q : G' => J' (⟨q.1.1, (hG'good q.1 q.2).1⟩, q.1.2.rep))
      (g := fun _ => 0) ?_ measurable_const hG'm
    exact hJ'.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      ((N21_2.measurable_rep hr).comp (measurable_snd.comp measurable_subtype_coe)))
  set Φ : ℤ → PlaneRay × WPField p.r → PlaneRay × PlaneField := fun m q =>
    (N22_1.liftRay (N20_0.planeContinuous q.1) (Jx q + m), shift q.2.rep ((m : ℝ) * p.r)) with hΦ
  have hΦm : ∀ m, Measurable (Φ m) := by
    intro m
    refine Measurable.prodMk ?_ ?_
    · exact N22_1.measurable_liftRay (N20_0.measurable_planeContinuous.comp measurable_fst)
        (fun _ => N20_0.planeContinuous_cont _) (hJxm.add_const m)
    · exact N21_2.measurable_shift_eval.comp
        ((measurable_const (a := (m : ℝ) * p.r)).prodMk
          ((N21_2.measurable_rep hr).comp measurable_snd))
  set D0 := toMeasurable J {x | ¬ Qx x} with hD0
  have hD0m : MeasurableSet D0 := measurableSet_toMeasurable _ _
  have hD00 : J D0 = 0 := by
    rw [hD0, measure_toMeasurable]
    exact ae_iff.1 hQJ
  have hIpre : T (I ⁻¹' D0) = 0 := by
    rw [hJdef, Measure.smul_apply, Measure.map_apply hI hD0m, smul_eq_mul, mul_eq_zero] at hD00
    exact hD00.resolve_left (ENNReal.ofReal_ne_zero_iff.2 hr)
  have hIae : ∀ᵐ y ∂Q, ∀ n : ℤ, I (y, n) ∉ D0 := by
    have h1 := (Measure.measure_prod_null (hI hD0m)).1 hIpre
    filter_upwards [h1] with y hy n hn
    have h2 := Measure.count_eq_zero_iff.1 hy
    have : n ∈ Prod.mk y ⁻¹' (I ⁻¹' D0) := hn
    rw [h2] at this
    exact this
  have hQent : ∀ᵐ q ∂entrance p, ∀ m : ℤ, Φ m q ∉ D0 := by
    have hset : MeasurableSet {q | ∀ m : ℤ, Φ m q ∉ D0} := by
      rw [show {q | ∀ m : ℤ, Φ m q ∉ D0} = ⋂ m : ℤ, (Φ m ⁻¹' D0)ᶜ by ext; simp]
      exact MeasurableSet.iInter fun m => (hΦm m hD0m).compl
    rw [← hJoin, ae_map_iff (N21_2.measurable_entranceJoin p).aemeasurable hset]
    have hG'Q : ∀ᵐ y ∂Q, N21_2.entranceJoin p y ∈ G' :=
      ae_of_ae_map (N21_2.measurable_entranceJoin p).aemeasurable (hJoin.symm ▸ hG'ae)
    filter_upwards [hIae, hAl, hRed, hG'Q] with y hIy hay hry hGy m
    set q := N21_2.entranceJoin p y with hqd
    have hgood := hG'good q hGy
    set n : ℤ := -⌊(F y) (unitTest ⊤) / p.r⌋ with hn
    have hq2 : q.2 = reduceField p.r (F y) := by
      rw [hry]
      rfl
    have hrep : q.2.rep = shift (F y) ((n : ℝ) * p.r) := by
      rw [hq2, N25_2Pin.rep_reduce (V := ⊤) ⟨0, trivial⟩ hr, hn]
      unfold N25_2Pin.canon
      push_cast
      ring_nf
    have halq : (q.1.addIndex n).aligned p q.2.rep := by
      rw [hrep]
      have hf := (N24_5Ray.atTip_of_generated hgood.1 0).1
      have h0 : (q.1.addIndex 0).aligned p (F y) := by
        rw [N27_1.planeRay_addIndex_zero]
        exact hay
      have := N29_1.aligned_add_int (p := p) hf h0 n
      rwa [zero_add] at this
    have hJq : Jx q = n := by
      simp only [hJx, dif_pos hGy]
      exact hJ'al (⟨q.1, _⟩, q.2.rep) n halq
    have hΦI : Φ m q = I (y, n + m) := by
      have h1 : N20_0.planeContinuous q.1 = q.1 := if_pos hgood.2
      have h2 : shift q.2.rep ((m : ℝ) * p.r) = shift (F y) (((n + m : ℤ) : ℝ) * p.r) := by
        rw [hrep, N25_2Pin.shift_shift]
        congr 1
        push_cast
        ring
      show (N22_1.liftRay (N20_0.planeContinuous q.1) (Jx q + m), shift q.2.rep ((m : ℝ) * p.r))
        = (N22_1.liftRay q.1 (n + m), shift (F y) (((n + m : ℤ) : ℝ) * p.r))
      rw [h1, hJq, h2]
    rw [hΦI]
    exact hIy (n + m)
  have hPent : ∀ᵐ ω ∂P, ∀ m : ℤ, Φ m (e ω, reduceField p.r (H ω)) ∉ D0 :=
    ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hQent)
  have hPG : ∀ᵐ ω ∂P, (e ω, reduceField p.r (H ω)) ∈ G' :=
    ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hG'ae)
  filter_upwards [hPent, hPG] with ω hω hGω
  have hgood := hG'good _ hGω
  refine ⟨hgood.1, hgood.2, fun i hi => ?_⟩
  set q : PlaneRay × WPField p.r := (e ω, reduceField p.r (H ω)) with hqd
  set n : ℤ := -⌊(H ω) (unitTest ⊤) / p.r⌋ with hn
  have hrep : q.2.rep = shift (H ω) ((n : ℝ) * p.r) := by
    show (reduceField p.r (H ω)).rep = _
    rw [N25_2Pin.rep_reduce (V := ⊤) ⟨0, trivial⟩ hr, hn]
    unfold N25_2Pin.canon
    push_cast
    ring_nf
  have halq : (q.1.addIndex (i + n)).aligned p q.2.rep := by
    rw [hrep]
    have hf := (N24_5Ray.atTip_of_generated hgood.1 0).1
    exact N29_1.aligned_add_int (p := p) hf hi n
  have hJq : Jx q = i + n := by
    simp only [hJx, dif_pos hGω]
    exact hJ'al (⟨q.1, _⟩, q.2.rep) (i + n) halq
  have hΦq : Φ (-n) q = ((e ω).addIndex i, H ω) := by
    have h1 : N20_0.planeContinuous q.1 = q.1 := if_pos hgood.2
    have h2 : shift q.2.rep (((-n : ℤ) : ℝ) * p.r) = H ω := by
      rw [hrep, N25_2Pin.shift_shift]
      convert N25_2Pin.shift_zero (H ω) using 2
      push_cast
      ring
    show (N22_1.liftRay (N20_0.planeContinuous q.1) (Jx q + -n),
      shift q.2.rep (((-n : ℤ) : ℝ) * p.r)) = _
    rw [h1, hJq, h2, add_neg_cancel_right]
    rfl
  have h := hω (-n)
  rw [hΦq] at h
  by_contra hc
  exact h (subset_toMeasurable J _ hc)

end IGBlueprint.Lib.N27_3
