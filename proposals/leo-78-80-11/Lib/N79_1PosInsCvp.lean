import IGBlueprint.Lib.N79_1PosInsCov
import IGBlueprint.Lib.N43_4FinCrd
import IGBlueprint.Lib.N79_1RayTransport

/-!
# `InsideStep`: almost surely the chord in a window is locally a disc ray

`ae_cover`, from 43.1 (`cell`), 27.3, 28.3: the field of the window is made from the field of the half-plane by the chart, and the rays of
the window are functions of it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N43_2Fin (frozen27_3 frozen28_3 law_stepsOf)

/-- The trivial past. -/
theorem given_trivial {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] :
    Given P (fun _ => ()) id fun _ => P := by
  refine ⟨aemeasurable_const, aemeasurable_id, aemeasurable_const, ae_of_all _ fun _ => inferInstance, fun A S _ _ => ?_⟩
  by_cases hA : () ∈ A
  · have e : (fun _ : Ω => ()) ⁻¹' A = univ := eq_univ_of_forall fun _ => hA
    rw [e, Measure.restrict_univ, lintegral_const, measure_univ, mul_one]
    congr 1
    ext h; simp [hA]
  · have e : (fun _ : Ω => ()) ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun _ => hA
    rw [e, Measure.restrict_empty, lintegral_zero_measure]
    have : {h : Ω | () ∈ A ∧ id h ∈ S} = ∅ := eq_empty_of_forall_notMem fun h hh => hA hh.1
    rw [this, measure_empty]

/-- The chart of a window and its inverse. -/
theorem conf_window {f : SphereMap} {W : Window} {arg : ℂ → ℝ} (hf : IsUniformization f half (onSphere W))
    (ha : Lift H (localCoord f) arg) : (∀ x ∈ H, f (pt x) = pt (localCoord f x)) ∧
      Conf hWin W (localCoord f) (localCoord (InverseOn f half)) arg := by
  have him : f '' half = onSphere W := hf.2.2.1.image_eq
  obtain ⟨h1, V, hVW, C⟩ := cell_chart (U := W) (a := arg) (by rw [him]; exact hf) (by rw [him]) ha
  have hV : V = W := by
    refine le_antisymm hVW fun w hw => ?_
    obtain ⟨_, ⟨x, hx, rfl⟩, h2⟩ := him.symm.subset ⟨w, hw, rfl⟩
    have h3 : localCoord f x = w := OnePoint.coe_injective ((h1 x hx).symm.trans h2)
    exact h3 ▸ C.bij.mapsTo hx
  subst hV
  refine ⟨h1, C.sc1, C.sc2, C.fd, C.bij, ?_, C.acont, C.arg⟩
  have hinv : ∀ x ∈ H, localCoord (InverseOn f half) (localCoord f x) = x := fun x hx => by
    have h2 : InverseOn f half (pt (localCoord f x)) ∈ half ∧ f (InverseOn f half (pt (localCoord f x))) = pt (localCoord f x) :=
      Classical.epsilon_spec (p := fun y => y ∈ half ∧ f y = pt (localCoord f x)) ⟨pt x, ⟨x, hx, rfl⟩, h1 x hx⟩
    have h3 := hf.2.2.1.injOn h2.1 ⟨x, hx, rfl⟩ (h2.2.trans (h1 x hx).symm)
    show value (InverseOn f half (pt (localCoord f x))) = x
    rw [h3]; rfl
  refine ⟨hinv, fun w hw => ?_⟩
  obtain ⟨x, hx, rfl⟩ := C.bij.surjOn hw
  rw [hinv x hx]

/-- **The cover.** -/
theorem ae_cover {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {f : SphereMap} {arg : ℂ → ℝ} {W : Window}
    (hf : Extended f half (onSphere W)) (ha : Lift H (localCoord f) arg) (hWa : LQGMetric.ZBAdmissible W) (hWt : W ≠ ⊤)
    {z : ℕ → ℂ} (hz : denseList W z) :
    ∀ᵐ x ∂paired k w, (x.1.map f).Simple →
      Cov k W z (pullAdd W (localCoord (InverseOn f half)) (fun v => chi k * arg (localCoord (InverseOn f half) v)) x.2) (x.1.map f) := by
  obtain ⟨hfH, C⟩ := conf_window hf.1 ha
  set g := localCoord (InverseOn f half) with hg
  set Y : HField → Fld W := pullAdd W g (fun v => chi k * arg (g v)) with hY
  set b := N7_1H.stepsOf k w with hbd
  have hb : b.valid := N7_1H.stepsOf_valid k w
  have hr : (b.word k 0 0).ready := N11_1FinWord.ready_norm hk.1 hw
  have hP : IsProbabilityMeasure b.law := N43_2Fin.isProb_law hk hb
  -- the law of the field of the window
  have hmH : Harmonic (points hWin) b.mean := (N25_6Fin.mean_spec hb).1
  have hgc : ContinuousOn (fun v => chi k * arg (g v)) (points W) := continuousOn_const.mul (C.acont.comp C.gd.continuousOn C.gmaps)
  set m : ℂ → ℝ := fun v => b.mean (g v) + chi k * arg (g v) with hm
  have hbij : SupercriticalConformalCovariance.IsConformalBijection g W hWin :=
    ⟨C.gd, C.gmaps, C.gi, fun x hx => ⟨localCoord f x, C.bij.mapsTo hx, C.inv.1 hx⟩⟩
  have hlaw : b.law.map Y = gffLaw W m :=
    N9_5Fin.pull_law half_greenian.1.2 hWa hbij (N25_2.continuousOn_of_harmonic hmH) hgc
  have hYm : Measurable Y := N9_5Fin.meas_pull hbij hgc
  have hYl : HasLawOn b.law Y (gffLaw W m) := ⟨hYm.aemeasurable, hlaw⟩
  have hmW : Harmonic (points W) m := fun v hv =>
    (N4_1.harmonicAt_comp (hmH _ (C.gmaps hv)) (C.gd.analyticAt (W.isOpen.mem_nhds hv))).add
      (N79_1.harmonic_chart_mean k C.gd C.gmaps C.fd ha v hv)
  have hWc : IsConnected (points W) := by
    rw [← C.bij.image_eq]; exact half_greenian.2.2.1.image _ C.fd.continuousOn
  have hWg : Greenian W := ⟨hWc.1, hWa⟩
  -- the rays of the window
  have hray := fun i => ray_known frozen27_3 frozen28_3 hk hWg hWt hWc hmW (hz.1 ⟨i, rfl⟩) 0
  choose F hF hFs using hray
  have hfit : (Background.proper W m).fits (.flow k 0 0) := ⟨Or.inl ⟨hWg, hWt, hmW, rfl⟩, hWc, fun h => absurd h hWt⟩
  have hsam : ∀ i, RaySample (.proper W m) (.flow k 0 0) b.law (z i) 0 Y fun h => F i (Y h) := fun i =>
    sample_of hWt (hF i) (hFs i) hYl
  have hSF : SameField (.proper W m) k b.law z (fun _ => 0) Y fun h i => F i (Y h) :=
    ⟨hk, hfit, hP, by rw [show (Background.proper W m).law = gffLaw W m from ite_eq_right hWt]; exact hYl, hsam⟩
  -- the pieces
  have hC : conditionalHelpers k 0 := cell hk (frozen27_3 k hk).1 (version_of frozen28_3 hk) 0
  have him : f '' half = onSphere W := hf.1.2.2.1.image_eq
  have h1 := hC b.law (.proper W m) Y z (fun h i => F i (Y h)) (fun _ => ()) (fun _ => b.law) (fun _ => b) (fun _ => f) (fun _ => arg)
    id hSF hz given_trivial aemeasurable_id (ae_of_all _ fun _ => by
      refine ⟨by rw [him]; exact hf.1, by rw [him]; exact subset_rfl, ha, hb, hr, ⟨aemeasurable_id, Measure.map_id⟩,
        ae_of_all _ fun h => ?_⟩
      show h = pullAdd hWin (localCoord f) (fun z => -chi k * arg z) (Y h)
      refine Eq.symm ((N4_6FieldCompose.pullAdd_comp (U := hWin) (V := W) (W := hWin) (f := g) (g := localCoord f)
        (a := fun v => chi k * arg (g v)) (b := fun v => -chi k * arg v) C.gd C.gi C.gmaps hgc C.fd C.bij.injOn C.bij.mapsTo
        (continuousOn_const.mul C.acont) h).trans ?_)
      refine ((N14_1.pullAdd_congrOn (fun v hv => C.inv.1 hv) (fun v hv => ?_) h).trans
        ((N27_3Fin.pullAdd_self le_rfl h).trans (N28_2Fin.restrict_self h)))
      have h2 : g (localCoord f v) = v := C.inv.1 hv
      show chi k * arg (g (localCoord f v)) + -chi k * arg v = 0
      rw [h2]; ring)
  have hne : NeZero (b.law.map fun _ => ()) := ⟨fun h => by
    have h2 := ((Measure.isProbabilityMeasure_map_iff (μ := b.law) (f := fun _ : HField => ()) aemeasurable_const).2 hP).measure_univ
    rw [h] at h2; simp at h2⟩
  obtain ⟨_, h2⟩ := h1.exists
  -- regular rays, and the stopped rays
  have h3 : ∀ᵐ h ∂b.law, ∀ i, Rg (.flow k 0 0) (around W (z i)) (F i (Y h)) := ae_all_iff.2 fun i =>
    ae_rg_one (flow_good hk) hfit (hsam i)
  have h4 : ∀ᵐ h ∂b.law, ∀ (i : ℕ) (u v δ η ε : ℚ), z i ∈ ball ((u:ℂ) + (v:ℂ) * Complex.I) (δ:ℝ) → (δ:ℝ) < η → (η:ℝ) < ε →
      closedBall ((u:ℂ) + (v:ℂ) * Complex.I) (ε:ℝ) ⊆ points W →
      Reads W (z i) (F i (Y h)) (win (ball ((u:ℂ) + (v:ℂ) * Complex.I) (δ:ℝ))) (discRay k ((u:ℂ) + (v:ℂ) * Complex.I) (z i) δ η ε (Y h)) := by
    simp only [ae_all_iff]
    intro i u v δ η ε c1 c2 c3 c4
    set c := (u:ℂ) + (v:ℂ) * Complex.I
    have hδ : (0:ℝ) < δ := pos_of_mem_ball c1
    have d1 := code_sample (flow_good hk) (version_of frozen28_3 hk) hfit (hsam i) (W := win (ball c (δ:ℝ))) (O := win (ball c (η:ℝ)))
      (by rw [N79_1.points_disc]; exact c1)
      (by rw [N79_1.points_disc]; exact (convex_ball _ _).isConnected ⟨_, c1⟩)
      (by rw [N79_1.points_disc]; exact (convex_ball _ _).isConnected ⟨_, ball_subset_ball c2.le c1⟩) (N79_1.disc_compactly c hδ c2)
      (by
        unfold insideCompactly
        rw [N79_1.points_disc, closure_ball _ (hδ.trans c2).ne']
        exact ⟨isCompact_closedBall _ _, (closedBall_subset_closedBall c3.le).trans c4⟩)
    have d2 := disc_code hk hWa hmW c1 c2 c3 (ball_subset_closedBall.trans c4)
    rw [← hlaw] at d2
    filter_upwards [d1, ae_of_ae_map hYm.aemeasurable d2] with h e1 e2
    rw [e2]
    rw [zero_mul] at e1
    exact e1
  -- the stage of the sample
  have h5 : ∀ᵐ h ∂b.law, (boundarySample k 0 b h).generated ∧
      InjOn (boundarySample k 0 b h).η {t : ℝ≥0 | (t : ℝ≥0∞) < (boundarySample k 0 b h).life} ∧
      graphPath k (b.word k 0 0) h = (boundarySample k 0 b h).path := by
    have a1 := N42_1Fin.ae_inj hk hr
    have a2 := N7_2Fin.ae_facts ⟨hk.1, hk.2.le⟩ hr
    rw [← N15_6.coupled_fst hk.1 hr.1] at a1 a2
    have a3 : ∀ᵐ p ∂coupled k (b.word k 0 0), graphPath k (b.word k 0 0) p.2 = p.1.path :=
      ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hr.1) (N15_6.fieldGraph_graphPath hk.1 hr.1).2
    have a4 := N43_1Fin.ae_sample hk hb hr (Q := fun p => (p.1.generated ∧ InjOn p.1.η {t : ℝ≥0 | (t : ℝ≥0∞) < p.1.life}) ∧
      graphPath k (b.word k 0 0) p.2 = p.1.path) (by
        filter_upwards [ae_of_ae_map measurable_fst.aemeasurable a1, ae_of_ae_map measurable_fst.aemeasurable a2, a3] with p b1 b2 b3
        exact ⟨⟨b2.2.1, b1.mono fun t (ht : (t : ℝ≥0∞) < _) => ht.le⟩, b3⟩)
    filter_upwards [a4] with h ⟨⟨c1, c2⟩, c3⟩
    refine ⟨c1, c2, ?_⟩
    rwa [zero_mul, N25_2Pin.shift_zero] at c3
  -- the statement for the graph
  have h6 : ∀ᵐ h ∂b.law, ((graphPath k (b.word k 0 0) h).map f).Simple → Cov k W z (Y h) ((graphPath k (b.word k 0 0) h).map f) := by
    filter_upwards [h2, h3, h4, h5] with h c1 c2 c3 ⟨c4, c5, c6⟩ hK
    rw [c6] at hK ⊢
    refine cov_of C hf.2 hfH c4 c5 c1 c2 (fun i c δ η ε hc => ?_) hK
    obtain ⟨u, v, rfl⟩ := hc
    exact c3 i u v δ η ε
  have e1 : paired k (b.word k 0 0) = paired k w := N11_1FinWord.paired_norm hk.1 hw.1
  rw [← e1]
  rw [← N42_1Fin.field_word hk.1 hb, ← N37_3.coupled_snd hk.1 hr.1] at h6
  have h7 : ∀ᵐ x ∂paired k (b.word k 0 0), graphPath k (b.word k 0 0) x.2 = x.1 := (N15_6.fieldGraph_graphPath hk.1 hr.1).2
  have h8 : (paired k (b.word k 0 0)).map Prod.snd = (coupled k (b.word k 0 0)).map Prod.snd := by
    unfold paired
    exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (N4_1.aemeasurable_pathPair hk.1 hr.1)
  rw [← h8] at h6
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h6, h7] with x c1 c2
  rw [c2] at c1
  exact c1

end IGBlueprint.Lib.N79_1Pos
