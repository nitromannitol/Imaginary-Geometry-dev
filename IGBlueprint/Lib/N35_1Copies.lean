import IGBlueprint.Lib.N35_1Inversion
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N27_5PlainLight
import IGBlueprint.Lib.N4_7

/-! 35.1, step 1: the disk field over the exterior field, and the two
conditionally independent copies of one augmented law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_1

open IGBlueprint IGBlueprint.Lib LQGMetric

/-! ### The inverted field on the punctured disk and on the disk -/

theorem points_punct : points punctured = D \ {0} := by
  change interior (D \ {0}) = _
  exact ((Metric.isOpen_ball.sdiff isClosed_singleton)).interior_eq

theorem points_disk : points dWin = D := by
  change interior D = D
  exact Metric.isOpen_ball.interior_eq

theorem punct_le : punctured ≤ dWin := by
  intro z hz
  have h : z ∈ points punctured := hz
  rw [points_punct] at h
  change z ∈ points dWin
  rw [points_disk]
  exact h.1

theorem punct_admissible : ZBAdmissible punctured := by
  refine N22_1.zbAdmissible_of_disjoint_ball (c := 3) (R := 1) one_pos ?_
  refine Set.disjoint_left.2 fun z hz hb => ?_
  rw [points_punct] at hz
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
  rw [Metric.mem_ball, dist_eq_norm] at hb
  have h2 : ‖(3 : ℂ)‖ ≤ ‖z‖ + ‖z - 3‖ := by
    have := norm_sub_le z (z - 3)
    rwa [sub_sub_cancel] at this
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  linarith

theorem points_ext (a : ℂ) (R : ℝ) : points (ext351 a R) = {v : ℂ | R < ‖v - a‖} := by
  change interior {v : ℂ | R < ‖v - a‖} = _
  exact (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).interior_eq

/-- Restricting the disk field to the punctured disk. -/
theorem map_restrict_disk (n : ℝ) :
    (gffLaw dWin fun _ => n).map (restrictField punctured) = gffLaw punctured fun _ => n := by
  have hD := N21_1Pair.diskWin_admissible
  have hn : ∀ U : Window, LocallyIntegrableOn (fun _ : ℂ => n) (points U) :=
    fun U => locallyIntegrableOn_const n
  have hG := N25_2.gff_gffLaw hD (hn dWin)
  haveI := hG.1
  have hm : Measurable (restrictField punctured : Fld dWin → Fld punctured) :=
    N2_3R.measurable_restrictField punct_le
  refine N27_1.map_eq_gffLaw_of punct_admissible (hn punctured) ⟨hG.1, hm, ?_⟩
  have hX := hG.2.2
  let ι : Test punctured → Test dWin := fun φ => asTest dWin φ
  have hι : ∀ φ : Test punctured, (ι φ : ℂ → ℝ) = φ := by
    intro φ
    refine funext (N4_7.asTest_apply punct_le φ)
  have e : (fun (φ : Test punctured) (T : Fld dWin) =>
      restrictField punctured T φ - ∫ z, n * φ z) =
      fun φ T => T (ι φ) - ∫ z, n * (ι φ) z := by
    funext φ T
    rw [N2_3R.restrictField_apply punct_le, hι]
  rw [e]
  refine ⟨fun φ => hX.measurable (ι φ), hX.gaussian.comp_right ι, fun φ => hX.centered (ι φ),
    fun φ ψ => ?_⟩
  refine (hX.covariance_eq (ι φ) (ι ψ)).trans ?_
  rw [hι, hι]
  have h := N25_1.zeroGFFTestCov_sdiff_finset dWin.isOpen ({0} : Finset ℂ)
    φ.contDiff.continuous φ.hasCompactSupport ψ.contDiff.continuous ψ.hasCompactSupport
  have hs : (dWin : Set ℂ) \ (({0} : Finset ℂ) : Set ℂ) = (punctured : Set ℂ) := by
    rw [Finset.coe_singleton]
    change points dWin \ {0} = points punctured
    rw [points_disk, points_punct]
  rw [hs] at h
  exact h.symm

/-- The chart from the punctured disk onto the exterior. -/
def inv351 (a : ℂ) (R : ℝ) (v : ℂ) := a + (R : ℂ) / v

theorem inv351_bij (a : ℂ) {R : ℝ} (hr : 0 < R) :
    SupercriticalConformalCovariance.IsConformalBijection (inv351 a R)
      (points punctured) (points (ext351 a R)) := by
  have h0 : ∀ v ∈ points punctured, v ≠ 0 ∧ ‖v‖ < 1 := by
    intro v hv
    rw [points_punct] at hv
    exact ⟨by simpa using hv.2, mem_ball_zero_iff.1 hv.1⟩
  have hR : (R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ((differentiableAt_const a).add
      ((differentiableAt_const (R : ℂ)).div differentiableAt_id (h0 v hv).1)).differentiableWithinAt
  · intro v hv
    obtain ⟨hv0, hv1⟩ := h0 v hv
    rw [points_ext]
    change R < ‖a + (R : ℂ) / v - a‖
    rw [add_sub_cancel_left, norm_div, hn, lt_div_iff₀ (norm_pos_iff.2 hv0)]
    nlinarith
  · intro v _ u _ h
    have h1 : (R : ℂ) / v = (R : ℂ) / u := add_left_cancel h
    rw [div_eq_mul_inv, div_eq_mul_inv] at h1
    exact inv_injective (mul_left_cancel₀ hR h1)
  · intro w hw
    rw [points_ext] at hw
    have hwa : R < ‖w - a‖ := hw
    have hne : w - a ≠ 0 := norm_pos_iff.1 (hr.trans hwa)
    refine ⟨(R : ℂ) / (w - a), ?_, ?_⟩
    · rw [points_punct]
      refine ⟨mem_ball_zero_iff.2 ?_, by simp [hR, hne]⟩
      rw [norm_div, hn, div_lt_one (hr.trans hwa)]
      exact hwa
    · change a + (R : ℂ) / ((R : ℂ) / (w - a)) = w
      rw [div_div_cancel₀ hR, add_sub_cancel]

/-- The inverted and negated field is a field on the punctured disk. -/
theorem exists_inverted (a : ℂ) {R : ℝ} (hr : 0 < R) (hG : Greenian (ext351 a R)) (m s : ℝ) :
    ∃ X : Fld (ext351 a R) → Fld punctured, Measurable X ∧
      (∀ h, PullAdd (inv351 a R) (fun _ => s) (-h) (X h)) ∧
      (gffLaw (ext351 a R) fun _ => m).map X = gffLaw punctured fun _ => s - m := by
  have hbij : SupercriticalConformalCovariance.IsConformalBijection (inv351 a R)
      (punctured : Set ℂ) (ext351 a R : Set ℂ) := inv351_bij a hr
  have hf : DifferentiableOn ℂ (inv351 a R) (points punctured) := hbij.1
  have hi : InjOn (inv351 a R) (points punctured) := hbij.2.injOn
  have hmaps : MapsTo (inv351 a R) (points punctured) (points (ext351 a R)) := hbij.2.mapsTo
  obtain ⟨P, hPs, hPv, hPa, hPd⟩ := N4_6FieldCompose.pullAdd_rule
    (U := ext351 a R) (b := fun _ => s) hf hi hmaps continuousOn_const
  let X : Fld (ext351 a R) → Fld punctured := fun h =>
    pullAdd punctured (inv351 a R) (fun _ => s) (-h)
  have hX : ∀ (h : Fld (ext351 a R)) (φ : Test punctured),
      X h φ = -(h (P φ)) + ∫ z, s * φ z := fun h φ => hPv (-h) φ
  have hXm : Measurable X := measurable_distOn_iff.2 fun φ => by
    have e : (fun h => X h φ) = fun h => -(h (P φ)) + ∫ z, s * φ z := funext fun h => hX h φ
    rw [e]
    exact (measurable_distOn_apply _).neg.add_const _
  refine ⟨X, hXm, fun h φ => ?_, ?_⟩
  · refine ⟨P φ, hPs φ, hPd φ, ?_⟩
    exact hPv (-h) φ
  have hmU : LocallyIntegrableOn (fun _ : ℂ => m) (points (ext351 a R)) :=
    locallyIntegrableOn_const m
  have hGf := N25_2.gff_gffLaw hG.2 hmU
  haveI := hGf.1
  refine N27_1.map_eq_gffLaw_of punct_admissible (locallyIntegrableOn_const _)
    ⟨hGf.1, hXm, ?_⟩
  have hW := hGf.2.2
  -- the test maps are the conformal pushforward
  have hP : ∀ φ, P φ = SupercriticalConformalCovariance.confPushTest hbij φ := by
    intro φ
    refine DFunLike.ext _ _ fun u => ?_
    by_cases hu : u ∈ points (ext351 a R)
    · obtain ⟨w, hw, rfl⟩ := hbij.2.surjOn hu
      have h1 := hPd φ w hw
      have h2 : SupercriticalConformalCovariance.confPushTest hbij φ (inv351 a R w) *
          ‖deriv (inv351 a R) w‖ ^ 2 = φ w := by
        change SmallGammaGeodesics.CC.confPullFun (Function.invFunOn (inv351 a R) (punctured : Set ℂ))
          (ext351 a R) φ (inv351 a R w) * ‖deriv (inv351 a R) w‖ ^ 2 = _
        rw [SmallGammaGeodesics.CC.confPullFun_of_mem (show inv351 a R w ∈ ext351 a R from hu),
          hbij.2.injOn.leftInvOn_invFunOn hw]
        have hinv := SmallGammaGeodesics.CC.deriv_leftInv_mul punctured.isOpen hbij.1
          hbij.2.injOn hbij.2.injOn.leftInvOn_invFunOn hw
        have hn := congrArg norm hinv
        rw [norm_mul, norm_one] at hn
        have he : ‖deriv (Function.invFunOn (inv351 a R) (punctured : Set ℂ)) (inv351 a R w)‖ ^ 2 *
            ‖deriv (inv351 a R) w‖ ^ 2 = 1 := by rw [← mul_pow, hn, one_pow]
        rw [mul_right_comm, he, one_mul]
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2
        (QuantumZipper.CA.deriv_ne_zero_of_injOn punctured.isOpen hf hi hw))) (h1.trans h2.symm)
    · have h1 : u ∉ tsupport (P φ : ℂ → ℝ) := fun h => hu (by
        obtain ⟨w, hw, rfl⟩ := hPs φ h
        exact hmaps hw)
      have h2 : u ∉ tsupport
          (SupercriticalConformalCovariance.confPushTest hbij φ : ℂ → ℝ) := fun h =>
        hu ((SupercriticalConformalCovariance.confPushTest hbij φ).tsupport_subset h)
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  have e : (fun (φ : Test punctured) (h : Fld (ext351 a R)) => X h φ - ∫ z, (s - m) * φ z) =
      fun φ h => (-1 : ℝ) • (h (P φ) - ∫ z, m * (P φ) z) := by
    funext φ h
    have h1 : ∫ z, m * (P φ) z = ∫ z, m * φ z := hPa (fun _ => m) φ
    have hint : ∀ t : ℝ, ∫ z, t * φ z = t * ∫ z, φ z := fun t => integral_const_mul t _
    rw [hX, h1, hint, hint, hint, smul_eq_mul]
    ring
  rw [e]
  refine ⟨fun φ => (hW.measurable (P φ)).const_smul (-1 : ℝ),
    (hW.gaussian.comp_right P).smul (fun _ => -1), fun φ => ?_, fun φ ψ => ?_⟩
  · simp only [smul_eq_mul]
    have h : ∫ T : Fld (ext351 a R), (T (P φ) - ∫ z, m * (P φ) z)
        ∂gffLaw (ext351 a R) (fun _ => m) = 0 := hW.centered (P φ)
    rw [integral_const_mul, h, mul_zero]
  · simp only [smul_eq_mul, neg_one_mul]
    rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg]
    refine (hW.covariance_eq (P φ) (P ψ)).trans ?_
    rw [hP, hP]
    exact SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hbij φ ψ

/-- The disk field and the disk growth, over the exterior field and two noises. -/
theorem exists_disk (a : ℂ) {R : ℝ} (hr : 0 < R) (hG : Greenian (ext351 a R)) (m θ : ℝ) :
    ∃ G : Fld (ext351 a R) × (unitInterval × unitInterval) → Ray × DiskField, Measurable G ∧
      HasLawOn ((gffLaw (ext351 a R) fun _ => m).prod (volume.prod volume)) G
        (maximal (ordinaryInversion 2) dWin (fun _ => shift351 θ - m)) ∧
      ∀ᵐ q ∂(gffLaw (ext351 a R) fun _ => m).prod (volume.prod volume),
        PullAdd (fun v : ℂ => a + (R : ℂ) / v) (fun _ => shift351 θ) (-q.1)
          (restrictField punctured (G q).2) := by
  set ν := gffLaw (ext351 a R) fun _ => m with hν
  set n := shift351 θ - m with hndef
  haveI : IsProbabilityMeasure ν :=
    N25_2.isProbabilityMeasure_gffLaw hG.2 (locallyIntegrableOn_const m)
  obtain ⟨X, hX, hPA, hXlaw⟩ := exists_inverted a hr hG m (shift351 θ)
  have hD := N21_1Pair.diskWin_admissible
  have hnD : LocallyIntegrableOn (fun _ : ℂ => n) (points dWin) := locallyIntegrableOn_const n
  haveI := N25_2.isProbabilityMeasure_gffLaw hD hnD
  set μD := gffLaw dWin fun _ => n with hμD
  have hY : Measurable (restrictField punctured : Fld dWin → Fld punctured) :=
    N2_3R.measurable_restrictField punct_le
  have hXY : ν.map X = μD.map (restrictField punctured) := by
    rw [hXlaw, hμD, map_restrict_disk]
  obtain ⟨δ, hδ, hδlaw⟩ := exists_noise μD (Y := restrictField punctured) (X := id)
    hY measurable_id
  let E : Fld (ext351 a R) × unitInterval → DiskField := fun q => δ (X q.1) q.2
  have hXp : Measurable (Prod.map X (id : unitInterval → unitInterval)) := hX.prodMap measurable_id
  have hE : Measurable E := hδ.comp hXp
  -- the joint law of the restriction and the sampled disk field
  have hpair : (ν.prod volume).map (fun q => (X q.1, E q)) =
      μD.map (fun T => (restrictField punctured T, T)) := by
    have h1 : (fun q : Fld (ext351 a R) × unitInterval => (X q.1, E q)) =
        (fun p : Fld punctured × unitInterval => (p.1, δ p.1 p.2)) ∘ Prod.map X id := rfl
    rw [h1, ← Measure.map_map (measurable_fst.prodMk hδ) hXp,
      ← Measure.map_prod_map _ _ hX measurable_id, Measure.map_id, hXY]
    exact hδlaw
  have hElaw : (ν.prod volume).map E = μD := by
    have hm1 : Measurable (fun q : Fld (ext351 a R) × unitInterval => (X q.1, E q)) :=
      (hX.comp measurable_fst).prodMk hE
    have hm2 : Measurable (fun T : DiskField => (restrictField punctured T, T)) :=
      hY.prodMk measurable_id
    have h1 := Measure.map_map (μ := ν.prod volume) measurable_snd hm1
    have h2 := Measure.map_map (μ := μD) measurable_snd hm2
    have h3 := h1.symm.trans ((congrArg (Measure.map Prod.snd) hpair).trans h2)
    exact h3.trans Measure.map_id
  have hrestrict : ∀ᵐ q ∂ν.prod volume, restrictField punctured (E q) = X q.1 := by
    have h1 : ∀ᵐ y ∂(ν.prod volume).map (fun q => (X q.1, E q)),
        restrictField punctured y.2 = y.1 := by
      rw [hpair]
      refine (ae_map_iff (hY.prodMk measurable_id).aemeasurable
        (measurableSet_eq_fun (hY.comp measurable_snd) measurable_fst)).2 ?_
      exact Eventually.of_forall fun _ => rfl
    exact ae_of_ae_map ((hX.comp measurable_fst).prodMk hE).aemeasurable h1
  -- the growth over the disk field
  have hpd : properData dWin (fun _ => n) := by
    have h0 := N27_5.properData_dWin
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, fun x _ => InnerProductSpace.harmonicAt_const n⟩
  have hp : (ordinaryInversion 2).good := by
    constructor <;> norm_num [ordinaryInversion, dual]
  obtain ⟨hMp, hC, hsnd⟩ := maximal_data _ hp dWin _ hpd
  haveI := hMp
  obtain ⟨γ, hγ, hγlaw⟩ := exists_ray_noise _ hC
  rw [hsnd, ← hμD] at hγlaw
  let G : Fld (ext351 a R) × (unitInterval × unitInterval) → Ray × DiskField := fun q =>
    (γ (E (q.1, q.2.1), q.2.2), E (q.1, q.2.1))
  have hsplit : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm : Fld (ext351 a R) × (unitInterval × unitInterval) → _)
      (ν.prod (volume.prod volume)) ((ν.prod volume).prod volume) :=
    (measurePreserving_prodAssoc ν volume volume).symm _
  have hEmp : MeasurePreserving (Prod.map E (id : unitInterval → unitInterval))
      ((ν.prod volume).prod volume) (μD.prod volume) :=
    MeasurePreserving.prod ⟨hE, hElaw⟩ (MeasurePreserving.id volume)
  have hmp := hEmp.comp hsplit
  have hGeq : G = (fun p : Fld dWin × unitInterval => (γ p, p.1)) ∘
      (Prod.map E id ∘ MeasurableEquiv.prodAssoc.symm) := rfl
  have hγm : Measurable (fun p : Fld dWin × unitInterval => (γ p, p.1)) :=
    hγ.prodMk measurable_fst
  have hGm : Measurable G := hγm.comp hmp.measurable
  refine ⟨G, hGm, ⟨hGm.aemeasurable, ?_⟩, ?_⟩
  · rw [hGeq, ← Measure.map_map hγm hmp.measurable, hmp.map_eq]
    exact hγlaw
  · have hfirst : MeasurePreserving
        (fun q : Fld (ext351 a R) × (unitInterval × unitInterval) => (q.1, q.2.1))
        (ν.prod (volume.prod volume)) (ν.prod volume) :=
      (MeasurePreserving.id ν).prod measurePreserving_fst
    filter_upwards [hfirst.quasiMeasurePreserving.ae hrestrict] with q hq
    change PullAdd (inv351 a R) (fun _ => shift351 θ) (-q.1)
      (restrictField punctured (E (q.1, q.2.1)))
    rw [hq]
    exact hPA q.1

end IGBlueprint.Lib.N35_1
