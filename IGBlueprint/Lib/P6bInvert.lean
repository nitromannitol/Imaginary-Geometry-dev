import IGBlueprint.Lib.P6bDomain
import IGBlueprint.Lib.N35_1Copies

/-!
The inverted and negated field of a domain: it is a field on the inverted domain without 0, and the
field of the inverted domain restricted there has the same law. Then the field of the inverted
domain and its growth, over the field of the domain and two noises.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P6b

open IGBlueprint IGBlueprint.Lib LQGMetric

variable {U : Window} {a : ℂ} {m : ℂ → ℝ}

lemma points_punct (h : Dom U m a) : points (punct U a) = dt U a \ {0} :=
  ((isOpen_dt h).sdiff isClosed_singleton).interior_eq

lemma punct_le (h : Dom U m a) : punct U a ≤ Dt U a := by
  intro z hz
  have h1 : z ∈ points (punct U a) := hz
  rw [points_punct h] at h1
  change z ∈ points (Dt U a)
  rw [points_Dt h]
  exact h1.1

lemma punct_admissible (h : Dom U m a) : ZBAdmissible (punct U a) :=
  admissible_of_subset h _ (by
    change points (punct U a) ⊆ dt U a
    rw [points_punct h]
    exact sdiff_subset)

lemma continuousOn_mean (h : Dom U m a) : ContinuousOn m (points U) := fun v hv =>
  (h.mean.2.2.2 v hv).1.continuousAt.continuousWithinAt

lemma continuousOn_nu (h : Dom U m a) (c : ℝ) : ContinuousOn (nu a m c) (dt U a) := fun y hy =>
  (harmonic_nu h c y hy).1.continuousAt.continuousWithinAt

lemma locallyIntegrableOn_mean (h : Dom U m a) : LocallyIntegrableOn m (points U) :=
  (continuousOn_mean h).locallyIntegrableOn U.isOpen.measurableSet

lemma locallyIntegrableOn_nu_Dt (h : Dom U m a) (c : ℝ) :
    LocallyIntegrableOn (nu a m c) (points (Dt U a)) := by
  refine ContinuousOn.locallyIntegrableOn ?_ (Dt U a).isOpen.measurableSet
  change ContinuousOn (nu a m c) (points (Dt U a))
  rw [points_Dt h]
  exact continuousOn_nu h c

lemma locallyIntegrableOn_nu_punct (h : Dom U m a) (c : ℝ) :
    LocallyIntegrableOn (nu a m c) (points (punct U a)) := by
  refine ContinuousOn.locallyIntegrableOn ?_ (punct U a).isOpen.measurableSet
  change ContinuousOn (nu a m c) (points (punct U a))
  rw [points_punct h]
  exact (continuousOn_nu h c).mono sdiff_subset

/-- Restricting the field of the inverted domain to the domain without 0. -/
theorem map_restrict_punct (h : Dom U m a) (c : ℝ) :
    (gffLaw (Dt U a) (nu a m c)).map (restrictField (punct U a)) =
      gffLaw (punct U a) (nu a m c) := by
  have hD := (greenian_Dt h).2
  have hG := N25_2.gff_gffLaw hD (locallyIntegrableOn_nu_Dt h c)
  have := hG.1
  have hm : Measurable (restrictField (punct U a) : Fld (Dt U a) → Fld (punct U a)) :=
    N2_3R.measurable_restrictField (punct_le h)
  refine N27_1.map_eq_gffLaw_of (punct_admissible h) (locallyIntegrableOn_nu_punct h c)
    ⟨hG.1, hm, ?_⟩
  have hX := hG.2.2
  let ι : Test (punct U a) → Test (Dt U a) := fun φ => asTest (Dt U a) φ
  have hι : ∀ φ : Test (punct U a), (ι φ : ℂ → ℝ) = φ := fun φ =>
    funext (N4_7.asTest_apply (punct_le h) φ)
  have e : (fun (φ : Test (punct U a)) (T : Fld (Dt U a)) =>
      restrictField (punct U a) T φ - ∫ z, nu a m c z * φ z) =
      fun φ T => T (ι φ) - ∫ z, nu a m c z * (ι φ) z := by
    funext φ T
    rw [N2_3R.restrictField_apply (punct_le h), hι]
  rw [e]
  refine ⟨fun φ => hX.measurable (ι φ), hX.gaussian.comp_right ι, fun φ => hX.centered (ι φ),
    fun φ ψ => ?_⟩
  refine (hX.covariance_eq (ι φ) (ι ψ)).trans ?_
  rw [hι, hι]
  have h0 := N25_1.zeroGFFTestCov_sdiff_finset (Dt U a).isOpen ({0} : Finset ℂ)
    φ.contDiff.continuous φ.hasCompactSupport ψ.contDiff.continuous ψ.hasCompactSupport
  have hs : (Dt U a : Set ℂ) \ (({0} : Finset ℂ) : Set ℂ) = (punct U a : Set ℂ) := by
    rw [Finset.coe_singleton]
    change points (Dt U a) \ {0} = points (punct U a)
    rw [points_Dt h, points_punct h]
  rw [hs] at h0
  exact h0.symm

/-- The chart from the inverted domain without 0 onto the domain. -/
lemma back_bij (h : Dom U m a) :
    SupercriticalConformalCovariance.IsConformalBijection (back a)
      (points (punct U a)) (points U) := by
  have h0 : ∀ y ∈ points (punct U a), y ≠ 0 ∧ back a y ∈ points U := by
    intro y hy
    rw [points_punct h] at hy
    exact ⟨by simpa using hy.2, hy.1.resolve_left (by simpa using hy.2)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ((differentiableAt_const a).add
      (differentiableAt_inv (h0 y hy).1)).differentiableWithinAt
  · exact fun y hy => (h0 y hy).2
  · intro y _ u _ e
    exact inv_injective (add_left_cancel e)
  · intro v hv
    refine ⟨push a v, ?_, back_push v⟩
    rw [points_punct h, ← image_push h.centre]
    exact mem_image_of_mem _ hv

/-- The inverted and negated field is a field on the inverted domain without 0. -/
theorem exists_inverted (h : Dom U m a) (c : ℝ) :
    ∃ X : Fld U → Fld (punct U a), Measurable X ∧
      (∀ T, PullAdd (back a) (fun _ => c) (-T) (X T)) ∧
      (gffLaw U m).map X = gffLaw (punct U a) (nu a m c) := by
  have hbij : SupercriticalConformalCovariance.IsConformalBijection (back a)
      (punct U a : Set ℂ) (U : Set ℂ) := back_bij h
  have hf : DifferentiableOn ℂ (back a) (points (punct U a)) := hbij.1
  have hi : InjOn (back a) (points (punct U a)) := hbij.2.injOn
  have hmaps : MapsTo (back a) (points (punct U a)) (points U) := hbij.2.mapsTo
  obtain ⟨P, hPs, hPv, hPa, hPd⟩ := N4_6FieldCompose.pullAdd_rule
    (U := U) (b := fun _ => c) hf hi hmaps continuousOn_const
  let X : Fld U → Fld (punct U a) := fun T => pullAdd (punct U a) (back a) (fun _ => c) (-T)
  have hX : ∀ (T : Fld U) (φ : Test (punct U a)),
      X T φ = -(T (P φ)) + ∫ z, c * φ z := fun T φ => hPv (-T) φ
  have hXm : Measurable X := measurable_distOn_iff.2 fun φ => by
    have e : (fun T => X T φ) = fun T => -(T (P φ)) + ∫ z, c * φ z := funext fun T => hX T φ
    rw [e]
    exact (measurable_distOn_apply _).neg.add_const _
  refine ⟨X, hXm, fun T φ => ⟨P φ, hPs φ, hPd φ, hPv (-T) φ⟩, ?_⟩
  have hGf := N25_2.gff_gffLaw h.mean.1.2 (locallyIntegrableOn_mean h)
  have := hGf.1
  refine N27_1.map_eq_gffLaw_of (punct_admissible h) (locallyIntegrableOn_nu_punct h c)
    ⟨hGf.1, hXm, ?_⟩
  have hW := hGf.2.2
  -- the test maps are the conformal pushforward
  have hP : ∀ φ, P φ = SupercriticalConformalCovariance.confPushTest hbij φ := by
    intro φ
    refine DFunLike.ext _ _ fun u => ?_
    by_cases hu : u ∈ points U
    · obtain ⟨w, hw, rfl⟩ := hbij.2.surjOn hu
      have h1 := hPd φ w hw
      have h2 : SupercriticalConformalCovariance.confPushTest hbij φ (back a w) *
          ‖deriv (back a) w‖ ^ 2 = φ w := by
        change SmallGammaGeodesics.CC.confPullFun
          (Function.invFunOn (back a) (punct U a : Set ℂ))
          U φ (back a w) * ‖deriv (back a) w‖ ^ 2 = _
        rw [SmallGammaGeodesics.CC.confPullFun_of_mem (show back a w ∈ U from hu),
          hbij.2.injOn.leftInvOn_invFunOn hw]
        have hinv := SmallGammaGeodesics.CC.deriv_leftInv_mul (punct U a).isOpen hbij.1
          hbij.2.injOn hbij.2.injOn.leftInvOn_invFunOn hw
        have hn := congrArg norm hinv
        rw [norm_mul, norm_one] at hn
        have he : ‖deriv (Function.invFunOn (back a) (punct U a : Set ℂ)) (back a w)‖ ^ 2 *
            ‖deriv (back a) w‖ ^ 2 = 1 := by rw [← mul_pow, hn, one_pow]
        rw [mul_right_comm, he, one_mul]
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2
        (QuantumZipper.CA.deriv_ne_zero_of_injOn (punct U a).isOpen hf hi hw)))
        (h1.trans h2.symm)
    · have h1 : u ∉ tsupport (P φ : ℂ → ℝ) := fun h' => hu (by
        obtain ⟨w, hw, rfl⟩ := hPs φ h'
        exact hmaps hw)
      have h2 : u ∉ tsupport
          (SupercriticalConformalCovariance.confPushTest hbij φ : ℂ → ℝ) := fun h' =>
        hu ((SupercriticalConformalCovariance.confPushTest hbij φ).tsupport_subset h')
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  have e : (fun (φ : Test (punct U a)) (T : Fld U) => X T φ - ∫ z, nu a m c z * φ z) =
      fun φ T => (-1 : ℝ) • (T (P φ) - ∫ z, m z * (P φ) z) := by
    funext φ T
    have h1 : ∫ z, m z * (P φ) z = ∫ z, m (back a z) * φ z := hPa m φ
    have hsub : ∀ z ∈ tsupport (φ : ℂ → ℝ), z ≠ 0 ∧ back a z ∈ points U := by
      intro z hz
      have hz' : z ∈ points (punct U a) := φ.tsupport_subset hz
      rw [points_punct h] at hz'
      exact ⟨by simpa using hz'.2, hz'.1.resolve_left (by simpa using hz'.2)⟩
    have hint : Integrable (fun z => m (back a z) * φ z) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport.mul_left
      refine continuous_of_tsupport fun z hz => ?_
      have hz' := hsub z (tsupport_mul_subset_right hz)
      have hm : ContinuousAt m (back a z) := (h.mean.2.2.2 _ hz'.2).1.continuousAt
      have hb : ContinuousAt (back a) z := continuousAt_const.add (continuousAt_inv₀ hz'.1)
      exact (ContinuousAt.comp (g := m) (f := back a) hm hb).mul
        φ.contDiff.continuous.continuousAt
    have hc : Integrable (fun z => c * φ z) :=
      (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
    have h2 : ∫ z, nu a m c z * φ z = (∫ z, c * φ z) - ∫ z, m (back a z) * φ z := by
      rw [← integral_sub hc hint]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
      · simp only [nu, mInv]
        rw [ite_eq_right (hsub z hz).1, sub_mul]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    rw [hX, h1, h2, smul_eq_mul]
    ring
  rw [e]
  refine ⟨fun φ => (hW.measurable (P φ)).const_smul (-1 : ℝ),
    (hW.gaussian.comp_right P).smul (fun _ => -1), fun φ => ?_, fun φ ψ => ?_⟩
  · simp only [smul_eq_mul]
    have h0 : ∫ T : Fld U, (T (P φ) - ∫ z, m z * (P φ) z) ∂gffLaw U m = 0 := hW.centered (P φ)
    rw [integral_const_mul, h0, mul_zero]
  · simp only [smul_eq_mul, neg_one_mul]
    rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg]
    refine (hW.covariance_eq (P φ) (P ψ)).trans ?_
    rw [hP, hP]
    exact SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hbij φ ψ

/-- The field of the inverted domain and its growth, over the field of the domain and two
noises. -/
theorem exists_disk (h : Dom U m a) (c : ℝ) :
    ∃ G : Fld U × (unitInterval × unitInterval) → Ray × Fld (Dt U a), Measurable G ∧
      HasLawOn ((gffLaw U m).prod (volume.prod volume)) G
        (maximal (ordinaryInversion 2) (Dt U a) (nu a m c)) ∧
      ∀ᵐ q ∂(gffLaw U m).prod (volume.prod volume),
        PullAdd (back a) (fun _ => c) (-q.1) (restrictField (punct U a) (G q).2) := by
  set ν := gffLaw U m with hν
  have : IsProbabilityMeasure ν :=
    N25_2.isProbabilityMeasure_gffLaw h.mean.1.2 (locallyIntegrableOn_mean h)
  obtain ⟨X, hX, hPA, hXlaw⟩ := exists_inverted h c
  have := N25_2.isProbabilityMeasure_gffLaw (greenian_Dt h).2 (locallyIntegrableOn_nu_Dt h c)
  set μD := gffLaw (Dt U a) (nu a m c) with hμD
  have hY : Measurable (restrictField (punct U a) : Fld (Dt U a) → Fld (punct U a)) :=
    N2_3R.measurable_restrictField (punct_le h)
  have hXY : ν.map X = μD.map (restrictField (punct U a)) := by
    rw [hXlaw, hμD, map_restrict_punct h]
  obtain ⟨δ, hδ, hδlaw⟩ := N35_1.exists_noise μD (Y := restrictField (punct U a)) (X := id)
    hY measurable_id
  let E : Fld U × unitInterval → Fld (Dt U a) := fun q => δ (X q.1) q.2
  have hXp : Measurable (Prod.map X (id : unitInterval → unitInterval)) := hX.prodMap measurable_id
  have hE : Measurable E := hδ.comp hXp
  -- the joint law of the restriction and the sampled field
  have hpair : (ν.prod volume).map (fun q => (X q.1, E q)) =
      μD.map (fun T => (restrictField (punct U a) T, T)) := by
    have h1 : (fun q : Fld U × unitInterval => (X q.1, E q)) =
        (fun p : Fld (punct U a) × unitInterval => (p.1, δ p.1 p.2)) ∘ Prod.map X id := rfl
    rw [h1, ← Measure.map_map (measurable_fst.prodMk hδ) hXp,
      ← Measure.map_prod_map _ _ hX measurable_id, Measure.map_id, hXY]
    exact hδlaw
  have hElaw : (ν.prod volume).map E = μD := by
    have hm1 : Measurable (fun q : Fld U × unitInterval => (X q.1, E q)) :=
      (hX.comp measurable_fst).prodMk hE
    have hm2 : Measurable (fun T : Fld (Dt U a) => (restrictField (punct U a) T, T)) :=
      hY.prodMk measurable_id
    have h1 := Measure.map_map (μ := ν.prod volume) measurable_snd hm1
    have h2 := Measure.map_map (μ := μD) measurable_snd hm2
    have h3 := h1.symm.trans ((congrArg (Measure.map Prod.snd) hpair).trans h2)
    exact h3.trans Measure.map_id
  have hrestrict : ∀ᵐ q ∂ν.prod volume, restrictField (punct U a) (E q) = X q.1 := by
    have h1 : ∀ᵐ y ∂(ν.prod volume).map (fun q => (X q.1, E q)),
        restrictField (punct U a) y.2 = y.1 := by
      rw [hpair]
      refine (ae_map_iff (hY.prodMk measurable_id).aemeasurable
        (measurableSet_eq_fun (hY.comp measurable_snd) measurable_fst)).2 ?_
      exact Eventually.of_forall fun _ => rfl
    exact ae_of_ae_map ((hX.comp measurable_fst).prodMk hE).aemeasurable h1
  -- the growth over the field
  have hpd : properData (Dt U a) (nu a m c) := (domainStmt U a m h).2.1 c
  have hp : (ordinaryInversion 2).good := by
    constructor <;> norm_num [ordinaryInversion, dual]
  obtain ⟨hMp, hC, hsnd⟩ := N35_1.maximal_data _ hp (Dt U a) _ hpd
  have := hMp
  obtain ⟨γ, hγ, hγlaw⟩ := N35_1.exists_ray_noise _ hC
  rw [hsnd, ← hμD] at hγlaw
  let G : Fld U × (unitInterval × unitInterval) → Ray × Fld (Dt U a) := fun q =>
    (γ (E (q.1, q.2.1), q.2.2), E (q.1, q.2.1))
  have hsplit : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm : Fld U × (unitInterval × unitInterval) → _)
      (ν.prod (volume.prod volume)) ((ν.prod volume).prod volume) :=
    (measurePreserving_prodAssoc ν volume volume).symm _
  have hEmp : MeasurePreserving (Prod.map E (id : unitInterval → unitInterval))
      ((ν.prod volume).prod volume) (μD.prod volume) :=
    MeasurePreserving.prod ⟨hE, hElaw⟩ (MeasurePreserving.id volume)
  have hmp := hEmp.comp hsplit
  have hGeq : G = (fun p : Fld (Dt U a) × unitInterval => (γ p, p.1)) ∘
      (Prod.map E id ∘ MeasurableEquiv.prodAssoc.symm) := rfl
  have hγm : Measurable (fun p : Fld (Dt U a) × unitInterval => (γ p, p.1)) :=
    hγ.prodMk measurable_fst
  have hGm : Measurable G := hγm.comp hmp.measurable
  refine ⟨G, hGm, ⟨hGm.aemeasurable, ?_⟩, ?_⟩
  · rw [hGeq, ← Measure.map_map hγm hmp.measurable, hmp.map_eq]
    exact hγlaw
  · have hfirst : MeasurePreserving
        (fun q : Fld U × (unitInterval × unitInterval) => (q.1, q.2.1))
        (ν.prod (volume.prod volume)) (ν.prod volume) :=
      (MeasurePreserving.id ν).prod measurePreserving_fst
    filter_upwards [hfirst.quasiMeasurePreserving.ae hrestrict] with q hq
    change PullAdd (back a) (fun _ => c) (-q.1)
      (restrictField (punct U a) (E (q.1, q.2.1)))
    rw [hq]
    exact hPA q.1

end IGBlueprint.Lib.P6b
