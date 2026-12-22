import IGBlueprint.Targets
import IGBlueprint.Lib.N34_2_Retune
import IGBlueprint.Lib.N24_2_StopObs

/-!
# Node 35.3: the constant of the disk law

* `harmonic_const`, `remainder_const`, `survivor_const`: the data of the disk law for the constant
  `C` and for the constant zero differ by `C`.
* `lower35`: subtracting the constant `C` from the field gives the disk law with constant zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N35_3

theorem harmonic_const (a : CircleWord) (q C : ℝ) (z : ℂ) :
    a.harmonic q 0 z = a.harmonic q C z + -C := by
  unfold CircleWord.harmonic
  ring

theorem survivor_const (r : Radial) (a : CircleWord) (q b C : ℝ) (t : ℝ≥0) (z : ℂ) :
    r.survivorMean a q b 0 t z = r.survivorMean a q b C t z + -C := by
  unfold Radial.survivorMean
  simp only [harmonic_const (r.atCut a t) q C]
  ring

theorem integrable_test {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points dWin)) (φ : DiskTest) :
    Integrable fun z => f z * φ z := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have h1 : IntegrableOn (fun z => φ z • f z) (tsupport φ) :=
    (hf.integrableOn_compact_subset φ.tsupport_subset hK).continuousOn_smul
      φ.continuous.continuousOn hK
  have h2 : IntegrableOn (fun z => f z * φ z) (tsupport φ) := by
    simpa only [smul_eq_mul, mul_comm] using h1
  exact (integrableOn_iff_integrable_of_support_subset
    (fun z hz => subset_tsupport _ (right_ne_zero_of_mul (Function.mem_support.1 hz)))).1 h2

theorem regular_const {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points dWin)) (c : ℝ) :
    regular dWin (fun z => m z + c) = regular dWin m + regular dWin (fun _ => c) := by
  have hc : LocallyIntegrableOn (fun _ : ℂ => c) (points dWin) := locallyIntegrableOn_const c
  have hs : LocallyIntegrableOn (fun z => m z + c) (points dWin) := hm.add hc
  refine N25_2.fld_ext fun φ => ?_
  have he : ∫ z, (m z + c) * φ z = (∫ z, m z * φ z) + ∫ z, c * φ z := by
    rw [← integral_add (integrable_test hm φ) (integrable_test hc φ)]
    exact integral_congr_ae (ae_of_all _ fun z => add_mul _ _ _)
  exact (N25_2.regular_apply hs φ).trans (he.trans (congrArg₂ (· + ·)
    (N25_2.regular_apply hm φ).symm (N25_2.regular_apply hc φ).symm))

theorem coefficients_const {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points dWin)) (c : ℝ)
    {n : ℕ} (v : Fin n → DiskTest) (h : DiskField) :
    coefficients v (fun z => m z + c) (shift h c) = coefficients v m h := by
  funext i
  unfold coefficients shift
  rw [regular_const hm c, add_sub_add_right_eq_sub]

theorem remainder_const {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points dWin)) (c : ℝ)
    {n : ℕ} (v : Fin n → DiskTest) (h : DiskField) :
    remainder v (fun z => m z + c) (shift h c) = shift (remainder v m h) c := by
  unfold remainder
  rw [coefficients_const hm c]
  unfold shift
  abel

theorem measurable_coef (m : ℂ → ℝ) {n : ℕ} (v : Fin n → DiskTest) (i : Fin n) :
    Measurable fun h : DiskField => coefficients v m h i :=
  (LQGMetric.measurable_distOn_apply _).comp
    (N25_2.measurable_sub_fld (W := dWin) (regular dWin m))

theorem measurable_rem (m : ℂ → ℝ) {n : ℕ} (v : Fin n → DiskTest) :
    Measurable (remainder v m : DiskField → DiskField) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have he : (fun h : DiskField => remainder v m h φ) =
      fun h => h φ - ∑ i, coefficients v m h i * regular dWin (v i) φ := by
    funext h
    unfold remainder
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply]
    rfl
  rw [he]
  exact (LQGMetric.measurable_distOn_apply φ).sub
    (Finset.measurable_sum _ fun i _ => (measurable_coef m v i).mul_const _)

theorem integrable_char {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) : Integrable (fun x => cis (f x)) μ :=
  Integrable.of_bound ((Complex.continuous_exp.measurable.comp
    (Complex.continuous_ofReal.measurable.mul_const Complex.I)).comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I])

/-- Translate the field and keep the radial path. -/
def keepShift (c : ℝ) : DiskPair ≃ᵐ DiskPair :=
  (MeasurableEquiv.refl Radial).prodCongr (N34_2.shiftEquiv c)

theorem survival_const {K C : ℝ} (hK : 0 < K) {a : CircleWord} (ha : a.legal)
    {κ : Measure DiskPair} (hκ : DiskSurvival K 0 C a κ) :
    DiskSurvival K 0 0 a (κ.map (keepShift (-C))) := by
  haveI : IsProbabilityMeasure κ := hκ.1
  set E : DiskPair ≃ᵐ DiskPair := keepShift (-C) with hE
  set J := κ.map E with hJdef
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).2 inferInstance
  have hEJ : J.map E.symm = κ := by
    rw [hJdef, Measure.map_map E.symm.measurable E.measurable]
    simp
  have haei (P : DiskPair → Prop) : (∀ᵐ y ∂J, P y) ↔ ∀ᵐ x ∂κ, P (E x) :=
    E.measurableEmbedding.ae_map_iff
  have hfst : J.map Prod.fst = κ.map Prod.fst := by
    rw [hJdef, Measure.map_map measurable_fst E.measurable]
    rfl
  have hcont : ∀ᵐ x ∂κ, Continuous x.1.W := by
    have h1 := N24_2.ae_radial_cont (μ := 0/Real.sqrt K) hK ha
    rw [← hκ.2.1.1] at h1
    exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun x hx => hx.1
  set ma := a.harmonic K C with hma
  have hmaint : LocallyIntegrableOn ma (points dWin) :=
    N21_1Pair.locallyIntegrable_diskHarmonic a K C
  have hmb : a.harmonic K 0 = fun z => ma z + -C := funext fun z => harmonic_const a K C z
  have hmbint : LocallyIntegrableOn (fun z => ma z + -C) (points dWin) :=
    hmaint.add (locallyIntegrableOn_const (-C))
  have hsh : Measurable fun h : DiskField => shift h (-C) := (N34_2.shiftEquiv (-C)).measurable
  refine ⟨inferInstance, ⟨hfst.trans hκ.2.1.1, ?_⟩, (haei _).2 hκ.2.2.1, fun τ hτ => ?_⟩
  · have h1 : J.map Prod.snd = (κ.map Prod.snd).map fun h => shift h (-C) := by
      rw [hJdef, Measure.map_map measurable_snd E.measurable, Measure.map_map hsh measurable_snd]
      rfl
    rw [h1, hκ.2.1.2, hmb, N21_1Pair.diskGffLaw_eq_map_add hmbint,
      N21_1Pair.diskGffLaw_eq_map_add hmaint,
      Measure.map_map hsh (N25_2.measurable_add_fld _), regular_const hmaint (-C)]
    congr 1
    funext h
    exact add_assoc _ _ _
  intro recd A
  rw [hfst] at hτ
  obtain ⟨hproj, hchar⟩ := hκ.2.2.2 τ hτ
  have h1 : (readSigma J recd).comap E ≤ readSigma κ recd :=
    N34_2.readSigma_comap_le κ E recd recd id measurable_id (ae_of_all _ fun _ => rfl)
  have h2 : (readSigma κ recd).comap E.symm ≤ readSigma J recd := by
    have hh := N34_2.readSigma_comap_le J E.symm recd recd id measurable_id
      (ae_of_all _ fun _ => rfl)
    rwa [hEJ] at hh
  have hGa : readSigma κ recd ≤ (inferInstance : MeasurableSpace DiskPair) :=
    N34_2.readSigma_le_top _ _
  have hGb : readSigma J recd ≤ (inferInstance : MeasurableSpace DiskPair) :=
    N34_2.readSigma_le_top _ _
  refine ⟨?_, fun φ => ?_⟩
  · intro n v hv u
    set Y : DiskPair → ℂ :=
      fun x => cis (∑ j, u j * coefficients v (a.harmonic K 0) x.2 j) with hYdef
    set Y1 : DiskPair → ℂ := fun x => cis (∑ j, u j * coefficients v ma x.2 j) with hY1
    change ∀ᵐ x ∂J, (∀ j, tsupport (v j) ⊆ A x) →
      (J[Y|readSigma J recd ⊔ observed (remainder v (a.harmonic K 0) ∘ Prod.snd)]) x =
        charGaussian 0 (∑ j, u j ^ 2)
    rw [hmb]
    have hbase : ∀ᵐ x ∂κ, (∀ j, tsupport (v j) ⊆ A x) →
        (κ[Y1|readSigma κ recd ⊔ observed (remainder v ma ∘ Prod.snd)]) x =
          charGaussian 0 (∑ j, u j ^ 2) := hproj n v hv u
    have hrem (x : DiskPair) : remainder v (fun z => ma z + -C) (E x).2 =
        shift (remainder v ma x.2) (-C) := remainder_const hmaint (-C) v x.2
    have hcoef (x : DiskPair) : coefficients v (fun z => ma z + -C) (E x).2 =
        coefficients v ma x.2 := coefficients_const hmaint (-C) v x.2
    have h3 : (readSigma J recd ⊔ observed (remainder v (fun z => ma z + -C) ∘ Prod.snd)).comap E ≤
        readSigma κ recd ⊔ observed (remainder v ma ∘ Prod.snd) := by
      rw [MeasurableSpace.comap_sup]
      refine sup_le (h1.trans le_sup_left) (le_trans ?_ le_sup_right)
      unfold observed
      rw [MeasurableSpace.comap_comp]
      have he : (remainder v (fun z => ma z + -C) ∘ Prod.snd) ∘ E =
          (N34_2.shiftEquiv (-C)) ∘ (remainder v ma ∘ Prod.snd) := funext hrem
      rw [he, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (N34_2.shiftEquiv (-C)).measurable.comap_le
    have h4 : (readSigma κ recd ⊔ observed (remainder v ma ∘ Prod.snd)).comap E.symm ≤
        readSigma J recd ⊔ observed (remainder v (fun z => ma z + -C) ∘ Prod.snd) := by
      rw [MeasurableSpace.comap_sup]
      refine sup_le (h2.trans le_sup_left) (le_trans ?_ le_sup_right)
      unfold observed
      rw [MeasurableSpace.comap_comp]
      have he : (remainder v ma ∘ Prod.snd) ∘ E.symm =
          (N34_2.shiftEquiv (-C)).symm ∘ (remainder v (fun z => ma z + -C) ∘ Prod.snd) := by
        funext y
        have h5 := hrem (E.symm y)
        rw [E.apply_symm_apply] at h5
        change remainder v ma (E.symm y).2 =
          (N34_2.shiftEquiv (-C)).symm (remainder v (fun z => ma z + -C) y.2)
        rw [h5]
        exact ((N34_2.shiftEquiv (-C)).symm_apply_apply _).symm
      rw [he, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (N34_2.shiftEquiv (-C)).symm.measurable.comap_le
    have hJ1le : readSigma κ recd ⊔ observed (remainder v ma ∘ Prod.snd) ≤
        (inferInstance : MeasurableSpace DiskPair) :=
      sup_le hGa ((measurable_rem ma v).comp measurable_snd).comap_le
    have hJσle : readSigma J recd ⊔ observed (remainder v (fun z => ma z + -C) ∘ Prod.snd) ≤
        (inferInstance : MeasurableSpace DiskPair) :=
      sup_le hGb ((measurable_rem _ v).comp measurable_snd).comap_le
    have hYint : Integrable Y J :=
      integrable_char J (Finset.measurable_sum _ fun j _ =>
        ((measurable_coef _ v j).comp measurable_snd).const_mul _)
    have hYE : Y ∘ E = Y1 := by
      funext x
      change cis (∑ j, u j * coefficients v (a.harmonic K 0) (E x).2 j) = _
      rw [hmb, hcoef]
    have htr := N34_2.condExp_equiv _ _ κ E hJσle hJ1le h3 h4 Y hYint
    rw [hYE] at htr
    refine (haei _).2 ?_
    filter_upwards [hbase, htr] with x hx hxt hsupp
    rw [hxt]
    exact hx hsupp
  · set k : ℂ := cis (-C * mass φ) with hk
    set Ya : DiskPair → ℂ := fun x => cis (x.2 φ) with hYa
    set Yb : DiskPair → ℂ := fun y => cis (y.2 φ) with hYb
    have hYint : Integrable Yb J :=
      integrable_char J ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)
    have hYE : Yb ∘ E = k • Ya := by
      funext x
      change cis (shift x.2 (-C) φ) = k * cis (x.2 φ)
      rw [N21_2.shift_apply_window, N21_2.cis_add, mul_comm]
    have htr := N34_2.condExp_equiv (readSigma J recd) (readSigma κ recd) κ E hGb hGa h1 h2
      Yb hYint
    rw [hYE] at htr
    refine (haei _).2 ?_
    filter_upwards [htr, condExp_smul (μ := κ) k Ya (readSigma κ recd), hchar φ, hcont]
      with x hxt hxs hx hxc hsupp
    change ((κ.map E)[Yb|readSigma (κ.map E) recd]) (E x) = _
    have hsupp' : tsupport φ ⊆ x.1.dom (τ x.1) := hsupp
    rw [hxt, hxs, Pi.smul_apply, hx hsupp']
    have hag : against (x.1.survivorMean a K 0 0 (τ x.1)) φ =
        against (x.1.survivorMean a K 0 C (τ x.1)) φ + -C * mass φ := by
      have hco : ContinuousOn (x.1.survivorMean a K 0 C (τ x.1)) (x.1.dom (τ x.1)) :=
        fun z hz => (N21_1Pair.survivorMean_harmonic x.1 hxc a K 0 C
          (τ x.1) z hz).1.continuousAt.continuousWithinAt
      have hKφ : IsCompact (tsupport φ) := φ.hasCompactSupport
      have hint : Integrable fun z => x.1.survivorMean a K 0 C (τ x.1) z * φ z := by
        have h5 : IntegrableOn (fun z => x.1.survivorMean a K 0 C (τ x.1) z * φ z)
            (tsupport φ) :=
          ((hco.mono hsupp').mul φ.continuous.continuousOn).integrableOn_compact hKφ
        exact (integrableOn_iff_integrable_of_support_subset
          (fun z hz => subset_tsupport _
            (right_ne_zero_of_mul (Function.mem_support.1 hz)))).1 h5
      unfold against mass
      simp only [survivor_const x.1 a K 0 C]
      rw [← integral_const_mul, ← integral_add hint]
      · exact integral_congr_ae (ae_of_all _ fun z => add_mul _ _ _)
      · exact (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul (-C)
    change k • charGaussian (against (x.1.survivorMean a K 0 C (τ x.1)) φ)
        (greenCov (x.1.dom (τ x.1)) φ φ) =
      charGaussian (against (x.1.survivorMean a K 0 0 (τ x.1)) φ)
        (greenCov (x.1.dom (τ x.1)) φ φ)
    rw [hag, hk, smul_eq_mul]
    unfold charGaussian cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem lower35 (K : ℝ) (hK : 0 < K) (C : ℝ) (a : CircleWord) (ha : a.legal) :
    (diskK K 0 C a).map (fun x : DiskPair => (x.1, shift x.2 (-C))) =
      diskK K 0 0 a := by
  have hs (c : ℝ) : DiskSurvival K 0 c a (diskK K 0 c a) :=
    N24_1.diskSurvival_of_diskKernels hK
      (Classical.epsilon_spec (N21_1Pair.exists_diskKernels_all K 0 c hK)) ha
  have hJ : DiskSurvival K 0 0 a
      ((diskK K 0 C a).map (fun x : DiskPair => (x.1, shift x.2 (-C)))) :=
    survival_const hK ha (hs C)
  exact (N24_2.identify hK ha hJ (hs 0) (N24_2.restart hK ha hJ) (N24_2.restart hK ha (hs 0))).2

end IGBlueprint.Lib.N35_3
