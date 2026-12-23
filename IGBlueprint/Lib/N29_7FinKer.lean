import IGBlueprint.Lib.N29_7FinFields
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N73_1FinMix
import IGBlueprint.Lib.N27_1FinRdF

/-! The conditional law of the grounded field given the grounded ray. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N28_4Fin LQGMetric

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : PlaneRay}

theorem good_seq (hN : Nice e) (n : ℕ) : e.sequence n ∈ Good := by
  obtain ⟨h1, h2, h3⟩ := hN.full.st.1
  have hm : ∀ t : ℝ, Continuous (min t) := fun t => continuous_const.min continuous_id
  exact ⟨h1.comp (hm _), h2.comp (hm _), h3.comp (hm _)⟩

theorem measurable_shift (c : ℝ) : Measurable fun g : PlaneField => shift g c := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [N25_2Pin.shift_apply]
  exact (LQGMetric.measurable_distOn_apply φ).add_const _

/-- Shifting a field with Gaussian characters shifts the mean. -/
theorem gaussOn_shift {J : Measure PlaneField} {S W : Set ℂ} {m : ℂ → ℝ} (hW : IsOpen W)
    (hm : ContinuousOn m W) (hJ : GaussOn J S W m) (c : ℝ) :
    GaussOn (J.map fun g => shift g c) S W fun z => m z + c := by
  intro φ hφ
  rw [integral_map (measurable_shift c).aemeasurable
    (N22_1Fin.measurable_test (h := fun g : PlaneField => g) measurable_id φ).aestronglyMeasurable]
  have h1 : ∀ g : PlaneField, cis (shift g c φ) = cis (g φ) * cis (c * mass φ) := fun g => by
    rw [N25_2Pin.shift_apply, N42_1Fin.cis_add]
  simp_rw [h1]
  rw [integral_mul_const, hJ φ hφ, ← N24_3Fin.charG_add]
  congr 1
  have h2 : ∫ z, (m z + c) * φ z = (∫ z, m z * φ z) + ∫ z, c * φ z := by
    rw [← integral_add (integrable_mul hW hm hφ) ((N25_1Fin.integrable_testC φ).const_mul c)]
    exact integral_congr_ae (ae_of_all _ fun z => add_mul _ _ _)
  rw [h2, integral_const_mul]; rfl

/-- The conditional laws of the field seen by the first ray, for a clean ray. -/
theorem kernel_fields (hp : p.good) {κ : Measure PlaneField} [IsProbabilityMeasure κ] (h : Clean e)
    (hbk : ∀ k : ℕ, e.hasBanks p k)
    (hκ : ∀ (W : Set ℂ), IsOpen W → W.Nonempty → W ⊆ slit e →
      TendstoLocallyUniformlyOn (fun (k : ℕ) z => e.mean p k z) (mlim p e) atTop W →
      ∀ φ : TestC, tsupport (φ : ℂ → ℝ) ⊆ W →
        ∫ g : PlaneField, cis (g φ) ∂κ = charGaussian (∫ z, mlim p e z * φ z) (greenCov (slit e) φ φ)) (a b : ℝ) :
    LensFields p a b e.sequence (κ.map fun g => shift g (-(a * p.σ))) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := κ) (measurable_shift (-(a * p.σ))).aemeasurable).2 inferInstance
  refine h.lensFields hp hbk (fun W hW hWne hWs hu => ?_) b
  refine gaussOn_shift hW (hu.continuousOn (Frequently.of_forall fun k z hz => ?_)) (hκ W hW hWne hWs hu) _
  exact ((hbk k).1 z (slit_sub _ (hWs hz))).1.continuousAt.continuousWithinAt

omit [MeasurableSpace Ω] in
/-- The grounded field is the shifted lift of the reduced field selected by the ray. -/
theorem ground_eq (hr : 0 < p.r) {I : PlanePair p → ℤ} {x : Ω} {e₀ : Ω → PlaneRay}
    (hI : ∀ i m : ℤ, ((e₀ x).addIndex i).aligned p
      (shift (reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h x))).rep (m * p.r)) →
        i = I (e₀ x, reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h x))) + m)
    (hN : Nice (e₀ x)) {i : ℤ} (hal : ((e₀ x).addIndex i).aligned p (moveField ⊤ 0 (θ 0 * p.σ) (h x)))
    (hs : γ x 0 = ((e₀ x).addIndex i).sequence) :
    (γ x 0).groundField p (h x) =
      shift (gfield I (e₀ x, reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h x)))) (-(θ 0 * p.σ)) := by
  obtain ⟨m, hm⟩ := N25_1Fin.exists_turn_rep hr (moveField ⊤ 0 (θ 0 * p.σ) (h x))
  have h1 := hI i m (hm ▸ hal)
  have h2 : (reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h x))).rep =
      shift (h x) (θ 0 * p.σ + -(m * p.r)) := by
    have h3 : shift (moveField ⊤ 0 (θ 0 * p.σ) (h x)) (-(m * p.r)) =
        (reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h x))).rep := by
      conv_lhs => rw [hm]
      rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
    rw [← h3, N29_1.moveField_plane_zero, N25_2Pin.shift_shift]
  unfold Ray.groundField gfield
  rw [hs, groundIndex_sequence hN]
  show shift (h x) _ = shift (shift (reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h x))).rep _) _
  rw [h2, N25_2Pin.shift_shift, N25_2Pin.shift_shift, h1]
  congr 1
  push_cast; ring

/-- **The conditional field given the grounded ray.** -/
theorem conditional_fields
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    Conditional P (fun x => (γ x 0).ground) (fun x => (γ x 0).groundField p (h x))
      (LensFields p (θ 0) (θ 1)) := by
  have hr := N21_3Fin.r_pos hp
  have hPr := isProb_ray hp
  have hEr := N24_5.Closed.isProb_entrance hp
  have hP : IsProbabilityMeasure P := hg.2.1
  obtain ⟨I, κ, hκm, hGm, hκ, hI, hchar⟩ := exists_reading hp hk
  obtain ⟨e₀, ⟨hem, hel⟩, he⟩ := sample_ray hp hk hg 0
  obtain ⟨dec, hdm, hdec⟩ := exists_dec hp hk
  have hN := ae_ray_nice hp hk
  set Y : Ω → PlanePair p := fun x => (e₀ x, reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h x))) with hY
  have he₀ : P.map e₀ = p.rayLaw := by
    rw [← N24_5.Closed.map_fst_entrance hp, ← hel, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hem]
    rfl
  have he₀m : AEMeasurable e₀ P := measurable_fst.comp_aemeasurable hem
  set S : PlaneRay → Ray := (aem_sequence hp).mk _ with hS
  have hSm : Measurable S := (aem_sequence hp).measurable_mk
  have hSe : ∀ᵐ e ∂p.rayLaw, S e = e.sequence := (aem_sequence hp).ae_eq_mk.mono fun _ h => h.symm
  -- the disintegration of the selected lift
  set κ' : PlaneRay → Measure PlaneField := fun e => (κ e).map fun g => shift g (-(θ 0 * p.σ)) with hκ'
  have hκ'm : Measurable κ' := (Measure.measurable_map _ (measurable_shift _)).comp κ.measurable
  have hκ'p : ∀ e, IsProbabilityMeasure (κ' e) := fun e =>
    (Measure.isProbabilityMeasure_map_iff (measurable_shift _).aemeasurable).2 inferInstance
  have h1 : Given (entrance p) Prod.fst (gfield I) (κ : PlaneRay → Measure PlaneField) := by
    have hG' : Given (entrance p) Prod.fst (hGm.mk (gfield I)) (κ : PlaneRay → Measure PlaneField) := by
      refine N37_3Kr.given_of_map_pair measurable_fst hGm.measurable_mk κ.measurable ?_
      rw [N24_5.Closed.map_fst_entrance hp]
      refine Eq.trans ?_ hκ.symm
      refine Measure.map_congr (hGm.ae_eq_mk.mono fun x hx => ?_)
      exact Prod.ext rfl hx.symm
    exact RMk.given_congr hG' (EventuallyEq.refl _ _) hGm.ae_eq_mk.symm
  have h2 : Given P e₀ (gfield I ∘ Y) (κ : PlaneRay → Measure PlaneField) := by
    rw [← hel] at h1
    exact N73_1Fin.given_pull hem h1
  have h3 := N73_1Fin.given_map_right h2 (measurable_shift (-(θ 0 * p.σ)))
  have heN : ∀ {Q : PlaneRay → Prop}, (∀ᵐ e ∂p.rayLaw, Q e) → ∀ᵐ x ∂P, Q (e₀ x) := fun hQ => by
    rw [← he₀] at hQ; exact ae_of_ae_map he₀m hQ
  have hA : (fun x => (γ x 0).ground) =ᵐ[P] S ∘ e₀ := by
    filter_upwards [he, heN hSe] with x hx h4
    obtain ⟨hNx, -, i, -, hs⟩ := hx
    show (γ x 0).ground = S (e₀ x)
    rw [h4, hs, ground_sequence hNx]
  have h4 : Given P (fun x => (γ x 0).ground)
      ((fun g => shift g (-(θ 0 * p.σ))) ∘ gfield I ∘ Y) (fun a => κ' (dec a)) := by
    refine N73_1Fin.given_push h3 hSm hA (hκ'm.comp hdm) (fun a => hκ'p _) ?_
    filter_upwards [heN hSe, heN hdec] with x h5 h6
    show κ' (dec (S (e₀ x))) = κ' (e₀ x)
    rw [h5, h6]
  have hI' : ∀ᵐ x ∂P, ∀ i m : ℤ, ((e₀ x).addIndex i).aligned p (shift (Y x).2.rep (m * p.r)) → i = I (Y x) + m := by
    rw [← hel] at hI; exact ae_of_ae_map hem hI
  refine ⟨fun a => κ' (dec a), RMk.given_congr h4 (EventuallyEq.refl _ _) ?_, ?_⟩
  · filter_upwards [he, hI'] with x hx h5
    obtain ⟨hNx, -, i, hal, hs⟩ := hx
    exact (ground_eq hr h5 hNx hal hs).symm
  · have hms : MeasurableSet {a : Ray | ∀ n, a n ∈ Good} := by
      have : {a : Ray | ∀ n, a n ∈ Good} = ⋂ n, (fun a : Ray => a n) ⁻¹' Good := by ext a; simp
      rw [this]
      exact MeasurableSet.iInter fun n => (measurable_pi_apply n) measurableSet_good
    have hlaw : P.map (fun x => (γ x 0).ground) = p.rayLaw.map S := by
      rw [Measure.map_congr hA, ← he₀, AEMeasurable.map_map_of_aemeasurable hSm.aemeasurable he₀m]
    rw [hlaw]
    refine ae_map_of_ae' hSm (stdAe_ray (hN.mono fun e he => he.1.full.st.1)) (N27_1Fin.stdAe_nice ((ae_map_iff hSm.aemeasurable hms).2 ?_)) ?_
    · filter_upwards [hN, hSe] with e h5 h6 n
      rw [h6]; exact good_seq h5.1 n
    · filter_upwards [hSe, hdec, ae_clean h29_5 hp hk hg hd, ae_banks hp hk, ae_char hp hk hchar] with e h5 h6 h7 h8 h9
      rw [h5]
      show LensFields p (θ 0) (θ 1) e.sequence (κ' (dec e.sequence))
      rw [h6]
      exact kernel_fields hp h7 h8 (h9 h7) (θ 0) (θ 1)

end IGBlueprint.Lib.N29_7Fin
