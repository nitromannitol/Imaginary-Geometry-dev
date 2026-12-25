import IGBlueprint.Lib.N24_1FinCrv
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N4_1FieldLimit
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinTransport
import IGBlueprint.S76WeldingData
import LQGMetric.Papers.CONF.S3D127A1
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S11ZAD
import MoT.S11ZGA
import MoT.Sk11Avg

/-!
# 11.C3, part B: limits of laws on events which are read near the root
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV
open scoped NNReal ENNReal Real Classical

namespace MoT.S11C3

open Anc Sk11

/-! ## The law of a pair of fields -/

section Pair

variable {U V : Window}

theorem meas_cis {U : Window} (φ : Test U) : Measurable fun h : Fld U => cis (h φ) :=
  Lib.N22_1Fin.continuous_cis.measurable.comp (LQGMetric.measurable_distOn_apply φ)

/-- **The law of a pair of fields is given by its characters.** -/
theorem pair_law_ext {μ ν : Measure (Fld U × Fld V)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (φ : Test U) (ψ : Test V), ∫ p, cis (p.1 φ) * cis (p.2 ψ) ∂μ = ∫ p, cis (p.1 φ) * cis (p.2 ψ) ∂ν) : μ = ν := by
  have e : ∀ x : ℝ, cis x = (Real.cos x : ℂ) + Real.sin x * Complex.I := fun x => by
    unfold cis; rw [Complex.exp_mul_I]; push_cast; rfl
  have mφ : ∀ φ : Test U, Measurable fun p : Fld U × Fld V => cis (p.1 φ) := fun φ => (meas_cis φ).comp measurable_fst
  have mψ : ∀ ψ : Test V, Measurable fun p : Fld U × Fld V => cis (p.2 ψ) := fun ψ => (meas_cis ψ).comp measurable_snd
  have mv : ∀ ψ : Test V, Measurable fun p : Fld U × Fld V => p.2 ψ := fun ψ => (LQGMetric.measurable_distOn_apply ψ).comp measurable_snd
  -- a real weight in the second field
  have key : ∀ (ψ : Test V) (f : ℝ → ℝ), Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ φ : Test U, ∫ p, cis (p.1 φ) * (f (p.2 ψ) : ℂ) ∂μ = ∫ p, cis (p.1 φ) * (f (p.2 ψ) : ℂ) ∂ν) →
      ∀ A : Set (Fld U), MeasurableSet A → ∫ p in Prod.fst ⁻¹' A, (f (p.2 ψ) : ℝ) ∂μ = ∫ p in Prod.fst ⁻¹' A, (f (p.2 ψ) : ℝ) ∂ν := by
    intro ψ f hf hf1 H A hA
    have w0 : ∀ x, 0 ≤ 1 + f x := fun x => by linarith [(abs_le.1 (hf1 x)).1]
    have w2 : ∀ x, 1 + f x ≤ 2 := fun x => by linarith [(abs_le.1 (hf1 x)).2]
    have mw : Measurable fun p : Fld U × Fld V => ENNReal.ofReal (1 + f (p.2 ψ)) := (measurable_const.add (hf.comp (mv ψ))).ennreal_ofReal
    have fin : ∀ (κ : Measure (Fld U × Fld V)) [IsFiniteMeasure κ], IsFiniteMeasure (κ.withDensity fun p => ENNReal.ofReal (1 + f (p.2 ψ))) := fun κ _ => by
      refine isFiniteMeasure_withDensity ?_
      refine ((lintegral_mono fun p => ENNReal.ofReal_le_ofReal (w2 _)).trans_lt ?_).ne
      rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have := fin μ
    have := fin ν
    have one : ∀ φ : Test U, ∫ p, cis (p.1 φ) ∂μ = ∫ p, cis (p.1 φ) ∂ν := fun φ => by
      have h1 := h φ 0
      have h0 : cis 0 = 1 := by simp [cis]
      simpa [h0] using h1
    have L : (μ.withDensity fun p => ENNReal.ofReal (1 + f (p.2 ψ))).map Prod.fst =
        (ν.withDensity fun p => ENNReal.ofReal (1 + f (p.2 ψ))).map Prod.fst := by
      refine S03F1.fld_law_ext fun φ => ?_
      rw [integral_map measurable_fst.aemeasurable (meas_cis φ).aestronglyMeasurable,
        integral_map measurable_fst.aemeasurable (meas_cis φ).aestronglyMeasurable]
      have r : ∀ (κ : Measure (Fld U × Fld V)) [IsFiniteMeasure κ], ∫ p, cis (p.1 φ) ∂κ.withDensity (fun p => ENNReal.ofReal (1 + f (p.2 ψ))) =
          ∫ p, cis (p.1 φ) ∂κ + ∫ p, cis (p.1 φ) * (f (p.2 ψ) : ℂ) ∂κ := fun κ _ => by
        rw [integral_withDensity_eq_integral_toReal_smul mw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_add]
        · refine integral_congr_ae (ae_of_all _ fun p => ?_)
          show (ENNReal.ofReal (1 + f (p.2 ψ))).toReal • cis (p.1 φ) = _
          rw [ENNReal.toReal_ofReal (w0 _), Complex.real_smul]; push_cast; ring
        · exact Integrable.of_bound (mφ φ).aestronglyMeasurable 1 (ae_of_all _ fun _ => (Lib.N22_1Fin.norm_cis _).le)
        · refine Integrable.of_bound ((mφ φ).mul (Complex.measurable_ofReal.comp (hf.comp (mv ψ)))).aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
          rw [norm_mul, Lib.N22_1Fin.norm_cis, one_mul, Complex.norm_real]; exact hf1 _
      rw [r μ, r ν, one, H]
    have L1 : μ.map Prod.fst = ν.map Prod.fst := by
      refine S03F1.fld_law_ext fun φ => ?_
      rw [integral_map measurable_fst.aemeasurable (meas_cis φ).aestronglyMeasurable,
        integral_map measurable_fst.aemeasurable (meas_cis φ).aestronglyMeasurable, one]
    have hm : MeasurableSet (Prod.fst ⁻¹' A : Set (Fld U × Fld V)) := measurable_fst hA
    have r : ∀ (κ : Measure (Fld U × Fld V)) [IsFiniteMeasure κ], ∫ p in Prod.fst ⁻¹' A, (f (p.2 ψ) : ℝ) ∂κ =
        ((κ.withDensity fun p => ENNReal.ofReal (1 + f (p.2 ψ))).map Prod.fst A).toReal - (κ.map Prod.fst A).toReal := fun κ _ => by
      rw [Measure.map_apply measurable_fst hA, Measure.map_apply measurable_fst hA, withDensity_apply _ hm]
      have i1 : Integrable (fun p : Fld U × Fld V => f (p.2 ψ)) (κ.restrict (Prod.fst ⁻¹' A)) :=
        Integrable.of_bound (hf.comp (mv ψ)).aestronglyMeasurable 1 (ae_of_all _ fun p => hf1 _)
      rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => w0 _) (measurable_const.add (hf.comp (mv ψ))).aestronglyMeasurable,
        integral_add (integrable_const _) i1, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      ring
    rw [r μ, r ν, L, L1]
  have cisr : ∀ (κ : Measure (Fld U × Fld V)) [IsFiniteMeasure κ] (φ : Test U) (ψ : Test V) (ε : ℝ), |ε| = 1 →
      Integrable (fun p => cis (p.1 φ) * cis (ε * p.2 ψ)) κ := fun κ _ φ ψ ε _ => by
    refine Integrable.of_bound ((mφ φ).mul (Lib.N22_1Fin.continuous_cis.measurable.comp ((mv ψ).const_mul ε))).aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    rw [norm_mul, Lib.N22_1Fin.norm_cis, Lib.N22_1Fin.norm_cis, one_mul]
  have hneg : ∀ (φ : Test U) (ψ : Test V), ∫ p, cis (p.1 φ) * cis (-1 * p.2 ψ) ∂μ = ∫ p, cis (p.1 φ) * cis (-1 * p.2 ψ) ∂ν := fun φ ψ => by
    have := h φ (-ψ)
    simpa only [map_neg, neg_one_mul] using this
  have hpos : ∀ (φ : Test U) (ψ : Test V), ∫ p, cis (p.1 φ) * cis (1 * p.2 ψ) ∂μ = ∫ p, cis (p.1 φ) * cis (1 * p.2 ψ) ∂ν := fun φ ψ => by
    simpa only [one_mul] using h φ ψ
  have hcos : ∀ (φ : Test U) (ψ : Test V), ∫ p, cis (p.1 φ) * (Real.cos (p.2 ψ) : ℂ) ∂μ = ∫ p, cis (p.1 φ) * (Real.cos (p.2 ψ) : ℂ) ∂ν := fun φ ψ => by
    have r : ∀ p : Fld U × Fld V, cis (p.1 φ) * (Real.cos (p.2 ψ) : ℂ) = (1 / 2 : ℂ) * (cis (p.1 φ) * cis (1 * p.2 ψ) + cis (p.1 φ) * cis (-1 * p.2 ψ)) := fun p => by
      rw [e (1 * _), e (-1 * _), one_mul, neg_one_mul, Real.cos_neg, Real.sin_neg]; push_cast; ring
    simp only [r, integral_const_mul]
    rw [integral_add (cisr μ φ ψ 1 (by simp)) (cisr μ φ ψ (-1) (by simp)), integral_add (cisr ν φ ψ 1 (by simp)) (cisr ν φ ψ (-1) (by simp)), hpos, hneg]
  have hsin : ∀ (φ : Test U) (ψ : Test V), ∫ p, cis (p.1 φ) * (Real.sin (p.2 ψ) : ℂ) ∂μ = ∫ p, cis (p.1 φ) * (Real.sin (p.2 ψ) : ℂ) ∂ν := fun φ ψ => by
    have r : ∀ p : Fld U × Fld V, cis (p.1 φ) * (Real.sin (p.2 ψ) : ℂ) = (-Complex.I / 2 : ℂ) * (cis (p.1 φ) * cis (1 * p.2 ψ) - cis (p.1 φ) * cis (-1 * p.2 ψ)) := fun p => by
      rw [e (1 * _), e (-1 * _), one_mul, neg_one_mul, Real.cos_neg, Real.sin_neg]; push_cast
      linear_combination (cis (p.1 φ) * Complex.sin (p.2 ψ)) * Complex.I_sq
    simp only [r, integral_const_mul]
    rw [integral_sub (cisr μ φ ψ 1 (by simp)) (cisr μ φ ψ (-1) (by simp)), integral_sub (cisr ν φ ψ 1 (by simp)) (cisr ν φ ψ (-1) (by simp)), hpos, hneg]
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hm : MeasurableSet (Prod.fst ⁻¹' A : Set (Fld U × Fld V)) := measurable_fst hA
  have L : (μ.restrict (Prod.fst ⁻¹' A)).map Prod.snd = (ν.restrict (Prod.fst ⁻¹' A)).map Prod.snd := by
    refine S03F1.fld_law_ext fun ψ => ?_
    rw [integral_map measurable_snd.aemeasurable (meas_cis ψ).aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable (meas_cis ψ).aestronglyMeasurable]
    have r : ∀ (κ : Measure (Fld U × Fld V)) [IsFiniteMeasure κ], ∫ p in Prod.fst ⁻¹' A, cis (p.2 ψ) ∂κ =
        ((∫ p in Prod.fst ⁻¹' A, Real.cos (p.2 ψ) ∂κ : ℝ) : ℂ) + ((∫ p in Prod.fst ⁻¹' A, Real.sin (p.2 ψ) ∂κ : ℝ) : ℂ) * Complex.I := fun κ _ => by
      simp only [e]
      have o : ∀ f : Fld U × Fld V → ℝ, ∫ p in Prod.fst ⁻¹' A, ((f p : ℝ) : ℂ) ∂κ = ((∫ p in Prod.fst ⁻¹' A, f p ∂κ : ℝ) : ℂ) := fun f => integral_ofReal
      rw [integral_add, integral_mul_const, o, o]
      · exact (Integrable.of_bound (Real.measurable_cos.comp (mv ψ)).aestronglyMeasurable 1 (ae_of_all _ fun p => Real.abs_cos_le_one _)).ofReal
      · exact (Integrable.of_bound (Real.measurable_sin.comp (mv ψ)).aestronglyMeasurable 1 (ae_of_all _ fun p => Real.abs_sin_le_one _)).ofReal.mul_const _
    rw [r μ, r ν, key ψ _ Real.measurable_cos Real.abs_cos_le_one (hcos · ψ) A hA, key ψ _ Real.measurable_sin Real.abs_sin_le_one (hsin · ψ) A hA]
  have h2 := congrArg (fun κ : Measure (Fld V) => κ B) L
  simp only [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)] at h2
  have e3 : A ×ˢ B = (Prod.snd ⁻¹' B : Set (Fld U × Fld V)) ∩ Prod.fst ⁻¹' A := by rw [Set.prod_eq, inter_comm]
  rw [e3]; exact h2

end Pair

/-! ## Functions which are read near the root -/

section Local

variable {Z C : Type} [MeasurableSpace Z] [MeasurableSpace C] [StandardBorelSpace C] {Q : ℝ → Measure Z} {Y : Z → HField × C}
  {μ : Measure (HField × C)} [IsProbabilityMeasure μ] {R : ℝ}

/-- The field near the root, with the second coordinate. -/
def nearC (R : ℝ) (p : HField × C) : Fld (ballWin hWin R) × C := (near R p.1, p.2)

omit [StandardBorelSpace C] in
theorem measurable_nearC (R : ℝ) : Measurable (nearC (C := C) R) :=
  ((S11ZG.measurable_near R).comp measurable_fst).prodMk measurable_snd

/-- A Borel function which only depends on the field near the root is a Borel function of the field near the root. -/
theorem exists_factor {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] {v : HField × C → X} (hv : Measurable v)
    (hl : ∀ g g' c, near R g = near R g' → v (g, c) = v (g', c)) :
    ∃ F : Fld (ballWin hWin R) × C → X, Measurable F ∧ v = F ∘ nearC R := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (ballWin hWin R)) := LQGMetric.standardBorelSpace_distOn _
  refine Measurable.exists_eq_measurable_comp fun S hS => S11ZA.saturated (measurable_nearC R) (hv hS) ?_
  rintro ⟨g, c⟩ ⟨g', c'⟩ h h1
  obtain ⟨h2, rfl⟩ := Prod.mk.inj h
  rw [mem_preimage, ← hl g g' c h2]; exact h1

variable (hQ : ∀ᶠ N in atTop, IsProbabilityMeasure (Q N)) (hY : ∀ N, AEMeasurable Y (Q N))
  (h : Tendsto (fun N => tvDist ((Q N).map fun q => nearC R (Y q)) (μ.map (nearC R))) atTop (𝓝 0))
include hQ hY h

theorem local_real {v : HField × C → ℝ} (hv : Measurable v) (h1 : ∀ p, |v p| ≤ 1)
    (hl : ∀ g g' c, near R g = near R g' → v (g, c) = v (g', c)) : Tendsto (fun N => ∫ q, v (Y q) ∂Q N) atTop (𝓝 (∫ p, v p ∂μ)) := by
  obtain ⟨F, hF, e⟩ := exists_factor hv hl
  let F' : Fld (ballWin hWin R) × C → ℝ := fun x => max (-1) (min 1 (F x))
  have hF' : Measurable F' := measurable_const.max (measurable_const.min hF)
  have hb : ∀ x, |F' x| ≤ 1 := fun x => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have e' : ∀ p, v p = F' (nearC R p) := fun p => by
    have h2 : v p = F (nearC R p) := congrFun e p
    have h3 := abs_le.1 (h1 p)
    show v p = max (-1) (min 1 (F (nearC R p)))
    rw [← h2, min_eq_right h3.2, max_eq_right h3.1]
  have hn := measurable_nearC (C := C) R
  have hμ : IsProbabilityMeasure (μ.map (nearC R)) := (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).2 inferInstance
  have h4 : Tendsto (fun N => 2 * (tvDist ((Q N).map fun q => nearC R (Y q)) (μ.map (nearC R))).toReal) atTop (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul 2
    simpa using this
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h4)
  filter_upwards [hQ] with N hN
  have hYn : AEMeasurable (fun q => nearC R (Y q)) (Q N) := hn.comp_aemeasurable (hY N)
  have : IsProbabilityMeasure ((Q N).map fun q => nearC R (Y q)) := (Measure.isProbabilityMeasure_map_iff hYn).2 inferInstance
  have h5 := abs_integral_sub_le (μ := (Q N).map fun q => nearC R (Y q)) (ν := μ.map (nearC R)) hF' hb
  rw [integral_map hYn hF'.aestronglyMeasurable, integral_map hn.aemeasurable hF'.aestronglyMeasurable] at h5
  rw [Real.dist_eq]
  simpa only [e'] using h5

/-- **Bounded functions which are read near the root.** -/
theorem local_tendsto {v : HField × C → ℂ} (hv : Measurable v) (h1 : ∀ p, ‖v p‖ ≤ 1)
    (hl : ∀ g g' c, near R g = near R g' → v (g, c) = v (g', c)) : Tendsto (fun N => ∫ q, v (Y q) ∂Q N) atTop (𝓝 (∫ p, v p ∂μ)) := by
  have a1 := local_real hQ hY h (Complex.measurable_re.comp hv) (fun p => (Complex.abs_re_le_norm _).trans (h1 p))
    fun g g' c hg => congrArg Complex.re (hl g g' c hg)
  have a2 := local_real hQ hY h (Complex.measurable_im.comp hv) (fun p => (Complex.abs_im_le_norm _).trans (h1 p))
    fun g g' c hg => congrArg Complex.im (hl g g' c hg)
  have e : ∀ {X : Type} [MeasurableSpace X] {κ : Measure X} {f : X → ℂ}, Integrable f κ →
      ((∫ x, (f x).re ∂κ : ℝ) : ℂ) + ((∫ x, (f x).im ∂κ : ℝ) : ℂ) * Complex.I = ∫ x, f x ∂κ := fun hf => integral_re_add_im hf
  have a3 := ((Complex.continuous_ofReal.tendsto _).comp a1).add (((Complex.continuous_ofReal.tendsto _).comp a2).mul_const Complex.I)
  simp only [Function.comp] at a3
  rw [e (Integrable.of_bound hv.aestronglyMeasurable 1 (ae_of_all _ h1))] at a3
  refine a3.congr' ?_
  filter_upwards [hQ] with N hN
  exact e (Integrable.of_bound (hv.comp_aemeasurable (hY N)).aestronglyMeasurable 1 (ae_of_all _ fun q => h1 _))

/-- **Events which are read near the root.** -/
theorem local_set {A : Set (HField × C)} (hA : MeasurableSet A) (hl : ∀ g g' c, near R g = near R g' → (g, c) ∈ A → (g', c) ∈ A) :
    Tendsto (fun N => Q N (Y ⁻¹' A)) atTop (𝓝 (μ A)) := by
  have h2 := local_real hQ hY h (v := A.indicator 1) (measurable_one.indicator hA)
    (fun p => by by_cases hp : p ∈ A <;> simp [hp]) fun g g' c hg => by
      by_cases hp : (g, c) ∈ A
      · rw [indicator_of_mem hp, indicator_of_mem (hl g g' c hg hp)]; rfl
      · rw [indicator_of_notMem hp, indicator_of_notMem fun h' => hp (hl g' g c hg.symm h')]
  rw [integral_indicator_one hA] at h2
  have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h3
  refine h3.congr' ?_
  filter_upwards [hQ] with N hN
  have e : (fun q => A.indicator (1 : HField × C → ℝ) (Y q)) = (Y ⁻¹' A).indicator 1 := by
    funext q; by_cases hp : Y q ∈ A <;> simp [hp, indicator]
  show ENNReal.ofReal (∫ q, A.indicator 1 (Y q) ∂Q N) = _
  rw [e, integral_indicator₀ ((hY N).nullMeasurableSet_preimage hA)]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end Local

/-! ## Events of the sample and the height -/

/-- An event which almost surely does not hold at all large heights has small probability at the random height. -/
theorem late_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : Set (Ω × ℝ)}
    (hE : NullMeasurableSet E (P.prod volume)) (h : ∀ᵐ ω ∂P, ∀ᶠ b in atTop, (ω, b) ∉ E) :
    Tendsto (fun N : ℝ => (P.prod (heightLaw N)) E) atTop (𝓝 0) := by
  set E' := toMeasurable (P.prod volume) E
  have hE' : MeasurableSet E' := measurableSet_toMeasurable _ _
  have e1 : ∀ᵐ q ∂P.prod (volume : Measure ℝ), (q ∈ E' ↔ q ∈ E) := hE.toMeasurable_ae_eq.mono fun q hq => by
    exact iff_of_eq hq
  have e2 : ∀ᵐ ω ∂P, ∀ᵐ b ∂(volume : Measure ℝ), ((ω, b) ∈ E' ↔ (ω, b) ∈ E) := Measure.ae_ae_of_ae_prod e1
  have h1 : Tendsto (fun N : ℝ => ∫⁻ ω, heightLaw N (Prod.mk ω ⁻¹' E') ∂P) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := P)]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (by simp) ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have := heightLaw_prob hN
      exact (measurable_measure_prodMk_left hE')
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have := heightLaw_prob hN
      exact ae_of_all _ fun ω => prob_le_one
    · filter_upwards [h, e2] with ω h2 h3
      obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 h2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop b₀] with N hN
      refine (measure_eq_zero_iff_ae_notMem.2 ?_).symm
      filter_upwards [heightLaw_ge N, (heightLaw_ac N).ae_le h3] with b h4 h5 h6
      exact hb₀ b (hN.trans h4) (h5.1 h6)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have := heightLaw_prob hN
  rw [← Measure.prod_apply hE']
  refine measure_congr ?_
  have : P.prod (heightLaw N) ≪ P.prod volume := Measure.AbsolutelyContinuous.rfl.prod (heightLaw_ac N)
  have e3 : ∀ᵐ q ∂P.prod (heightLaw N), (q ∈ E' ↔ q ∈ E) := this.ae_le e1
  exact e3.mono fun q hq => propext hq

/-- Two families which are close in probability have the same limits. -/
theorem limit_eq {Z : Type} [MeasurableSpace Z] {Q : ℝ → Measure Z} (hQ : ∀ᶠ N in atTop, IsProbabilityMeasure (Q N)) {U : Z → ℂ}
    (hU : ∀ N, AEStronglyMeasurable U (Q N)) (hU1 : ∀ q, ‖U q‖ ≤ 1) {a b₀ : ℂ} (ha : Tendsto (fun N => ∫ q, U q ∂Q N) atTop (𝓝 a))
    (h : ∀ δ > 0, ∃ (V : Z → ℂ) (b : ℂ), (∀ N, AEStronglyMeasurable V (Q N)) ∧ (∀ q, ‖V q‖ ≤ 1) ∧ Tendsto (fun N => ∫ q, V q ∂Q N) atTop (𝓝 b) ∧
      ‖b - b₀‖ ≤ δ ∧ ∀ᶠ N in atTop, Q N {q | δ < ‖U q - V q‖} ≤ ENNReal.ofReal δ) : a = b₀ := by
  refine eq_of_forall_dist_le fun e he => ?_
  obtain ⟨V, b, hV, hV1, hb, hbb, hs⟩ := h (e / 4) (by linarith)
  have h1 : ‖a - b‖ ≤ 3 * (e / 4) := by
    refine le_of_tendsto (ha.sub hb).norm ?_
    filter_upwards [hQ, hs] with N hN hsN
    have iU : Integrable U (Q N) := Integrable.of_bound (hU N) 1 (ae_of_all _ hU1)
    have iV : Integrable V (Q N) := Integrable.of_bound (hV N) 1 (ae_of_all _ hV1)
    set B := {q | e / 4 < ‖U q - V q‖} with hB
    have hBm : NullMeasurableSet B (Q N) := nullMeasurableSet_lt aemeasurable_const ((hU N).sub (hV N)).norm.aemeasurable
    have iB : Integrable (B.indicator fun _ => (2 : ℝ)) (Q N) := (integrable_const _).indicator₀ hBm
    rw [← integral_sub iU iV]
    have h2 : ∀ q, ‖U q - V q‖ ≤ e / 4 + B.indicator (fun _ => (2 : ℝ)) q := fun q => by
      by_cases hq : q ∈ B
      · rw [indicator_of_mem hq]
        have := (norm_sub_le (U q) (V q)).trans (add_le_add (hU1 q) (hV1 q))
        linarith
      · rw [indicator_of_notMem hq, add_zero]; exact not_lt.1 hq
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (iU.sub iV).norm ((integrable_const _).add iB) h2).trans ?_)
    rw [integral_add' (integrable_const _) iB, integral_const, integral_indicator₀ hBm, setIntegral_const]
    have h3 : (Q N).real B ≤ e / 4 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsN
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    simp only [smul_eq_mul, probReal_univ, one_mul]
    linarith
  rw [dist_eq_norm]
  calc ‖a - b₀‖ ≤ ‖a - b‖ + ‖b - b₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ e := by linarith

end MoT.S11C3
