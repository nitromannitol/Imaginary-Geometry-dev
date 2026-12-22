import IGBlueprint.Lib.N30_4FinOwLB
import IGBlueprint.Lib.N30_4FinCurDefs

/-!
# Node 30.4: an observation inside a ball is local (`ownLocal`)

`ownLocal_on` is the general form: a closed set with a cut-off in place of the ball, and an event of the observation
on which its Green form is known. `ownLocal` is the case of a ball and of the whole space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N30_4FinOwL

open IGBlueprint N25_1Fin

section Cond

variable {Ω : Type} {G H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A conditional probability which is read by a smaller σ-algebra is the one given that σ-algebra. -/
theorem cp_down (hGH : G ≤ H) (hH : H ≤ mΩ) {D : Set Ω} (h : AEStronglyMeasurable[G] (cp H P D) P) :
    cp G P D =ᵐ[P] cp H P D :=
  (condExp_condExp_of_le hGH hH).symm.trans (condExp_of_aestronglyMeasurable' (hGH.trans hH) h (cp_int D))

end Cond

variable {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {P : Measure (E × X)} [IsProbabilityMeasure P]

/-- **A kernel from local events.** If the conditional probabilities of the events inside `S` given `x` are read by
`ρ x`, then so is the conditional law on `S`. -/
theorem kernel_on {ρ : X → Y} (hρ : Measurable ρ) {S : Set E} (hS : MeasurableSet S)
    (h : ∀ D : Set E, MeasurableSet D → D ⊆ S → AEStronglyMeasurable[observed fun x : E × X => ρ x.2]
      (cp (observed (Prod.snd : E × X → X)) P (Prod.fst ⁻¹' D)) P) :
    ∃ κ' : Kernel Y E, ∃ _ : IsMarkovKernel κ',
      (P.restrict (S ×ˢ univ)).map Prod.swap = (P.map Prod.snd) ⊗ₘ ((κ'.restrict hS).comap ρ hρ) := by
  have hρ' : Measurable fun x : E × X => ρ x.2 := hρ.comp measurable_snd
  have hX : Measurable (Prod.snd : E × X → X) := measurable_snd
  refine ⟨condDistrib Prod.fst (fun x : E × X => ρ x.2) P, inferInstance, ?_⟩
  set η := condDistrib Prod.fst (fun x : E × X => ρ x.2) P with hη
  have hPm : IsProbabilityMeasure (P.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  refine Measure.ext_prod fun {K D} hK hD => ?_
  have hDS := hD.inter hS
  have hD' : MeasurableSet (Prod.fst ⁻¹' (D ∩ S) : Set (E × X)) := measurable_fst hDS
  have hK' : MeasurableSet (Prod.snd ⁻¹' K : Set (E × X)) := hX hK
  -- the left side
  have h1 : (P.restrict (S ×ˢ univ)).map Prod.swap (K ×ˢ D) =
      P (Prod.snd ⁻¹' K ∩ Prod.fst ⁻¹' (D ∩ S)) := by
    rw [Measure.map_apply measurable_swap (hK.prod hD), Measure.restrict_apply (measurable_swap (hK.prod hD))]
    congr 1
    ext ⟨a, b⟩
    simp only [mem_inter_iff, mem_preimage, Prod.swap_prod_mk, mem_prod, mem_univ, and_true]
    tauto
  -- the right side
  have h2 : ((P.map Prod.snd) ⊗ₘ ((η.restrict hS).comap ρ hρ)) (K ×ˢ D) =
      ∫⁻ x in Prod.snd ⁻¹' K, η (ρ x.2) (D ∩ S) ∂P := by
    rw [Measure.compProd_apply_prod hK hD]
    have e : ∀ g : X, (η.restrict hS).comap ρ hρ g D = η (ρ g) (D ∩ S) := fun g => by
      rw [Kernel.comap_apply, Kernel.restrict_apply' _ _ _ hD]
    simp only [e]
    exact setLIntegral_map hK ((η.measurable_coe hDS).comp hρ) hX
  have hle : (observed fun x : E × X => ρ x.2) ≤ observed (Prod.snd : E × X → X) :=
    measurable_iff_comap_le.1 (hρ.comp (comap_measurable _))
  have h3 : ∀ᵐ x ∂P, η (ρ x.2) (D ∩ S) =
      ENNReal.ofReal (cp (observed (Prod.snd : E × X → X)) P (Prod.fst ⁻¹' (D ∩ S)) x) := by
    have a1 := condDistrib_ae_eq_condExp (μ := P) hρ' (measurable_fst (α := E) (β := X)) hDS
    filter_upwards [a1, cp_down hle hX.comap_le (h _ hDS inter_subset_right)] with x b1 b2
    rw [← b2]
    refine Eq.trans ?_ (congrArg ENNReal.ofReal b1)
    exact (ofReal_measureReal (measure_ne_top _ _)).symm
  have h4 : 0 ≤ᵐ[P] cp (observed (Prod.snd : E × X → X)) P (Prod.fst ⁻¹' (D ∩ S)) :=
    condExp_nonneg (ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
  rw [h1, h2, lintegral_congr_ae (ae_restrict_of_ae h3),
    ← ofReal_integral_eq_lintegral_ofReal (cp_int _).integrableOn (ae_restrict_of_ae h4)]
  have h5 : ∫ x in Prod.snd ⁻¹' K, cp (observed (Prod.snd : E × X → X)) P (Prod.fst ⁻¹' (D ∩ S)) x ∂P =
      P.real (Prod.snd ⁻¹' K ∩ Prod.fst ⁻¹' (D ∩ S)) := by
    refine (setIntegral_condExp hX.comap_le (ind_int hD') ⟨K, hK, rfl⟩).trans ?_
    rw [setInt_ind hK', ← real_inter hK' hD']
  rw [h5, ofReal_measureReal (measure_ne_top _ _)]

/-- The Markov form of `ownLocal_on`. -/
theorem ownLocal_core (U W : Window) (M₀ : Fld U) (E : Type) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E (Fld U)) [IsMarkovKernel κ] (M : E → Fld U) (A : E → Window)
    (S : Set E) (hS : MeasurableSet S) (T V : Set ℂ) (χ : ℂ → ℝ) (hT : IsClosed T) (hχ : smooth χ)
    (hχc : HasCompactSupport (fderiv ℝ χ)) (hV : IsOpen V) (hTV : T ⊆ V) (h1 : ∀ z ∈ V, χ z = 1)
    (B : Window) (hB : B ≤ U) (hBχ : points U ∩ tsupport χ ⊆ points B) (hWU : W ≤ U) (hW : LQGMetric.ZBAdmissible W)
    (hM : HarmonicDist M₀ (points W))
    (hc : ∀ φ : Test U, ∫ h, cis (h φ) ∂(ν.bind κ) = charGaussian (M₀ φ) (greenCov (points W) φ φ))
    (hA : ∀ᵐ f ∂ν, f ∈ S → A f ≤ W ∧ LQGMetric.ZBAdmissible (A f) ∧ points W \ T ⊆ points (A f) ∧
      HarmonicDist (M f) (points (A f)) ∧
      ∀ φ : Test U, ∫ h, cis (h φ) ∂κ f = charGaussian (M f φ) (greenCov (points (A f)) φ φ)) :
    ∃ κ' : Kernel (Fld B) E, ∃ _ : IsMarkovKernel κ', ((ν ⊗ₘ κ).restrict (S ×ˢ univ)).map Prod.swap =
      (ν.bind κ) ⊗ₘ ((κ'.restrict hS).comap (restrictField B) (N2_3R.measurable_restrictField hB)) := by
  obtain ⟨κ', h, he⟩ := kernel_on (P := ν ⊗ₘ κ) (N2_3R.measurable_restrictField hB) hS fun D hD hDS =>
    event_local hWU hW hM hc hT hχ hχc hV hTV h1 hB hBχ hA hD hDS
  refine ⟨κ', h, he.trans ?_⟩
  have e : (ν ⊗ₘ κ).map Prod.snd = ν.bind κ := Measure.snd_compProd ν κ
  rw [e]

/-- **An observation whose Green form only changes inside a closed set is local**, on an event of the observation. The
closed set `T` can be unbounded and the window `W` can have holes; only the gradient of the cut-off is compactly
supported. -/
theorem ownLocal_on (U W : Window) (M₀ : Fld U) (E : Type) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E (Fld U)) [IsMarkovKernel κ] (M : E → Fld U) (A : E → Window)
    (S : Set E) (hS : MeasurableSet S) (T V : Set ℂ) (χ : ℂ → ℝ) (hT : IsClosed T) (hχ : smooth χ)
    (hχc : HasCompactSupport (fderiv ℝ χ)) (hV : IsOpen V) (hTV : T ⊆ V) (h1 : ∀ z ∈ V, χ z = 1)
    (B : Window) (hB : B ≤ U) (hBχ : points U ∩ tsupport χ ⊆ points B) (hWU : W ≤ U) (hW : LQGMetric.ZBAdmissible W)
    (hM : HarmonicDist M₀ (points W))
    (hc : ∀ φ : Test U, ∫ h, cis (h φ) ∂(ν.bind κ) = charGaussian (M₀ φ) (greenCov (points W) φ φ))
    (hA : ∀ᵐ f ∂ν, f ∈ S → A f ≤ W ∧ LQGMetric.ZBAdmissible (A f) ∧ points W \ T ⊆ points (A f) ∧
      HarmonicDist (M f) (points (A f)) ∧
      ∀ φ : Test U, ∫ h, cis (h φ) ∂κ f = charGaussian (M f φ) (greenCov (points (A f)) φ φ)) :
    ∃ κ' : Kernel (Fld B) E, IsFiniteKernel κ' ∧ ((ν ⊗ₘ κ).restrict (S ×ˢ univ)).map Prod.swap =
      (ν.bind κ) ⊗ₘ (κ'.comap (restrictField B) (N2_3R.measurable_restrictField hB)) := by
  obtain ⟨κ', h, he⟩ := ownLocal_core U W M₀ E ν κ M A S hS T V χ hT hχ hχc hV hTV h1 B hB hBχ hWU hW hM hc hA
  exact ⟨κ'.restrict hS, inferInstance, he⟩

/-- A cut-off for two concentric balls, also if the radii are not positive. -/
theorem exists_ball_cut (c : ℂ) {s t : ℝ} (hst : s < t) : ∃ (V : Set ℂ) (χ : ℂ → ℝ), smooth χ ∧
    HasCompactSupport (fderiv ℝ χ) ∧ IsOpen V ∧ Metric.closedBall c s ⊆ V ∧ (∀ z ∈ V, χ z = 1) ∧
    tsupport χ ⊆ Metric.ball c t := by
  rcases le_or_gt t 0 with ht | ht
  · refine ⟨∅, fun _ => 0, contDiff_const, ?_, isOpen_empty, ?_, fun z hz => hz.elim, ?_⟩
    · exact (HasCompactSupport.zero (α := ℂ) (β := ℝ)).fderiv (𝕜 := ℝ)
    · rw [Metric.closedBall_eq_empty.2 (hst.trans_le ht)]
    · have : tsupport (fun _ : ℂ => (0 : ℝ)) = ∅ := by simp [tsupport]
      rw [this]; exact empty_subset _
  · have hm : max s 0 < t := max_lt hst ht
    have h0 := le_max_right s 0
    have hs := le_max_left s 0
    let β : ContDiffBump c := ⟨(2 * max s 0 + t) / 3, (max s 0 + 2 * t) / 3, by linarith, by linarith⟩
    refine ⟨Metric.ball c β.rIn, β, β.contDiff, β.hasCompactSupport.fderiv (𝕜 := ℝ), Metric.isOpen_ball, ?_,
      fun z hz => β.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), ?_⟩
    · refine Metric.closedBall_subset_ball ?_
      show s < (2 * max s 0 + t) / 3
      linarith
    · rw [β.tsupport_eq]
      refine Metric.closedBall_subset_ball ?_
      show (max s 0 + 2 * t) / 3 < t
      linarith

end IGBlueprint.Lib.N30_4FinOwL

namespace IGBlueprint.Lib.N30_4Fin

/-- **An observation inside a ball is local.** -/
theorem ownLocal : OwnLocal := by
  intro U W M₀ E _ _ _ ν _ κ _ M A c s t B hB hWU hW hM hc hA hst hBt
  obtain ⟨V, χ, h1, h2, h3, h4, h5, h6⟩ := N30_4FinOwL.exists_ball_cut c hst
  obtain ⟨κ', h, he⟩ := N30_4FinOwL.ownLocal_core U W M₀ E ν κ M A univ MeasurableSet.univ (Metric.closedBall c s) V χ
    Metric.isClosed_closedBall h1 h2 h3 h4 h5 B hB ((inter_subset_inter_right _ h6).trans hBt) hWU hW hM hc
    (hA.mono fun f hf _ => hf)
  refine ⟨κ', h, ?_⟩
  rw [univ_prod_univ, Measure.restrict_univ, Kernel.restrict_univ] at he
  exact he

end IGBlueprint.Lib.N30_4Fin
