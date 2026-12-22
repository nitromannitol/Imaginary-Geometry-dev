import IGBlueprint.Lib.N25_6FinGsn

/-!
# Node 25.6: the conditional law given the record of a stop of the exit law

`ae_gauss`: for almost every record `y` the proper field is Gaussian with a grounded mean of `y`.
`ae_compare`: for almost every record `y` the plane pair read in the chart of `y` has the null sets
of the disk kernel. `ae_of_record`: an almost sure property of the triple which depends only on the
record holds for almost every record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N21_2Fin (GivenL givenL_of_given)

theorem ind_mul {α β : Type} (Y : α → β) (B : Set β) (u : α → ℂ) (x : α) :
    (Y ⁻¹' B).indicator u x = u x * B.indicator 1 (Y x) := by
  by_cases h : Y x ∈ B
  · rw [indicator_of_mem (show x ∈ Y ⁻¹' B from h), indicator_of_mem h, Pi.one_apply, mul_one]
  · rw [indicator_of_notMem (show x ∉ Y ⁻¹' B from h), indicator_of_notMem h, mul_zero]

variable {p : Seed} {ν : Measure (PlanePair p)} {m : ℂ → ℝ} {V O U : Window} {T : ℝ}
  {M₀ : PlanePair p → PlaneField}

variable (S : Setup p ν m V O U T M₀) {τ : PlaneRay → ℝ} (hτ : exitStop V S.law τ)
  {κ : Kernel (ℝ × PlaneRay) (PlanePair p × Fld U)} [IsMarkovKernel κ]
  (hκ : GivenL S.Q (fun x => rcd τ (ray V T M₀ x)) id κ)
include S hτ hκ

theorem ae_of_record {R : ℝ × PlaneRay → Prop} (h : ∀ᵐ x ∂S.Q, R (rcd τ (ray V T M₀ x))) :
    ∀ᵐ y ∂S.Q.map fun x => rcd τ (ray V T M₀ x), R y := by
  have := S.prob
  filter_upwards [ae_record S hτ hκ, fibre' hκ h] with y h1 h2
  obtain ⟨x, h3, h4⟩ := (h1.2.and h2).exists
  rwa [h3] at h4

/-- **The proper field given the record.** -/
theorem ae_gauss : ∀ᵐ y ∂S.Q.map fun x => rcd τ (ray V T M₀ x),
    ∃ M : Fld U, y.2.grounded p m y.1 M ∧ IsClosed (y.2.trace y.1) ∧
      ∀ φ : Test U, ∫ x, cis (x.2 φ) ∂κ y =
        charGaussian (M φ) (greenCov (points U \ y.2.trace y.1) φ φ) := by
  have := S.prob
  have hY := S.aem_rcd hτ
  have hUad := S.hU.1.2
  set μ := S.Q.map fun x => rcd τ (ray V T M₀ x) with hμ
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  choose Γ hΓ hgr hφ using fun i : ℕ × ℤ => S.exists_piece hτ i.1 i.2
  choose v hv hv0 hvA hvC using fun (i : ℕ × ℤ) (c : CoordJ) => hφ i (comb U c)
  -- the characters on the generating tests
  have h1 : ∀ᵐ y ∂μ, ∀ (i : ℕ × ℤ) (c : CoordJ), lab y = i →
      ∫ x, cis (x.2 (comb U c)) ∂κ y = charGaussian (Γ i y (comb U c)) (v i c y) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun c => ?_
    set A : Set (ℝ × PlaneRay) := {y | lab y = i}
    have hA : MeasurableSet A := measurable_lab (measurableSet_singleton i)
    have hf : Measurable fun z : (ℝ × PlaneRay) × (PlanePair p × Fld U) => cis (z.2.2 (comb U c)) :=
      (measurable_cis_apply _).comp measurable_snd.snd
    have hu : Measurable fun y => ∫ x, cis (x.2 (comb U c)) ∂κ y :=
      N24_2Fin.measurable_int κ ((measurable_cis_apply _).comp measurable_snd)
    have hw : Measurable fun y => charGaussian (Γ i y (comb U c)) (v i c y) :=
      N4_1Kernel.continuous_charGaussian.measurable.comp
        (((measurable_distOn_apply _).comp (hΓ i)).prodMk (hv i c))
    refine (ae_restrict_iff' hA).1 ?_
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (Integrable.of_bound hu.aestronglyMeasurable 1 (ae_of_all _ fun y =>
        N24_2Fin.norm_int_le κ (fun x => (norm_cis1 _).le) y))
      (Integrable.of_bound hw.aestronglyMeasurable 1 (ae_of_all _ fun y =>
        N4_1Kernel.norm_charGaussian_le (hv0 i c y))) fun C hC _ => ?_
    rw [Measure.restrict_restrict hC]
    have hCA : MeasurableSet (C ∩ A) := hC.inter hA
    have e1 := hκ.setIntegral hf (fun z => (norm_cis1 _).le) hCA
    have e2 := hvC i c C hC
    rw [hμ, setIntegral_map hCA hu.aestronglyMeasurable hY, ← e1,
      setIntegral_map hCA hw.aestronglyMeasurable hY]
    have hn : NullMeasurableSet ((fun x => rcd τ (ray V T M₀ x)) ⁻¹' (C ∩ A)) S.Q :=
      hY.nullMeasurableSet_preimage hCA
    rw [← integral_indicator₀ hn, ← integral_indicator₀ hn]
    rw [inter_comm] at e2
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      (e2.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
    · exact ind_mul (fun x => rcd τ (ray V T M₀ x)) (C ∩ A) (fun x => cis (x.2 (comb U c))) x
    · exact (ind_mul (fun x => rcd τ (ray V T M₀ x)) (C ∩ A) (fun x => charGaussian
        (Γ i (rcd τ (ray V T M₀ x)) (comb U c)) (v i c (rcd τ (ray V T M₀ x)))) x).symm
  -- the mean and the variances at the record
  have h2 : ∀ᵐ y ∂μ, IsClosed (y.2.trace y.1) ∧ ∀ i : ℕ × ℤ, lab y = i →
      y.2.grounded p m y.1 (Γ i y) ∧
      ∀ c : CoordJ, greenCov (points U \ y.2.trace y.1) (comb U c) (comb U c) = v i c y := by
    refine ae_of_record S hτ hκ (R := fun y => IsClosed (y.2.trace y.1) ∧ ∀ i : ℕ × ℤ, lab y = i →
      y.2.grounded p m y.1 (Γ i y) ∧
      ∀ c : CoordJ, greenCov (points U \ y.2.trace y.1) (comb U c) (comb U c) = v i c y) ?_
    filter_upwards [S.ae_adm_ray, ae_all_iff.2 hgr, ae_all_iff.2 fun i => ae_all_iff.2 (hvA i)]
      with x h3 h4 h5
    have hsp := SamePast.absolute (ray V T M₀ x) (τ (ray V T M₀ x))
    have ha : Tendsto (ray V T M₀ x).η atBot (𝓝 0) := h3.2.1.1.1
    have hc : Continuous (ray V T M₀ x).η := h3.good.2.1
    have ht : (ray V T M₀ x).trace (τ (ray V T M₀ x)) =
        (rcd τ (ray V T M₀ x)).2.trace (rcd τ (ray V T M₀ x)).1 := hsp.trace le_rfl
    refine ⟨ht ▸ N21_3.isClosed_trace _ _ ha hc.continuousOn, fun i hi => ⟨?_, fun c => ?_⟩⟩
    · exact hsp.grounded ha hc.continuousOn le_rfl p (h4 i hi)
    · rw [← ht]; exact h5 i c hi
  filter_upwards [h1, h2] with y h3 h4
  obtain ⟨h5, h6⟩ := h4.2 (lab y) rfl
  refine ⟨Γ (lab y) y, h5, h4.1, ?_⟩
  let A : Window := ⟨points U \ y.2.trace y.1, U.isOpen.sdiff h4.1⟩
  have hAU : A ≤ U := fun z hz => hz.1
  exact char_all (A := A) hUad hAU measurable_snd fun c => by
    rw [h3 (lab y) c rfl, ← h6 c]; rfl

/-- **The plane pair in the chart of the record.** -/
theorem ae_compare {L : CircleWord → Measure DiskPair}
    (hL : ∀ σ : PlaneRay → ℝ, RecordStop (ν.map Prod.fst) PlaneRay.past σ →
      Given ν (fun x => x.1.record p.ρ (σ x.1)) (fun x => rdg p (σ x.1) x)
        (fun z => (L z.2.2).map (diskReduction p.r))) :
    ∀ᵐ y ∂S.Q.map fun x => rcd τ (ray V T M₀ x), ∃ G : PlanePair p → Rdg p.r, Measurable G ∧
      (∀ᵐ x ∂κ y, G x.1 = rdg p y.1 x.1) ∧
      Equivalent ((κ y).map fun x => G x.1) ((L (dec p y).2.2).map (diskReduction p.r)) := by
  have := S.prob
  choose G hG hGe hGq using fun i : ℕ × ℤ => compare_piece S hτ hL hκ i.1 i.2
  filter_upwards [ae_record S hτ hκ, fibre' hκ (ae_all_iff.2 hGe), ae_all_iff.2 hGq] with y h1 h2 h3
  refine ⟨G (lab y), hG _, ?_, h3 (lab y) rfl⟩
  filter_upwards [h1.2, h2] with x h4 h5
  have := h5 (lab y) (by rw [h4])
  rw [this, h4]

end IGBlueprint.Lib.N25_6Fin
