import IGBlueprint.Lib.ExtBeffaraDim
import IGBlueprint.Lib.N4_7Meas

/-!
# Node 56.6: the lower dimension bound on every initial piece of the ordinary trace

Beffara's lower bound is stated for the whole trace. The event `dim ≤ d` for the piece up to `T` is measurable, decreases in `T`, and its probability
does not depend on `T` by scaling; so it is null for `d < 1 + κ/8`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric InteractingSLE QuantumZipper QuantumZipper.RS
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N56_6Fin

/-- Containment of a compact piece in an open set is measurable. -/
theorem measurableSet_piece {X : Type*} [MeasurableSpace X] {η : X → ℝ → ℂ} (hm : Measurable η) (hc : ∀ x, Continuous (η x)) (T : ℝ)
    {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {x | η x '' Icc 0 T ⊆ O} := by
  rcases le_or_gt T 0 with hT | hT
  · rcases hT.lt_or_eq with h | rfl
    · simp [Icc_eq_empty (not_le.2 h)]
    · simp only [Icc_self, image_singleton, singleton_subset_iff]
      exact (measurable_pi_iff.1 hm 0) hO.measurableSet
  have e : {x | η x '' Icc 0 T ⊆ O} = ⋃ n : ℕ, ⋂ r : ℚ, ⋂ (_ : (r : ℝ) ∈ Icc 0 T), {x | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ infEDist (η x r) Oᶜ} := by
    ext x
    simp only [mem_iUnion, mem_iInter]
    constructor
    · intro h
      have hK : IsCompact (η x '' Icc 0 T) := isCompact_Icc.image (hc x)
      obtain ⟨δ, hδ, hd⟩ := hK.exists_thickening_subset_open hO h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨n, fun r hr => le_infEDist.2 fun y hy => ?_⟩
      by_contra hlt
      refine hy (hd (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hr, ?_⟩))
      rw [not_le, edist_dist, dist_comm] at hlt
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlt).trans hn
    · rintro ⟨n, h⟩ _ ⟨t, ht, rfl⟩
      have hcl : IsClosed {t : ℝ | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ infEDist (η x t) Oᶜ} :=
        isClosed_le continuous_const (continuous_infEDist.comp (hc x))
      have h1 : Ioo 0 T ⊆ {t : ℝ | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ infEDist (η x t) Oᶜ} := fun s hs => by
        refine hcl.closure_subset_iff.2 ?_ (Rat.isDenseEmbedding_coe_real.dense.open_subset_closure_inter isOpen_Ioo hs)
        rintro _ ⟨hr, ⟨r, rfl⟩⟩
        exact h r ⟨hr.1.le, hr.2.le⟩
      have h2 := hcl.closure_subset_iff.2 h1
      rw [closure_Ioo hT.ne] at h2
      by_contra hn
      have h3 := h2 ht
      rw [mem_ofPred_eq, infEDist_zero_of_mem (show η x t ∈ Oᶜ from hn), nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h3
      exact absurd h3 (not_le.2 (by positivity))
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le measurable_const (continuous_infEDist.measurable.comp (measurable_pi_iff.1 hm r))

theorem measurableSet_dim_piece {X : Type*} [MeasurableSpace X] {η : X → ℝ → ℂ} (hm : Measurable η) (hc : ∀ x, Continuous (η x)) (T d : ℝ) :
    MeasurableSet {x | dimH (η x '' Icc 0 T) ≤ ENNReal.ofReal d} := by
  have e : {x | dimH (η x '' Icc 0 T) ≤ ENNReal.ofReal d} = ⋂ q : ℚ, ⋂ (_ : max d 0 < (q : ℝ)), ⋂ n : ℕ, ⋃ t : Finset (ℕ × ℚ),
      ⋃ (_ : N4_7Meas.Small q n t), {x | η x '' Icc 0 T ⊆ N4_7Meas.cover t} := by
    ext x
    rw [mem_ofPred_eq, N4_7Meas.dimH_le_iff (isCompact_Icc.image (hc x))]
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    exact forall_congr' fun q => forall_congr' fun _ => forall_congr' fun n => exists_congr fun t => ⟨fun h => ⟨h.2, h.1⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
  rw [e]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun t =>
    MeasurableSet.iUnion fun _ => measurableSet_piece hm hc T (N4_7Meas.isOpen_cover t)

/-- **The lower bound on every initial piece.** -/
theorem ae_small_dim {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (μ : Measure CPath) [IsProbabilityMeasure μ] (hμ : IsBrownianReal canonBM μ) :
    ∀ᵐ f ∂μ, ∀ t : ℝ, 0 < t → ENNReal.ofReal (1 + κ / 8) ≤ dimH (sleTrace κ canonBM f '' Icc 0 t) := by
  obtain ⟨η, hηm, hηc, hηe⟩ := exists_measurable_sleTrace_of_ne_eight hμ hκ hκ8.ne
  have hlim := ae_tendsto_fwdMapInv_of_ne_eight hμ hκ hκ8.ne
  let E : ℝ → ℝ → Set CPath := fun d T => {f | dimH (η f '' Icc 0 T) ≤ ENNReal.ofReal d}
  have hE : ∀ d T, MeasurableSet (E d T) := fun d T => measurableSet_dim_piece hηm hηc T d
  -- scaling
  have hsc : ∀ d a : ℝ, 0 < a → μ (E d (a ^ 2)) = μ (E d 1) := fun d a ha => by
    have hne : (a ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
    let B' : ℝ≥0 → CPath → ℝ := fun t ω => (√((a ^ 2).toNNReal : ℝ))⁻¹ * canonBM ((a ^ 2).toNNReal * t) ω
    have hB' : IsBrownianReal B' μ := hμ.smul hne
    have hm' : ∀ t, Measurable (B' t) := fun t => (measurable_canonBM _).const_mul _
    have hc' : ∀ f, Continuous (B' · f) := fun f => continuous_const.mul ((continuous_canonBM f).comp (continuous_const.mul continuous_id))
    have hΦ := measurable_toCPath hm' hc'
    have hmap : μ.map (toCPath B' hc') = μ := by
      rw [map_toCPath_eq hB'.toIsPreBrownianReal hμ.toIsPreBrownianReal hm' measurable_canonBM hc' continuous_canonBM]
      exact Measure.map_id
    have h1 : ∀ᵐ f ∂μ, EqOn (η (toCPath B' hc' f)) (sleTrace κ canonBM (toCPath B' hc' f)) (Ici 0) :=
      ae_of_ae_map hΦ.aemeasurable (hmap.symm ▸ hηe)
    conv_rhs => rw [← hmap, Measure.map_apply hΦ (hE d 1)]
    refine measure_congr ?_
    filter_upwards [h1, hηe, ae_sleTrace_scale_of_tendsto hμ hlim ha] with f h1 h2 h3
    have e : η (toCPath B' hc' f) '' Icc 0 1 = (fun z : ℂ => (a : ℂ)⁻¹ * z) '' (η f '' Icc 0 (a ^ 2)) := by
      have h4 : ∀ s : ℝ, 0 ≤ s → η (toCPath B' hc' f) s = (a : ℂ)⁻¹ * η f (a ^ 2 * s) := fun s hs => by
        rw [h1 hs, h2 (mul_nonneg (sq_nonneg a) hs), ← div_eq_inv_mul]
        exact h3 s hs
      have h5 : (fun s : ℝ => a ^ 2 * s) '' Icc 0 1 = Icc 0 (a ^ 2) := by
        have h6 : (0 : ℝ) < a ^ 2 := by positivity
        ext s
        constructor
        · rintro ⟨r, hr, rfl⟩; exact ⟨mul_nonneg h6.le hr.1, mul_le_of_le_one_right h6.le hr.2⟩
        · intro hs; exact ⟨s / a ^ 2, ⟨div_nonneg hs.1 h6.le, (div_le_one h6).2 hs.2⟩, mul_div_cancel₀ s h6.ne'⟩
      rw [← h5, image_image, image_image]
      exact image_congr fun s hs => h4 s hs.1
    have hdim : dimH (η (toCPath B' hc' f) '' Icc 0 1) = dimH (η f '' Icc 0 (a ^ 2)) := by
      have ha' : (a : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast ha.ne')
      rw [e]
      exact (LinearEquiv.smulOfNeZero ℂ ℂ _ ha').toContinuousLinearEquiv.dimH_image _
    exact propext (show dimH _ ≤ _ ↔ dimH _ ≤ _ by rw [hdim])
  have hnull : ∀ d : ℝ, 0 ≤ d → d < 1 + κ / 8 → ∀ T : ℝ, 0 < T → μ (E d T) = 0 := fun d hd0 hd T hT => by
    have h1 : ∀ T : ℝ, 0 < T → μ (E d T) = μ (E d 1) := fun T hT => by
      have := hsc d (√T) (Real.sqrt_pos.2 hT); rwa [Real.sq_sqrt hT.le] at this
    have hanti : Antitone fun n : ℕ => E d (n + 1 : ℝ) := fun m n hmn f hf =>
      (dimH_mono (image_mono (Icc_subset_Icc_right (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
                                                       linarith)))).trans hf
    have h2 : μ (⋂ n : ℕ, E d (n + 1 : ℝ)) = 0 := by
      refine measure_mono_null (t := {f | ¬ (ENNReal.ofReal (1 + κ / 8) ≤ dimH (sleTrace κ canonBM f '' Ici 0) ∧ EqOn (η f) (sleTrace κ canonBM f) (Ici 0))}) (fun f hf hg => ?_)
        (ae_iff.1 ((ExtBeffara.dimH_ge hκ hκ8 hμ).and hηe))
      have h3 : sleTrace κ canonBM f '' Ici 0 ⊆ ⋃ n : ℕ, η f '' Icc 0 (n + 1 : ℝ) := by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨n, hn⟩ := exists_nat_ge t
        exact mem_iUnion.2 ⟨n, t, ⟨ht, by linarith⟩, hg.2 ht⟩
      have h4 := hg.1.trans (dimH_mono h3)
      rw [dimH_iUnion] at h4
      exact absurd (h4.trans (iSup_le fun n => mem_iInter.1 hf n)) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hd))
    have h3 := tendsto_measure_iInter_atTop (μ := μ) (fun n : ℕ => (hE d (n + 1 : ℝ)).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [h2] at h3
    have h4 : (fun n : ℕ => μ (E d (n + 1 : ℝ))) = fun _ => μ (E d 1) := funext fun n => h1 _ (by positivity)
    rw [h1 T hT]
    exact tendsto_nhds_unique tendsto_const_nhds ((congrArg (fun g => Tendsto g atTop (𝓝 0)) h4).mp h3)
  have hall : ∀ᵐ f ∂μ, ∀ m n : ℕ, f ∉ E (1 + κ / 8 * (1 - 1 / ((m : ℝ) + 1))) (1 / ((n : ℝ) + 1)) := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hnull _ ?_ ?_ _ (by positivity))
    · have : 1 / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])
      have := mul_nonneg (by positivity : 0 ≤ κ / 8) (sub_nonneg.2 this)
      linarith
    · have : 0 < κ / 8 * (1 / ((m : ℝ) + 1)) := by positivity
      linarith
  filter_upwards [hall, hηe] with f h1 h2 t ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
  have h3 : dimH (η f '' Icc 0 (1 / ((n : ℝ) + 1))) ≤ dimH (sleTrace κ canonBM f '' Icc 0 t) := dimH_mono (by
    rintro _ ⟨s, hs, rfl⟩; exact ⟨s, ⟨hs.1, hs.2.trans hn.le⟩, (h2 hs.1).symm⟩)
  refine le_trans ?_ h3
  have h4 : Tendsto (fun m : ℕ => ENNReal.ofReal (1 + κ / 8 * (1 - 1 / ((m : ℝ) + 1)))) atTop (𝓝 (ENNReal.ofReal (1 + κ / 8))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1:ℝ)).const_mul (κ / 8)).const_add (1:ℝ)
  exact le_of_tendsto' h4 fun m => (not_le.1 (h1 m n)).le

end IGBlueprint.Lib.N56_6Fin
