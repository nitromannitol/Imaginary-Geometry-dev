import IGBlueprint.Lib.N38_6FinOccA
import IGBlueprint.Lib.N21_3Had

/-!
# Node 38.6: the tip is on the circle only for a null set of times

For a point `p ≠ 0` of the disk the kernel `pk W s p` is the derivative of `log |g_s(p)|`, so its integral over all times is
at most `-log |p|` (`time_bound`). By `one_le_mean` and Tonelli the times at which the tip is outside the circle of radius `ρ`
have total length at most `-log ρ`; let `ρ ↑ 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- A set of times which contains all earlier times is exhausted by its rational times. -/
theorem lintegral_le_of_down {f : ℝ → ℝ≥0∞} {A : Set ℝ} {C : ℝ≥0∞} (hA : ∀ t ∈ A, 0 ≤ t ∧ Icc 0 t ⊆ A)
    (h : ∀ t ∈ A, ∫⁻ s in Icc 0 t, f s ≤ C) : ∫⁻ s in A, f s ≤ C := by
  let N : Set ℝ := {x ∈ A | ∀ t ∈ A, t ≤ x}
  have hN : N.Subsingleton := fun x hx y hy => le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
  have hsub : A ⊆ (⋃ q : {q : ℚ // (q : ℝ) ∈ A}, Icc (0 : ℝ) (q.1 : ℝ)) ∪ N := by
    intro s hs
    by_cases hx : ∀ t ∈ A, t ≤ s
    · exact Or.inr ⟨hs, hx⟩
    · push Not at hx
      obtain ⟨t, ht, hst⟩ := hx
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hst
      have hs0 := (hA s hs).1
      exact Or.inl (mem_iUnion.2 ⟨⟨q, (hA t ht).2 ⟨hs0.trans h1.le, h2.le⟩⟩, hs0, h1.le⟩)
  have hdir : Directed (· ⊆ ·) fun q : {q : ℚ // (q : ℝ) ∈ A} => Icc (0 : ℝ) (q.1 : ℝ) := by
    intro a b
    rcases le_total a.1 b.1 with hab | hab
    · exact ⟨b, Icc_subset_Icc_right (by exact_mod_cast hab), subset_rfl⟩
    · exact ⟨a, subset_rfl, Icc_subset_Icc_right (by exact_mod_cast hab)⟩
  calc ∫⁻ s in A, f s ≤ ∫⁻ s in (⋃ q : {q : ℚ // (q : ℝ) ∈ A}, Icc (0 : ℝ) (q.1 : ℝ)) ∪ N, f s :=
        lintegral_mono_set hsub
    _ = ∫⁻ s in ⋃ q : {q : ℚ // (q : ℝ) ∈ A}, Icc (0 : ℝ) (q.1 : ℝ), f s :=
        setLIntegral_congr (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (hN.measure_zero _)))
    _ = ⨆ q : {q : ℚ // (q : ℝ) ∈ A}, ∫⁻ s in Icc (0 : ℝ) (q.1 : ℝ), f s := setLIntegral_iUnion_of_directed _ hdir
    _ ≤ C := iSup_le fun q => h _ q.2

variable {W : Angle}

/-- The integral of the kernel while the point survives. -/
theorem time_bound_of_mem (hW : Continuous W) {p : ℂ} (hp : p ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : p ∈ radialDomain W t.toNNReal) :
    ∫⁻ s in Icc 0 t, ENNReal.ofReal (pk W s.toNNReal p) ≤ ENNReal.ofReal (-Real.log ‖p‖) := by
  obtain ⟨y, hy⟩ := ht
  have hT : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht0
  have hyc : ContinuousOn y (Icc 0 t) := fun u hu => by
    have := (hy.2.2 u (by rwa [hT])).continuousWithinAt
    rwa [hT] at this
  have hyD : ∀ u ∈ Icc 0 t, ‖y u‖ < 1 := fun u hu => mem_ball_zero_iff.1 (hy.2.1 (by rwa [hT]))
  let F : ℝ → ℝ := fun u => (radQ (y u * cis (-W u.toNNReal))).re
  have hcis : Continuous fun u : ℝ => cis (-W u.toNNReal) := by
    unfold cis
    have := hW.comp continuous_real_toNNReal
    have h2 : Continuous fun u : ℝ => (((-W u.toNNReal : ℝ)) : ℂ) := Complex.continuous_ofReal.comp this.neg
    exact Complex.continuous_exp.comp (h2.mul continuous_const)
  have hFc : ContinuousOn F (Icc 0 t) := by
    have h1 : ContinuousOn (fun u => y u * cis (-W u.toNNReal)) (Icc 0 t) := hyc.mul hcis.continuousOn
    refine Complex.continuous_re.comp_continuousOn ((continuousOn_const.add h1).div (continuousOn_const.sub h1) ?_)
    intro u hu h0
    have h2 : ‖y u * cis (-W u.toNNReal)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hyD u hu
    rw [← sub_eq_zero.1 h0, norm_one] at h2
    exact lt_irrefl _ h2
  have hpk : ∀ s ∈ Icc 0 t, pk W s.toNNReal p = F s := by
    intro s hs
    have hle : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hs.2
    have hmem : p ∈ radialDomain W s.toNNReal := ⟨y, N21_3.diskSol_restrict hy hle⟩
    rw [pk, ite_eq_left hmem, N21_3.radialMap_eq_of_le hy hle, Real.coe_toNNReal _ hs.1]
  have hcg : ∫⁻ s in Icc 0 t, ENNReal.ofReal (pk W s.toNNReal p) = ∫⁻ s in Icc 0 t, ENNReal.ofReal (F s) :=
    setLIntegral_congr_fun measurableSet_Icc fun s hs => by simp only [hpk s hs]
  rw [hcg]
  have hint : IntegrableOn F (Icc 0 t) := hFc.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 t)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [← hpk s hs]; exact pk_nonneg p
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0]
  have hd : ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun s => Real.log ‖y s‖) (F u) (Icc 0 t) u := fun u hu => by
    have := N21_3.hasDerivWithinAt_log_norm_diskSol hy hp (u := u) (by rwa [hT])
    rwa [hT] at this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht0).2 hint), hy.1]
  have : Real.log ‖y t‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (hyD t ⟨ht0, le_rfl⟩).le
  linarith

/-- **The integral of the kernel over all times.** -/
theorem time_bound (hW : Continuous W) {p : ℂ} (hp : p ≠ 0) :
    ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (pk W s.toNNReal p) ≤ ENNReal.ofReal (-Real.log ‖p‖) := by
  let A : Set ℝ := {s | 0 ≤ s ∧ p ∈ radialDomain W s.toNNReal}
  have hA : ∀ t ∈ A, 0 ≤ t ∧ Icc 0 t ⊆ A := fun t ht => ⟨ht.1, fun s hs =>
    ⟨hs.1, N20_2.radialDomain_anti (Real.toNNReal_le_toNNReal hs.2) ht.2⟩⟩
  have h1 := lintegral_le_of_down hA fun t ht => time_bound_of_mem hW hp ht.1 ht.2
  refine le_trans (le_of_eq ?_) h1
  have hsub : A ⊆ Ici 0 := fun s hs => hs.1
  have hAm : MeasurableSet A := (by
    refine OrdConnected.measurableSet ⟨fun a ha b hb s hs => ?_⟩
    exact (hA b hb).2 ⟨ha.1.trans hs.1, hs.2⟩)
  rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator hAm]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs, indicator_of_mem (hsub hs)]
  · rw [indicator_of_notMem hs]
    by_cases h0 : s ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem h0, pk, ite_eq_right fun h => hs ⟨h0, h⟩, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem h0]

theorem measurable_pk (hW : Continuous W) (ρ : ℝ) :
    Measurable fun p : ℝ × ℝ => pk W p.1.toNNReal (circleMap 0 ρ p.2) := by
  have h : (fun p : ℝ × ℝ => pk W p.1.toNNReal (circleMap 0 ρ p.2)) = fun p =>
      N21_1Pair.diskPoissonRead (InteractingSLE.Sec2.Assembly.enc W, p.1.toNNReal, circleMap 0 ρ p.2) := by
    funext p
    have := N21_1Pair.diskPoissonRead_eq (r := ⟨W, fun _ _ => 0, ⊤⟩) hW p.1.toNNReal (circleMap 0 ρ p.2)
    rw [this]
    rfl
  rw [h]
  refine N21_1Pair.measurable_diskPoissonRead.comp (measurable_const.prodMk (Measurable.prodMk ?_ ?_))
  · exact measurable_real_toNNReal.comp measurable_fst
  · exact (continuous_circleMap 0 ρ).measurable.comp measurable_snd

theorem ofReal_integral_le {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (μ : Measure ℝ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hf.aestronglyMeasurable]
  exact ENNReal.ofReal_toReal_le

theorem one_le_lint (hA : AllGen W) {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ≥0} (ht : ρ < ‖radialTip W t‖) :
    1 ≤ ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (pk W t (circleMap 0 ρ θ)) := by
  have h1 := one_le_mean hA.cont (hA.gen0 t) hρ ht
  rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)] at h1
  have hm : Measurable fun θ : ℝ => pk W t (circleMap 0 ρ θ) := by
    have h := (measurable_pk hA.cont ρ).comp ((measurable_const (a := (t : ℝ))).prodMk measurable_id)
    simpa only [Function.comp_def, Real.toNNReal_coe, id] using h
  have h2 := ofReal_integral_le hm (fun θ => pk_nonneg _) (volume.restrict (Ioc 0 (2 * π)))
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal ((2 * π)⁻¹ * ∫ θ in Ioc 0 (2 * π), pk W t (circleMap 0 ρ θ)) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (2 * π)⁻¹ * ENNReal.ofReal (∫ θ in Ioc 0 (2 * π), pk W t (circleMap 0 ρ θ)) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := mul_le_mul_right h2 _

/-- The length of the times with the tip outside the circle of radius `ρ`. -/
theorem occ_bound (hA : AllGen W) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    volume {t : ℝ | 0 ≤ t ∧ radialTip W t.toNNReal ∈ circle} ≤ ENNReal.ofReal (-Real.log ρ) := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ radialTip W t.toNNReal ∈ circle}
  have hSm : MeasurableSet S := (isClosed_Ici.inter
    (isClosed_sphere.preimage (hA.tip0.comp continuous_real_toNNReal))).measurableSet
  let G : ℝ → ℝ → ℝ≥0∞ := fun s θ => ENNReal.ofReal (pk W s.toNNReal (circleMap 0 ρ θ))
  have hGm : Measurable (Function.uncurry G) := (measurable_pk hA.cont ρ).ennreal_ofReal
  have hmean : ∀ s ∈ S, 1 ≤ ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ θ in Ioc 0 (2 * π), G s θ := fun s hs =>
    one_le_lint hA hρ (by rw [mem_sphere_zero_iff_norm.1 hs.2]; exact hρ1)
  calc volume S = ∫⁻ s in S, 1 := by rw [setLIntegral_one]
    _ ≤ ∫⁻ s in S, ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ θ in Ioc 0 (2 * π), G s θ := setLIntegral_mono' hSm hmean
    _ ≤ ∫⁻ s in Ici 0, ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ θ in Ioc 0 (2 * π), G s θ := lintegral_mono_set fun s hs => hs.1
    _ = ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ s in Ici 0, ∫⁻ θ in Ioc 0 (2 * π), G s θ :=
        lintegral_const_mul _ (Measurable.lintegral_prod_right' (f := Function.uncurry G) hGm)
    _ = ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ θ in Ioc 0 (2 * π), ∫⁻ s in Ici 0, G s θ := by
        rw [lintegral_lintegral_swap hGm.aemeasurable]
    _ ≤ ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (-Real.log ρ) := by
        refine mul_le_mul_right (lintegral_mono fun θ => ?_) _
        have hn : ‖circleMap 0 ρ θ‖ = ρ := by rw [norm_circleMap_zero, abs_of_pos hρ]
        have := time_bound hA.cont (p := circleMap 0 ρ θ) (norm_ne_zero_iff.1 (by rw [hn]; exact hρ.ne'))
        rwa [hn] at this
    _ = ENNReal.ofReal (-Real.log ρ) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm (ENNReal.ofReal (-Real.log ρ)), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- **`OccStep` holds.** -/
theorem occStep : OccStep := by
  intro W hA
  have h1 : Tendsto (fun ρ : ℝ => ENNReal.ofReal (-Real.log ρ)) (𝓝[<] 1) (𝓝 0) := by
    have h2 : Tendsto (fun ρ : ℝ => -Real.log ρ) (𝓝 1) (𝓝 0) := by
      have h3 := (Real.continuousAt_log one_ne_zero).tendsto.neg
      rwa [Real.log_one, neg_zero] at h3
    simpa using (ENNReal.tendsto_ofReal h2).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  refine le_antisymm (ge_of_tendsto h1 ?_) bot_le
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with ρ hρ using occ_bound hA hρ.1 hρ.2

end IGBlueprint.Lib.N38_6Fin
