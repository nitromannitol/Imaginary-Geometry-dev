import IGBlueprint.Lib.N8_2FinLevy

/-!
# Node 9.4: asymptotic independence of the germ at the ends

`mixing`: let the observations `S j` generate decreasing sigma fields with a trivial intersection. Bounded
functions `F n` which are asymptotically determined by every single `S j` are asymptotically independent
of every bounded function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N9_4Fin

variable {Ω E : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace E]
  [StandardBorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Given one observation, resampling changes the functions by little. -/
theorem resample {S : Ω → E} (hS : Measurable S) {F : ℕ → Ω → ℝ} (hF : ∀ n, Measurable (F n)) {C : ℝ}
    (hC : ∀ n ω, |F n ω| ≤ C) {G : Set Ω} (hG : ∀ᵐ ω ∂P, ω ∈ G)
    (h : ∀ ω ∈ G, ∀ ω' ∈ G, S ω = S ω' → Tendsto (fun n => F n ω - F n ω') atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |F n ω - (P[F n | MeasurableSpace.comap S inferInstance]) ω| ∂P) atTop (𝓝 0) := by
  set κ := condDistrib id S P with hκ
  have hj : (P.map S) ⊗ₘ κ = P.map fun ω => (S ω, ω) := compProd_map_condDistrib hS.aemeasurable aemeasurable_id
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (Classical.arbitrary Ω))
  have hm : Measurable fun ω => (S ω, ω) := hS.prodMk measurable_id
  -- the resampled point has the same observation and is good
  have h1 : ∀ᵐ ω ∂P, ∀ᵐ ω' ∂κ (S ω), S ω' = S ω ∧ ω' ∈ G := by
    have hdiag : MeasurableSet {z : E × Ω | S z.2 = z.1} :=
      measurableSet_eq_fun (hS.comp measurable_snd) measurable_fst
    have h2 : ∀ᵐ z ∂(P.map S) ⊗ₘ κ, S z.2 = z.1 := by
      rw [hj]; exact (ae_map_iff hm.aemeasurable hdiag).2 (.of_forall fun ω => rfl)
    have hN : MeasurableSet {z : E × Ω | z.2 ∈ (toMeasurable P Gᶜ)ᶜ} :=
      ((measurableSet_toMeasurable _ _).compl).preimage measurable_snd
    have h3 : ∀ᵐ z ∂(P.map S) ⊗ₘ κ, z.2 ∈ (toMeasurable P Gᶜ)ᶜ := by
      rw [hj]
      refine (ae_map_iff hm.aemeasurable hN).2 ?_
      show ∀ᵐ ω ∂P, ω ∈ (toMeasurable P Gᶜ)ᶜ
      rw [ae_iff]
      simp only [mem_compl_iff, not_not, Set.ofPred_mem_eq, measure_toMeasurable]
      exact ae_iff.1 hG
    have h4 := ae_of_ae_map hS.aemeasurable (Measure.ae_ae_of_ae_compProd (h2.and h3))
    filter_upwards [h4] with ω h5
    filter_upwards [h5] with ω' h6
    refine ⟨h6.1, ?_⟩
    by_contra hn
    exact h6.2 (subset_toMeasurable _ _ hn)
  set A : ℕ → Ω → ℝ := fun n ω => ∫ ω', |F n ω - F n ω'| ∂κ (S ω) with hA
  have hAm : ∀ n, StronglyMeasurable (A n) := fun n => by
    have h2 : StronglyMeasurable fun z : Ω × Ω => |F n z.1 - F n z.2| :=
      (((hF n).comp measurable_fst).sub ((hF n).comp measurable_snd)).abs.stronglyMeasurable
    exact h2.integral_kernel_prod_right' (κ := κ.comap S hS)
  have hdiff : ∀ n ω ω', |F n ω - F n ω'| ≤ 2 * C := fun n ω ω' => by
    have := (abs_sub (F n ω) (F n ω')).trans (add_le_add (hC n ω) (hC n ω')); linarith
  have hAb : ∀ n ω, ‖A n ω‖ ≤ 2 * C := fun n ω => by
    refine (norm_integral_le_of_norm_le_const (C := 2 * C) (.of_forall fun ω' => ?_)).trans (by simp)
    rw [Real.norm_eq_abs, abs_abs]; exact hdiff n ω ω'
  have hA0 : Tendsto (fun n => ∫ ω, A n ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * C) (fun n => (hAm n).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall (hAb n)) ?_
    filter_upwards [h1, hG] with ω h2 h3
    rw [← integral_zero Ω ℝ (μ := κ (S ω))]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * C)
      (fun n => ((measurable_const.sub (hF n)).abs).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun ω' => by rw [Real.norm_eq_abs, abs_abs]; exact hdiff n ω ω') ?_
    filter_upwards [h2] with ω' h4
    simpa using (h ω h3 ω' h4.2 h4.1.symm).abs
  refine squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n => ?_) hA0
  have hFi : Integrable (F n) P := Integrable.of_bound (hF n).aestronglyMeasurable C (.of_forall (hC n))
  refine integral_mono_ae (hFi.sub integrable_condExp).abs
    (Integrable.of_bound (hAm n).aestronglyMeasurable _ (.of_forall (hAb n))) ?_
  filter_upwards [condExp_ae_eq_integral_condDistrib_id hS hFi] with ω h2
  show |F n ω - _| ≤ A n ω
  have h3 : Integrable (F n) (κ (S ω)) := Integrable.of_bound (hF n).aestronglyMeasurable C (.of_forall (hC n))
  rw [h2]
  have h4 : F n ω - ∫ y, F n y ∂κ (S ω) = ∫ y, (F n ω - F n y) ∂κ (S ω) := by
    rw [integral_sub (integrable_const _) h3]; simp
  rw [h4]
  exact abs_integral_le_integral_abs

/-- **Asymptotic independence.** -/
theorem mixing {S : ℕ → Ω → E} (hS : ∀ j, Measurable (S j))
    (hanti : Antitone fun j => MeasurableSpace.comap (S j) inferInstance)
    (h01 : ∀ A : Set Ω, (∀ j, MeasurableSet[MeasurableSpace.comap (S j) inferInstance] A) → P A = 0 ∨ P A = 1)
    {F : ℕ → Ω → ℝ} (hF : ∀ n, Measurable (F n)) {C : ℝ}
    (hC : ∀ n ω, |F n ω| ≤ C) {G : Set Ω} (hG : ∀ᵐ ω ∂P, ω ∈ G)
    (h : ∀ j, ∀ ω ∈ G, ∀ ω' ∈ G, S j ω = S j ω' → Tendsto (fun n => F n ω - F n ω') atTop (𝓝 0))
    {g : Ω → ℝ} (hg : Measurable g) {D : ℝ} (hD : ∀ ω, |g ω| ≤ D) :
    Tendsto (fun n => ∫ ω, g ω * F n ω ∂P - (∫ ω, g ω ∂P) * ∫ ω, F n ω ∂P) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (Classical.arbitrary Ω))
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD (Classical.arbitrary Ω))
  set 𝒢 : ℕ → MeasurableSpace Ω := fun j => MeasurableSpace.comap (S j) inferInstance with h𝒢
  have hle : ∀ j, 𝒢 j ≤ (inferInstance : MeasurableSpace Ω) := fun j => (hS j).comap_le
  have hgi : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable D (.of_forall hD)
  have hFi : ∀ n, Integrable (F n) P := fun n =>
    Integrable.of_bound (hF n).aestronglyMeasurable C (.of_forall (hC n))
  set m : ℝ := ∫ ω, g ω ∂P with hmd
  set g₀ : Ω → ℝ := fun ω => g ω - m with hg₀
  have hm : |m| ≤ D := by
    have h1 := norm_integral_le_of_norm_le_const (μ := P) (f := g) (C := D)
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hD ω)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at h1
  have hg₀b : ∀ ω, |g₀ ω| ≤ 2 * D := fun ω => by
    have := (abs_sub (g ω) m).trans (add_le_add (hD ω) hm); linarith
  have hg₀i : Integrable g₀ P := hgi.sub (integrable_const _)
  have hle2 : ∀ (j n : ℕ), |∫ ω, g ω * F n ω ∂P - m * ∫ ω, F n ω ∂P| ≤
      2 * D * ∫ ω, |F n ω - (P[F n | 𝒢 j]) ω| ∂P + C * ∫ ω, |(P[g | 𝒢 j]) ω - m| ∂P := by
    intro j n
    set Φ := P[F n | 𝒢 j] with hΦ
    have hΦb : ∀ᵐ ω ∂P, |Φ ω| ≤ C := by
      exact ae_bdd_abs_condExp_of_ae_bdd_abs (m := 𝒢 j) (R := C) (f := F n) (μ := P) (.of_forall (hC n))
    have hΦi : Integrable Φ P := integrable_condExp
    have i1 : Integrable (fun ω => g₀ ω * F n ω) P :=
      (hFi n).bdd_mul (c := 2 * D) hg₀i.aestronglyMeasurable (.of_forall hg₀b)
    have i2 : Integrable (fun ω => g₀ ω * Φ ω) P :=
      hΦi.bdd_mul (c := 2 * D) hg₀i.aestronglyMeasurable (.of_forall hg₀b)
    have e1 : ∫ ω, g ω * F n ω ∂P - m * ∫ ω, F n ω ∂P = ∫ ω, g₀ ω * F n ω ∂P := by
      rw [← integral_const_mul, ← integral_sub ((hFi n).bdd_mul (c := D) hg.aestronglyMeasurable (.of_forall hD))
        ((hFi n).const_mul _)]
      exact integral_congr_ae (.of_forall fun ω => by simp only [hg₀]; ring)
    have e2 : ∫ ω, g₀ ω * Φ ω ∂P = ∫ ω, ((P[g | 𝒢 j]) ω - m) * Φ ω ∂P := by
      have h1 : P[fun ω => Φ ω * g₀ ω | 𝒢 j] =ᵐ[P] fun ω => Φ ω * (P[g₀ | 𝒢 j]) ω :=
        condExp_stronglyMeasurable_mul_of_bound (hle j) stronglyMeasurable_condExp hg₀i C hΦb
      have h2 : P[g₀ | 𝒢 j] =ᵐ[P] fun ω => (P[g | 𝒢 j]) ω - m := by
        have := condExp_sub hgi (integrable_const m) (𝒢 j) (μ := P)
        rw [condExp_const (hle j)] at this
        exact this
      calc ∫ ω, g₀ ω * Φ ω ∂P = ∫ ω, Φ ω * g₀ ω ∂P := by simp only [mul_comm]
        _ = ∫ ω, (P[fun ω => Φ ω * g₀ ω | 𝒢 j]) ω ∂P := (integral_condExp (hle j)).symm
        _ = ∫ ω, ((P[g | 𝒢 j]) ω - m) * Φ ω ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [h1, h2] with ω h3 h4
          rw [h3, h4, mul_comm]
    have b1 : |∫ ω, g₀ ω * (F n ω - Φ ω) ∂P| ≤ 2 * D * ∫ ω, |F n ω - Φ ω| ∂P := by
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
        (((hFi n).sub hΦi).abs.const_mul _) (.of_forall fun ω => ?_))
      show |g₀ ω * (F n ω - Φ ω)| ≤ 2 * D * |F n ω - Φ ω|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hg₀b ω) (abs_nonneg _)
    have b2 : |∫ ω, ((P[g | 𝒢 j]) ω - m) * Φ ω ∂P| ≤ C * ∫ ω, |(P[g | 𝒢 j]) ω - m| ∂P := by
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
        ((integrable_condExp.sub (integrable_const _)).abs.const_mul _) ?_)
      filter_upwards [hΦb] with ω h1
      show |_ * Φ ω| ≤ _
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have e3 : ∫ ω, g₀ ω * F n ω ∂P = ∫ ω, g₀ ω * (F n ω - Φ ω) ∂P + ∫ ω, g₀ ω * Φ ω ∂P := by
      have i3 : Integrable (fun ω => g₀ ω * (F n ω - Φ ω)) P :=
        (i1.sub i2).congr (.of_forall fun ω => by simp only [Pi.sub_apply]; ring)
      rw [← integral_add i3 i2]
      exact integral_congr_ae (.of_forall fun ω => by ring)
    rw [e1, e3, e2]
    exact (abs_add_le _ _).trans (add_le_add b1 b2)
  have hlev := N8_2Fin.levy_down (P := P) hle hanti hg hD h01
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := (hlev.eventually (gt_mem_nhds (show 0 < ε / (2 * (C + 1)) by positivity))).exists
  have hr := resample (P := P) (hS j) hF hC hG (h j)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds (show 0 < ε / (4 * (D + 1)) by positivity)))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  refine (hle2 j n).trans_lt ?_
  have h1 := hN n hn.le
  have a1 : 2 * D * ∫ ω, |F n ω - (P[F n | 𝒢 j]) ω| ∂P ≤ 2 * D * (ε / (4 * (D + 1))) :=
    mul_le_mul_of_nonneg_left h1.le (by positivity)
  have a2 : C * ∫ ω, |(P[g | 𝒢 j]) ω - m| ∂P ≤ C * (ε / (2 * (C + 1))) :=
    mul_le_mul_of_nonneg_left hj.le hC0
  have a3 : 2 * D * (ε / (4 * (D + 1))) < ε / 2 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have a4 : C * (ε / (2 * (C + 1))) < ε / 2 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  linarith

end IGBlueprint.Lib.N9_4Fin
