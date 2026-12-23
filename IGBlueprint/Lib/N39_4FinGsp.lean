import IGBlueprint.Lib.N39_4FinGau
import IGBlueprint.Lib.N39_3FinIso

/-!
# Node 39.4: the total energy of a Gaussian family

`tail_tot`: `N` sequences of vectors `v j i` of the energy space, which together form a bounded operator with a bounded sum of square norms.
The sum of the squares of the variables exceeds `l` with probability at most `exp (2 t S - t l)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_3Fin

variable {U : Window}

theorem iso_sum (hA : ZBAdmissible U) (hne : (points U).Nonempty) {m : ℕ} (c : Fin m → ℝ) (v : Fin m → EH U) :
    ∀ᵐ T ∂gffLaw U 0, Iso hA hne (∑ a, c a • v a) T = ∑ a, c a * Iso hA hne (v a) T := by
  rw [map_sum]
  have h1 : ∀ᵐ T ∂gffLaw U 0, ∀ a, Iso hA hne (c a • v a) T = c a * Iso hA hne (v a) T := ae_all_iff.2 fun a => by
    rw [map_smul]; exact Lp.coeFn_smul (c a) (Iso hA hne (v a))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun a => Iso hA hne (c a • v a), h1] with T h2 h3
  rw [h2, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => h3 a

/-- Finitely many variables. -/
theorem gsp_fin (hA : ZBAdmissible U) (hne : (points U).Nonempty) {m : ℕ} (v : Fin m → EH U) {C₀ S t : ℝ} (ht : 0 ≤ t)
    (h1 : ∀ c : Fin m → ℝ, ‖∑ a, c a • v a‖ ^ 2 ≤ C₀ * ∑ a, c a ^ 2) (h2 : ∑ a, ‖v a‖ ^ 2 ≤ S) (htC : 4 * (t * C₀) ≤ 1) :
    ∫⁻ T, ENNReal.ofReal (Real.exp (t * ∑ a, Iso hA hne (v a) T ^ 2)) ∂gffLaw U 0 ≤ ENNReal.ofReal (Real.exp (2 * t * S)) := by
  have := prob_zero hA
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EH U :=
    { toFun := fun u => ∑ a, u a • v a
      map_add' := fun u w => by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hLs : ∀ i, L (EuclideanSpace.single i 1) = v i := fun i => by
    change ∑ a, (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin m)) a • v a = v i
    simp
  let Y : Fld U → EuclideanSpace ℝ (Fin m) := fun T => WithLp.toLp 2 fun a => Iso hA hne (v a) T
  have hY : AEMeasurable Y (gffLaw U 0) :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun a => (Lp.aestronglyMeasurable _).aemeasurable)
  have hP : IsProbabilityMeasure ((gffLaw U 0).map Y) := (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  have h3 := exp_law L ((gffLaw U 0).map Y) (fun u => by
    have hc : Continuous fun y : EuclideanSpace ℝ (Fin m) => cis ⟪u, y⟫ := cont_cis.comp (continuous_const.inner continuous_id)
    rw [integral_map hY hc.aestronglyMeasurable, ← iso_char hA hne]
    refine integral_congr_ae ?_
    filter_upwards [iso_sum hA hne u v] with T hT
    change _ = cis (Iso hA hne (∑ a, u a • v a) T)
    rw [hT, PiLp.inner_apply]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by simp [Y, mul_comm]) ht (C₀ := C₀) (fun u => by
      rw [EuclideanSpace.real_norm_sq_eq]; exact h1 u) htC
  rw [lintegral_map' (by fun_prop) hY] at h3
  simp only [hLs, EuclideanSpace.real_norm_sq_eq] at h3
  refine h3.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 (by positivity))))

theorem gsp_type (hA : ZBAdmissible U) (hne : (points U).Nonempty) {κ : Type} [Fintype κ] (v : κ → EH U) {C₀ S t : ℝ} (ht : 0 ≤ t)
    (h1 : ∀ c : κ → ℝ, ‖∑ a, c a • v a‖ ^ 2 ≤ C₀ * ∑ a, c a ^ 2) (h2 : ∑ a, ‖v a‖ ^ 2 ≤ S) (htC : 4 * (t * C₀) ≤ 1) :
    ∫⁻ T, ENNReal.ofReal (Real.exp (t * ∑ a, Iso hA hne (v a) T ^ 2)) ∂gffLaw U 0 ≤ ENNReal.ofReal (Real.exp (2 * t * S)) := by
  let e := (Fintype.equivFin κ).symm
  have h3 := gsp_fin hA hne (fun a => v (e a)) (C₀ := C₀) (S := S) ht (fun c => by
    have h4 := h1 fun a => c (e.symm a)
    rw [← e.sum_comp, ← e.sum_comp] at h4
    simpa only [Equiv.symm_apply_apply] using h4) (by rw [e.sum_comp (fun a => ‖v a‖ ^ 2)]; exact h2) htC
  refine (le_of_eq (lintegral_congr fun T => ?_)).trans h3
  rw [e.sum_comp fun a => Iso hA hne (v a) T ^ 2]

/-- **The tail of the total energy.** -/
theorem tail_tot (hA : ZBAdmissible U) (hne : (points U).Nonempty) {N : ℕ} {ι : Fin N → Type} [∀ j, Countable (ι j)] (v : ∀ j, ι j → EH U)
    {C₀ S t : ℝ} (ht : 0 < t) (h1 : ∀ (s : ∀ j, Finset (ι j)) (c : ∀ j, ι j → ℝ), ‖∑ j, ∑ i ∈ s j, c j i • v j i‖ ^ 2 ≤ C₀ * ∑ j, ∑ i ∈ s j, c j i ^ 2)
    (h2 : ∀ s : ∀ j, Finset (ι j), ∑ j, ∑ i ∈ s j, ‖v j i‖ ^ 2 ≤ S) (htC : 4 * (t * C₀) ≤ 1) (l : ℝ) :
    gffLaw U 0 {T | ENNReal.ofReal l < ∑ j, ∑' i, ENNReal.ofReal (Iso hA hne (v j i) T ^ 2)} ≤ ENNReal.ofReal (Real.exp (2 * t * S - t * l)) := by
  classical
  let E : (∀ j, Finset (ι j)) → Set (Fld U) := fun s => {T | ENNReal.ofReal l < ∑ j, ∑ i ∈ s j, ENNReal.ofReal (Iso hA hne (v j i) T ^ 2)}
  have hE : ∀ s, gffLaw U 0 (E s) ≤ ENNReal.ofReal (Real.exp (2 * t * S - t * l)) := by
    intro s
    have h3 : ∫⁻ T, ENNReal.ofReal (Real.exp (t * ∑ a : (Σ j, {i // i ∈ s j}), Iso hA hne (v a.1 a.2) T ^ 2)) ∂gffLaw U 0 ≤ ENNReal.ofReal (Real.exp (2 * t * S)) := by
      refine gsp_type hA hne (fun a : (Σ j, {i // i ∈ s j}) => v a.1 a.2) (C₀ := C₀) ht.le (fun c => ?_) ?_ htC
      · have h4 := h1 s fun j i => if h : i ∈ s j then c ⟨j, ⟨i, h⟩⟩ else 0
        rw [Fintype.sum_sigma, Fintype.sum_sigma]
        have e1 : ∀ j, ∑ i ∈ s j, (if h : i ∈ s j then c ⟨j, ⟨i, h⟩⟩ else 0) • v j i = ∑ i : {i // i ∈ s j}, c ⟨j, i⟩ • v j i := fun j => by
          rw [← Finset.sum_coe_sort]
          exact Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2]
        have e2 : ∀ j, ∑ i ∈ s j, (if h : i ∈ s j then c ⟨j, ⟨i, h⟩⟩ else 0) ^ 2 = ∑ i : {i // i ∈ s j}, c ⟨j, i⟩ ^ 2 := fun j => by
          rw [← Finset.sum_coe_sort]
          exact Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2]
        simp only [e1, e2] at h4
        exact h4
      · rw [Fintype.sum_sigma]
        refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans (h2 s)
        exact Finset.sum_coe_sort (s j) fun i => ‖v j i‖ ^ 2
    have h5 : ∀ T, ∑ a : (Σ j, {i // i ∈ s j}), Iso hA hne (v a.1 a.2) T ^ 2 = ∑ j, ∑ i ∈ s j, Iso hA hne (v j i) T ^ 2 := fun T => by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_coe_sort (s j) fun i => Iso hA hne (v j i) T ^ 2
    simp only [h5] at h3
    have h6 : AEMeasurable (fun T => ENNReal.ofReal (Real.exp (t * ∑ j, ∑ i ∈ s j, Iso hA hne (v j i) T ^ 2))) (gffLaw U 0) := by
      refine (Real.measurable_exp.comp_aemeasurable (AEMeasurable.const_mul ?_ t)).ennreal_ofReal
      exact Finset.aemeasurable_fun_sum _ fun j _ => Finset.aemeasurable_fun_sum _ fun i _ => (Lp.aestronglyMeasurable (Iso hA hne (v j i))).aemeasurable.pow_const 2
    have h7 : E s ⊆ {T | ENNReal.ofReal (Real.exp (t * l)) ≤ ENNReal.ofReal (Real.exp (t * ∑ j, ∑ i ∈ s j, Iso hA hne (v j i) T ^ 2))} := by
      intro T hT
      have h8 : ENNReal.ofReal l < ENNReal.ofReal (∑ j, ∑ i ∈ s j, Iso hA hne (v j i) T ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _]
        refine lt_of_lt_of_eq hT (Finset.sum_congr rfl fun j _ => ?_)
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ENNReal.ofReal_lt_ofReal_iff'.1 h8).1.le ht.le))
    have h9 := (mul_meas_ge_le_lintegral₀ h6 (ENNReal.ofReal (Real.exp (t * l)))).trans h3
    have h10 : ENNReal.ofReal (Real.exp (-(t * l))) * ENNReal.ofReal (Real.exp (t * l)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
    calc gffLaw U 0 (E s) ≤ _ := measure_mono h7
      _ = ENNReal.ofReal (Real.exp (-(t * l))) * (ENNReal.ofReal (Real.exp (t * l)) * gffLaw U 0 _) := by rw [← mul_assoc, h10, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(t * l))) * ENNReal.ofReal (Real.exp (2 * t * S)) := mul_le_mul_right h9 _
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  have hmono : Monotone E := by
    intro s s' hss T hT
    change ENNReal.ofReal l < ∑ j, ∑ i ∈ s' j, ENNReal.ofReal (Iso hA hne (v j i) T ^ 2)
    exact lt_of_lt_of_le hT (Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset (hss j))
  have hsub : {T | ENNReal.ofReal l < ∑ j, ∑' i, ENNReal.ofReal (Iso hA hne (v j i) T ^ 2)} ⊆ ⋃ s, E s := by
    intro T hT
    have h3 : Tendsto (fun s : ∀ j, Finset (ι j) => ∑ j, ∑ i ∈ s j, ENNReal.ofReal (Iso hA hne (v j i) T ^ 2)) atTop
        (𝓝 (∑ j, ∑' i, ENNReal.ofReal (Iso hA hne (v j i) T ^ 2))) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      have h4 : Tendsto (fun s : ∀ j, Finset (ι j) => s j) atTop atTop := tendsto_atTop.2 fun a => by
        filter_upwards [eventually_ge_atTop (Function.update (fun _ => ∅) j a)] with s hs
        have := hs j
        rwa [Function.update_self] at this
      exact (ENNReal.summable (f := fun i => ENNReal.ofReal (Iso hA hne (v j i) T ^ 2))).hasSum.comp h4
    obtain ⟨s, hs⟩ := (h3.eventually_const_lt hT).exists
    exact mem_iUnion.2 ⟨s, hs⟩
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le hE

end IGBlueprint.Lib.N39_4Fin
