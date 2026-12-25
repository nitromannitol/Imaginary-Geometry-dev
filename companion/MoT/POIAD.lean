import MoT.POIAC

/-!
# Uniqueness of the law, independence of restrictions, tilt, finiteness
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.POIA

variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] {N : Ω → Measure S} {M : Measure S} {P : Measure Ω}

theorem measurable_nexp_int {f : S → ℝ≥0∞} (hf : Measurable f) : Measurable fun n : Measure S => nexp (∫⁻ x, f x ∂n) :=
  measurable_nexp.comp (Measure.measurable_lintegral hf)

/-- Uniqueness of the law. -/
theorem uniq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {N' : Ω' → Measure S} [SigmaFinite M] (h : IsPoisson N M P)
    (h' : IsPoisson N' M P') (hN : AEMeasurable N P) (hN' : AEMeasurable N' P') : IdentDistrib N N' P P' := by
  have := prob h
  have := prob h'
  refine ⟨hN, hN', ?_⟩
  have : IsFiniteMeasure (P.map N) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (P'.map N') := Measure.isFiniteMeasure_map _ _
  refine ext_measure fun f hf => ?_
  rw [lintegral_map' (measurable_nexp_int hf).aemeasurable hN, lintegral_map' (measurable_nexp_int hf).aemeasurable hN', lap h hf, lap h' hf]

theorem measurable_restr {A : Set S} (hA : MeasurableSet A) : Measurable fun n : Measure S => n.restrict A := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [Measure.restrict_apply hB]
  exact Measure.measurable_coe (hB.inter hA)

/-- `∑_i ν|_{A_i}(f_i) = ν(∑_i f_i 1_{A_i})`. -/
theorem sum_restr {ι : Type*} [Fintype ι] {A : ι → Set S} (hA : ∀ i, MeasurableSet (A i)) {f : ι → S → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (ν : Measure S) :
    ∑ i, ∫⁻ x, f i x ∂ν.restrict (A i) = ∫⁻ x, ∑ i, (A i).indicator (f i) x ∂ν := by
  rw [lintegral_finsetSum _ fun i _ => (hf i).indicator (hA i)]
  exact Finset.sum_congr rfl fun i _ => (lintegral_indicator (hA i) _).symm

/-- Restrictions to finitely many disjoint sets are independent. -/
theorem indep_restr_fintype [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {ι : Type*} [Fintype ι] {A : ι → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    iIndepFun (fun i ω => (N ω).restrict (A i)) P := by
  have := prob h
  have hm : ∀ i, AEMeasurable (fun ω => (N ω).restrict (A i)) P := fun i => (measurable_restr (hA i)).comp_aemeasurable hN
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  have hp : ∀ i, IsProbabilityMeasure (P.map fun ω => (N ω).restrict (A i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hm i)).2 inferInstance
  have : IsFiniteMeasure (P.map fun ω i => (N ω).restrict (A i)) := Measure.isFiniteMeasure_map _ _
  refine ext_measure_pi fun f hf => ?_
  have hg : Measurable fun n : ι → Measure S => nexp (∑ i, ∫⁻ x, f i x ∂n i) :=
    measurable_nexp.comp (Finset.measurable_fun_sum _ fun i _ => (Measure.measurable_lintegral (hf i)).comp (measurable_pi_apply i))
  rw [lintegral_map' hg.aemeasurable (aemeasurable_pi_iff.2 hm)]
  simp_rw [sum_restr hA hf]
  rw [lap h (Finset.measurable_fun_sum _ fun i _ => (hf i).indicator (hA i))]
  have h1 : ∀ x, 1 - nexp (∑ i, (A i).indicator (f i) x) = ∑ i, (A i).indicator (fun x => 1 - nexp (f i x)) x := by
    intro x
    by_cases hx : ∃ j, x ∈ A j
    · obtain ⟨j, hj⟩ := hx
      have h0 : ∀ i, i ≠ j → x ∉ A i := fun i hi hxi => Set.disjoint_left.1 (hd hi) hxi hj
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [h0 i hi]) (by simp),
        Finset.sum_eq_single j (fun i _ hi => by simp [h0 i hi]) (by simp)]
      simp [hj]
    · push Not at hx
      simp [hx]
  simp_rw [h1, nexp_sum]
  rw [lintegral_pi_prod _ fun i => measurable_nexp_int (hf i),
    ← sum_restr hA (f := fun i x => 1 - nexp (f i x)) (fun i => measurable_const.sub (measurable_nexp.comp (hf i))) M, nexp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_map' (measurable_nexp_int (hf i)).aemeasurable (hm i), lap (restr h (hA i)) (hf i)]

/-- Restrictions to disjoint sets are independent. -/
theorem indep_restr [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {ι : Type*} {A : ι → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    iIndepFun (fun i ω => (N ω).restrict (A i)) P := by
  rw [iIndepFun_iff_finset]
  intro s
  exact indep_restr_fintype h hN (fun i : s => hA i) fun i j hij => hd (Subtype.val_injective.ne hij)

/-- Tilt. -/
theorem tilt [SigmaFinite M] (h : IsPoisson N M P) {f : S → ℝ≥0∞} (hf : Measurable f)
    (hM : ∫⁻ x, (1 - nexp (f x)) ∂M ≠ ⊤) :
    IsPoisson N (M.withDensity fun x => nexp (f x))
      ((∫⁻ ω, nexp (∫⁻ x, f x ∂N ω) ∂P)⁻¹ • P.withDensity fun ω => nexp (∫⁻ x, f x ∂N ω)) := by
  have := prob h
  have hd : AEMeasurable (fun ω => nexp (∫⁻ x, f x ∂N ω)) P := measurable_nexp.comp_aemeasurable (aemeasurable_int h hf)
  have hdf : Measurable fun x => nexp (f x) := measurable_nexp.comp hf
  have hac : ((∫⁻ ω, nexp (∫⁻ x, f x ∂N ω) ∂P)⁻¹ • P.withDensity fun ω => nexp (∫⁻ x, f x ∂N ω)) ≪ P :=
    (withDensity_absolutelyContinuous _ _).smul_left _
  refine of_lap (fun A hA _ => ?_) fun g hg => ?_
  · have h1 := aemeasurable_int h (measurable_one.indicator hA)
    simp only [lintegral_indicator_one hA] at h1
    exact h1.mono_ac hac
  · have hdg : Measurable fun x => nexp (g x) := measurable_nexp.comp hg
    have hd' : AEMeasurable (fun ω => nexp (∫⁻ x, g x ∂N ω)) P := measurable_nexp.comp_aemeasurable (aemeasurable_int h hg)
    rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul₀ hd hd', smul_eq_mul, lap h hf]
    have h1 : ∀ ω, ((fun ω => nexp (∫⁻ x, f x ∂N ω)) * fun ω => nexp (∫⁻ x, g x ∂N ω)) ω = nexp (∫⁻ x, (f x + g x) ∂N ω) := by
      intro ω
      rw [lintegral_add_left hf, nexp_add]
      rfl
    simp_rw [h1]
    rw [lap h (f := fun x => f x + g x) (hf.add hg), lintegral_withDensity_eq_lintegral_mul _ hdf (g := fun x => 1 - nexp (g x)) (measurable_const.sub hdg)]
    have h2 : ∫⁻ x, (1 - nexp (f x + g x)) ∂M =
        ∫⁻ x, (1 - nexp (f x)) ∂M + ∫⁻ x, ((fun x => nexp (f x)) * fun x => 1 - nexp (g x)) x ∂M := by
      rw [← lintegral_add_left (f := fun x => 1 - nexp (f x)) (measurable_const.sub hdf)]
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply]
      rw [nexp_add, ENNReal.mul_sub fun _ _ => nexp_ne_top _, mul_one]
      exact (tsub_add_tsub_cancel (nexp_le_one _) (mul_le_of_le_one_right' (nexp_le_one _))).symm
    rw [h2, nexp_add, ← mul_assoc, ENNReal.inv_mul_cancel (fun h0 => hM (nexp_eq_zero.1 h0)) (nexp_ne_top _), one_mul]

/-- Void probability. -/
theorem void_aux [SigmaFinite M] (h : IsPoisson N M P) {A : Set S} (hA : MeasurableSet A) : P {ω | N ω A = 0} = nexp (M A) := by
  have h1 := lap h (f := A.indicator fun _ => ⊤) (measurable_const.indicator hA)
  have h2 : ∀ x, 1 - nexp (A.indicator (fun _ => ⊤) x) = A.indicator 1 x := by
    intro x
    by_cases hx : x ∈ A <;> simp [hx]
  have hm : AEMeasurable (fun ω => N ω A) P := by
    simpa only [lintegral_indicator_one hA] using aemeasurable_int h (measurable_one.indicator hA)
  simp_rw [h2, lintegral_indicator_one hA, lintegral_indicator_const hA] at h1
  rw [← h1]
  have h3 : ∀ ω, nexp (⊤ * N ω A) = {ω | N ω A = 0}.indicator 1 ω := by
    intro ω
    by_cases hω : N ω A = 0
    · simp [hω]
    · simp [hω, ENNReal.top_mul hω]
  simp_rw [h3]
  exact (lintegral_indicator_one₀ (hm.nullMeasurable (measurableSet_singleton 0))).symm

/-- Counts are natural numbers. -/
theorem natCast_aux (h : IsPoisson N M P) {A : Set S} (hA : MeasurableSet A) (hM : M A ≠ ⊤) : ∀ᵐ ω ∂P, ∃ k : ℕ, N ω A = k := by
  have h1 := h.law A hA hM
  have hr : MeasurableSet (range fun k : ℕ => (k : ℝ≥0∞)) := (countable_range _).measurableSet
  have h2 : ∀ᵐ x ∂poiE (M A).toNNReal, x ∈ range fun k : ℕ => (k : ℝ≥0∞) :=
    (ae_map_iff measurable_from_nat.aemeasurable hr).2 (.of_forall fun k => ⟨k, rfl⟩)
  have h3 : ∀ᵐ x ∂P.map (fun ω => N ω A), x ∈ range fun k : ℕ => (k : ℝ≥0∞) := by
    rw [h1.map_eq]
    exact h2
  filter_upwards [ae_of_ae_map h1.aemeasurable h3] with ω ⟨k, hk⟩
  exact ⟨k, hk.symm⟩

/-- `N(f) < ∞` if `M(1-e^{-f}) < ∞`. -/
theorem finite_aux [SigmaFinite M] (h : IsPoisson N M P) {f : S → ℝ≥0∞} (hf : Measurable f) (hf' : ∀ x, f x ≠ ⊤)
    (hM : ∫⁻ x, (1 - nexp (f x)) ∂M ≠ ⊤) : ∀ᵐ ω ∂P, ∫⁻ x, f x ∂N ω < ⊤ := by
  have := prob h
  let a : ℕ → ℝ≥0∞ := fun n => ((n : ℝ≥0∞) + 1)⁻¹
  have ha : Tendsto a atTop (𝓝 0) := by
    have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp [a]
  have ha1 : ∀ n, a n ≤ 1 := fun n => ENNReal.inv_le_one.2 le_add_self
  have hap : ∀ n, a n ≠ 0 := fun n => ENNReal.inv_ne_zero.2 (by finiteness)
  -- the right side tends to one
  have hR : Tendsto (fun n => ∫⁻ x, (1 - nexp (a n * f x)) ∂M) atTop (𝓝 (∫⁻ x, 0 ∂M)) := by
    refine tendsto_lintegral_of_dominated_convergence _ (fun n => measurable_const.sub (measurable_nexp.comp (hf.const_mul _)))
      (fun n => .of_forall fun x => tsub_le_tsub_left (nexp_antitone (mul_le_of_le_one_left' (ha1 n))) 1) hM (.of_forall fun x => ?_)
    have h1 : Tendsto (fun n => a n * f x) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const ha (.inr (hf' x))
    have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) ((continuous_nexp.tendsto _).comp h1) (.inl ENNReal.one_ne_top)
    simpa using h2
  have hle : ∀ n, ∫⁻ ω, nexp (∫⁻ x, a n * f x ∂N ω) ∂P ≤ P {ω | ∫⁻ x, f x ∂N ω < ⊤} := by
    intro n
    have hs : NullMeasurableSet {ω | ∫⁻ x, f x ∂N ω < ⊤} P := (aemeasurable_int h hf).nullMeasurable measurableSet_Iio
    rw [← lintegral_indicator_one₀ hs]
    refine lintegral_mono fun ω => ?_
    rw [lintegral_const_mul _ hf]
    by_cases hω : ∫⁻ x, f x ∂N ω < ⊤
    · simp [hω, nexp_le_one]
    · simp [not_lt_top_iff.1 hω, ENNReal.mul_top (hap n)]
  have h1 : (1 : ℝ≥0∞) ≤ P {ω | ∫⁻ x, f x ∂N ω < ⊤} := by
    have h2 := (continuous_nexp.tendsto _).comp hR
    simp only [lintegral_zero, nexp_zero] at h2
    refine le_of_tendsto h2 (.of_forall fun n => ?_)
    simp only [Function.comp]
    rw [← lap h (hf.const_mul (a n))]
    exact hle n
  exact (prob_compl_eq_zero_iff₀ ((aemeasurable_int h hf).nullMeasurable measurableSet_Iio)).2 (le_antisymm prob_le_one h1)

end MoT.POIA
