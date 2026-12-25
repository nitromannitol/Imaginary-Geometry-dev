import MoT.S06O3A
import MoT.S03A1B

/-!
# P2, part C: the area to the left of the cut as a Borel function of the field there
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P2

open Anc6 QuantumZipper

/-! ## The mass as a Borel function of the field -/

theorem measurable_dens' (γ : ℝ) (U : Window) : Measurable fun q : (Fld U × ℂ) × ℝ => areaDens γ q.1.1 q.2 q.1.2 := by
  have h0 : Measurable fun p : (ℝ × ℂ) × Fld U => areaDens γ p.2 p.1.1 p.1.2 := S03A1A.measurable_molDens S03A1A.isMoll_bulkBump γ U
  generalize (areaDens γ : Fld U → ℝ → ℂ → ℝ) = F at h0 ⊢
  exact h0.comp ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_fst))

theorem measurable_dens (γ : ℝ) (U : Window) (n : ℕ) :
    Measurable fun p : Fld U × ℂ => ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), areaDens γ p.1 s p.2) := by
  have h1 := measurable_dens' γ U
  generalize (areaDens γ : Fld U → ℝ → ℂ → ℝ) = F at h1 ⊢
  have h2 : (fun p : Fld U × ℂ => ∫ s in (n : ℝ)..(2 * n : ℝ), F p.1 s p.2) =
      fun p : Fld U × ℂ => ∫ s in Ioc (n : ℝ) (2 * n : ℝ), F p.1 s p.2 := funext fun p =>
    intervalIntegral.integral_of_le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have h3 : StronglyMeasurable fun q : (Fld U × ℂ) × ℝ => F q.1.1 q.2 q.1.2 := h1.stronglyMeasurable
  have h4 := (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (n : ℝ) (2 * n : ℝ))) h3).measurable
  rw [← h2] at h4
  exact ENNReal.measurable_ofReal.comp (h4.const_mul _)

theorem measurable_test (γ : ℝ) (U : Window) (j : ℕ) {f : ℂ → ℝ} (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) :
    Measurable fun g : Fld U => ∫ z, f z ∂areaSeq γ g j := by
  have h5 := measurable_dens γ U (2 ^ j)
  unfold areaSeq areaApp
  generalize (areaDens γ : Fld U → ℝ → ℂ → ℝ) = F at h5 ⊢
  have h1 : (fun g : Fld U => ∫ z, f z ∂(volume.restrict (points U)).withDensity fun z =>
      ENNReal.ofReal (((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), F g s z)) = fun g : Fld U => (∫⁻ z in points U,
      ENNReal.ofReal (((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), F g s z) * ENNReal.ofReal (f z)).toReal := by
    funext g
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hf.aestronglyMeasurable]
    have h2 : Measurable fun z : ℂ => ENNReal.ofReal (((2 ^ j : ℕ) : ℝ)⁻¹ *
        ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), F g s z) := h5.comp measurable_prodMk_left
    have h3 : Measurable fun z : ℂ => ENNReal.ofReal (f z) := ENNReal.measurable_ofReal.comp hf.measurable
    exact congrArg ENNReal.toReal (lintegral_withDensity_eq_lintegral_mul _ h2 h3)
  rw [h1]
  exact (Measurable.lintegral_prod_right' (ν := volume.restrict (points U))
    (h5.mul (ENNReal.measurable_ofReal.comp (hf.measurable.comp measurable_snd)))).ennreal_toReal

theorem exists_mass (γ : ℝ) (U : Window) : ∃ A : Fld U → ℝ≥0∞, Measurable A ∧
    ∀ g, IsVagueLimitOn (points U) (areaSeq γ g) (qArea γ g) → A g = qArea γ g univ := by
  have hU : IsOpen (points U) := U.isOpen
  obtain ⟨K, hK1, hK2, hK3⟩ : ∃ K : ℕ → Set ℂ, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ points U) ∧ ⋃ n, K n = points U ∧ Monotone K := by
    obtain ⟨F, hF1, hF2, hF3, hF4⟩ := hU.exists_iUnion_isClosed
    exact ⟨fun n => F n ∩ Metric.closedBall 0 n, fun n => (isCompact_closedBall _ _).inter_left (hF1 n),
      fun n => inter_subset_left.trans (hF2 n), by
        refine subset_antisymm (iUnion_subset fun n => inter_subset_left.trans (hF2 n)) fun z hz => ?_
        rw [← hF3] at hz
        obtain ⟨n, hn⟩ := mem_iUnion.1 hz
        obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
        exact mem_iUnion.2 ⟨max n m, hF4 (le_max_left _ _) hn, by
          rw [mem_closedBall_zero_iff]; exact hm.trans (by exact_mod_cast le_max_right n m)⟩,
      fun a b hab => inter_subset_inter (hF4 hab) (Metric.closedBall_subset_closedBall (by exact_mod_cast hab))⟩
  have hf : ∀ n, ∃ f : ℂ → ℝ, Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ points U ∧ (∀ z ∈ K n, f z = 1) ∧
      ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun n => by
    obtain ⟨f, h1, h2, h3, h4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen (hK1 n) hU (hK2 n)
    exact ⟨f, f.continuous, h2, h3, fun z hz => h1 hz, h4⟩
  choose f f1 f2 f3 f4 f5 using hf
  refine ⟨fun g => ⨆ n, limsup (fun j => ENNReal.ofReal (∫ z, f n z ∂areaSeq γ g j)) atTop,
    Measurable.iSup fun n => Measurable.limsup fun j => ENNReal.measurable_ofReal.comp
      (measurable_test γ U j (f1 n) fun z => (f5 n z).1), fun g hg => ?_⟩
  have e : ∀ n, limsup (fun j => ENNReal.ofReal (∫ z, f n z ∂areaSeq γ g j)) atTop = ∫⁻ z, ENNReal.ofReal (f n z) ∂qArea γ g := fun n => by
    have h := (ENNReal.continuous_ofReal.tendsto _).comp (hg.2.2 (f n) (f1 n) (f2 n) (f3 n))
    refine h.limsup_eq.trans ?_
    exact ofReal_integral_eq_lintegral_ofReal
      (VagueOpen.integrable_of_testFun (f1 n) (f2 n) (hg.2.1 _ (f2 n) (f3 n))) (Eventually.of_forall fun z => (f5 n z).1)
  simp only [e]
  refine le_antisymm (iSup_le fun n => ?_) ?_
  · calc _ ≤ ∫⁻ _, 1 ∂qArea γ g := lintegral_mono fun z => ENNReal.ofReal_le_one.2 (f5 n z).2
      _ = _ := lintegral_one
  · have h1 : qArea γ g univ = qArea γ g (points U) := by
      refine le_antisymm ?_ (measure_mono (subset_univ _))
      calc _ ≤ qArea γ g (points U) + qArea γ g (points U)ᶜ := by rw [← union_compl_self (points U)]; exact measure_union_le _ _
        _ = _ := by rw [hg.1, add_zero]
    rw [h1, ← hK3.1, hK3.2.measure_iUnion]
    refine iSup_mono fun n => ?_
    calc _ = ∫⁻ z, (K n).indicator 1 z ∂qArea γ g := (lintegral_indicator_one (hK1 n).measurableSet).symm
      _ ≤ _ := lintegral_mono fun z => by
        by_cases hz : z ∈ K n
        · simp [hz, f4 n z hz]
        · simp [hz]

theorem exists_leftMass (γ : ℝ) : ∃ A : Fld leftStrip → ℝ≥0∞, Measurable A ∧
    ∀ h : Fld quantumStrip, IsVagueLimitOn (points quantumStrip) (areaSeq γ h) (qArea γ h) →
      A (restrictField leftStrip h) = qArea γ h {z | z.re < 0} := by
  obtain ⟨A, h1, h2⟩ := exists_mass γ leftStrip
  refine ⟨A, h1, fun h hh => ?_⟩
  obtain ⟨h3, h4⟩ := S03A1B.area_window S06O3.left_le hh
  rw [h2 _ h3, h4, Measure.restrict_apply_univ, S06O3.points_left]
  refine le_antisymm (measure_mono fun z hz => hz.2) ?_
  calc _ ≤ qArea γ h ({z | z ∈ stripArea ∧ z.re < 0} ∪ (points quantumStrip)ᶜ) := measure_mono fun z hz => by
        by_cases h5 : z ∈ points quantumStrip
        · exact Or.inl ⟨S06O2.points_strip ▸ h5, hz⟩
        · exact Or.inr h5
    _ ≤ _ := (measure_union_le _ _).trans (by rw [hh.1, add_zero])

end MoT.S06P2
