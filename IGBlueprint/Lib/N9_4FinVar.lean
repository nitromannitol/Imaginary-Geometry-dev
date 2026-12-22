import IGBlueprint.Lib.N9_4FinMix2
import IGBlueprint.Lib.N9_4FinJnt
import IGBlueprint.Lib.N9_4FinWk

/-!
# Node 9.4: limits of integrals along varying laws and varying functions

`given_int`, `joint_int`: conditional laws and integrals of bounded real functions. `var_lim`: bounded
functions which converge almost everywhere and laws which converge setwise. `prod_lim`: weak convergence of one
factor of a product.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint

section Given

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Ω] [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty Y]

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem int_of_lint {ν : Measure Y} [IsProbabilityMeasure ν] {f : Y → ℝ} (hf : AEMeasurable f ν) {C : ℝ}
    (hC : ∀ᵐ y ∂ν, |f y| ≤ C) : ∫ y, f y ∂ν = (∫⁻ y, ENNReal.ofReal (f y + C) ∂ν).toReal - C := by
  have hi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable C hC
  have h0 : 0 ≤ᵐ[ν] fun y => f y + C := hC.mono fun y hy => by
    show 0 ≤ f y + C; linarith [neg_abs_le (f y)]
  rw [← integral_eq_lintegral_of_nonneg_ae h0 (hf.add_const C).aestronglyMeasurable,
    integral_add hi (integrable_const _)]
  simp

/-- **Integrals of bounded functions under a conditional law.** -/
theorem given_int {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) {Λ : X × Y → ℝ} (hΛ : AEMeasurable (fun ω => Λ (F ω, G ω)) P) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, |Λ (F ω, G ω)| ≤ C) :
    AEMeasurable (fun ω => ∫ y, Λ (F ω, y) ∂K (F ω)) P ∧
      ∫ ω, ∫ y, Λ (F ω, y) ∂K (F ω) ∂P = ∫ ω, Λ (F ω, G ω) ∂P := by
  have h1 := N8_1Fin.given_lint h (Λ := fun z => ENNReal.ofReal (Λ z + C)) (hΛ.add_const C).ennreal_ofReal
  have h2 := N8_1Fin.given_ae h (p := fun z => |Λ z| ≤ C) hC
  have h3 : ∀ᵐ ω ∂P, IsProbabilityMeasure (K (F ω)) := ae_of_ae_map h.1 h.2.2.2.1
  have h4 : ∀ᵐ ω ∂P, AEMeasurable (fun y => Λ (F ω, y)) (K (F ω)) := by
    -- the real function is recovered from the shifted one, up to the bound
    filter_upwards [h1.1, h2] with ω a1 a2
    refine (a1.ennreal_toReal.sub_const C).congr (a2.mono fun y hy => ?_)
    show (ENNReal.ofReal _).toReal - C = _
    rw [ENNReal.toReal_ofReal (by linarith [neg_abs_le (Λ (F ω, y))])]; ring
  have h5 : (fun ω => (∫⁻ y, ENNReal.ofReal (Λ (F ω, y) + C) ∂K (F ω)).toReal - C) =ᵐ[P]
      fun ω => ∫ y, Λ (F ω, y) ∂K (F ω) := by
    filter_upwards [h2, h3, h4] with ω a1 a2 a3
    exact (int_of_lint a3 a1).symm
  refine ⟨(h1.2.1.ennreal_toReal.sub_const C).congr h5, ?_⟩
  have hfin : ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (Λ (F ω, y) + C) ∂K (F ω) ∂P ≠ ⊤ := by
    rw [h1.2.2]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (C + C)) ENNReal.ofReal_ne_top ?_
    calc ∫⁻ ω, ENNReal.ofReal (Λ (F ω, G ω) + C) ∂P ≤ ∫⁻ _, ENNReal.ofReal (C + C) ∂P :=
          lintegral_mono_ae (hC.mono fun ω hω => ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (Λ (F ω, G ω))]))
      _ = _ := by simp
  have hint : Integrable (fun ω => (∫⁻ y, ENNReal.ofReal (Λ (F ω, y) + C) ∂K (F ω)).toReal) P :=
    integrable_toReal_of_lintegral_ne_top h1.2.1 hfin
  rw [← integral_congr_ae h5, integral_sub hint (integrable_const _), int_of_lint hΛ hC, ← h1.2.2,
    integral_toReal h1.2.1 (ae_lt_top' h1.2.1 hfin)]
  simp

/-- The same for a joint law, over the first marginal. -/
theorem joint_int {L : Measure (X × Y)} [IsProbabilityMeasure L] {μ : Measure X} (hL : L.map Prod.fst = μ)
    {K : X → Measure Y} (hG : Given L Prod.fst Prod.snd K) {Λ : X × Y → ℝ} (hΛ : AEMeasurable Λ L) {C : ℝ}
    (hC : ∀ᵐ z ∂L, |Λ z| ≤ C) :
    AEMeasurable (fun x => ∫ y, Λ (x, y) ∂K x) μ ∧ ∫ x, ∫ y, Λ (x, y) ∂K x ∂μ = ∫ z, Λ z ∂L := by
  obtain ⟨h1, h2⟩ := given_int hG (Λ := Λ) hΛ hC
  have h3 : AEMeasurable (fun x => ∫ y, Λ (x, y) ∂K x) μ := by
    rw [← hL]
    exact AeFactor.aemeasurable_of_factor measurable_fst (φ := h1.mk _) h1.measurable_mk
      (h1.ae_eq_mk.mono fun ω h => h.symm)
  refine ⟨h3, ?_⟩
  rw [← h2, ← hL, integral_map measurable_fst.aemeasurable (by rw [hL]; exact h3.aestronglyMeasurable)]

end Given

/-! ### Varying laws and varying functions -/

/-- **Bounded functions which converge a.e. and laws which converge setwise.** -/
theorem var_lim {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Q : ℕ → Measure Ω} {Q' : Measure Ω}
    [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure Q'] (hQ : ∀ n, Q n ≪ P) (hQ' : Q' ≪ P)
    (hS : Setwise atTop Q Q') {g : ℕ → Ω → ℝ} {g' : Ω → ℝ} (hg : ∀ n, AEMeasurable (g n) P)
    (hg' : AEMeasurable g' P) {C : ℝ} (hC : ∀ n, ∀ᵐ ω ∂P, |g n ω| ≤ C)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 (g' ω))) :
    Tendsto (fun n => ∫ ω, g n ω ∂Q n) atTop (𝓝 (∫ ω, g' ω ∂Q')) := by
  have hC0 : 0 ≤ C := by
    have h0 : ∀ᵐ ω ∂Q', |g 0 ω| ≤ C := hQ'.ae_le (hC 0)
    obtain ⟨ω, hω⟩ := h0.exists; exact (abs_nonneg _).trans hω
  have hC' : ∀ᵐ ω ∂P, |g' ω| ≤ C := by
    filter_upwards [hl, ae_all_iff.2 hC] with ω h1 h2
    exact le_of_tendsto h1.abs (.of_forall h2)
  have hcm : Measurable (clp C) := measurable_const.max (measurable_id.min measurable_const)
  set G : ℕ → Ω → ℝ := fun n ω => clp C ((hg n).mk _ ω) with hG
  set G' : Ω → ℝ := fun ω => clp C (hg'.mk _ ω) with hG'
  have mG : ∀ n, Measurable (G n) := fun n => hcm.comp (hg n).measurable_mk
  have mG' : Measurable G' := hcm.comp hg'.measurable_mk
  have bG : ∀ n ω, |G n ω| ≤ C := fun n ω => clp_le hC0 _
  have bG' : ∀ ω, |G' ω| ≤ C := fun ω => clp_le hC0 _
  have e1 : ∀ᵐ ω ∂P, ∀ n, g n ω = G n ω := ae_all_iff.2 fun n => by
    filter_upwards [(hg n).ae_eq_mk, hC n] with c h1 h2
    show _ = clp C _
    rw [← h1, clp_eq h2]
  have e2 : ∀ᵐ ω ∂P, g' ω = G' ω := by
    filter_upwards [hg'.ae_eq_mk, hC'] with c h1 h2
    show _ = clp C _
    rw [← h1, clp_eq h2]
  have hl' : ∀ᵐ ω ∂Q', Tendsto (fun n => G n ω) atTop (𝓝 (G' ω)) := by
    filter_upwards [hQ'.ae_le e1, hQ'.ae_le e2, hQ'.ae_le hl] with ω h1 h2 h3
    rw [← h2]; exact h3.congr h1
  have iG : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] {f : Ω → ℝ}, Measurable f → (∀ ω, |f ω| ≤ C) →
      Integrable f ν := fun ν _ f hf hb => Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hb)
  rw [integral_congr_ae (hQ'.ae_le e2)]
  have e3 : ∀ n, ∫ ω, g n ω ∂Q n = ∫ ω, G n ω ∂Q n := fun n =>
    integral_congr_ae ((hQ n).ae_le (e1.mono fun ω h => h n))
  simp only [e3]
  rw [Metric.tendsto_atTop']
  intro ε hε
  set δ : ℝ := ε / (4 * C + 4) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨t, ht, ht1, ht2⟩ := tendstoUniformlyOn_of_ae_tendsto' (μ := Q') (fun n => (mG n).stronglyMeasurable)
    mG'.stronglyMeasurable hl' (ε := ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ0)
  have ht1' : Q'.real t ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ0.le ht1
  have h1 := hS (t.indicator 1) (measurable_one.indicator ht) ⟨1, fun x => by
    by_cases hx : x ∈ t <;> simp [hx]⟩
  simp only [integral_indicator_one ht] at h1
  have h2 := hS G' mG' ⟨C, bG'⟩
  rw [Metric.tendsto_atTop'] at h2
  obtain ⟨N₂, h2⟩ := h2 δ hδ0
  obtain ⟨N₁, h1'⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (show Q'.real t < 2 * δ by linarith)))
  obtain ⟨N₃, h3⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 ht2 δ hδ0)
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have n1 : N₁ ≤ n := ((le_max_left _ _).trans hn.le)
  have n2 : N₂ < n := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
  have n3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn.le
  have a1 : |∫ ω, G n ω ∂Q n - ∫ ω, G' ω ∂Q n| ≤ δ + 2 * C * (Q n).real t := by
    rw [← integral_sub (iG _ (mG n) (bG n)) (iG _ mG' bG')]
    refine (norm_integral_le_integral_norm (μ := Q n) (fun ω => G n ω - G' ω)).trans ?_
    calc ∫ ω, ‖G n ω - G' ω‖ ∂Q n ≤ ∫ ω, (δ + 2 * C * t.indicator 1 ω) ∂Q n := by
          refine integral_mono ((iG _ (mG n) (bG n)).sub (iG _ mG' bG')).norm
            ((integrable_const _).add (((integrable_const (1 : ℝ)).indicator ht).const_mul _)) fun ω => ?_
          rw [Real.norm_eq_abs]
          by_cases hω : ω ∈ t
          · have := abs_sub (G n ω) (G' ω)
            have b1 := bG n ω; have b2 := bG' ω
            simp only [indicator_of_mem hω, Pi.one_apply]
            linarith
          · have := h3 n n3 ω hω
            rw [dist_comm, Real.dist_eq] at this
            simp only [indicator_of_notMem hω]
            linarith
      _ = _ := by
          have hti : Integrable (t.indicator (1 : Ω → ℝ)) (Q n) := (integrable_const (1 : ℝ)).indicator ht
          rw [integral_add (integrable_const _) (hti.const_mul _), integral_const_mul,
            integral_indicator_one ht]
          simp
  have a2 := h2 n n2
  rw [Real.dist_eq] at a2 ⊢
  have a3 := h1' n n1
  have a4 : |∫ ω, G n ω ∂Q n - ∫ ω, G' ω ∂Q'| ≤ |∫ ω, G n ω ∂Q n - ∫ ω, G' ω ∂Q n| +
      |∫ ω, G' ω ∂Q n - ∫ ω, G' ω ∂Q'| := abs_sub_le _ _ _
  have a5 : 2 * C * (Q n).real t ≤ 2 * C * (2 * δ) := by
    refine mul_le_mul_of_nonneg_left a3.le (by positivity)
  have a6 : δ * (4 * C + 4) = ε := by rw [hδ]; field_simp
  nlinarith

/-- **Weak convergence of the first factor of a product.** -/
theorem prod_lim {X Y : Type} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology X]
    [SecondCountableTopology Y] {ν : ℕ → Measure X} {ν' : Measure X}
    [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ν'] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    (h : ∀ g : X → ℝ, LipT g → Tendsto (fun n => ∫ x, g x ∂ν n) atTop (𝓝 (∫ x, g x ∂ν')))
    {A : Set X} {B : Set Y} (hA : ∀ n, ∀ᵐ x ∂ν n, x ∈ A) (hA' : ∀ᵐ x ∂ν', x ∈ A) (hB : ∀ᵐ y ∂ρ, y ∈ B)
    {H : X × Y → ℝ} (hH : ContinuousOn H (A ×ˢ B)) {C : ℝ} (hC : ∀ z ∈ A ×ˢ B, |H z| ≤ C) :
    Tendsto (fun n => ∫ z, H z ∂(ν n).prod ρ) atTop (𝓝 (∫ z, H z ∂ν'.prod ρ)) := by
  have hm : ∀ (ν : Measure X) [IsProbabilityMeasure ν], (∀ᵐ x ∂ν, x ∈ A) → ∀ᵐ z ∂ν.prod ρ, z ∈ A ×ˢ B :=
    fun ν _ hν => by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν, Measure.quasiMeasurePreserving_snd.ae hB]
        with z h1 h2 using ⟨h1, h2⟩
  have hi : ∀ (ν : Measure X) [IsProbabilityMeasure ν], (∀ᵐ x ∂ν, x ∈ A) → Integrable H (ν.prod ρ) :=
    fun ν _ hν => good_int (hm ν hν) hH hC
  have e : ∀ (ν : Measure X) [IsProbabilityMeasure ν], (∀ᵐ x ∂ν, x ∈ A) →
      ∫ z, H z ∂ν.prod ρ = ∫ y, ∫ x, H (x, y) ∂ν ∂ρ := fun ν _ hν => integral_prod_symm _ (hi ν hν)
  rw [e ν' hA']
  simp only [fun n => e (ν n) (hA n)]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hi (ν n) (hA n)).swap.integral_prod_left.aestronglyMeasurable) (integrable_const _)
    (fun n => ?_) ?_
  · filter_upwards [hB] with y hy
    refine (norm_integral_le_of_norm_le (integrable_const C) ((hA n).mono fun x hx => hC (x, y) ⟨hx, hy⟩)).trans
      (by simp)
  · filter_upwards [hB] with y hy
    exact weak_good h hA hA' (f := fun x => H (x, y))
      (hH.comp (Continuous.prodMk_left y).continuousOn fun x hx => ⟨hx, hy⟩) (C := C)
      fun x hx => hC (x, y) ⟨hx, hy⟩

end IGBlueprint.Lib.N9_4Fin
