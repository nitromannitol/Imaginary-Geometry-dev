import InteractingSLE.Spec.Sec2.Assembly2Life
import InteractingSLE.Spec.Sec2.GirsanovDensity

/-!
# Properties of the restarted path under a change of drift with bounded energy

Let bounded drifts `θ n` have energy `∫ θ n ²` bounded by one constant, and let the paths of
`B + ∫ θ n` restarted at a stopping time `τ` converge to `X`. A property of pairs (parameter, path)
which holds for every parameter along almost every Brownian path then holds for an
`𝓕_τ`-measurable parameter and the path `X`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Girsanov InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly
open QuantumZipper.StrongMarkov

namespace IGBlueprint.PrintedIV.EndGirsanov

/-- The bound on the probability of a set in terms of its measure under the reference law. -/
def Phi (M x : ℝ≥0∞) : ℝ≥0∞ := M ^ ((1:ℝ)/2) * (M ^ ((1:ℝ)/2) * x ^ ((1:ℝ)/2)) ^ ((1:ℝ)/2)

theorem tendsto_Phi {M : ℝ≥0∞} (hM : M ≠ ⊤) : Tendsto (Phi M) (𝓝 0) (𝓝 0) := by
  have hM' : M ^ ((1:ℝ)/2) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM
  have hr : Tendsto (fun x : ℝ≥0∞ => x ^ ((1:ℝ)/2)) (𝓝 0) (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := (1:ℝ)/2)).tendsto 0
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h
  have h1 := ENNReal.Tendsto.const_mul (a := M ^ ((1:ℝ)/2)) hr (Or.inr hM')
  rw [mul_zero] at h1
  have h2 := ENNReal.Tendsto.const_mul (a := M ^ ((1:ℝ)/2)) (hr.comp h1) (Or.inr hM')
  rw [mul_zero] at h2
  exact h2

theorem holder_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, f ω * g ω ∂μ ≤ (∫⁻ ω, f ω ^ 2 ∂μ) ^ ((1:ℝ)/2) * (∫⁻ ω, g ω ^ 2 ∂μ) ^ ((1:ℝ)/2) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    (Real.holderConjugate_iff.2 ⟨one_lt_two, by norm_num⟩) hf.aemeasurable hg.aemeasurable
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using h

theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ ((1:ℝ)/2)) ^ 2 = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- If `∫ Z⁻¹` and `∫ Z²` are bounded and, under `Z • P`, the pair `(ξ, Y)` has a product law, then
the probability of a set under `P` is small when its product measure under `P` is small. -/
theorem measure_le_of_density {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → S} {Y : Ω → T}
    (hξ : Measurable ξ) (hY : Measurable Y) {ν : Measure T} [IsProbabilityMeasure ν]
    {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) (hZ0 : ∀ ω, Z ω ≠ 0) (hZt : ∀ ω, Z ω ≠ ⊤)
    {M : ℝ≥0∞} (hinv : ∫⁻ ω, (Z ω)⁻¹ ∂P ≤ M) (hsq : ∫⁻ ω, Z ω ^ 2 ∂P ≤ M)
    (hlaw : (P.withDensity Z).map (fun ω => (ξ ω, Y ω)) = ((P.withDensity Z).map ξ).prod ν)
    {A : Set (S × T)} (hA : MeasurableSet A) :
    P ((fun ω => (ξ ω, Y ω)) ⁻¹' A) ≤ Phi M ((P.map ξ).prod ν A) := by
  set F : Set Ω := (fun ω => (ξ ω, Y ω)) ⁻¹' A with hF
  have hFm : MeasurableSet F := (hξ.prodMk hY) hA
  set c : S → ℝ≥0∞ := fun s => ν (Prod.mk s ⁻¹' A) with hc
  have hcm : Measurable c := measurable_measure_prodMk_left hA
  have h1F : Measurable (F.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hFm
  have hroot : Measurable fun ω => Z ω ^ ((1:ℝ)/2) := hZ.pow_const _
  have h1 : P F ≤ (∫⁻ ω, (Z ω)⁻¹ ∂P) ^ ((1:ℝ)/2) * (∫⁻ ω in F, Z ω ∂P) ^ ((1:ℝ)/2) := by
    have e : ∀ ω, F.indicator (1 : Ω → ℝ≥0∞) ω =
        (Z ω ^ ((1:ℝ)/2))⁻¹ * (Z ω ^ ((1:ℝ)/2) * F.indicator 1 ω) := by
      intro ω
      have h0 : Z ω ^ ((1:ℝ)/2) ≠ 0 := by
        simpa [ENNReal.rpow_eq_zero_iff, hZt ω] using hZ0 ω
      have ht : Z ω ^ ((1:ℝ)/2) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hZt ω)
      rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
    have h := holder_two P (hroot.inv) (hroot.mul h1F)
    have e1 : ∀ ω, ((Z ω ^ ((1:ℝ)/2))⁻¹) ^ 2 = (Z ω)⁻¹ := fun ω => by
      rw [← ENNReal.inv_pow, rpow_half_sq]
    have e2 : ∀ ω, (Z ω ^ ((1:ℝ)/2) * F.indicator 1 ω) ^ 2 = F.indicator Z ω := fun ω => by
      rw [mul_pow, rpow_half_sq]
      by_cases hω : ω ∈ F <;> simp [hω]
    simp only [Pi.inv_apply, Pi.mul_apply, e1, e2, lintegral_indicator hFm] at h
    calc P F = ∫⁻ ω, F.indicator 1 ω ∂P := (lintegral_indicator_one hFm).symm
      _ = ∫⁻ ω, (Z ω ^ ((1:ℝ)/2))⁻¹ * (Z ω ^ ((1:ℝ)/2) * F.indicator 1 ω) ∂P :=
          lintegral_congr e
      _ ≤ _ := h
  have h2 : (∫⁻ ω in F, Z ω ∂P) = ∫⁻ ω, Z ω * c (ξ ω) ∂P := by
    calc (∫⁻ ω in F, Z ω ∂P) = P.withDensity Z F := (withDensity_apply _ hFm).symm
      _ = (P.withDensity Z).map (fun ω => (ξ ω, Y ω)) A := (Measure.map_apply (hξ.prodMk hY) hA).symm
      _ = ∫⁻ s, c s ∂((P.withDensity Z).map ξ) := by rw [hlaw, Measure.prod_apply hA]
      _ = ∫⁻ ω, c (ξ ω) ∂(P.withDensity Z) := lintegral_map hcm hξ
      _ = ∫⁻ ω, Z ω * c (ξ ω) ∂P := lintegral_withDensity_eq_lintegral_mul _ hZ (hcm.comp hξ)
  have h3 : ∫⁻ ω, c (ξ ω) ^ 2 ∂P ≤ (P.map ξ).prod ν A := by
    rw [Measure.prod_apply hA, lintegral_map hcm hξ]
    refine lintegral_mono fun ω => ?_
    have hle : c (ξ ω) ≤ 1 := prob_le_one
    calc c (ξ ω) ^ 2 = c (ξ ω) * c (ξ ω) := sq _
      _ ≤ c (ξ ω) * 1 := mul_le_mul_right hle _
      _ = c (ξ ω) := mul_one _
  have h4 := holder_two P hZ (hcm.comp hξ)
  simp only [Function.comp_apply] at h4
  refine h1.trans (mul_le_mul' (ENNReal.rpow_le_rpow hinv (by norm_num))
    (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  rw [h2]
  exact h4.trans (mul_le_mul' (ENNReal.rpow_le_rpow hsq (by norm_num))
    (ENNReal.rpow_le_rpow h3 (by norm_num)))

/-- A set of product measure zero is not visited by the limit of the pairs `(ξ, Y n)`. -/
theorem ae_notMem_of_limit {Ω S T : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace T] [TopologicalSpace.PseudoMetrizableSpace T] [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T] {P : Measure Ω} {ξ : Ω → S} {Y : Ω → T}
    {Yn : ℕ → Ω → T} (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => Yn n ω) atTop (𝓝 (Y ω)))
    (m : Measure (S × T)) [IsFiniteMeasure m] {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hbound : ∀ n U, IsOpen U → P ((fun ω => (ξ ω, Yn n ω)) ⁻¹' U) ≤ Phi M (m U))
    {A : Set (S × T)} (hm : m A = 0) : ∀ᵐ ω ∂P, (ξ ω, Y ω) ∉ A := by
  have hle : ∀ ε : ℝ≥0∞, 0 < ε → ∃ x, x ≤ ε ∧ P ((fun ω => (ξ ω, Y ω)) ⁻¹' A) ≤ Phi M x := by
    intro ε hε
    obtain ⟨U, hAU, hUo, hUm⟩ := Set.exists_isOpen_lt_of_lt (μ := m) A ε (by rw [hm]; exact hε)
    refine ⟨m U, hUm.le, ?_⟩
    set F : ℕ → Set Ω := fun N => ⋂ n ≥ N, (fun ω => (ξ ω, Yn n ω)) ⁻¹' U with hF
    have hmono : Monotone F := fun a b hab ω hω => by
      simp only [hF, mem_iInter] at hω ⊢
      exact fun n hn => hω n (hab.trans hn)
    have hsub : ∀ᵐ ω ∂P, ω ∈ (fun ω => (ξ ω, Y ω)) ⁻¹' A → ω ∈ ⋃ N, F N := by
      filter_upwards [hconv] with ω hω hmem
      have ht : Tendsto (fun n => (ξ ω, Yn n ω)) atTop (𝓝 (ξ ω, Y ω)) :=
        tendsto_const_nhds.prodMk_nhds hω
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (hUo.mem_nhds (hAU hmem)))
      simp only [mem_iUnion, hF, mem_iInter]
      exact ⟨N, fun n hn => hN n hn⟩
    calc P ((fun ω => (ξ ω, Y ω)) ⁻¹' A) ≤ P (⋃ N, F N) := measure_mono_ae hsub
      _ = ⨆ N, P (F N) := hmono.measure_iUnion
      _ ≤ Phi M (m U) := iSup_le fun N =>
          (measure_mono (biInter_subset_of_mem (le_refl N))).trans (hbound N U hUo)
  have h0 : P ((fun ω => (ξ ω, Y ω)) ⁻¹' A) = 0 := by
    have hseq : ∀ k : ℕ, ∃ x, x ≤ (k : ℝ≥0∞)⁻¹ ∧ P ((fun ω => (ξ ω, Y ω)) ⁻¹' A) ≤ Phi M x :=
      fun k => hle _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k))
    choose x hx hP using hseq
    have hx0 : Tendsto x atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) hx
    exact le_antisymm (ge_of_tendsto' ((tendsto_Phi hM).comp hx0) hP) bot_le
  exact measure_eq_zero_iff_ae_notMem.1 h0

section Drift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {B θ : ℝ≥0 → Ω → ℝ}

theorem stochIntegral_const_mul (c : ℝ) (hB : IsFilteredPreBrownian B 𝓕 P)
    (hθm : StronglyAdapted 𝓕 θ) {C : ℝ} (hθb : ∀ t ω, |θ t ω| ≤ C)
    (hθreg : IsRiemannRegular P θ) (t : ℝ≥0) :
    stochIntegral P 𝓕 B (fun s ω => c * θ s ω) t
      =ᵐ[P] fun ω => c * stochIntegral P 𝓕 B θ t ω := by
  have h := isRiemannLimit_stochIntegral hB hθm hθb hθreg t
  have hb' : ∀ s ω, |c * θ s ω| ≤ |c| * C := fun s ω => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hθb s ω) (abs_nonneg c)
  have hreg' : IsRiemannRegular P (fun s ω => c * θ s ω) := by
    filter_upwards [hθreg] with ω hω
    filter_upwards [hω] with u hu
    exact hu.const_mul c
  refine stochIntegral_ae_eq_of_isRiemannLimit hB (fun s => (hθm s).const_mul c) hb' hreg'
    ⟨h.1.const_mul c, ?_⟩
  have e : ∀ n, riemannSum B (fun s ω => c * θ s ω) n t - (fun ω => c * stochIntegral P 𝓕 B θ t ω)
      = c • (riemannSum B θ n t - stochIntegral P 𝓕 B θ t) := fun n => by
    funext ω
    simp only [riemannSum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum,
      mul_assoc]
  simp only [e, eLpNorm_const_smul]
  have h2 := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) h.2 (Or.inr enorm_ne_top)
  rwa [mul_zero] at h2

theorem quadInt_const_mul (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    quadInt (fun s ω => c * θ s ω) t ω = c ^ 2 * quadInt θ t ω := by
  simp only [quadInt, mul_pow, intervalIntegral.integral_const_mul]

/-- The expectation of the density of the drift `c θ` is one. -/
theorem lintegral_doleans_const_mul (c : ℝ) (hB : IsFilteredPreBrownian B 𝓕 P)
    (hθ : IsStronglyProgressive 𝓕 θ) {C : ℝ} (hθb : ∀ t ω, |θ t ω| ≤ C)
    (hθreg : IsRiemannRegular P θ) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (doleansDensity P 𝓕 B (fun s ω => c * θ s ω) t ω) ∂P = 1 := by
  have hm : StronglyAdapted 𝓕 (fun s ω => c * θ s ω) := fun s => (hθ.stronglyAdapted s).const_mul c
  have hb' : ∀ s ω, |c * θ s ω| ≤ |c| * C := fun s ω => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hθb s ω) (abs_nonneg c)
  have hreg' : IsRiemannRegular P (fun s ω => c * θ s ω) := by
    filter_upwards [hθreg] with ω hω
    filter_upwards [hω] with u hu
    exact hu.const_mul c
  have hint := (memLp_doleansDensity (B := B) hm hb' hreg' t).integrable one_le_two
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun ω => (doleansDensity_pos t ω).le),
    integral_doleansDensity (B := B) hm hb' hreg' t, ENNReal.ofReal_one]

theorem lintegral_inv_and_sq_le (hB : IsFilteredPreBrownian B 𝓕 P)
    (hθ : IsStronglyProgressive 𝓕 θ) {C : ℝ} (hθb : ∀ t ω, |θ t ω| ≤ C)
    (hθreg : IsRiemannRegular P θ) (t : ℝ≥0) {C0 : ℝ} (hq : ∀ ω, quadInt θ t ω ≤ C0) :
    (∫⁻ ω, (ENNReal.ofReal (doleansDensity P 𝓕 B θ t ω))⁻¹ ∂P ≤ ENNReal.ofReal (Real.exp C0)) ∧
      ∫⁻ ω, ENNReal.ofReal (doleansDensity P 𝓕 B θ t ω) ^ 2 ∂P
        ≤ ENNReal.ofReal (Real.exp C0) := by
  have key : ∀ (c : ℝ) (f : Ω → ℝ≥0∞),
      (∀ᵐ ω ∂P, f ω ≤ ENNReal.ofReal (Real.exp C0) *
        ENNReal.ofReal (doleansDensity P 𝓕 B (fun s ω => c * θ s ω) t ω)) →
      ∫⁻ ω, f ω ∂P ≤ ENNReal.ofReal (Real.exp C0) := by
    intro c f hf
    refine (lintegral_mono_ae hf).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_doleans_const_mul c hB hθ hθb hθreg t, mul_one]
  constructor
  · refine key (-1) _ ?_
    filter_upwards [stochIntegral_const_mul (-1) hB hθ.stronglyAdapted hθb hθreg t] with ω hω
    rw [← ENNReal.ofReal_inv_of_pos (doleansDensity_pos t ω),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [doleansDensity, hω, quadInt_const_mul, ← Real.exp_neg, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hq ω])
  · refine key 2 _ ?_
    filter_upwards [stochIntegral_const_mul 2 hB hθ.stronglyAdapted hθb hθreg t] with ω hω
    rw [← ENNReal.ofReal_pow (doleansDensity_pos t ω).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [doleansDensity, hω, quadInt_const_mul, sq (Real.exp _), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hq ω])

/-- **A property of the restarted path survives a drift of bounded energy.** -/
theorem ae_mem_of_drift {S : Type*} [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω)) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) {ξ : Ω → S}
    (hξ : Measurable[hτ.measurableSpace] ξ) {θ : ℕ → ℝ≥0 → Ω → ℝ}
    (hθ : ∀ n, IsStronglyProgressive 𝓕 (θ n)) (C : ℕ → ℝ) (hθb : ∀ n t ω, |θ n t ω| ≤ C n)
    (hθreg : ∀ n, IsRiemannRegular P (θ n)) (T : ℕ → ℝ≥0)
    (hθT : ∀ n t ω, T n ≤ t → θ n t ω = 0) {C0 : ℝ} (hq : ∀ n ω, quadInt (θ n) (T n) ω ≤ C0)
    {X : Ω → ℝ≥0 → ℝ}
    (hconv : ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun n => smPath (girsanovProcess B (θ n)) τ ω t) atTop (𝓝 (X ω t)))
    {G : Set (S × PCode)} (hG : MeasurableSet G)
    (hfull : ∀ e, ∀ᵐ ω ∂P, (e, enc (fun s => B s ω)) ∈ G) :
    ∀ᵐ ω ∂P, (ξ ω, enc (X ω)) ∈ G := by
  have hFB := isFilteredPreBrownian_of_isFilteredBrownianReal hB
  have hBm : ∀ t, Measurable (B t) := fun t => (hB.2.1 t).mono (𝓕.le t) le_rfl
  have hBp : Measurable fun ω (s : ℝ≥0) => B s ω := measurable_pi_iff.2 hBm
  have hencm := InteractingSLE.Sec2.Assembly2.measurable_enc
  set ν : Measure PCode := P.map (fun ω => enc (fun s => B s ω)) with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hξm : Measurable ξ := hξ.mono hτ.measurableSpace_le le_rfl
  have hm : (P.map ξ).prod ν Gᶜ = 0 := by
    rw [Measure.prod_apply hG.compl]
    have hz : ∀ e, ν (Prod.mk e ⁻¹' Gᶜ) = 0 := fun e => by
      rw [hν, Measure.map_apply (f := fun ω => enc (fun s => B s ω)) (hencm.comp hBp)
        (hG.compl.preimage measurable_prodMk_left)]
      exact ae_iff.1 (hfull e)
    simp only [hz, lintegral_zero]
  set Yn : ℕ → Ω → PCode := fun n ω => enc (smPath (girsanovProcess B (θ n)) τ ω) with hYn
  have hbound : ∀ n U, IsOpen U → P ((fun ω => (ξ ω, Yn n ω)) ⁻¹' U)
      ≤ EndGirsanov.Phi (ENNReal.ofReal (Real.exp C0)) ((P.map ξ).prod ν U) := by
    intro n U hU
    have hB' := isFilteredBrownianReal_girsanov hB (hθ n) (hθb n) (hθreg n) (hθT n)
    set Z : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (doleansDensity P 𝓕 B (θ n) (T n) ω) with hZ
    have hQ : girsanovMeasure P 𝓕 B (θ n) (T n) = P.withDensity Z := rfl
    rw [hQ] at hB'
    have := hB'.isProbabilityMeasure'
    have hB'c : ∀ ω, Continuous (girsanovProcess B (θ n) · ω) := fun ω =>
      (hBc ω).add (continuous_drift (hθ n) (hθb n) ω)
    have hB'm : ∀ t, Measurable (girsanovProcess B (θ n) t) := fun t =>
      (hB'.2.1 t).mono (𝓕.le t) le_rfl
    have hind := InteractingSLE.Sec2.Restart.indep_future hB'
    have hpre := hB'.1.toIsPreBrownianReal
    have hτm := QuantumZipper.StrongMarkov.measurable_of_isStoppingTime hτ
    have hsm := measurable_smPath hB'c hB'm hτm
    have hY : Measurable (Yn n) := hencm.comp hsm
    have hZm : Measurable Z := ENNReal.measurable_ofReal.comp
      ((stronglyMeasurable_doleansDensity (B := B) (hθ n) (hθb n) (hθreg n) (T n)).mono
        (𝓕.le _)).measurable
    have hlawX : (P.withDensity Z).map (Yn n) = ν := by
      have h1 : (P.withDensity Z).map (smPath (girsanovProcess B (θ n)) τ)
          = (P.withDensity Z).map (fun ω s => girsanovProcess B (θ n) s ω) := by
        have h := map_restrict_smPath_eq hpre hB'c hB'm hind hτ
          (@MeasurableSet.univ Ω hτ.measurableSpace)
        rwa [Measure.restrict_univ, measure_univ, one_smul] at h
      have h2 := InteractingSLE.Sec2.Assembly2.map_path_eq_map_path hpre
        hB.1.toIsPreBrownianReal (measurable_pi_iff.2 hB'm) hBp
      have h3 : Yn n = enc ∘ smPath (girsanovProcess B (θ n)) τ := rfl
      rw [h3, ← Measure.map_map hencm hsm, h1, h2, Measure.map_map hencm hBp]
      rfl
    have hindep : IndepFun ξ (Yn n) (P.withDensity Z) :=
      (indepFun_smPath hpre hB'c hB'm hind hτ hξ).comp measurable_id hencm
    have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hξm.aemeasurable hY.aemeasurable).1 hindep
    rw [hlawX] at hlaw
    have hinv := lintegral_inv_and_sq_le hFB (hθ n) (hθb n) (hθreg n) (T n) (hq n)
    exact measure_le_of_density hξm hY hZm
      (fun ω => (ENNReal.ofReal_pos.2 (doleansDensity_pos _ ω)).ne')
      (fun ω => ENNReal.ofReal_ne_top) hinv.1 hinv.2 hlaw hU.measurableSet
  have hcv : ∀ᵐ ω ∂P, Tendsto (fun n => Yn n ω) atTop (𝓝 (enc (X ω))) := by
    filter_upwards [hconv] with ω hω
    exact tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun k => hω (dyad n k)
  have h := ae_notMem_of_limit (ξ := ξ) (Y := fun ω => enc (X ω)) hcv ((P.map ξ).prod ν)
    ENNReal.ofReal_ne_top hbound hm
  filter_upwards [h] with ω hω
  exact not_not.1 hω

end Drift
end IGBlueprint.PrintedIV.EndGirsanov
