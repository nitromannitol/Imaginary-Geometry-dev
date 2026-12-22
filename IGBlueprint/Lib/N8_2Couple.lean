import IGBlueprint.Laws
import IGBlueprint.Lib.CurveBorel
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Node 8.2: weak convergence from couplings (C1 board draft, not compiled)

The proof of 8.2 (IG.tex 3263-3374) couples the walks for the changed top with those of the original
wall and shows that the coupled curves are close in probability, with an extra error `O(δ)` that is
removed after `n → ∞`. This module turns such couplings into `WeakFor`, for any Polish metric space
with its Borel σ-algebra, in particular `Curve` with `Curve.fd` (`CurveBorel.dist_eq_fd`).

* `continuous_of_pointwise`: the `WeakFor` test functions are continuous.
* `exists_uniform_near`: a continuous real function is uniformly continuous at a compact set (Lebesgue
  number lemma).
* `weakFor_of_coupling`: if for all `ρ, η > 0` eventually some probability coupling of `μ i` and `ν`
  has `π {ρ ≤ dist} ≤ η`, then `WeakFor dist L μ ν` (no hypothesis on `ν`: a coupling makes it a
  probability law). The single law `ν` is tight
  (`exists_isCompact_closure_measure_compl_lt`), and the test function is uniformly continuous at
  the compact set.
* `weakFor_of_coupling_approx`: the same with an additional error `η₀(δ)` that tends to `0` as `δ ↓ 0`,
  the order of limits of the proof ("let `δ` decrease after taking `n → ∞`").
* `weakFor_fd_of_coupling_approx`: the `Curve.fd` form.
* `weakFor_of_tendsto`: weak convergence of the probability laws gives `WeakFor`.
* `weakFor_of_lipschitz`: bounded Lipschitz test functions suffice (Mathlib's portmanteau
  `tendsto_iff_forall_lipschitz_integral_tendsto`).
* `weakFor_of_coupled_weakFor`: laws coupled close in probability to laws converging weakly converge
  to the same limit. This chains coupling steps (C1-C4, C6) with weak convergence steps (C5, 8.1).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N8_2Couple
open IGBlueprint

section Generic
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]

/-- The `WeakFor` test functions are continuous. -/
theorem continuous_of_pointwise {f : X → ℝ}
    (hf : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y, dist x y < δ → |f x - f y| < ε) :
    Continuous f := by
  refine Metric.continuous_iff.2 fun b ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := hf b ε hε
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact h a (by rw [dist_comm]; exact ha)

/-- A continuous real function is uniformly continuous at a compact set. -/
theorem exists_uniform_near {f : X → ℝ} (hf : Continuous f) {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ y ∈ K, ∀ x, dist x y < ρ → |f x - f y| < ε := by
  have ho : ∀ z : X, IsOpen {x | |f x - f z| < ε / 2} := fun z =>
    isOpen_lt (hf.sub continuous_const).abs continuous_const
  have hcov : K ⊆ ⋃ z : X, {x | |f x - f z| < ε / 2} := fun y _ =>
    mem_iUnion.2 ⟨y, by simp only [mem_setOf_eq, sub_self, abs_zero]; linarith⟩
  obtain ⟨ρ, hρ, hball⟩ := lebesgue_number_lemma_of_metric hK ho hcov
  refine ⟨ρ, hρ, fun y hy x hx => ?_⟩
  obtain ⟨z, hz⟩ := hball y hy
  have h1 : |f x - f z| < ε / 2 := hz (mem_ball.2 hx)
  have h2 : |f y - f z| < ε / 2 := hz (mem_ball_self hρ)
  have h3 := abs_sub_le (f x) (f z) (f y)
  rw [abs_sub_comm (f z) (f y)] at h3
  linarith

/-- One coupled estimate: the integrals of a test function bounded by `B`, uniformly continuous
within `ρ` at `K` up to `ε'`, differ by at most `ε' + 2B π{ρ ≤ dist} + 2B ν Kᶜ`. -/
theorem integral_sub_le {f : X → ℝ} (hfm : Measurable f) {B : ℝ} (hB0 : 0 ≤ B)
    (hfB : ∀ x, |f x| ≤ B) {K : Set X} (hKm : MeasurableSet K) {ρ ε' : ℝ} (hε' : 0 ≤ ε')
    (hunif : ∀ y ∈ K, ∀ x, dist x y < ρ → |f x - f y| < ε') {μ ν : Measure X}
    {π : Measure (X × X)} [IsProbabilityMeasure π] (h1 : π.map Prod.fst = μ)
    (h2 : π.map Prod.snd = ν) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤
      ε' + 2 * B * π.real {p | ρ ≤ dist p.1 p.2} + 2 * B * ν.real Kᶜ := by
  have hDm : MeasurableSet {p : X × X | ρ ≤ dist p.1 p.2} :=
    measurableSet_le measurable_const measurable_dist
  have hEm : MeasurableSet (Prod.snd ⁻¹' Kᶜ : Set (X × X)) := measurable_snd hKm.compl
  have hE : π.real (Prod.snd ⁻¹' Kᶜ) = ν.real Kᶜ := by
    rw [← h2]
    simp only [measureReal_def]
    rw [Measure.map_apply measurable_snd hKm.compl]
  have hbd : ∀ g : X × X → ℝ, Measurable g → (∀ p, |g p| ≤ B) → Integrable g π :=
    fun g hg hgB => (integrable_const B).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgB p)
  have hi1 : Integrable (fun p : X × X => f p.1) π :=
    hbd _ (hfm.comp measurable_fst) fun p => hfB _
  have hi2 : Integrable (fun p : X × X => f p.2) π :=
    hbd _ (hfm.comp measurable_snd) fun p => hfB _
  have hiD : Integrable ({p : X × X | ρ ≤ dist p.1 p.2}.indicator (1 : X × X → ℝ)) π :=
    (integrable_const (1 : ℝ)).indicator hDm
  have hiE : Integrable ((Prod.snd ⁻¹' Kᶜ : Set (X × X)).indicator (1 : X × X → ℝ)) π :=
    (integrable_const (1 : ℝ)).indicator hEm
  have hpt : ∀ p : X × X, |f p.1 - f p.2| ≤
      ε' + 2 * B * {p : X × X | ρ ≤ dist p.1 p.2}.indicator (1 : X × X → ℝ) p +
        2 * B * (Prod.snd ⁻¹' Kᶜ : Set (X × X)).indicator (1 : X × X → ℝ) p := by
    intro p
    have hb : |f p.1 - f p.2| ≤ 2 * B := by
      have ha := abs_le.1 (hfB p.1)
      have hb := abs_le.1 (hfB p.2)
      rw [abs_le]
      constructor <;> linarith
    have hD0 : 0 ≤ 2 * B * {p : X × X | ρ ≤ dist p.1 p.2}.indicator (1 : X × X → ℝ) p :=
      mul_nonneg (by linarith) (indicator_nonneg (fun _ _ => zero_le_one) p)
    have hE0 : 0 ≤ 2 * B * (Prod.snd ⁻¹' Kᶜ : Set (X × X)).indicator (1 : X × X → ℝ) p :=
      mul_nonneg (by linarith) (indicator_nonneg (fun _ _ => zero_le_one) p)
    by_cases hpD : ρ ≤ dist p.1 p.2
    · have e : {p : X × X | ρ ≤ dist p.1 p.2}.indicator (1 : X × X → ℝ) p = 1 :=
        indicator_of_mem (show p ∈ {p : X × X | ρ ≤ dist p.1 p.2} from hpD) _
      rw [e]
      linarith
    · by_cases hpK : p.2 ∈ K
      · have := hunif p.2 hpK p.1 (not_le.1 hpD)
        linarith
      · have e : (Prod.snd ⁻¹' Kᶜ : Set (X × X)).indicator (1 : X × X → ℝ) p = 1 :=
          indicator_of_mem (show p ∈ (Prod.snd ⁻¹' Kᶜ : Set (X × X)) from hpK) _
        rw [e]
        linarith
  rw [← hE, ← h1, ← h2, integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable, ← integral_sub hi1 hi2]
  calc |∫ p, (f p.1 - f p.2) ∂π| ≤ ∫ p, |f p.1 - f p.2| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ p, (ε' + 2 * B * {p : X × X | ρ ≤ dist p.1 p.2}.indicator (1 : X × X → ℝ) p +
          2 * B * (Prod.snd ⁻¹' Kᶜ : Set (X × X)).indicator (1 : X × X → ℝ) p) ∂π :=
        integral_mono (hi1.sub hi2).abs
          (((integrable_const ε').add (hiD.const_mul (2 * B))).add (hiE.const_mul (2 * B))) hpt
    _ = ε' + 2 * B * π.real {p | ρ ≤ dist p.1 p.2} + 2 * B * π.real (Prod.snd ⁻¹' Kᶜ) := by
        rw [integral_add, integral_add, integral_const, integral_const_mul, integral_const_mul,
          integral_indicator_one hDm, integral_indicator_one hEm, probReal_univ, smul_eq_mul,
          one_mul]
        all_goals first
          | exact (integrable_const ε').add (hiD.const_mul (2 * B))
          | exact hiE.const_mul (2 * B)
          | exact integrable_const ε'
          | exact hiD.const_mul (2 * B)

/-- Weak convergence from couplings that are close in probability, for a probability law `ν`. -/
theorem weakFor_of_coupling_of_prob {ι : Type} {L : Filter ι} {μ : ι → Measure X} {ν : Measure X}
    [IsProbabilityMeasure ν]
    (h : ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∀ᶠ i in L, ∃ π : Measure (X × X),
      IsProbabilityMeasure π ∧ π.map Prod.fst = μ i ∧ π.map Prod.snd = ν ∧
        π.real {p | ρ ≤ dist p.1 p.2} ≤ η) :
    WeakFor dist L μ ν := by
  intro f hf hC
  obtain ⟨C, hC⟩ := hC
  have hfc : Continuous f := continuous_of_pointwise hf
  have hfm : Measurable f := hfc.measurable
  obtain ⟨B, hB0, hfB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B :=
    ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hden : 0 < 4 * B + 2 := by linarith
  obtain ⟨ε', hε', hε'ε⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' * (4 * B + 1) < ε :=
    ⟨ε / (4 * B + 2), div_pos hε hden, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith⟩
  -- tightness of the limit law
  obtain ⟨K0, hK0, hK0c⟩ := exists_isCompact_closure_measure_compl_lt ν (ENNReal.ofReal ε')
    (ENNReal.ofReal_pos.2 hε')
  have hνK : ν.real (closure K0)ᶜ ≤ ε' := by
    have h1 : ν (closure K0)ᶜ ≤ ν K0ᶜ := measure_mono (compl_subset_compl.2 subset_closure)
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hε'.le (h1.trans hK0c.le)
  obtain ⟨ρ, hρ, hunif⟩ := exists_uniform_near hfc hK0 hε'
  filter_upwards [h ρ hρ ε' hε'] with i hi
  obtain ⟨π, hπ, h1, h2, h3⟩ := hi
  haveI := hπ
  have hle := integral_sub_le hfm hB0 hfB isClosed_closure.measurableSet hε'.le hunif h1 h2
  have hB2 : 0 ≤ 2 * B := by linarith
  rw [Real.dist_eq]
  calc |∫ x, f x ∂μ i - ∫ x, f x ∂ν| ≤ ε' + 2 * B * π.real {p | ρ ≤ dist p.1 p.2} +
        2 * B * ν.real (closure K0)ᶜ := hle
    _ ≤ ε' + 2 * B * ε' + 2 * B * ε' :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hB2))
          (mul_le_mul_of_nonneg_left hνK hB2)
    _ = ε' * (4 * B + 1) := by ring
    _ < ε := hε'ε

/-- **Weak convergence from couplings that are close in probability.** The limit law is a
probability law as soon as one coupling exists; for `L = ⊥` there is nothing to prove. -/
theorem weakFor_of_coupling {ι : Type} {L : Filter ι} {μ : ι → Measure X} {ν : Measure X}
    (h : ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∀ᶠ i in L, ∃ π : Measure (X × X),
      IsProbabilityMeasure π ∧ π.map Prod.fst = μ i ∧ π.map Prod.snd = ν ∧
        π.real {p | ρ ≤ dist p.1 p.2} ≤ η) :
    WeakFor dist L μ ν := by
  rcases Filter.eq_or_neBot L with hL | hL
  · subst hL
    intro f _ _
    exact tendsto_bot
  · haveI := hL
    obtain ⟨i, π, hπ, -, h2, -⟩ := (h 1 one_pos 1 one_pos).exists
    haveI := hπ
    haveI : IsProbabilityMeasure ν := h2 ▸ (inferInstance : IsProbabilityMeasure (π.map Prod.snd))
    exact weakFor_of_coupling_of_prob h

/-- **Weak convergence from approximate couplings**: closeness up to errors `η₁ δ` in distance and
`η₀ δ` in probability, both vanishing as `δ ↓ 0`, for every `δ > 0` after `i` is large. -/
theorem weakFor_of_coupling_approx {ι : Type} {L : Filter ι} {μ : ι → Measure X} {ν : Measure X}
    (η₀ η₁ : ℝ → ℝ) (h0 : Tendsto η₀ (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto η₁ (𝓝[>] 0) (𝓝 0))
    (h : ∀ δ : ℝ, 0 < δ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∀ᶠ i in L,
      ∃ π : Measure (X × X), IsProbabilityMeasure π ∧ π.map Prod.fst = μ i ∧
        π.map Prod.snd = ν ∧ π.real {p | ρ + η₁ δ ≤ dist p.1 p.2} ≤ η + η₀ δ) :
    WeakFor dist L μ ν := by
  refine weakFor_of_coupling fun ρ hρ η hη => ?_
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := ((h0.eventually (gt_mem_nhds (half_pos hη))).and
    ((h1.eventually (gt_mem_nhds (half_pos hρ))).and hpos)).exists
  filter_upwards [h δ hδ (ρ / 2) (half_pos hρ) (η / 2) (half_pos hη)] with i hi
  obtain ⟨π, hπ, hf, hs, hb⟩ := hi
  haveI := hπ
  refine ⟨π, hπ, hf, hs, ?_⟩
  have hsub : {p : X × X | ρ ≤ dist p.1 p.2} ⊆ {p | ρ / 2 + η₁ δ ≤ dist p.1 p.2} :=
    fun p hp => by
      have hp' : ρ ≤ dist p.1 p.2 := hp
      show ρ / 2 + η₁ δ ≤ dist p.1 p.2
      linarith
  calc π.real {p | ρ ≤ dist p.1 p.2} ≤ π.real {p | ρ / 2 + η₁ δ ≤ dist p.1 p.2} :=
        measureReal_mono hsub
    _ ≤ η / 2 + η₀ δ := hb
    _ ≤ η := by linarith

/-- **Weak convergence of the probability laws gives `WeakFor`.** -/
theorem weakFor_of_tendsto {ι : Type} {L : Filter ι} {μ : ι → Measure X} {ν : Measure X}
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) [IsProbabilityMeasure ν]
    (h : Tendsto (β := ProbabilityMeasure X) (fun i => (⟨μ i, hμ i⟩ : ProbabilityMeasure X)) L
      (𝓝 (⟨ν, inferInstance⟩ : ProbabilityMeasure X))) :
    WeakFor dist L μ ν := by
  intro f hf hC
  obtain ⟨C, hC⟩ := hC
  have hfc : Continuous f := continuous_of_pointwise hf
  let F : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨f, hfc⟩ (2 * C) fun x y => by
      obtain ⟨h1a, h1b⟩ := abs_le.1 (hC x)
      obtain ⟨h2a, h2b⟩ := abs_le.1 (hC y)
      show dist (f x) (f y) ≤ 2 * C
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h F

/-- **Bounded Lipschitz test functions suffice** for `WeakFor` between probability laws. -/
theorem weakFor_of_lipschitz {ι : Type} {L : Filter ι} [L.IsCountablyGenerated]
    {μ : ι → Measure X} {ν : Measure X} (hμ : ∀ i, IsProbabilityMeasure (μ i))
    [IsProbabilityMeasure ν]
    (h : ∀ f : X → ℝ, (∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) → (∃ K, LipschitzWith K f) →
      Tendsto (fun i => ∫ x, f x ∂μ i) L (𝓝 (∫ x, f x ∂ν))) :
    WeakFor dist L μ ν :=
  weakFor_of_tendsto hμ (tendsto_iff_forall_lipschitz_integral_tendsto.2 h)

/-- **Coupled close to weakly converging laws.** If `μ i` and `μ' i` admit, eventually, probability
couplings that are within `ρ` except with probability `η`, for all `ρ, η > 0`, and `μ' → ν` weakly,
then `μ → ν` weakly. -/
theorem weakFor_of_coupled_weakFor {ι : Type} {L : Filter ι} [L.IsCountablyGenerated]
    {μ μ' : ι → Measure X} {ν : Measure X} (hμ : ∀ i, IsProbabilityMeasure (μ i))
    [IsProbabilityMeasure ν]
    (hc : ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∀ᶠ i in L, ∃ π : Measure (X × X),
      IsProbabilityMeasure π ∧ π.map Prod.fst = μ i ∧ π.map Prod.snd = μ' i ∧
        π.real {p | ρ ≤ dist p.1 p.2} ≤ η)
    (h : WeakFor dist L μ' ν) : WeakFor dist L μ ν := by
  obtain ⟨x0⟩ : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := measure_univ (μ := ν)
    rw [Set.univ_eq_empty_iff.2 hne, measure_empty] at h1
    exact zero_ne_one h1
  refine weakFor_of_lipschitz hμ fun f hC hK => ?_
  obtain ⟨C, hC⟩ := hC
  obtain ⟨K, hK⟩ := hK
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hB : ∀ x, |f x| ≤ |f x0| + C := fun x => by
    have h1 := hC x x0
    rw [Real.dist_eq] at h1
    have h2 := abs_sub_abs_le_abs_sub (f x) (f x0)
    linarith
  have hB0 : 0 ≤ |f x0| + C := (abs_nonneg _).trans (hB x0)
  have hfm : Measurable f := hK.continuous.measurable
  have hlip : ∀ x y, |f x - f y| ≤ K * dist x y := fun x y => by
    have := hK.dist_le_mul x y
    rwa [Real.dist_eq] at this
  -- the weak limit along `μ'`
  have h2 := h f (fun x ε hε => ⟨ε / (K + 1), div_pos hε (by linarith), fun y hy => by
      have hK1 : (0 : ℝ) < K + 1 := by linarith
      calc |f x - f y| ≤ K * dist x y := hlip x y
        _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hy.le hK0
        _ < ε := by
          rw [← mul_div_assoc, div_lt_iff₀ hK1]
          nlinarith⟩) ⟨|f x0| + C, hB⟩
  -- the coupled difference tends to zero
  have hdiff : Tendsto (fun i => ∫ x, f x ∂μ i - ∫ x, f x ∂μ' i) L (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hK1 : (0 : ℝ) < K + 1 := by linarith
    obtain ⟨ρ, hρ, hρε⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (K : ℝ) * ρ < ε / 2 :=
      ⟨ε / (2 * (K + 1)), div_pos hε (by linarith), by
        rw [← mul_div_assoc, div_lt_div_iff₀ (by linarith) (by norm_num)]
        nlinarith⟩
    have hB1 : (0 : ℝ) < 4 * (|f x0| + C + 1) := by linarith
    obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ 2 * (|f x0| + C) * η < ε / 2 :=
      ⟨ε / (4 * (|f x0| + C + 1)), div_pos hε hB1, by
        rw [← mul_div_assoc, div_lt_div_iff₀ hB1 (by norm_num)]
        nlinarith⟩
    filter_upwards [hc ρ hρ η hη] with i hi
    obtain ⟨π, hπ, h1, h1', h3⟩ := hi
    haveI := hπ
    have hunif : ∀ y ∈ (univ : Set X), ∀ x, dist x y < ρ → |f x - f y| < ε / 2 :=
      fun y _ x hxy =>
        lt_of_le_of_lt ((hlip x y).trans (mul_le_mul_of_nonneg_left hxy.le hK0)) hρε
    have hle := integral_sub_le hfm hB0 hB MeasurableSet.univ (by linarith) hunif h1 h1'
    rw [compl_univ, measureReal_empty, mul_zero, add_zero] at hle
    rw [Real.dist_eq, sub_zero]
    calc |∫ x, f x ∂μ i - ∫ x, f x ∂μ' i|
        ≤ ε / 2 + 2 * (|f x0| + C) * π.real {p | ρ ≤ dist p.1 p.2} := hle
      _ ≤ ε / 2 + 2 * (|f x0| + C) * η :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by linarith))
      _ < ε := by linarith
  have := hdiff.add h2
  simpa using this

end Generic

/-- **The `Curve.fd` form of `weakFor_of_coupling_approx`.** -/
theorem weakFor_fd_of_coupling_approx {ι : Type} {L : Filter ι} {μ : ι → Measure Curve}
    {ν : Measure Curve} (η₀ η₁ : ℝ → ℝ)
    (h0 : Tendsto η₀ (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto η₁ (𝓝[>] 0) (𝓝 0))
    (h : ∀ δ : ℝ, 0 < δ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∀ᶠ i in L,
      ∃ π : Measure (Curve × Curve), IsProbabilityMeasure π ∧ π.map Prod.fst = μ i ∧
        π.map Prod.snd = ν ∧ π.real {p | ρ + η₁ δ ≤ Curve.fd p.1 p.2} ≤ η + η₀ δ) :
    WeakFor Curve.fd L μ ν :=
  weakFor_of_coupling_approx η₀ η₁ h0 h1 h

end IGBlueprint.Lib.N8_2Couple
