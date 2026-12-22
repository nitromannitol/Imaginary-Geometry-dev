import IGBlueprint.Fields
import LQGMetric.Field.StandardBorelDist
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! A conditional character identity known for every fixed test extends to tests chosen
measurably from the conditioning σ-algebra. This is the tool for card 15 of node 34.2. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Distributions Classical ENNReal BoundedContinuousFunction

namespace IGBlueprint.Lib.N34_2

open IGBlueprint

local instance (K : Compacts ℂ) : MeasurableSpace 𝓓^{⊤}_{K}(ℂ,ℝ) := borel _
local instance (K : Compacts ℂ) : BorelSpace 𝓓^{⊤}_{K}(ℂ,ℝ) := ⟨rfl⟩

/-- Pairing a distribution with a test of fixed compact support is jointly measurable. -/
theorem measurable_testPairing {U : Window} {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U) :
    Measurable fun p : 𝓓^{⊤}_{K}(ℂ,ℝ) × Fld U => p.2 (TestFunction.ofSupportedIn hK p.1) :=
  have hp : Measurable (Function.uncurry fun (f : 𝓓^{⊤}_{K}(ℂ,ℝ)) (H : Fld U) =>
      H (TestFunction.ofSupportedIn hK f)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun H => (map_continuous H).comp (TestFunction.ofSupportedInCLM ℝ hK).continuous)
      (fun _ => LQGMetric.measurable_distOn_apply _)
  hp

/-- The `L²` pairing of two tests with fixed compact support is continuous. -/
theorem continuous_testInner (K : Compacts ℂ) :
    Continuous fun p : 𝓓^{⊤}_{K}(ℂ,ℝ) × 𝓓^{⊤}_{K}(ℂ,ℝ) => ∫ z, p.1 z * p.2 z := by
  have e : (fun p : 𝓓^{⊤}_{K}(ℂ,ℝ) × 𝓓^{⊤}_{K}(ℂ,ℝ) => ∫ z, p.1 z * p.2 z) =
      fun p => ∫ z in (K : Set ℂ), p.1 z * p.2 z := by
    funext p
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [p.1.zero_on_compl hz, Pi.zero_apply, zero_mul]
  rw [e]
  let B := ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ
    (E := ℂ) (F := ℝ) (n := ⊤) (K := K)
  have hB : ∀ (f : 𝓓^{⊤}_{K}(ℂ,ℝ)) z, B f z = f z := fun _ _ => rfl
  have : Fact (volume (K : Set ℂ) < ∞) := ⟨K.isCompact.measure_lt_top⟩
  refine continuous_iff_continuousAt.2 fun p0 => ?_
  have h1 : ∀ᶠ p in 𝓝 p0, ‖B p.1‖ < ‖B p0.1‖ + 1 :=
    ((B.continuous.comp continuous_fst).norm.tendsto p0).eventually
      (eventually_lt_nhds (lt_add_one _))
  have h2 : ∀ᶠ p in 𝓝 p0, ‖B p.2‖ < ‖B p0.2‖ + 1 :=
    ((B.continuous.comp continuous_snd).norm.tendsto p0).eventually
      (eventually_lt_nhds (lt_add_one _))
  refine continuousAt_of_dominated
    (bound := fun _ => (‖B p0.1‖ + 1) * (‖B p0.2‖ + 1))
    (Eventually.of_forall fun p =>
      (p.1.continuous.mul p.2.continuous).aestronglyMeasurable) ?_ (integrable_const _)
    (Eventually.of_forall fun z => ?_)
  · filter_upwards [h1, h2] with p a1 a2
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, ← hB p.1 z, ← hB p.2 z]
    exact mul_le_mul (((B p.1).norm_coe_le_norm z).trans a1.le)
      (((B p.2).norm_coe_le_norm z).trans a2.le) (norm_nonneg _)
      (add_nonneg (norm_nonneg _) zero_le_one)
  · have c1 : Continuous fun p : 𝓓^{⊤}_{K}(ℂ,ℝ) × 𝓓^{⊤}_{K}(ℂ,ℝ) => B p.1 z :=
      (continuous_eval_const z).comp (B.continuous.comp continuous_fst)
    have c2 : Continuous fun p : 𝓓^{⊤}_{K}(ℂ,ℝ) × 𝓓^{⊤}_{K}(ℂ,ℝ) => B p.2 z :=
      (continuous_eval_const z).comp (B.continuous.comp continuous_snd)
    exact (c1.mul c2).continuousAt

/-- A character identity against all bounded continuous functions gives it on all sets. -/
theorem setIntegral_preimage_eq_of_bcf {Ω β : Type*} [MeasurableSpace Ω] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [HasOuterApproxClosed β]
    (μ : Measure Ω) [IsFiniteMeasure μ] {W : Ω → β} (hW : Measurable W) {Y : Ω → ℝ}
    (hY : Measurable Y) (hYb : ∀ y, |Y y| ≤ 1) (c : ℝ)
    (h : ∀ g : β →ᵇ ℝ, ∫ y, g (W y) * Y y ∂μ = c * ∫ y, g (W y) ∂μ)
    {T : Set β} (hT : MeasurableSet T) :
    ∫ y in W ⁻¹' T, Y y ∂μ = c * μ.real (W ⁻¹' T) := by
  set a : ℝ := |c| with ha
  have hYi : Integrable Y μ :=
    Integrable.of_bound hY.aestronglyMeasurable 1 (Eventually.of_forall fun y => hYb y)
  have hp : ∀ y, 0 ≤ Y y + 1 + a := fun y => by
    have := (abs_le.1 (hYb y)).1
    have := abs_nonneg c
    linarith
  have hq : 0 ≤ c + 1 + a := by
    have := neg_abs_le c
    linarith
  set d1 : Ω → ℝ≥0∞ := fun y => ENNReal.ofReal (Y y + 1 + a) with hd1
  set d2 : Ω → ℝ≥0∞ := fun _ => ENNReal.ofReal (c + 1 + a) with hd2
  have hd1m : Measurable d1 := ((hY.add_const _).add_const _).ennreal_ofReal
  have hd2m : Measurable d2 := measurable_const
  have : IsFiniteMeasure (μ.withDensity d1) :=
    isFiniteMeasure_withDensity_ofReal
      ((hYi.add (integrable_const 1)).add (integrable_const a)).2
  have : IsFiniteMeasure (μ.withDensity d2) :=
    isFiniteMeasure_withDensity_ofReal (integrable_const (c + 1 + a)).2
  have key : (μ.withDensity d1).map W = (μ.withDensity d2).map W := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    have hgm : Measurable fun y => g (W y) := g.continuous.measurable.comp hW
    have hgi : Integrable (fun y => g (W y)) μ :=
      Integrable.of_bound hgm.aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun y => g.norm_coe_le_norm _)
    have hgY : Integrable (fun y => g (W y) * Y y) μ :=
      Integrable.of_bound (hgm.mul hY).aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun y => by
          rw [norm_mul, Real.norm_eq_abs (Y y)]
          exact (mul_le_mul (g.norm_coe_le_norm _) (hYb y) (abs_nonneg _)
            (norm_nonneg _)).trans_eq (mul_one _))
    rw [integral_map hW.aemeasurable g.continuous.aestronglyMeasurable,
      integral_map hW.aemeasurable g.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hd1m
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hd2m
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have e1 : (fun y => (d1 y).toReal • g (W y)) =
        fun y => g (W y) * Y y + (1 + a) * g (W y) := by
      funext y
      rw [hd1, ENNReal.toReal_ofReal (hp y), smul_eq_mul]
      ring
    have e2 : (fun y => (d2 y).toReal • g (W y)) = fun y => (c + 1 + a) * g (W y) := by
      funext y
      rw [hd2, ENNReal.toReal_ofReal hq, smul_eq_mul]
    rw [e1, e2, integral_add hgY (hgi.const_mul _), h g, integral_const_mul,
      integral_const_mul]
    ring
  have hset := congrArg (fun ν : Measure β => ∫ _ in T, (1 : ℝ) ∂ν) key
  rw [setIntegral_map hT aestronglyMeasurable_const hW.aemeasurable,
    setIntegral_map hT aestronglyMeasurable_const hW.aemeasurable,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hd1m
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ (hW hT),
    setIntegral_withDensity_eq_setIntegral_toReal_smul hd2m
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ (hW hT)] at hset
  have e1 : (fun y => (d1 y).toReal • (1:ℝ)) = fun y => Y y + (1 + a) := by
    funext y
    rw [hd1, ENNReal.toReal_ofReal (hp y), smul_eq_mul, mul_one, add_assoc]
  have e2 : (fun y => (d2 y).toReal • (1:ℝ)) = fun _ => c + (1 + a) := by
    funext y
    rw [hd2, ENNReal.toReal_ofReal hq, smul_eq_mul, mul_one, add_assoc]
  rw [e1, e2, integral_add hYi.integrableOn (integrable_const _).integrableOn,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at hset
  linear_combination hset

/-- Simple approximations of a measurable map that only take values attained on `S`. -/
theorem exists_simple_approx {Ω P : Type*} [MeasurableSpace Ω] [TopologicalSpace P]
    [MetrizableSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P] (τ : Ω → P) (hτ : Measurable τ)
    (S : Set Ω) {x0 : Ω} (hx0 : x0 ∈ S) :
    ∃ τN : ℕ → SimpleFunc Ω P, (∀ N y, τN N y ∈ τ '' S) ∧
      ∀ y ∈ S, Tendsto (fun N => τN N y) atTop (𝓝 (τ y)) := by
  letI := TopologicalSpace.metrizableSpaceMetric P
  have h0 : τ x0 ∈ τ '' S := mem_image_of_mem τ hx0
  have : SeparableSpace (τ '' S) := (IsSeparable.of_separableSpace (τ '' S)).separableSpace
  refine ⟨fun N => SimpleFunc.approxOn τ hτ (τ '' S) (τ x0) h0 N,
    fun N y => SimpleFunc.approxOn_mem hτ h0 N y, fun y hy => ?_⟩
  exact SimpleFunc.tendsto_approxOn hτ h0 (subset_closure (mem_image_of_mem τ hy))

/-- The tests carried by one point: test functions, their Dirichlet tests and probes. -/
abbrev TestData (K : Compacts ℂ) (n r : ℕ) :=
  (Fin n → 𝓓^{⊤}_{K}(ℂ,ℝ)) × (Fin n → 𝓓^{⊤}_{K}(ℂ,ℝ)) × (Fin r → 𝓓^{⊤}_{K}(ℂ,ℝ))

/-- The pairing of a random field with a test of fixed compact support. -/
def testEval {Ω : Type*} {U : Window} {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U) (h : Ω → Fld U)
    (f : 𝓓^{⊤}_{K}(ℂ,ℝ)) (y : Ω) : ℝ :=
  h y (TestFunction.ofSupportedIn hK f)

/-- The probes of the remainder at frozen test data. -/
def testW {Ω : Type*} {U : Window} {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U) (h : Ω → Fld U)
    {n r : ℕ} (b : Ω → Fin r → ℝ) (p : TestData K n r) (y : Ω) : Fin r → ℝ := fun k =>
  b y k - (testEval hK h (p.2.2 k) y -
    ∑ i, testEval hK h (p.2.1 i) y * ∫ z, p.1 i z * p.2.2 k z)

/-- The character of the projected coefficients at frozen test data. -/
def testY {Ω : Type*} {U : Window} {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U) (h : Ω → Fld U)
    {n r : ℕ} (u : Fin n → ℝ) (p : TestData K n r) (y : Ω) : ℂ :=
  cis (∑ i, u i * testEval hK h (p.2.1 i) y)

theorem continuous_cis : Continuous cis := by
  unfold cis
  fun_prop

theorem norm_testY {Ω : Type*} {U : Window} {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U)
    (h : Ω → Fld U) {n r : ℕ} (u : Fin n → ℝ) (p : TestData K n r) (y : Ω) :
    ‖testY hK h u p y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem continuous_testEval {Ω : Type*} {U : Window} {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U)
    (h : Ω → Fld U) (y : Ω) : Continuous fun f : 𝓓^{⊤}_{K}(ℂ,ℝ) => testEval hK h f y :=
  (map_continuous (h y)).comp (TestFunction.ofSupportedInCLM ℝ hK).continuous

theorem measurable_testEval {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {U : Window}
    {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U) {h : Ω → Fld U} (hh : Measurable h)
    {f : α → 𝓓^{⊤}_{K}(ℂ,ℝ)} (hf : Measurable f) {e : α → Ω} (he : Measurable e) :
    Measurable fun a => testEval hK h (f a) (e a) :=
  (measurable_testPairing hK).comp (hf.prodMk (hh.comp he))

theorem continuous_testW {Ω : Type*} {U : Window} {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U)
    (h : Ω → Fld U) {n r : ℕ} (b : Ω → Fin r → ℝ) (y : Ω) :
    Continuous fun p : TestData K n r => testW hK h b p y := by
  have h1 : ∀ i : Fin n, Continuous fun p : TestData K n r => p.1 i := fun i =>
    (continuous_apply i).comp continuous_fst
  have h2 : ∀ i : Fin n, Continuous fun p : TestData K n r => p.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have h3 : ∀ k : Fin r, Continuous fun p : TestData K n r => p.2.2 k := fun k =>
    (continuous_apply k).comp (continuous_snd.comp continuous_snd)
  refine continuous_pi fun k => continuous_const.sub (Continuous.sub ?_
    (continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_))
  · exact (continuous_testEval hK h y).comp (h3 k)
  · exact (continuous_testEval hK h y).comp (h2 i)
  · exact (continuous_testInner K).comp ((h1 i).prodMk (h3 k))

theorem continuous_testY {Ω : Type*} {U : Window} {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U)
    (h : Ω → Fld U) {n r : ℕ} (u : Fin n → ℝ) (y : Ω) :
    Continuous fun p : TestData K n r => testY hK h u p y := by
  have h2 : ∀ i : Fin n, Continuous fun p : TestData K n r => p.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  exact continuous_cis.comp (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_testEval hK h y).comp (h2 i)))

theorem measurable_testW {Ω : Type*} [MeasurableSpace Ω] {U : Window} {K : Compacts ℂ}
    (hK : (K : Set ℂ) ⊆ U) {h : Ω → Fld U} (hh : Measurable h) {n r : ℕ}
    {b : Ω → Fin r → ℝ} (hb : Measurable b) :
    Measurable fun q : TestData K n r × Ω => testW hK h b q.1 q.2 := by
  have m1 : ∀ i : Fin n, Measurable fun q : TestData K n r × Ω => q.1.1 i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have m2 : ∀ i : Fin n, Measurable fun q : TestData K n r × Ω => q.1.2.1 i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have m3 : ∀ k : Fin r, Measurable fun q : TestData K n r × Ω => q.1.2.2 k := fun k =>
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hinner : Measurable fun q : 𝓓^{⊤}_{K}(ℂ,ℝ) × 𝓓^{⊤}_{K}(ℂ,ℝ) =>
      ∫ z, q.1 z * q.2 z := (continuous_testInner K).measurable
  refine measurable_pi_iff.2 fun k => ?_
  refine ((measurable_pi_apply k).comp (hb.comp measurable_snd)).sub
    (Measurable.sub (measurable_testEval hK hh (m3 k) measurable_snd)
      (Finset.measurable_sum _ fun i _ => Measurable.mul
        (measurable_testEval hK hh (m2 i) measurable_snd) (hinner.comp ((m1 i).prodMk (m3 k)))))

theorem measurable_testY {Ω : Type*} [MeasurableSpace Ω] {U : Window} {K : Compacts ℂ}
    (hK : (K : Set ℂ) ⊆ U) {h : Ω → Fld U} (hh : Measurable h) {n r : ℕ} (u : Fin n → ℝ) :
    Measurable fun q : TestData K n r × Ω => testY hK h u q.1 q.2 := by
  have m2 : ∀ i : Fin n, Measurable fun q : TestData K n r × Ω => q.1.2.1 i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  exact continuous_cis.measurable.comp (Finset.measurable_sum _ fun i _ =>
    Measurable.const_mul (measurable_testEval hK hh (m2 i) measurable_snd) _)

/-- An identity known at every frozen parameter passes to the parameter chosen measurably
from the conditioning σ-algebra. -/
theorem frozen_limit {Ω P : Type*} {G : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (hG : G ≤ m0) (μ : Measure Ω) [IsFiniteMeasure μ]
    [TopologicalSpace P] [MetrizableSpace P] [SecondCountableTopology P] [MeasurableSpace P]
    [BorelSpace P] {r : ℕ} (Wp : P → Ω → Fin r → ℝ) (Yp : P → Ω → ℂ)
    (hWm : Measurable fun q : P × Ω => Wp q.1 q.2) (hYm : Measurable fun q : P × Ω => Yp q.1 q.2)
    (hWc : ∀ y, Continuous fun p => Wp p y) (hYc : ∀ y, Continuous fun p => Yp p y)
    (hYn : ∀ p y, ‖Yp p y‖ = 1) {τ : Ω → P} (hτ : Measurable[G] τ)
    {S : Set Ω} (hS : MeasurableSet[G] S) {x0 : Ω} (hx0 : x0 ∈ S) (c : ℂ)
    (hfix : ∀ x ∈ S, ∀ D : Set Ω, MeasurableSet[G] D → D ⊆ S → ∀ g : (Fin r → ℝ) →ᵇ ℝ,
      ∫ y in D, (g (Wp (τ x) y) : ℂ) * Yp (τ x) y ∂μ = c * ∫ y in D, (g (Wp (τ x) y) : ℂ) ∂μ)
    (g : (Fin r → ℝ) →ᵇ ℝ) :
    ∫ y in S, (g (Wp (τ y) y) : ℂ) * Yp (τ y) y ∂μ =
      c * ∫ y in S, (g (Wp (τ y) y) : ℂ) ∂μ := by
  obtain ⟨τN, hτv, hτl⟩ := @exists_simple_approx Ω P G _ _ _ _ _ τ hτ S x0 hx0
  have hτNm : ∀ N, Measurable[G] (τN N) := fun N => @SimpleFunc.measurable Ω P G _ (τN N)
  have hNm : ∀ N, Measurable fun y => τN N y := fun N => (hτNm N).mono hG le_rfl
  have hSm : MeasurableSet S := hG S hS
  have hgc : Continuous fun w : Fin r → ℝ => (g w : ℂ) :=
    Complex.continuous_ofReal.comp g.continuous
  have hgn : ∀ w, ‖(g w : ℂ)‖ ≤ ‖g‖ := fun w => by
    rw [Complex.norm_real]
    exact g.norm_coe_le_norm w
  have hF1 : ∀ N, Measurable fun y => (g (Wp (τN N y) y) : ℂ) := fun N =>
    hgc.measurable.comp (hWm.comp ((hNm N).prodMk measurable_id))
  have hF2 : ∀ N, Measurable fun y => Yp (τN N y) y := fun N =>
    hYm.comp ((hNm N).prodMk measurable_id)
  have hstep : ∀ N, ∫ y in S, (g (Wp (τN N y) y) : ℂ) * Yp (τN N y) y ∂μ =
      c * ∫ y in S, (g (Wp (τN N y) y) : ℂ) ∂μ := by
    intro N
    have hi1 : Integrable (fun y => (g (Wp (τN N y) y) : ℂ)) μ :=
      Integrable.of_bound (hF1 N).aestronglyMeasurable ‖g‖ (Eventually.of_forall fun y => hgn _)
    have hi2 : Integrable (fun y => (g (Wp (τN N y) y) : ℂ) * Yp (τN N y) y) μ :=
      Integrable.of_bound ((hF1 N).mul (hF2 N)).aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun y => by
          rw [norm_mul, hYn, mul_one]
          exact hgn _)
    set D : P → Set Ω := fun p => S ∩ τN N ⁻¹' {p} with hD
    have hDG : ∀ p, MeasurableSet[G] (D p) := fun p =>
      @MeasurableSet.inter Ω G _ _ hS (hτNm N (measurableSet_singleton p))
    have hDm : ∀ p, MeasurableSet (D p) := fun p => hG _ (hDG p)
    have hU : S = ⋃ p ∈ @SimpleFunc.range Ω P G (τN N), D p := by
      ext y
      simp only [hD, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, exists_prop]
      exact ⟨fun hy => ⟨τN N y, @SimpleFunc.mem_range_self Ω P G (τN N) y, hy, rfl⟩, fun ⟨_, _, hy, _⟩ => hy⟩
    have hdis : Set.Pairwise (↑(@SimpleFunc.range Ω P G (τN N))) (Function.onFun Disjoint D) := by
      intro p _ q _ hpq
      refine disjoint_left.2 fun y hyp hyq => hpq ?_
      exact hyp.2.symm.trans hyq.2
    have hp : ∀ p ∈ @SimpleFunc.range Ω P G (τN N),
        ∫ y in D p, (g (Wp (τN N y) y) : ℂ) * Yp (τN N y) y ∂μ =
          c * ∫ y in D p, (g (Wp (τN N y) y) : ℂ) ∂μ := by
      intro p hpr
      obtain ⟨y0, rfl⟩ := (@SimpleFunc.mem_range Ω P G (τN N) p).1 hpr
      obtain ⟨x, hx, hxp⟩ := hτv N y0
      have e1 : ∫ y in D (τN N y0), (g (Wp (τN N y) y) : ℂ) * Yp (τN N y) y ∂μ =
          ∫ y in D (τN N y0), (g (Wp (τ x) y) : ℂ) * Yp (τ x) y ∂μ := by
        refine setIntegral_congr_fun (hDm _) fun y hy => ?_
        have h1 : τN N y = τ x := hy.2.trans hxp.symm
        simp only [h1]
      have e2 : ∫ y in D (τN N y0), (g (Wp (τN N y) y) : ℂ) ∂μ =
          ∫ y in D (τN N y0), (g (Wp (τ x) y) : ℂ) ∂μ := by
        refine setIntegral_congr_fun (hDm _) fun y hy => ?_
        have h1 : τN N y = τ x := hy.2.trans hxp.symm
        simp only [h1]
      rw [e1, e2]
      exact hfix x hx _ (hDG _) inter_subset_left g
    have s1 : ∀ F : Ω → ℂ, Integrable F μ →
        ∫ y in S, F y ∂μ = ∑ p ∈ @SimpleFunc.range Ω P G (τN N), ∫ y in D p, F y ∂μ := fun F hF => by
      conv_lhs => rw [hU]
      exact integral_biUnion_finset _ (fun p _ => hDm p) hdis (fun _ _ => hF.integrableOn)
    rw [s1 _ hi2, s1 _ hi1, Finset.mul_sum]
    exact Finset.sum_congr rfl hp
  have t1 : Tendsto (fun N => ∫ y in S, (g (Wp (τN N y) y) : ℂ) * Yp (τN N y) y ∂μ) atTop
      (𝓝 (∫ y in S, (g (Wp (τ y) y) : ℂ) * Yp (τ y) y ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun N => ((hF1 N).mul (hF2 N)).aestronglyMeasurable)
      (integrable_const _) (fun N => Eventually.of_forall fun y => ?_) ?_
    · rw [norm_mul, hYn, mul_one]
      exact hgn _
    · refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun y hy => ?_)
      exact (((hgc.comp (hWc y)).mul (hYc y)).tendsto (τ y)).comp (hτl y hy)
  have t2 : Tendsto (fun N => ∫ y in S, (g (Wp (τN N y) y) : ℂ) ∂μ) atTop
      (𝓝 (∫ y in S, (g (Wp (τ y) y) : ℂ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun N => (hF1 N).aestronglyMeasurable)
      (integrable_const _) (fun N => Eventually.of_forall fun y => hgn _) ?_
    refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun y hy => ?_)
    exact ((hgc.comp (hWc y)).tendsto (τ y)).comp (hτl y hy)
  rw [funext hstep] at t1
  exact tendsto_nhds_unique t1 (t2.const_mul c)

/-- A constant character identity against bounded continuous functions of `W` gives it on
every set of the form `S ∩ W ⁻¹' T`. -/
theorem setIntegral_inter_of_bcf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {r : ℕ} {W : Ω → Fin r → ℝ} (hW : Measurable W) {Y : Ω → ℂ}
    (hY : Measurable Y) (hYn : ∀ y, ‖Y y‖ ≤ 1) (S : Set Ω) (c : ℂ)
    (hg : ∀ g : (Fin r → ℝ) →ᵇ ℝ,
      ∫ y in S, (g (W y) : ℂ) * Y y ∂μ = c * ∫ y in S, (g (W y) : ℂ) ∂μ)
    {T : Set (Fin r → ℝ)} (hT : MeasurableSet T) :
    ∫ y in S ∩ W ⁻¹' T, Y y ∂μ = c * (μ.real (S ∩ W ⁻¹' T) : ℂ) := by
  have hYi : ∀ ν : Measure Ω, IsFiniteMeasure ν → Integrable Y ν := fun ν _ =>
    Integrable.of_bound hY.aestronglyMeasurable 1 (Eventually.of_forall hYn)
  have hgY : ∀ g : (Fin r → ℝ) →ᵇ ℝ,
      Integrable (fun y => (g (W y) : ℂ) * Y y) (μ.restrict S) := fun g =>
    Integrable.of_bound
      (((Complex.continuous_ofReal.comp g.continuous).measurable.comp hW).mul
        hY).aestronglyMeasurable ‖g‖ (Eventually.of_forall fun y => by
          rw [norm_mul, Complex.norm_real]
          exact (mul_le_mul (g.norm_coe_le_norm _) (hYn y) (norm_nonneg _)
            (norm_nonneg _)).trans_eq (mul_one _))
  have hpart : ∀ (L : ℂ →L[ℝ] ℝ), (∀ z, |L z| ≤ ‖z‖) → (∀ (t : ℝ) z, L ((t:ℂ) * z) = t * L z) →
      (∀ t : ℝ, L (c * (t:ℂ)) = L c * t) →
      ∫ y in W ⁻¹' T, L (Y y) ∂(μ.restrict S) = L c * (μ.restrict S).real (W ⁻¹' T) := by
    intro L hL hLm hLc
    refine setIntegral_preimage_eq_of_bcf (μ.restrict S) hW
      (L.continuous.measurable.comp hY) (fun y => (hL _).trans (hYn _)) (L c)
      (fun g => ?_) hT
    have h1 := congrArg L (hg g)
    rw [← L.integral_comp_comm (hgY g), integral_complex_ofReal, hLc] at h1
    simpa only [hLm, Function.comp_def] using h1
  have hre := hpart Complex.reCLM (fun z => Complex.abs_re_le_norm z)
    (fun t z => Complex.re_ofReal_mul t z) (fun t => Complex.re_mul_ofReal c t)
  have him := hpart Complex.imCLM (fun z => Complex.abs_im_le_norm z)
    (fun t z => Complex.im_ofReal_mul t z) (fun t => Complex.im_mul_ofReal c t)
  have hWT : MeasurableSet (W ⁻¹' T) := hW hT
  have hres : (μ.restrict S).restrict (W ⁻¹' T) = μ.restrict (S ∩ W ⁻¹' T) := by
    rw [Measure.restrict_restrict hWT, inter_comm]
  have hreal : (μ.restrict S).real (W ⁻¹' T) = μ.real (S ∩ W ⁻¹' T) := by
    rw [measureReal_restrict_apply hWT, inter_comm]
  rw [hres, hreal] at hre him
  have hYi' := hYi (μ.restrict (S ∩ W ⁻¹' T)) inferInstance
  apply Complex.ext
  · rw [Complex.re_mul_ofReal]
    exact (integral_re hYi').symm.trans hre
  · rw [Complex.im_mul_ofReal]
    exact (integral_im hYi').symm.trans him

/-- The identity at frozen test data: the character is constant over the σ-algebra of the
probes, on every conditioning subset of `S`. -/
theorem frozen_identity {Ω : Type*} {G : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (hG : G ≤ m0) (μ : Measure Ω) [IsFiniteMeasure μ]
    {U : Window} {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U) {h : Ω → Fld U} (hh : Measurable h)
    {n r : ℕ} (p : TestData K n r) {b : Ω → Fin r → ℝ} (hb : Measurable[G] b)
    {S : Set Ω} (u : Fin n → ℝ) (c : ℂ) (R : Fld U → Fld U)
    (hR : ∀ (H : Fld U) (φ : Test U), R H φ =
      H φ - ∑ i, H (TestFunction.ofSupportedIn hK (p.2.1 i)) * ∫ z, p.1 i z * φ z)
    (hfix : ∀ᵐ y ∂μ, y ∈ S →
      condExp (G ⊔ MeasurableSpace.comap (fun z => R (h z)) inferInstance) μ
        (testY hK h u p) y = c)
    {D : Set Ω} (hD : MeasurableSet[G] D) (hDS : D ⊆ S) (g : (Fin r → ℝ) →ᵇ ℝ) :
    ∫ y in D, (g (testW hK h b p y) : ℂ) * testY hK h u p y ∂μ =
      c * ∫ y in D, (g (testW hK h b p y) : ℂ) ∂μ := by
  have hRm : Measurable fun z => R (h z) := by
    refine measurable_iff_comap_le.2 ?_
    have : Measurable fun z => fun φ : Test U => R (h z) φ := by
      refine measurable_pi_iff.2 fun φ => ?_
      simp only [hR]
      exact ((LQGMetric.measurable_distOn_apply φ).comp hh).sub
        (Finset.measurable_sum _ fun i _ =>
          ((LQGMetric.measurable_distOn_apply _).comp hh).mul_const _)
    have h2 := this.comap_le
    rw [show (fun z => fun φ : Test U => R (h z) φ) =
      (fun H : Fld U => fun φ : Test U => H φ) ∘ (fun z => R (h z)) from rfl,
      ← MeasurableSpace.comap_comp] at h2
    exact h2
  have hDm : MeasurableSet D := hG D hD
  have hYm : Measurable (testY hK h u p) :=
    continuous_cis.measurable.comp (Finset.measurable_sum _ fun i _ => Measurable.const_mul
      ((LQGMetric.measurable_distOn_apply _).comp hh) _)
  have hYi : Integrable (testY hK h u p) μ :=
    Integrable.of_bound hYm.aestronglyMeasurable 1
      (Eventually.of_forall fun y => (norm_testY hK h u p y).le)
  have hgc : Continuous fun w : Fin r → ℝ => (g w : ℂ) :=
    Complex.continuous_ofReal.comp g.continuous
  have hgn : ∀ w, ‖(g w : ℂ)‖ ≤ ‖g‖ := fun w => by
    rw [Complex.norm_real]
    exact g.norm_coe_le_norm w
  set J := G ⊔ MeasurableSpace.comap (fun z => R (h z)) inferInstance with hJ
  have hJm : J ≤ m0 := sup_le hG hRm.comap_le
  have hGJ : G ≤ J := le_sup_left
  have hWJ : Measurable[J] (testW hK h b p) := by
    refine @measurable_pi_iff Ω (Fin r) (fun _ => ℝ) J _ _ |>.2 fun k => ?_
    have e : (fun y => testW hK h b p y k) = fun y => b y k -
        R (h y) (TestFunction.ofSupportedIn hK (p.2.2 k)) := by
      funext y
      rw [hR]
      rfl
    rw [e]
    have hbk : Measurable[J] fun y => b y k := ((measurable_pi_apply k).comp hb).mono hGJ le_rfl
    have hRk : Measurable[J] fun y => R (h y) (TestFunction.ofSupportedIn hK (p.2.2 k)) :=
      ((LQGMetric.measurable_distOn_apply _).comp
        (comap_measurable (fun z => R (h z)))).mono le_sup_right le_rfl
    exact hbk.sub hRk
  set Z : Ω → ℂ := D.indicator (fun y => (g (testW hK h b p y) : ℂ)) with hZ
  have hZJ : StronglyMeasurable[J] Z :=
    (hgc.measurable.comp hWJ).stronglyMeasurable.indicator (hGJ _ hD)
  have hZn : ∀ y, ‖Z y‖ ≤ ‖g‖ := fun y => (norm_indicator_le_norm_self _ _).trans (hgn _)
  have hZY : Integrable (fun y => Z y * testY hK h u p y) μ :=
    Integrable.of_bound ((hZJ.mono hJm).aestronglyMeasurable.mul
      hYm.aestronglyMeasurable) ‖g‖ (Eventually.of_forall fun y => by
        rw [norm_mul, norm_testY, mul_one]
        exact hZn y)
  have hpull := condExp_bilin_of_stronglyMeasurable_left (μ := μ) (m := J)
    (ContinuousLinearMap.mul ℝ ℂ) hZJ (g := testY hK h u p) hZY hYi
  have hmain : ∫ y, Z y * testY hK h u p y ∂μ = c * ∫ y, Z y ∂μ := by
    have e1 : ∫ y, (condExp J μ fun y => Z y * testY hK h u p y) y ∂μ =
        ∫ y, Z y * testY hK h u p y ∂μ := integral_condExp hJm
    rw [← e1, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hpull, hfix] with y h1 h2
    refine Eq.trans h1 ?_
    show Z y * (condExp J μ (testY hK h u p)) y = c * Z y
    by_cases hy : y ∈ D
    · rw [h2 (hDS hy), mul_comm]
    · rw [hZ, indicator_of_notMem hy, zero_mul, mul_zero]
  have l1 : ∫ y in D, (g (testW hK h b p y) : ℂ) * testY hK h u p y ∂μ =
      ∫ y, Z y * testY hK h u p y ∂μ := by
    rw [← integral_indicator hDm]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ D
    · simp only [hZ, indicator_of_mem hy]
    · simp only [hZ, indicator_of_notMem hy, zero_mul]
  have l2 : ∫ y in D, (g (testW hK h b p y) : ℂ) ∂μ = ∫ y, Z y ∂μ := by
    rw [← integral_indicator hDm]
  rw [l1, l2, hmain]

/-- A conditional character identity for every test frozen at a point of `S` holds for the
tests chosen measurably from the conditioning σ-algebra. -/
theorem random_test {Ω : Type*} {G m0 : MeasurableSpace Ω} (hG : G ≤ m0)
    (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    {U : Window} {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U)
    {h : Ω → Fld U} (hh : Measurable[m0] h) {n r : ℕ}
    (v ξ : Ω → Fin n → 𝓓^{⊤}_{K}(ℂ,ℝ)) (ψ : Ω → Fin r → 𝓓^{⊤}_{K}(ℂ,ℝ))
    (hv : Measurable[G] v) (hξ : Measurable[G] ξ) (hψ : Measurable[G] ψ)
    (b : Ω → Fin r → ℝ) (hb : Measurable[G] b)
    {S : Set Ω} (hS : MeasurableSet[G] S) (u : Fin n → ℝ) (c : ℂ)
    (R : Ω → Fld U → Fld U)
    (hR : ∀ x ∈ S, ∀ (H : Fld U) (φ : Test U), R x H φ =
      H φ - ∑ i, H (TestFunction.ofSupportedIn hK (ξ x i)) * ∫ z, v x i z * φ z)
    (hfix : ∀ x ∈ S, ∀ᵐ y ∂μ, y ∈ S →
      condExp (G ⊔ MeasurableSpace.comap (fun z => R x (h z)) inferInstance) μ
        (fun z => cis (∑ i, u i * h z (TestFunction.ofSupportedIn hK (ξ x i)))) y = c)
    {T : Set (Fin r → ℝ)} (hT : MeasurableSet T) :
    ∫ y in S ∩ (fun y => testW hK h b (v y, ξ y, ψ y) y) ⁻¹' T,
        testY hK h u (v y, ξ y, ψ y) y ∂μ =
      c * (μ.real (S ∩ (fun y => testW hK h b (v y, ξ y, ψ y) y) ⁻¹' T) : ℂ) := by
  rcases S.eq_empty_or_nonempty with hSe | ⟨x0, hx0⟩
  · simp [hSe]
  let τ : Ω → TestData K n r := fun x => (v x, ξ x, ψ x)
  have hτ : Measurable[G] τ := hv.prodMk (hξ.prodMk hψ)
  have hτ0 : Measurable[m0] τ := hτ.mono hG le_rfl
  have hbm : Measurable[m0] b := hb.mono hG le_rfl
  have hWm := measurable_testW (n := n) hK hh hbm
  have hYm := measurable_testY (r := r) hK hh u
  have hg := frozen_limit (m0 := m0) hG μ (testW hK h b) (testY hK h u) hWm hYm
    (continuous_testW hK h b) (continuous_testY hK h u) (norm_testY hK h u) hτ hS hx0 c
    (fun x hx D hD hDS g => frozen_identity (m0 := m0) hG μ hK hh (τ x) hb u c (R x) (hR x hx)
      (hfix x hx) hD hDS g)
  have hWmτ : Measurable[m0] fun y => testW hK h b (τ y) y :=
    Measurable.comp (g := fun q : TestData K n r × Ω => testW hK h b q.1 q.2)
      (f := fun y => (τ y, y)) hWm (hτ0.prodMk measurable_id)
  have hYmτ : Measurable[m0] fun y => testY hK h u (τ y) y :=
    Measurable.comp (g := fun q : TestData K n r × Ω => testY hK h u q.1 q.2)
      (f := fun y => (τ y, y)) hYm (hτ0.prodMk measurable_id)
  exact setIntegral_inter_of_bcf μ hWmτ hYmτ (fun y => (norm_testY hK h u _ _).le) S c hg hT

/-- Conditional expectation is constant on `S` if the integral identity holds on the finite
cylinders of the adjoined observation. -/
theorem condExp_of_cylinders {Ω ι : Type*} {G m0 : MeasurableSpace Ω} (hGle : G ≤ m0)
    {μ : @Measure Ω m0} [IsFiniteMeasure μ] {R : Ω → ι → ℝ} (hRm : Measurable[m0] R)
    {Y : Ω → ℂ} (hYi : Integrable Y μ) {S : Set Ω} (hSm : MeasurableSet[G] S) (c : ℂ)
    (hint : ∀ B : Set Ω, MeasurableSet[G] B → ∀ (s : Finset ι) (T : Set (s → ℝ)),
      MeasurableSet T →
      (∫ x in (B ∩ S) ∩ (fun y (i : s) => R y i) ⁻¹' T, Y x ∂μ) =
        c * (μ.real ((B ∩ S) ∩ (fun y (i : s) => R y i) ⁻¹' T))) :
    ∀ᵐ x ∂μ, x ∈ S → condExp (G ⊔ MeasurableSpace.comap R inferInstance) μ Y x = c := by
  set M := G ⊔ MeasurableSpace.comap R inferInstance with hM
  have hJle : M ≤ m0 := sup_le hGle hRm.comap_le
  have hGM : G ≤ M := le_sup_left
  have hSJ : MeasurableSet[M] S := hGM S hSm
  have hS0 : MeasurableSet[m0] S := hJle S hSJ
  set F : Ω → ℂ := S.indicator (fun x => Y x - c) with hF
  have hFi : Integrable F μ := (hYi.sub (integrable_const c)).indicator hS0
  set sys : Set (Set Ω) := {E | ∃ (B : Set Ω) (s : Finset ι) (T : Set (s → ℝ)),
    MeasurableSet[G] B ∧ MeasurableSet T ∧ E = B ∩ (fun y (i : s) => R y i) ⁻¹' T} with hsys
  have hbase : ∀ E ∈ sys, ∫ x in E, F x ∂μ = 0 := by
    rintro E ⟨B, s, T, hB, hT, rfl⟩
    have h := hint B hB s T hT
    have e : (B ∩ (fun y (i : s) => R y i) ⁻¹' T) ∩ S =
        (B ∩ S) ∩ (fun y (i : s) => R y i) ⁻¹' T := inter_right_comm _ _ _
    rw [hF, setIntegral_indicator hS0, e,
      integral_sub hYi.integrableOn (integrable_const c).integrableOn,
      h, setIntegral_const, Complex.real_smul, mul_comm, sub_self]
  have hsm : ∀ s : Finset ι, Measurable[M] fun y (i : s) => R y i := fun s =>
    have h1 : Measurable[M] R := (comap_measurable R).mono le_sup_right le_rfl
    @measurable_pi_iff Ω s (fun _ => ℝ) M _ _ |>.2 fun i => (measurable_pi_apply i.1).comp h1
  have hgen : M = MeasurableSpace.generateFrom sys := by
    refine le_antisymm (sup_le (fun B hB => ?_) ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨B, ∅, univ, hB, .univ, by simp⟩
    · conv_lhs => rw [show (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)) =
        MeasurableSpace.generateFrom (measurableCylinders fun _ : ι => ℝ) from
          generateFrom_measurableCylinders.symm, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨s, T, hT, rfl⟩ := (mem_measurableCylinders A).1 hA
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨univ, s, T, @MeasurableSet.univ Ω G, hT, (univ_inter _).symm⟩
    · rintro _ ⟨B, s, T, hB, hT, rfl⟩
      exact @MeasurableSet.inter Ω M _ _ (hGM B hB) (hsm s hT)
  have hpi : IsPiSystem sys := by
    rintro E ⟨B, s, T, hB, hT, rfl⟩ E' ⟨B', s', T', hB', hT', rfl⟩ -
    let p : (↥(s ∪ s') → ℝ) → (s → ℝ) := fun x i => x ⟨i.1, Finset.mem_union_left _ i.2⟩
    let p' : (↥(s ∪ s') → ℝ) → (s' → ℝ) := fun x i => x ⟨i.1, Finset.mem_union_right _ i.2⟩
    have hp : Measurable p := measurable_pi_iff.2 fun _ => measurable_pi_apply _
    have hp' : Measurable p' := measurable_pi_iff.2 fun _ => measurable_pi_apply _
    refine ⟨B ∩ B', s ∪ s', p ⁻¹' T ∩ p' ⁻¹' T', @MeasurableSet.inter Ω G _ _ hB hB',
      (hp hT).inter (hp' hT'), ?_⟩
    rw [inter_inter_inter_comm]
    rfl
  have htot : ∫ x, F x ∂μ = 0 := by
    rw [← setIntegral_univ]
    exact hbase univ ⟨univ, ∅, univ, @MeasurableSet.univ Ω G, .univ, by simp⟩
  have hall : ∀ E, MeasurableSet[M] E → ∫ x in E, F x ∂μ = 0 := by
    intro E hE
    refine MeasurableSpace.induction_on_inter (m := M)
      (C := fun E _ => ∫ x in E, F x ∂μ = 0) hgen hpi (by simp) (fun t ht => hbase t ht)
      (fun t ht h => ?_) (fun f hd hfm h => ?_) E hE
    · rw [setIntegral_compl (hJle t ht) hFi, htot, h, sub_zero]
    · rw [integral_iUnion (fun i => hJle _ (hfm i)) hd hFi.integrableOn]
      simp [h]
  have hce : F =ᵐ[μ] 0 → True := fun _ => trivial
  have h0 : condExp M μ F =ᵐ[μ] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hJle hFi
      (g := fun _ => (0:ℂ)) (fun s _ _ => (integrable_zero _ _ _).integrableOn)
      (fun s hs _ => ?_) aestronglyMeasurable_const).symm
    rw [hall s hs, integral_zero]
  have h1 : condExp M μ F =ᵐ[μ] S.indicator (condExp M μ (fun x => Y x - c)) :=
    condExp_indicator (hYi.sub (integrable_const c)) hSJ
  have h2 : condExp M μ (fun x => Y x - c) =ᵐ[μ] fun x => condExp M μ Y x - c := by
    have := condExp_sub (μ := μ) hYi (integrable_const c) M
    filter_upwards [this] with x hx
    refine Eq.trans hx ?_
    rw [Pi.sub_apply, condExp_const hJle]
  filter_upwards [h0, h1, h2] with x a0 a1 a2 hx
  rw [a1, indicator_of_mem hx, a2] at a0
  exact sub_eq_zero.1 a0

end IGBlueprint.Lib.N34_2
