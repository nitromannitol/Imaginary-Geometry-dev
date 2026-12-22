import IGBlueprint.Lib.N11_1RepSum
import IGBlueprint.Lib.N27_1FinCond

/-! # Node 11.1, the law of the field given the record: countably many tests are enough -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex TopologicalSpace
open scoped NNReal ENNReal Classical Distributions

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint IGBlueprint.Lib.N11_1FinRec
open IGBlueprint.Lib.N11_1FinKer (offCov)
open IGBlueprint.Lib.N4_1Kernel (measurable_cexp_test norm_cexp_test continuous_charGaussian)
open InteractingSLE

/-! ### A countable family of tests -/

/-- Finite unions of balls from a countable family. -/
def cK (s : Finset (ℕ × ℕ)) : Compacts ℂ :=
  ⟨⋃ p ∈ s, Metric.closedBall (denseSeq ℂ p.1) (1 / ((p.2 : ℝ) + 1)),
    s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _⟩

theorem exists_cK {C U : Set ℂ} (hC : IsCompact C) (hU : IsOpen U) (h : C ⊆ U) :
    ∃ s, C ⊆ (cK s : Set ℂ) ∧ (cK s : Set ℂ) ⊆ U := by
  have key : ∀ x ∈ C, ∃ p : ℕ × ℕ, x ∈ Metric.ball (denseSeq ℂ p.1) (1 / ((p.2 : ℝ) + 1)) ∧
      Metric.closedBall (denseSeq ℂ p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U := by
    intro x hx
    obtain ⟨d, hd, hdU⟩ := Metric.isOpen_iff.1 hU x (h hx)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < d / 2 by positivity)
    obtain ⟨i, hi⟩ := (denseRange_denseSeq ℂ).exists_dist_lt x
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    refine ⟨(i, n), hi, fun y hy => hdU ?_⟩
    have h1 : dist y (denseSeq ℂ i) ≤ 1 / ((n : ℝ) + 1) := hy
    have h2 := dist_triangle_right y x (denseSeq ℂ i)
    exact Metric.mem_ball.2 (by linarith)
  choose! p hp hpU using key
  obtain ⟨t, ht, htC⟩ := hC.elim_nhds_subcover
    (fun x => Metric.ball (denseSeq ℂ (p x).1) (1 / (((p x).2 : ℝ) + 1)))
    fun x hx => Metric.isOpen_ball.mem_nhds (hp x hx)
  refine ⟨t.image p, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htC hx)
    exact mem_iUnion₂.2 ⟨p y, Finset.mem_image_of_mem p hy, Metric.ball_subset_closedBall hxy⟩
  · refine iUnion₂_subset fun q hq => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    exact hpU y (ht y hy)

/-- The labels of the tests. -/
abbrev Tix := {s : Finset (ℕ × ℕ) // (cK s : Set ℂ) ⊆ hWin} × ℕ

/-- A countable family of tests which is dense for each support. -/
def tst (i : Tix) : HTest :=
  TestFunction.ofSupportedIn i.1.2 (denseSeq 𝓓^{⊤}_{cK i.1.1}(ℂ, ℝ) i.2)

theorem tst_supp (i : Tix) : tsupport (tst i) ⊆ (cK i.1.1 : Set ℂ) := by
  refine closure_minimal (fun x hx => ?_) (cK i.1.1).isCompact.isClosed
  by_contra h
  exact hx ((denseSeq 𝓓^{⊤}_{cK i.1.1}(ℂ, ℝ) i.2).zero_on_compl h)

/-- Every test is a limit of tests of the family with support in a compact neighborhood. -/
theorem exists_tst {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ hWin) {φ : HTest} (hφ : tsupport φ ⊆ U) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ U ∧ tsupport φ ⊆ K ∧ ∃ j : ℕ → Tix,
      (∀ i, tsupport (tst (j i)) ⊆ K) ∧ Tendsto (fun i => tst (j i)) atTop (𝓝 φ) := by
  obtain ⟨s, h1, h2⟩ := exists_cK φ.hasCompactSupport.isCompact hU hφ
  have h3 : (cK s : Set ℂ) ⊆ hWin := h2.trans hUH
  let ψ : 𝓓^{⊤}_{cK s}(ℂ, ℝ) :=
    ⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (h1 h)⟩
  have hψ : TestFunction.ofSupportedIn h3 ψ = φ := by ext; rfl
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_denseSeq 𝓓^{⊤}_{cK s}(ℂ, ℝ) ψ)
  choose j hj using hx
  refine ⟨cK s, (cK s).isCompact, h2, h1, fun i => (⟨s, h3⟩, j i), fun i => tst_supp _, ?_⟩
  have h4 := ((TestFunction.ofSupportedInCLM ℝ h3).continuous.tendsto ψ).comp hlim
  rw [show (TestFunction.ofSupportedInCLM ℝ h3) ψ = φ from hψ] at h4
  refine h4.congr fun i => ?_
  rw [Function.comp_apply, ← hj i]
  rfl

/-! ### Continuity in the test -/

theorem tendsto_mean {m : ℂ → ℝ} {U K : Set ℂ} (hm : ContinuousOn m U) (hK : IsCompact K) (hKU : K ⊆ U)
    {φ : HTest} {ψ : ℕ → HTest} (hφ : tsupport φ ⊆ K) (hψ : ∀ i, tsupport (ψ i) ⊆ K)
    (h : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun i => ∫ z, m z * ψ i z) atTop (𝓝 (∫ z, m z * φ z)) := by
  have hi : Integrable (K.indicator m) :=
    ((hm.mono hKU).integrableOn_compact hK).integrable_indicator hK.isClosed.measurableSet
  have hr := N25_2.regular_apply (W := hWin) (hi.locallyIntegrable.locallyIntegrableOn _)
  have e : ∀ χ : HTest, tsupport χ ⊆ K → regular hWin (K.indicator m) χ = ∫ z, m z * χ z := fun χ hχ => by
    rw [hr]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ K
    · simp only [indicator_of_mem hz]
    · have : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hχ h)
      simp only [this, mul_zero]
  have h1 : Tendsto (fun i => regular hWin (K.indicator m) (ψ i)) atTop
      (𝓝 (regular hWin (K.indicator m) φ)) :=
    ((regular hWin (K.indicator m)).continuous.tendsto φ).comp h
  rw [e φ hφ] at h1
  exact h1.congr fun i => e _ (hψ i)

/-- The variance at the end of a path. -/
def Qe (a : Stage) (T : ℝ≥0∞) (φ : HTest) : ℝ := ⨅ j : ℕ, offCov a (min T (j : ℝ≥0∞)).toNNReal φ

theorem tendsto_Qe {a : Stage} (ha : Continuous a.η) (T : ℝ≥0∞) (φ : HTest) :
    Tendsto (fun j : ℕ => offCov a (min T (j : ℝ≥0∞)).toNNReal φ) atTop (𝓝 (Qe a T φ)) := by
  refine tendsto_atTop_ciInf (fun i j h => offCov_anti ha ?_ φ)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact offCov_nonneg ha _ φ⟩
  exact ENNReal.toNNReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) (min_le_right _ _))
    (min_le_min_left _ (by exact_mod_cast h))

theorem Qe_nonneg {a : Stage} (ha : Continuous a.η) (T : ℝ≥0∞) (φ : HTest) : 0 ≤ Qe a T φ :=
  le_ciInf fun _ => offCov_nonneg ha _ φ

theorem Qe_smul {a : Stage} (ha : Continuous a.η) (T : ℝ≥0∞) (c : ℝ) (φ : HTest) :
    Qe a T (c • φ) = c ^ 2 * Qe a T φ := by
  refine tendsto_nhds_unique (tendsto_Qe ha T (c • φ)) (((tendsto_Qe ha T φ).const_mul _).congr fun j => ?_)
  exact (offCov_smul ha _ c φ).symm

theorem Qe_cont {a : Stage} (ha : Continuous a.η) (T : ℝ≥0∞) {φ : HTest} {ψ : ℕ → HTest}
    (hψ : Tendsto ψ atTop (𝓝 φ)) : Tendsto (fun i => Qe a T (ψ i)) atTop (𝓝 (Qe a T φ)) := by
  have h0 : Tendsto (fun i => ψ i - φ) atTop (𝓝 0) := by simpa using hψ.sub_const φ
  have h1 := N27_1Fin.tendsto_cov_top N7_1F.hWin_adm h0
  have h2 : Tendsto (fun i => Real.sqrt (greenCov (points hWin) (ψ i - φ : HTest) (ψ i - φ : HTest)))
      atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp h1
    rw [Real.sqrt_zero] at this
    exact this
  have key : ∀ (t : ℝ≥0) (χ χ' : HTest), |Real.sqrt (offCov a t χ) - Real.sqrt (offCov a t χ')| ≤
      Real.sqrt (greenCov (points hWin) (χ - χ' : HTest) (χ - χ' : HTest)) := fun t χ χ' => by
    have hD := isOpen_off ha t
    have hDH := off_subset a t
    have hi : ∀ χ : HTest, offCov a t χ =
        ‖QuantumZipper.Thm11Asm.covVec (IGBlueprint.H \ (IGBlueprint.H ∩ a.track t)) χ‖ ^ 2 := fun χ => by
      rw [← real_inner_self_eq_norm_sq]
      exact LocalSets.zeroGFFTestCov_eq_inner_covVec hD hDH χ χ
    rw [hi, hi, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← LocalSets.covVec_sub hD hDH]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← hi]
    exact LocalSets.zeroGFFTestCov_mono hD QuantumZipper.isOpen_H hDH subset_rfl _
  have h3 : ∀ i, |Real.sqrt (Qe a T (ψ i)) - Real.sqrt (Qe a T φ)| ≤
      Real.sqrt (greenCov (points hWin) (ψ i - φ : HTest) (ψ i - φ : HTest)) := fun i => by
    have a1 := (Real.continuous_sqrt.tendsto _).comp (tendsto_Qe ha T (ψ i))
    have a2 := (Real.continuous_sqrt.tendsto _).comp (tendsto_Qe ha T φ)
    exact le_of_tendsto (a1.sub a2).abs (Eventually.of_forall fun j => key _ _ _)
  have h4 : Tendsto (fun i => Real.sqrt (Qe a T (ψ i))) atTop (𝓝 (Real.sqrt (Qe a T φ))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) h3 h2
  have h5 := h4.pow 2
  simpa only [Real.sq_sqrt (Qe_nonneg ha T _)] using h5

/-! ### The Gaussian law at all tests -/

theorem gauss_one {Γ : Measure HField} [IsProbabilityMeasure Γ] {φ : HTest} {μ v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t : ℝ, ∫ g : HField, cexp (I * ((g (t • φ) : ℝ) : ℂ)) ∂Γ = charGaussian (t * μ) (t ^ 2 * v)) :
    Integrable (fun g : HField => g φ) Γ ∧ ∫ g : HField, g φ ∂Γ = μ := by
  have hm : Measurable fun g : HField => g φ := LQGMetric.measurable_distOn_apply φ
  have e : Γ.map (fun g : HField => g φ) = gaussianReal μ v.toNNReal := by
    have : IsProbabilityMeasure (Γ.map fun g : HField => g φ) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_gaussianReal, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    have h1 := h t
    unfold charGaussian at h1
    rw [Real.coe_toNNReal _ hv]
    convert h1 using 2
    · funext g
      rw [map_smul, smul_eq_mul]
      push_cast
      ring_nf
    · push_cast
      ring
  constructor
  · have h2 : Integrable (fun x : ℝ => x) (Γ.map fun g : HField => g φ) := by
      rw [e]; exact (memLp_id_gaussianReal 1).integrable le_rfl
    exact h2.comp_measurable hm
  · have h2 := integral_id_gaussianReal (μ := μ) (v := v.toNNReal)
    rw [← e, integral_map hm.aemeasurable (by fun_prop)] at h2
    exact h2

/-- **The law at the countable family gives the law at all tests.** -/
theorem law_all {Γ : Measure HField} [IsProbabilityMeasure Γ] {a : Stage} (ha : Continuous a.η)
    {T : ℝ≥0∞} {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ hWin) {m : ℂ → ℝ} (hm : Harmonic U m)
    (h : ∀ i : Tix, tsupport (tst i) ⊆ U → ∫ g : HField, cexp (I * ((g (tst i) : ℝ) : ℂ)) ∂Γ =
      charGaussian (∫ z, m z * tst i z) (Qe a T (tst i))) (φ : HTest) (hφ : tsupport φ ⊆ U) :
    Integrable (fun g : HField => g φ) Γ ∧ ∫ g : HField, g φ ∂Γ = ∫ z, m z * φ z ∧
      ∫ g : HField, cexp (I * ((g φ : ℝ) : ℂ)) ∂Γ = charGaussian (∫ z, m z * φ z) (Qe a T φ) := by
  have key : ∀ φ : HTest, tsupport φ ⊆ U → ∫ g : HField, cexp (I * ((g φ : ℝ) : ℂ)) ∂Γ =
      charGaussian (∫ z, m z * φ z) (Qe a T φ) := by
    intro φ hφ
    obtain ⟨K, hK, hKU, hφK, j, hj, hlim⟩ := exists_tst hU hUH hφ
    have hL : Tendsto (fun k => ∫ g : HField, cexp (I * ((g (tst (j k)) : ℝ) : ℂ)) ∂Γ)
        atTop (𝓝 (∫ g : HField, cexp (I * ((g φ : ℝ) : ℂ)) ∂Γ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun k => (measurable_cexp_test _).aestronglyMeasurable) (integrable_const _)
        (fun k => Eventually.of_forall fun g => norm_cexp_test _ _) (Eventually.of_forall fun g => ?_)
      have h1 : Tendsto (fun k => g (tst (j k))) atTop (𝓝 (g φ)) := (g.continuous.tendsto φ).comp hlim
      exact (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp h1)).cexp
    have hR := (continuous_charGaussian.tendsto _).comp
      ((tendsto_mean (fun z hz => (hm z hz).1.continuousAt.continuousWithinAt) hK hKU hφK hj hlim).prodMk_nhds
        (Qe_cont ha T hlim))
    refine tendsto_nhds_unique hL (hR.congr fun k => ?_)
    exact (h (j k) ((hj k).trans hKU)).symm
  have h1 := gauss_one (Γ := Γ) (φ := φ) (Qe_nonneg ha T φ) (μ := ∫ z, m z * φ z) fun t => by
    have hs : tsupport (t • φ : HTest) ⊆ U := (tsupport_smul_subset_right (fun _ => t) φ).trans hφ
    rw [key _ hs, Qe_smul ha]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show m z * (t * φ z) = t * (m z * φ z)
    ring
  exact ⟨h1.1, h1.2, key φ hφ⟩

end IGBlueprint.Lib.N11_1Rep
