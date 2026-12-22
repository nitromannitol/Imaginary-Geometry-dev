import IGBlueprint.Lib.N22_1FinSel
import IGBlueprint.Lib.N22_1FinDictB
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Node 22.1: choosing the pieces of the dictionary from the past

The event that a closed set misses the trace at a stop belongs to the past at the stop
(`miss_set`). A first good index is measurable (`exists_first`). Along measurable indices the small
pieces of a test vanish in the limit, on the plane (`lim_chi`) and for the proper field (`lim_xi`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

section Hit

variable {p : Seed} {ν : Measure (PlanePair p)}

theorem fst_set {τ : PlaneRay → ℝ} (hm : AEMeasurable (hist (p := p) τ) ν)
    {D : Set (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord)} (hD : MeasurableSet D) :
    ∃ S, MeasurableSet[Fst ν τ] S ∧ ∀ᵐ x ∂ν, x ∈ S ↔ hist τ x ∈ D := by
  have h : ∀ᵐ x ∂ν, x ∈ (hm.mk _) ⁻¹' D ↔ hist τ x ∈ D := by
    filter_upwards [hm.ae_eq_mk] with x hx
    rw [mem_preimage, ← hx]
  exact ⟨_, mem_readSigma.2 ⟨hm.measurable_mk hD, D, hD, h⟩, h⟩

/-- A closed set off the origin is met by a path from the origin exactly when the distance is
arbitrarily small at rational times. -/
theorem hit_iff {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) {C : Set ℂ}
    (hC : IsClosed C) (hCn : C.Nonempty) (h0C : (0 : ℂ) ∉ C) (t : ℝ) :
    (∃ s ≤ t, η s ∈ C) ↔ ∀ k : ℕ, ∃ q : ℚ, Metric.infDist (η (min q t)) C < 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro ⟨s, hs, hsC⟩ k
    have hc : Continuous fun u => Metric.infDist (η (min u t)) C :=
      (Metric.continuous_infDist_pt C).comp (hη.comp (continuous_id.min continuous_const))
    have ho : IsOpen {u : ℝ | Metric.infDist (η (min u t)) C < 1 / ((k : ℝ) + 1)} :=
      isOpen_lt hc continuous_const
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨s, by
      show Metric.infDist (η (min s t)) C < _
      rw [min_eq_left hs, Metric.infDist_zero_of_mem hsC]
      positivity⟩
    exact ⟨q, hq⟩
  · intro h
    choose q hq using h
    -- the times are bounded below
    have hd : 0 < Metric.infDist 0 C := (hC.notMem_iff_infDist_pos hCn).1 h0C
    have h1 : ∀ᶠ s in atBot, Metric.infDist 0 C / 2 < Metric.infDist (η s) C := by
      have h2 := ((Metric.continuous_infDist_pt C).tendsto 0).comp h0
      exact h2.eventually_const_lt (by linarith)
    obtain ⟨B, hB⟩ := eventually_atBot.1 h1
    have h3 : ∀ᶠ k : ℕ in atTop, min (q k : ℝ) t ∈ Icc (min B t) t := by
      have h4 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [h4.eventually_lt_const (show 0 < Metric.infDist 0 C / 2 by linarith)] with k hk
      refine ⟨?_, min_le_right _ _⟩
      by_contra h5
      push Not at h5
      have h6 : min (q k : ℝ) t ≤ B := (h5.trans_le (min_le_left _ _)).le
      linarith [hB _ h6, hq k]
    obtain ⟨s, hs, φ, hφ, hφs⟩ := isCompact_Icc.tendsto_subseq' h3.frequently
    refine ⟨s, hs.2, ?_⟩
    refine (hC.mem_iff_infDist_zero hCn).2 ?_
    have h4 : Tendsto (fun k => Metric.infDist (η (min (q (φ k)) t)) C) atTop
        (𝓝 (Metric.infDist (η s) C)) :=
      ((Metric.continuous_infDist_pt C).comp hη |>.tendsto s).comp hφs
    have h5 : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact le_antisymm (le_of_tendsto_of_tendsto' h4 h5 fun k => (hq _).le) Metric.infDist_nonneg

/-- **Missing a closed set belongs to the past.** -/
theorem miss_set (hp : p.good) (hJ : PlanePrescription p ν) {τ : PlaneRay → ℝ}
    (hτ : RecordStop (ν.map Prod.fst) PlaneRay.past τ) {C : Set ℂ} (hC : IsClosed C) :
    ∃ S, MeasurableSet[Fst ν τ] S ∧ ∀ᵐ x ∂ν, x ∈ S ↔ C ⊆ x.1.outside (τ x.1) := by
  by_cases h0 : (0 : ℂ) ∈ C
  · exact ⟨∅, @MeasurableSet.empty _ (Fst ν τ), Eventually.of_forall fun x =>
      ⟨fun h => h.elim, fun h => (h h0 (mem_insert _ _)).elim⟩⟩
  rcases C.eq_empty_or_nonempty with he | hne
  · exact ⟨univ, @MeasurableSet.univ _ (Fst ν τ), Eventually.of_forall fun x =>
      ⟨fun _ => by rw [he]; exact empty_subset _, fun _ => mem_univ _⟩⟩
  let D : Set (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) :=
    ⋂ k : ℕ, ⋃ q : ℚ, {y | Metric.infDist (y.2.1 q).2.2 C < 1 / ((k : ℝ) + 1)}
  have hD : MeasurableSet D := by
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => ?_
    have h1 : Measurable fun y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => (y.2.1 q).2.2 :=
      ((measurable_pi_apply (q : ℝ)).comp measurable_snd.fst).snd.snd
    exact measurableSet_lt ((Metric.continuous_infDist_pt C).measurable.comp h1) measurable_const
  obtain ⟨S, hS, hSD⟩ := fst_set (aem_hist hp hJ hτ) hD.compl
  refine ⟨S, hS, ?_⟩
  filter_upwards [hSD, hJ.2.2.1] with x h1 h2
  rw [h1, mem_compl_iff]
  have h3 := hit_iff (N21_3Fin.admissible_cont h2).1.2 (h2.2 0).1.1 hC hne h0 (τ x.1)
  have h4 : hist τ x ∈ D ↔ ∃ s ≤ τ x.1, x.1.η s ∈ C := by
    rw [h3]; simp only [D, mem_iInter, mem_iUnion]; rfl
  rw [h4]
  constructor
  · intro h z hz hzt
    rcases hzt with rfl | ⟨s, hs, rfl⟩
    · exact h0 hz
    · exact h ⟨s, hs, hz⟩
  · rintro h ⟨s, hs, hz⟩
    exact h hz (Or.inr ⟨s, hs, rfl⟩)

end Hit

/-- the first index of a countable family of events -/
theorem exists_first {Ω : Type} {F : MeasurableSpace Ω} {S : ℕ → Set Ω}
    (hS : ∀ j, MeasurableSet (S j)) :
    ∃ ι : Ω → ℕ, Measurable ι ∧ ∀ x, (∃ j, x ∈ S j) → x ∈ S (ι x) := by
  classical
  have hex : ∀ x, ∃ j, x ∈ S j ∨ ∀ i, x ∉ S i := fun x => by
    by_cases h : ∃ j, x ∈ S j
    · exact ⟨h.choose, Or.inl h.choose_spec⟩
    · exact ⟨0, Or.inr fun i hi => h ⟨i, hi⟩⟩
  refine ⟨fun x => Nat.find (hex x), measurable_find hex fun j => ?_, fun x hx => ?_⟩
  · refine (hS j).union ?_
    have h1 : {x | ∀ i, x ∉ S i} = ⋂ i, (S i)ᶜ := by ext x; simp
    have h2 : MeasurableSet {x | ∀ i, x ∉ S i} := by
      rw [h1]; exact MeasurableSet.iInter fun i => (hS i).compl
    exact h2
  · rcases Nat.find_spec (hex x) with h | h
    · exact h
    · exact (h _ hx.choose_spec).elim

/-- integrals which agree on the fibres of an index agree -/
theorem integral_fibers {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ι : Ω → ℕ}
    (hι : Measurable ι) {f g : Ω → ℂ} (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ j, ∫ x in ι ⁻¹' {j}, f x ∂P = ∫ x in ι ⁻¹' {j}, g x ∂P) :
    ∫ x, f x ∂P = ∫ x, g x ∂P := by
  have hu : ⋃ j, ι ⁻¹' {j} = univ := by ext x; simp
  have hd : Pairwise (Function.onFun Disjoint fun j => ι ⁻¹' {j}) := fun i j hij =>
    Disjoint.preimage ι (disjoint_singleton.2 hij)
  have hm : ∀ j, MeasurableSet (ι ⁻¹' {j}) := fun j => hι (measurableSet_singleton j)
  have h1 := hasSum_integral_iUnion (μ := P) (f := f) hm hd hf.integrableOn
  have h2 := hasSum_integral_iUnion (μ := P) (f := g) hm hd hg.integrableOn
  rw [hu, Measure.restrict_univ] at h1 h2
  simp only [h] at h1
  exact h1.unique h2

/-- a countable family composed with an index -/
theorem aesm_index {Ω E : Type} {F : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} {ι : Ω → ℕ} (hι : Measurable[F] ι) {f : ℕ → Ω → E}
    (hf : ∀ j, AEStronglyMeasurable[F] (f j) P) :
    AEStronglyMeasurable[F] (fun x => f (ι x) x) P := by
  have h1 : Measurable[F] fun x => (hf (ι x)).mk (f (ι x)) x := by
    have h2 : @Measurable (ℕ × Ω) E (@Prod.instMeasurableSpace ℕ Ω _ F) _
        fun y => (hf y.1).mk (f y.1) y.2 :=
      @measurable_from_prod_countable_right ℕ Ω E _ F _ _ _ _
        fun j => (hf j).stronglyMeasurable_mk.measurable
    exact h2.comp (@meas_prod Ω ℕ Ω F _ F _ _ hι (@measurable_id Ω F))
  refine ⟨_, h1.stronglyMeasurable, ?_⟩
  filter_upwards [ae_all_iff.2 fun j => (hf j).ae_eq_mk] with x hx using hx _

/-- **Gluing conditionally Gaussian variables along an index of the past.** -/
theorem CG.glue {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : G ≤ mΩ) {Y v : ℕ → Ω → ℝ} (h : ∀ j, CG P G (Y j) (v j))
    {ι : Ω → ℕ} (hι : Measurable[G] ι) :
    CG P G (fun x => Y (ι x) x) fun x => v (ι x) x := by
  have hm : AEStronglyMeasurable (fun x => Y (ι x) x) P :=
    aesm_index (F := mΩ) (hι.mono hG le_rfl) fun j => (h j).meas.aestronglyMeasurable
  have hv : AEStronglyMeasurable[G] (fun x => v (ι x) x) P := aesm_index hι fun j => (h j).vm
  refine ⟨hm.aemeasurable, hv, ?_, fun s S hS => ?_⟩
  · filter_upwards [ae_all_iff.2 fun j => (h j).nn] with x hx using hx _
  · have hc : Continuous fun x : ℝ => ((Real.exp (-(s ^ 2 * x / 2)) : ℝ) : ℂ) := by fun_prop
    refine integral_fibers (P := P.restrict S) (hι.mono hG le_rfl) ?_ ?_ fun j => ?_
    · exact Integrable.of_bound ((continuous_cis'.measurable.comp_aemeasurable
        (hm.aemeasurable.const_mul s)).aestronglyMeasurable.restrict) 1
          (Eventually.of_forall fun x => (norm_cis1 _).le)
    · refine Integrable.of_bound (hc.comp_aestronglyMeasurable (hv.mono hG)).restrict 1 ?_
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_all_iff.2 fun j => (h j).nn] with x hx
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by have := hx (ι x); have := sq_nonneg s; nlinarith)
    · have hj : MeasurableSet[G] (ι ⁻¹' {j}) := hι (measurableSet_singleton j)
      rw [Measure.restrict_restrict (hG _ hj)]
      have h1 := (h j).char s _ (@MeasurableSet.inter _ G _ _ hj hS)
      have hm' : MeasurableSet (ι ⁻¹' {j} ∩ S) := hG _ (@MeasurableSet.inter _ G _ _ hj hS)
      refine Eq.trans (setIntegral_congr_fun hm' fun x hx => ?_) (h1.trans
        (setIntegral_congr_fun hm' fun x hx => ?_))
      · show cis (s * Y (ι x) x) = _
        rw [show ι x = j from hx.1]
      · show _ = ((Real.exp (-(s ^ 2 * v (ι x) x / 2)) : ℝ) : ℂ)
        rw [show ι x = j from hx.1]

/-- the lift of the plane field minus the mean of the matching integer -/
def rest {p : Seed} (M : PlanePair p → PlaneField) (φ : TestC) (x : PlanePair p) : ℝ :=
  dif Prod.snd M φ x - p.r * nIdx p.r (fun k => dif Prod.snd M (nearTest k) x) * mass φ

theorem lim_chi {p : Seed} {ν : Measure (PlanePair p)} (hp : p.good) (hJ : PlanePrescription p ν)
    {τ : PlaneRay → ℝ} {M : PlanePair p → PlaneField} {n : PlanePair p → ℤ} (h : StopData ν τ M n)
    {χ : ℕ → ℕ → TestC} {ι : ℕ → PlanePair p → ℕ} (hι : ∀ k, Measurable[Fst ν τ] (ι k))
    (hv : ∀ᵐ x ∂ν, ∀ k, greenCov (x.1.outside (τ x.1)) (χ k (ι k x)) (χ k (ι k x)) ≤ (1 / 4) ^ k) :
    ∀ᵐ x ∂ν, Tendsto (fun k => rest M (χ k (ι k x)) x) atTop (𝓝 0) := by
  have := hJ.1
  have h1 : ∀ φ : TestC, CG ν (Fst ν τ) (rest M φ) fun x => greenCov (x.1.outside (τ x.1)) φ φ :=
    fun φ => cg_index (F := hist τ) (r_pos hp) measurable_snd.aemeasurable h.green
      (ae_pit hp hJ τ) φ
  refine CG.tendsto_zero (fst_le (ν := ν) τ)
    (fun k => CG.glue (fst_le (ν := ν) τ) (fun j => h1 (χ k j)) (hι k)) ?_
  filter_upwards [hv] with x hx
  have hs : Summable fun k : ℕ => ((1 : ℝ) / 4) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hx k)).trans_lt ?_
  exact hs.tsum_ofReal_lt_top

/-- **Small tests vanish for the proper field, uniformly in the index.** -/
theorem lim_xi {U : Window} {m : ℂ → ℝ} (hU : properData U m) {ξ : ℕ → ℕ → Test U}
    (hξ : ∀ k j, greenCov (points U) (ξ k j) (ξ k j) ≤ (1 / 8) ^ (k + j)) :
    ∀ᵐ g ∂gffLaw U m, ∀ ι : ℕ → ℕ,
      Tendsto (fun k => g (ξ k (ι k)) - ∫ z, m z * ξ k (ι k) z) atTop (𝓝 0) := by
  have hml := locallyIntegrableOn_of_proper hU
  have hG := N25_2.gff_gffLaw hU.1.2 hml
  have hP := hG.1
  set P := gffLaw U m
  let Z : ℕ → ℕ → Fld U → ℝ := fun k j g => g (ξ k j) - ∫ z, m z * ξ k j z
  have hZm : ∀ k j, Measurable (Z k j) := fun k j => (measurable_distOn_apply _).sub_const _
  have h2 : ∀ k j, ∫⁻ g, ENNReal.ofReal (Z k j g ^ 2) ∂P ≤
      ENNReal.ofReal ((1 / 8) ^ k * (1 / 8) ^ j) := fun k j => by
    have hX := hG.2.2
    have hL : HasGaussianLaw (Z k j) P := hX.gaussian.hasGaussianLaw_eval (ξ k j)
    have hvar : Var[Z k j; P] = greenCov (points U) (ξ k j) (ξ k j) := by
      rw [← covariance_self hL.aemeasurable]; exact hX.covariance_eq _ _
    have h0 : ∫ g, Z k j g ∂P = 0 := hX.centered (ξ k j)
    rw [variance_of_integral_eq_zero hL.aemeasurable h0] at hvar
    rw [← ofReal_integral_eq_lintegral_ofReal hL.memLp_two.integrable_sq
      (Eventually.of_forall fun g => sq_nonneg _), ← pow_add]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans (le_of_eq ?_) (hξ k j)
    rw [← hvar]
  have hs : Summable fun k : ℕ => ((1 : ℝ) / 8) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h3 : ∫⁻ g, ∑' k, ∑' j, ENNReal.ofReal (Z k j g ^ 2) ∂P < ⊤ := by
    have hm2 : ∀ k j, AEMeasurable (fun g => ENNReal.ofReal (Z k j g ^ 2)) P := fun k j =>
      ((hZm k j).pow_const 2).ennreal_ofReal.aemeasurable
    rw [lintegral_tsum fun k => AEMeasurable.ennreal_tsum (hm2 k)]
    simp_rw [lintegral_tsum (hm2 _)]
    refine (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun j => h2 k j).trans_lt ?_
    simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ (1 / 8) ^ _ by positivity), ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hs.tsum_ofReal_lt_top hs.tsum_ofReal_lt_top
  have h4 := ae_lt_top' (AEMeasurable.ennreal_tsum fun k => AEMeasurable.ennreal_tsum fun j =>
    ((hZm k j).pow_const 2).ennreal_ofReal.aemeasurable) h3.ne
  filter_upwards [h4] with g hg ι
  have h5 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hg.ne
  have h6 : Tendsto (fun k => ENNReal.ofReal (Z k (ι k) g ^ 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun k => bot_le)
      fun k => ENNReal.le_tsum (f := fun j => ENNReal.ofReal (Z k j g ^ 2)) (ι k)
  have h7 : Tendsto (fun k => Z k (ι k) g ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h6
    refine this.congr fun k => ?_
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have h8 := h7.sqrt
  rw [Real.sqrt_zero] at h8
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 (h8.congr fun k => Real.sqrt_sq_eq_abs _)

end IGBlueprint.Lib.N22_1Fin
