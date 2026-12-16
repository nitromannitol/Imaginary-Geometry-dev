import IGBlueprint.Lib.SemimartYWFun

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Pathwise uniqueness of Yamada–Watanabe type

Two coordinates `Xⁱ, Xʲ` of an `ItoData` process with the same start, drifts differing by at
most `L |Xⁱ - Xʲ|` and bracket of the difference `aⁱⁱ - aⁱʲ - aʲⁱ + aʲʲ` at most
`C |Xⁱ - Xʲ|` (the ½-Hölder diffusion case) agree for all times, almost surely
(`ItoData.ae_eq_of_yamadaWatanabe`).

Itô's formula for `ψ_m(Xⁱ - Xʲ)` with the profiles of `SemimartYWFun` gives
`E|Δ_t| ≤ e^{-(m+1)²} + (1 + B/(m+1)) L ∫₀ᵗ E|Δ_u| du + t O(1/(m+1))`, hence
`E|Δ_t| ≤ L ∫₀ᵗ E|Δ_u| du`, and Gronwall's iteration `E|Δ_t| ≤ B (Lt)ᵏ/k!` closes. -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The gap between two coordinates, along real time. -/
def gap (X : ℝ≥0 → Ω → ι → ℝ) (i j : ι) (u : ℝ) (ω : Ω) : ℝ :=
  X u.toNNReal ω i - X u.toNNReal ω j

/-- The mean absolute gap. -/
def gapMean (P : Measure Ω) (X : ℝ≥0 → Ω → ι → ℝ) (i j : ι) (u : ℝ) : ℝ :=
  ∫ ω, |gap X i j u ω| ∂P

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

theorem continuous_gap (i j : ι) (ω : Ω) : Continuous fun u => gap X i j u ω :=
  ((continuous_apply i).comp (h.continuous_X_real ω)).sub
    ((continuous_apply j).comp (h.continuous_X_real ω))

theorem measurable_gap (i j : ι) (u : ℝ) : Measurable (gap X i j u) :=
  ((measurable_pi_apply i).comp (h.measurable_X _)).sub
    ((measurable_pi_apply j).comp (h.measurable_X _))

theorem abs_gap_le (i j : ι) {u : ℝ} {T : ℝ≥0} (hu : u ≤ T) (ω : Ω) :
    |gap X i j u ω| ≤ 2 * (K + K * T) := by
  have hut : u.toNNReal ≤ T := by rw [Real.toNNReal_le_iff_le_coe]; exact hu
  have hX := h.norm_X_le_of_le hut ω
  have hi' : |X u.toNNReal ω i| ≤ ‖X u.toNNReal ω‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ i
  have hj' : |X u.toNNReal ω j| ≤ ‖X u.toNNReal ω‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ j
  have hi := hi'.trans hX
  have hj := hj'.trans hX
  unfold gap
  linarith [abs_sub (X u.toNNReal ω i) (X u.toNNReal ω j)]

theorem measurable_uncurry_gap (i j : ι) :
    Measurable (Function.uncurry fun (u : ℝ) (ω : Ω) => |gap X i j u ω|) :=
  measurable_uncurry_of_continuous_of_measurable (fun ω => (h.continuous_gap i j ω).abs)
    (fun u => (h.measurable_gap i j u).abs)

theorem measurable_gapMean (i j : ι) : Measurable (gapMean P X i j) := by
  have := (h.measurable_uncurry_gap i j).stronglyMeasurable.integral_prod_right' (ν := P)
  exact this.measurable

theorem gapMean_nonneg (i j : ι) (u : ℝ) : 0 ≤ gapMean P X i j u :=
  integral_nonneg fun _ => abs_nonneg _

theorem gapMean_le (i j : ι) {u : ℝ} {T : ℝ≥0} (hu : u ≤ T) :
    gapMean P X i j u ≤ 2 * (K + K * T) := by
  unfold gapMean
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _)
    (.of_forall fun ω => h.abs_gap_le i j hu ω)).trans (by simp)

theorem intervalIntegrable_gapMean (i j : ι) {t : ℝ} {T : ℝ≥0} (ht : t ≤ T) :
    IntervalIntegrable (gapMean P X i j) volume 0 t := by
  refine (intervalIntegrable_const (c := 2 * (K + K * T))).mono_fun'
    (h.measurable_gapMean i j).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun u hu => ?_)
  show ‖gapMean P X i j u‖ ≤ 2 * (K + K * T)
  rw [Real.norm_eq_abs, abs_of_nonneg (h.gapMean_nonneg i j u)]
  refine h.gapMean_le i j ?_
  rcases le_total 0 t with h0 | h0
  · rw [uIoc_of_le h0] at hu; exact hu.2.trans ht
  · rw [uIoc_of_ge h0] at hu; exact hu.2.trans (NNReal.coe_nonneg T)

/-- Fubini for the absolute gap on `[0, t]`. -/
theorem integral_intervalIntegral_gap (i j : ι) {t : ℝ} {T : ℝ≥0} (ht0 : 0 ≤ t)
    (ht : t ≤ T) :
    Integrable (fun ω => ∫ u in (0 : ℝ)..t, |gap X i j u ω|) P ∧
      ∫ ω, (∫ u in (0 : ℝ)..t, |gap X i j u ω|) ∂P =
        ∫ u in (0 : ℝ)..t, gapMean P X i j u := by
  set f : ℝ → Ω → ℝ := fun u ω => |gap X i j u ω|
  haveI : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) t)) := by
    rw [uIoc_of_le ht0]
    exact isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hint : Integrable (Function.uncurry f) ((volume.restrict (uIoc 0 t)).prod P) := by
    refine Integrable.of_bound (h.measurable_uncurry_gap i j).aestronglyMeasurable
      (2 * (K + K * T)) ?_
    have hu : ∀ᵐ u ∂(volume.restrict (uIoc 0 t)), ∀ ω, ‖f u ω‖ ≤ 2 * (K + K * T) := by
      refine (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun u hu ω => ?_)
      rw [uIoc_of_le ht0] at hu
      rw [Real.norm_eq_abs, abs_abs]
      exact h.abs_gap_le i j (hu.2.trans ht) ω
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu] with p hp
    exact hp p.2
  refine ⟨?_, (intervalIntegral_integral_swap hint).symm⟩
  have := hint.integral_prod_right
  refine this.congr (.of_forall fun ω => ?_)
  simp only [f, Function.uncurry_apply_pair]
  rw [intervalIntegral.integral_of_le ht0, uIoc_of_le ht0]

end ItoData

/-! ### The main estimate -/

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

/-- The one-step mean bound, for the profile `ψ_m`. -/
theorem gapMean_le_profile {i j : ι} (hij : i ≠ j) {L C : ℝ} (hL : 0 ≤ L) {T : ℝ≥0}
    (h0 : ∀ ω, X 0 ω i = X 0 ω j)
    (hb : ∀ u ∈ Icc (0 : ℝ) T, ∀ ω, |b i u ω - b j u ω| ≤ L * |gap X i j u ω|)
    (ha : ∀ u ∈ Icc (0 : ℝ) T, ∀ ω,
      |a i i u ω - a i j u ω - a j i u ω + a j j u ω| ≤ C * |gap X i j u ω|)
    {B1 B2 : ℝ} (hB1 : ∀ x, |deriv Real.smoothTransition x| ≤ B1)
    (hB2 : ∀ x, |deriv (deriv Real.smoothTransition) x| ≤ B2)
    (m : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    gapMean P X i j t ≤ Real.exp (-(((m : ℝ) + 1) ^ 2)) +
      (1 + B1 / ((m : ℝ) + 1)) * L * (∫ u in (0 : ℝ)..t, gapMean P X i j u) +
      t * ((B1 + B2) / ((m : ℝ) + 1) * |C| / 2) := by
  set A : ℝ := (1 + B1 / ((m : ℝ) + 1)) * L with hA
  set c : ℝ := (B1 + B2) / ((m : ℝ) + 1) * |C| / 2 with hc
  set R : ℝ := 2 * (K + K * T) with hR
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hB1' : 0 ≤ B1 := (abs_nonneg _).trans (hB1 0)
  have hB2' : 0 ≤ B2 := (abs_nonneg _).trans (hB2 0)
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) hL
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨F, hF⟩ : ∃ F : (ι → ℝ) → ℝ, F = fun y => ywψ m (y i - y j) := ⟨_, rfl⟩
  have hFc : ContDiff ℝ 3 F := by
    rw [hF]; exact (contDiff_ywψ m).comp ((contDiff_apply ℝ ℝ i).sub (contDiff_apply ℝ ℝ j))
  -- the generator along the path
  have hgen : ∀ u ∈ Icc (0 : ℝ) T, ∀ ω,
      itoGen F (X u.toNNReal ω) (fun k => b k u ω) (fun k l => a k l u ω) ≤
        A * |gap X i j u ω| + c ∧
      |itoGen F (X u.toNNReal ω) (fun k => b k u ω) (fun k l => a k l u ω)| ≤ A * R + c := by
    intro u hu ω
    rw [hF, itoGen_diff (differentiable_ywψ m) (differentiable_deriv_ywψ m) hij]
    have e1 := abs_deriv_ywψ_le m hB1 (gap X i j u ω)
    have e2 := abs_mul_deriv2_ywψ_le m hB1 hB2 (gap X i j u ω)
    have hbu := hb u hu ω
    have hau := ha u hu ω
    have hg := h.abs_gap_le i j hu.2 ω
    have hd1 : |deriv (ywψ m) (gap X i j u ω) * (b i u ω - b j u ω)| ≤ A * |gap X i j u ω| := by
      rw [abs_mul, hA, mul_assoc]
      exact mul_le_mul e1 hbu (abs_nonneg _) (by positivity)
    have hd2 : |(1 / 2) * deriv (deriv (ywψ m)) (gap X i j u ω) *
        (a i i u ω - a i j u ω - a j i u ω + a j j u ω)| ≤ c := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hc]
      have : |deriv (deriv (ywψ m)) (gap X i j u ω)| *
          |a i i u ω - a i j u ω - a j i u ω + a j j u ω| ≤
          (B1 + B2) / ((m : ℝ) + 1) * |C| := by
        calc _ ≤ |deriv (deriv (ywψ m)) (gap X i j u ω)| * (|C| * |gap X i j u ω|) :=
              mul_le_mul_of_nonneg_left (hau.trans (mul_le_mul_of_nonneg_right
                (le_abs_self C) (abs_nonneg _))) (abs_nonneg _)
          _ = (|deriv (deriv (ywψ m)) (gap X i j u ω)| * |gap X i j u ω|) * |C| := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right e2 (abs_nonneg _)
      linarith
    have hgap : X u.toNNReal ω i - X u.toNNReal ω j = gap X i j u ω := rfl
    rw [hgap]
    constructor
    · exact (add_le_add (le_abs_self _) (le_abs_self _)).trans (add_le_add hd1 hd2)
    · refine (abs_add_le _ _).trans (add_le_add (hd1.trans ?_) hd2)
      exact mul_le_mul_of_nonneg_left hg hA0
  -- Itô's formula
  have hIto := h.integral_mul_ito_eq_zero_smooth hFc (bot_le : (0 : ℝ≥0) ≤ t)
    (ξ := fun _ => (1 : ℝ)) stronglyMeasurable_const (fun _ => by simp)
  have hF0 : ∀ ω, F (X 0 ω) = 0 := fun ω => by
    rw [hF]; simp only [h0 ω, sub_self, ywψ_zero]
  have heq : ∀ ω, (F (X t ω) - F (X 0 ω) - ∫ u in ((0 : ℝ≥0) : ℝ)..t,
      itoGen F (X u.toNNReal ω) (fun k => b k u ω) (fun k l => a k l u ω)) =
      F (X t ω) - genInt F X b a 0 t ω := fun ω => by rw [hF0 ω, sub_zero]; rfl
  have hIto' : ∫ ω, (F (X t ω) - genInt F X b a 0 t ω) ∂P = 0 := by
    rw [← integral_congr_ae (.of_forall heq)]
    simp only [one_mul] at hIto
    exact hIto
  -- integrability
  have hmeasF : Measurable fun ω => F (X t ω) := hFc.continuous.measurable.comp (h.measurable_X t)
  have hFbd : ∀ ω, |F (X t ω)| ≤ R := fun ω => by
    have : |F (X t ω)| ≤ |gap X i j t ω| := by
      rw [hF]
      simp only [ywψ, ywP, gap, Real.toNNReal_coe, abs_mul, abs_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_ywK_le m _)
    refine this.trans ((h.abs_gap_le i j le_rfl ω).trans ?_)
    rw [hR]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.2 ht) h.K_nonneg) K) (by norm_num)
  have hgenI : ∀ ω, |genInt F X b a 0 t ω| ≤ (A * R + c) * t := fun ω => by
    unfold genInt
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := ((0 : ℝ≥0) : ℝ))
      (b := (t : ℝ)) (C := A * R + c)
      (f := fun u => itoGen F (X u.toNNReal ω) (fun k => b k u ω) (fun k l => a k l u ω))
      (fun u hu => by
        rw [NNReal.coe_zero, uIoc_of_le (NNReal.coe_nonneg t)] at hu
        rw [Real.norm_eq_abs]
        exact (hgen u ⟨hu.1.le, hu.2.trans ht⟩ ω).2)
    rwa [Real.norm_eq_abs, NNReal.coe_zero, sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg t)] at this
  have hgenM : Measurable (genInt F X b a 0 t) := h.measurable_genInt hFc bot_le
  have hIntF : Integrable (fun ω => F (X t ω)) P := integrable_of_abs_le hmeasF hFbd
  have hIntG : Integrable (genInt F X b a 0 t) P := integrable_of_abs_le hgenM hgenI
  have hE : ∫ ω, F (X t ω) ∂P = ∫ ω, genInt F X b a 0 t ω ∂P := by
    have : ∫ ω, (F (X t ω) - genInt F X b a 0 t ω) ∂P = 0 := hIto'
    rwa [integral_sub hIntF hIntG, sub_eq_zero] at this
  -- pathwise bound of the generator integral
  obtain ⟨hIg, hFub⟩ := h.integral_intervalIntegral_gap i j (NNReal.coe_nonneg t) ht
  have hpath : ∀ ω, genInt F X b a 0 t ω ≤
      A * (∫ u in (0 : ℝ)..t, |gap X i j u ω|) + t * c := by
    intro ω
    unfold genInt
    rw [NNReal.coe_zero]
    have hcont : Continuous fun u => A * |gap X i j u ω| + c :=
      (continuous_const.mul (h.continuous_gap i j ω).abs).add continuous_const
    have hii : IntervalIntegrable (fun u =>
        itoGen F (X u.toNNReal ω) (fun k => b k u ω) (fun k l => a k l u ω)) volume 0 t := by
      refine (intervalIntegrable_const (c := A * R + c)).mono_fun'
        (h.measurable_itoGen_path hFc ω).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun u hu => ?_)
      rw [uIoc_of_le (NNReal.coe_nonneg t)] at hu
      dsimp only
      rw [Real.norm_eq_abs]
      exact (hgen u ⟨hu.1.le, hu.2.trans ht⟩ ω).2
    calc (∫ u in (0 : ℝ)..t,
          itoGen F (X u.toNNReal ω) (fun k => b k u ω) (fun k l => a k l u ω))
        ≤ ∫ u in (0 : ℝ)..t, (A * |gap X i j u ω| + c) :=
          intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) hii
            (hcont.intervalIntegrable _ _) fun u hu => (hgen u ⟨hu.1, hu.2.trans ht⟩ ω).1
      _ = A * (∫ u in (0 : ℝ)..t, |gap X i j u ω|) + t * c := by
          rw [intervalIntegral.integral_add (f := fun u => A * |gap X i j u ω|) (g := fun _ => c)
            ((continuous_const.mul (h.continuous_gap i j ω).abs).intervalIntegrable _ _)
            intervalIntegrable_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hEg : ∫ ω, genInt F X b a 0 t ω ∂P ≤
      A * (∫ u in (0 : ℝ)..t, gapMean P X i j u) + t * c := by
    rw [← hFub]
    calc ∫ ω, genInt F X b a 0 t ω ∂P
        ≤ ∫ ω, (A * (∫ u in (0 : ℝ)..t, |gap X i j u ω|) + t * c) ∂P :=
          integral_mono hIntG ((hIg.const_mul A).add (integrable_const _)) hpath
      _ = _ := by
          rw [integral_add (hIg.const_mul A) (integrable_const _), integral_const_mul,
            integral_const]
          simp
  -- compare with the absolute value
  have hlow : gapMean P X i j t ≤ ∫ ω, F (X t ω) ∂P + Real.exp (-(((m : ℝ) + 1) ^ 2)) := by
    unfold gapMean
    have hcmp : ∀ ω, |gap X i j t ω| ≤ F (X t ω) + Real.exp (-(((m : ℝ) + 1) ^ 2)) :=
      fun ω => by
        have := le_ywψ m (gap X i j t ω)
        rw [hF]
        simp only [gap, Real.toNNReal_coe] at this ⊢
        linarith
    calc ∫ ω, |gap X i j t ω| ∂P
        ≤ ∫ ω, (F (X t ω) + Real.exp (-(((m : ℝ) + 1) ^ 2))) ∂P :=
          integral_mono (integrable_of_abs_le (h.measurable_gap i j t).abs
            (fun ω => by rw [abs_abs]; exact h.abs_gap_le i j le_rfl ω))
            (hIntF.add (integrable_const _)) hcmp
      _ = _ := by rw [integral_add hIntF (integrable_const _)]; simp
  rw [hE] at hlow
  linarith

/-- **Pathwise uniqueness (Yamada–Watanabe).** -/
theorem ae_eq_of_yamadaWatanabe {i j : ι} (hij : i ≠ j) {L C : ℝ} (hL : 0 ≤ L) {T : ℝ≥0}
    (h0 : ∀ ω, X 0 ω i = X 0 ω j)
    (hb : ∀ u ∈ Icc (0 : ℝ) T, ∀ ω, |b i u ω - b j u ω| ≤ L * |gap X i j u ω|)
    (ha : ∀ u ∈ Icc (0 : ℝ) T, ∀ ω,
      |a i i u ω - a i j u ω - a j i u ω + a j j u ω| ≤ C * |gap X i j u ω|)
    {t : ℝ≥0} (ht : t ≤ T) : ∀ᵐ ω ∂P, X t ω i = X t ω j := by
  obtain ⟨B1, hB1⟩ := exists_bound_deriv_smoothTransition
  obtain ⟨B2, hB2⟩ := exists_bound_deriv2_smoothTransition
  set R : ℝ := 2 * (K + K * T) with hR
  -- the integral inequality
  have hineq : ∀ s : ℝ≥0, s ≤ T →
      gapMean P X i j s ≤ L * ∫ u in (0 : ℝ)..s, gapMean P X i j u := by
    intro s hs
    have hlim : Tendsto (fun m : ℕ => Real.exp (-(((m : ℝ) + 1) ^ 2)) +
        (1 + B1 / ((m : ℝ) + 1)) * L * (∫ u in (0 : ℝ)..s, gapMean P X i j u) +
        s * ((B1 + B2) / ((m : ℝ) + 1) * |C| / 2)) atTop
        (𝓝 (0 + (1 + 0) * L * (∫ u in (0 : ℝ)..s, gapMean P X i j u) + s * (0 * |C| / 2))) := by
      have hinv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hexp : Tendsto (fun m : ℕ => Real.exp (-(((m : ℝ) + 1) ^ 2))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
        refine (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp ?_
        exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun m : ℕ => B1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        have := hinv.const_mul B1
        rw [mul_zero] at this
        exact this.congr fun m => by ring
      have h2 : Tendsto (fun m : ℕ => (B1 + B2) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        have := hinv.const_mul (B1 + B2)
        rw [mul_zero] at this
        exact this.congr fun m => by ring
      exact (hexp.add ((((tendsto_const_nhds (x := (1 : ℝ))).add h1).mul_const L).mul_const
        (∫ u in (0 : ℝ)..s, gapMean P X i j u))).add
        (((h2.mul_const |C|).div_const 2).const_mul (s : ℝ))
    have := ge_of_tendsto' hlim fun m =>
      h.gapMean_le_profile hij hL h0 hb ha hB1 hB2 m hs
    simpa using this
  -- Gronwall by iteration
  have hiter : ∀ k : ℕ, ∀ s : ℝ≥0, s ≤ T →
      gapMean P X i j s ≤ R * (L * s) ^ k / k.factorial := by
    intro k
    induction k with
    | zero =>
      intro s hs
      simpa using h.gapMean_le i j (u := s) hs
    | succ k ih =>
      intro s hs
      refine (hineq s hs).trans ?_
      have hmono : ∫ u in (0 : ℝ)..s, gapMean P X i j u ≤
          ∫ u in (0 : ℝ)..s, R * (L * u) ^ k / k.factorial := by
        refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg s)
          (h.intervalIntegrable_gapMean i j (le_refl (s : ℝ) |>.trans
            (NNReal.coe_le_coe.2 hs)))
          (((continuous_const.mul ((continuous_const.mul continuous_id).pow k)).div_const
            _).intervalIntegrable _ _) fun u hu => ?_
        have hu0 : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.1
        have := ih u.toNNReal (by
          rw [Real.toNNReal_le_iff_le_coe]; exact hu.2.trans (NNReal.coe_le_coe.2 hs))
        rwa [hu0] at this
      have hcalc : ∫ u in (0 : ℝ)..s, R * (L * u) ^ k / k.factorial =
          R * L ^ k / k.factorial * ((s : ℝ) ^ (k + 1) / (k + 1)) := by
        have : (fun u : ℝ => R * (L * u) ^ k / k.factorial) =
            fun u => R * L ^ k / k.factorial * u ^ k := by
          funext u; rw [mul_pow]; ring
        rw [this, intervalIntegral.integral_const_mul, integral_pow]
        simp
      rw [hcalc] at hmono
      calc L * ∫ u in (0 : ℝ)..s, gapMean P X i j u
          ≤ L * (R * L ^ k / k.factorial * ((s : ℝ) ^ (k + 1) / (k + 1))) :=
            mul_le_mul_of_nonneg_left hmono hL
        _ = R * (L * s) ^ (k + 1) / (k + 1).factorial := by
            rw [Nat.factorial_succ]; push_cast
            field_simp
            ring
  -- conclusion
  have hzero : gapMean P X i j t = 0 := by
    have hlim : Tendsto (fun k : ℕ => R * (L * t) ^ k / k.factorial) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using (FloorSemiring.tendsto_pow_div_factorial_atTop (L * t)).const_mul R
    exact le_antisymm (ge_of_tendsto' hlim fun k => hiter k t ht) (h.gapMean_nonneg i j t)
  have hae : ∀ᵐ ω ∂P, |gap X i j t ω| = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => abs_nonneg _)
      (integrable_of_abs_le (h.measurable_gap i j t).abs
        (fun ω => by rw [abs_abs]; exact h.abs_gap_le i j ht ω))).1 hzero
  filter_upwards [hae] with ω hω
  rw [abs_eq_zero] at hω
  simpa [gap, Real.toNNReal_coe, sub_eq_zero] using hω

end ItoData

end IGBlueprint.Lib.Semimart
