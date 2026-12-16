import IGBlueprint.Lib.SemimartItoD
import MathFin.Probability.Martingales.MartingaleSetIntegral

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # The Itô process is a martingale

* `ItoData.measurable_genInt_le`: `∫₀ᵗ itoGen` is `𝓕_t`-measurable (a limit of `𝓕_t`-measurable
  Riemann sums);
* **`ItoData.martingale_itoProc`**: `F(X_t) − ∫₀ᵗ itoGen F X b a` is a martingale;
* `ae_eq_of_martingale_sq`: a bounded martingale whose square is a martingale is constant. -/

section Generic

variable {Ω' : Type*} {m : MeasurableSpace Ω'} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem measurable_mainTerm_of {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F)
    {x d : Ω' → ι → ℝ} {A : Ω' → ι → ι → ℝ} (hx : Measurable x) (hd : Measurable d)
    (hA : ∀ i j, Measurable fun ω => A ω i j) :
    Measurable fun ω => mainTerm F (x ω) (d ω) (A ω) := by
  unfold mainTerm
  refine (Finset.measurable_sum _ fun i _ => ?_).add (measurable_const.mul
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_))
  · exact ((measurable_pi_apply i).comp hd).mul ((continuous_D1 hF i).measurable.comp hx)
  · exact (hA i j).mul ((continuous_D2 hF i j).measurable.comp hx)

theorem measurable_pi_of {f : Ω' → ι → ℝ} (hf : ∀ i, Measurable fun ω => f ω i) :
    Measurable f :=
  measurable_pi_iff.2 hf

end Generic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Itô process `F(X_t) − ∫₀ᵗ itoGen`. -/
def itoProc (F : (ι → ℝ) → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (b : ι → ℝ → Ω → ℝ)
    (a : ι → ι → ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  F (X t ω) - genInt F X b a 0 t ω

theorem abs_itoGen_le {F : (ι → ℝ) → ℝ} {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (x β : ι → ℝ) (α : ι → ι → ℝ) (hβ : ∀ i, |β i| ≤ K) (hα : ∀ i j, |α i j| ≤ K) :
    |itoGen F x β α| ≤ C * K * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) := by
  have e : itoGen F x β α = mainTerm F x β α := itoGen_eq F x β α
  rw [e]
  exact abs_mainTerm_le hC hK hD1 hD2 x β α hβ hα

/-- **Zero bracket.** A bounded martingale whose square is a martingale is constant in time. -/
theorem ae_eq_of_martingale_sq {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P)
    (hN2 : Martingale (fun t ω => N t ω ^ 2) 𝓕 P) {K : ℝ} (hK : ∀ t ω, |N t ω| ≤ K)
    {s t : ℝ≥0} (hst : s ≤ t) : N t =ᵐ[P] N s := by
  have hNs : StronglyMeasurable[𝓕 s] (N s) := hN.stronglyAdapted s
  have z1 := MathFin.LevyQuadraticSums.integral_mul_increment_eq_zero hN hst hNs (hK s)
  have z2 : ∫ ω, N t ω ^ 2 ∂P = ∫ ω, N s ω ^ 2 ∂P := by
    have := hN2.setIntegral_eq hst (MeasurableSet.univ)
    simpa using this.symm
  have hb : ∀ r, Integrable (fun ω => N r ω ^ 2) P := fun r => hN2.integrable r
  have hi1 : Integrable (fun ω => N s ω * (N t ω - N s ω)) P :=
    ((hN.integrable t).sub (hN.integrable s)).bdd_mul
      (hNs.mono (𝓕.le s)).aestronglyMeasurable (.of_forall (hK s))
  have hsq : ∫ ω, (N t ω - N s ω) ^ 2 ∂P = 0 := by
    have e : (fun ω => (N t ω - N s ω) ^ 2) =
        fun ω => N t ω ^ 2 - N s ω ^ 2 - 2 * (N s ω * (N t ω - N s ω)) := by
      funext ω; ring
    have hd : Integrable (fun ω => N t ω ^ 2 - N s ω ^ 2) P := (hb t).sub (hb s)
    rw [e, integral_sub hd (hi1.const_mul 2), integral_sub (hb t) (hb s),
      integral_const_mul, z1, z2]
    ring
  have hint : Integrable (fun ω => (N t ω - N s ω) ^ 2) P := by
    have e : (fun ω => (N t ω - N s ω) ^ 2) =
        fun ω => N t ω ^ 2 - N s ω ^ 2 - 2 * (N s ω * (N t ω - N s ω)) := by
      funext ω; ring
    rw [e]; exact ((hb t).sub (hb s)).sub (hi1.const_mul 2)
  have h0 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).1 hsq
  filter_upwards [h0] with ω hω
  have : (N t ω - N s ω) ^ 2 = 0 := hω
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

theorem measurable_X_le {r t : ℝ≥0} (hr : r ≤ t) : Measurable[𝓕 t] (X r) :=
  ((h.adapted r).mono (𝓕.mono hr)).measurable

theorem measurable_M_le (i : ι) {r t : ℝ≥0} (hr : r ≤ t) : Measurable[𝓕 t] (M i r) :=
  (((h.mart i).stronglyAdapted r).mono (𝓕.mono hr)).measurable

theorem measurable_Dv_le {r t : ℝ≥0} (hr : r ≤ t) : Measurable[𝓕 t] (Dv b r) := by
  have e : Dv b r = fun ω => X r ω - Mv M r ω := funext fun ω => by rw [h.eq r ω]; abel
  rw [e]
  exact (h.measurable_X_le hr).sub
    (measurable_pi_of (m := 𝓕 t) fun i => h.measurable_M_le i hr)

theorem measurable_Ab_le (i j : ι) {r t : ℝ≥0} (hr : r ≤ t) : Measurable[𝓕 t] (Ab a i j r) := by
  have hQ := (((h.bracket i j).stronglyAdapted r).mono (𝓕.mono hr)).measurable
  have e : Ab a i j r = fun ω => M i r ω * M j r ω - (M i r ω * M j r ω - Ab a i j r ω) :=
    funext fun ω => by ring
  rw [e]
  exact ((h.measurable_M_le i hr).mul (h.measurable_M_le j hr)).sub hQ

theorem measurable_mainSum_le {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (t : ℝ≥0) (n : ℕ) :
    Measurable[𝓕 t] fun ω => mainSum F X b a 0 t n ω := by
  unfold mainSum
  refine Finset.measurable_sum _ fun k hk => ?_
  have hk1 : grid 0 t n (k + 1) ≤ t :=
    (grid_mem (show (0 : ℝ≥0) ≤ t from bot_le) (Finset.mem_range.1 hk)).2
  have hk0 : grid 0 t n k ≤ t := (grid_le_succ n k).trans hk1
  exact measurable_mainTerm_of (m := 𝓕 t) hF (h.measurable_X_le hk0)
    ((h.measurable_Dv_le hk1).sub (h.measurable_Dv_le hk0))
    (fun i j => (h.measurable_Ab_le i j hk1).sub (h.measurable_Ab_le i j hk0))

theorem measurable_genInt_le {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (t : ℝ≥0) :
    Measurable[𝓕 t] (genInt F X b a 0 t) :=
  @measurable_of_tendsto_metrizable Ω ℝ (𝓕 t) _ _ _ _ _ _
    (fun n => h.measurable_mainSum_le hF t n)
    (tendsto_pi_nhds.2 fun ω => h.tendsto_mainSum hF (show (0 : ℝ≥0) ≤ t from bot_le) ω)

theorem measurable_itoGen_path {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (ω : Ω) :
    Measurable fun u : ℝ =>
      itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω) := by
  simp only [itoGen_eq]
  refine (Finset.measurable_sum _ fun i _ => ?_).add (measurable_const.mul
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_))
  · exact (h.b_meas i ω).mul ((continuous_D1 hF i).comp (h.continuous_X_real ω)).measurable
  · exact (h.a_meas i j ω).mul ((continuous_D2 hF i j).comp (h.continuous_X_real ω)).measurable

theorem intervalIntegrable_itoGen {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C) (ω : Ω)
    (p q : ℝ) : IntervalIntegrable (fun u : ℝ =>
      itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)) volume p q :=
  intervalIntegrable_of_bdd (h.measurable_itoGen_path hF ω) (fun u =>
    abs_itoGen_le hC h.K_nonneg hD1 hD2 _ _ _ (fun i => h.b_bdd i u ω)
      (fun i j => h.a_bdd i j u ω)) p q

theorem genInt_sub {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (s t : ℝ≥0) (ω : Ω) :
    genInt F X b a 0 t ω - genInt F X b a 0 s ω = genInt F X b a s t ω := by
  unfold genInt
  simp only [NNReal.coe_zero]
  exact intervalIntegral.integral_interval_sub_left
    (h.intervalIntegrable_itoGen hF hC hD1 hD2 ω _ _)
    (h.intervalIntegrable_itoGen hF hC hD1 hD2 ω _ _)

/-- **The Itô process is a martingale** (Itô's formula in martingale-problem form, process
version, in an arbitrary filtration). -/
theorem martingale_itoProc {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hF0 : ∀ x, |F x| ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖) :
    Martingale (itoProc F X b a) 𝓕 P := by
  have hm : ∀ t, Measurable[𝓕 t] (itoProc F X b a t) := fun t =>
    (hF.continuous.measurable.comp (h.measurable_X_le le_rfl)).sub (h.measurable_genInt_le hF t)
  have hi : ∀ t, Integrable (itoProc F X b a t) P := by
    intro t
    refine integrable_of_abs_le ((hm t).mono (𝓕.le t) le_rfl)
      (B := C + C * K * ((t : ℝ) - (0 : ℝ≥0)) *
        ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2)) fun ω => ?_
    unfold itoProc
    exact (abs_sub _ _).trans (add_le_add (hF0 _)
      (h.abs_genInt_le hF hC hD1 hD2 (show (0 : ℝ≥0) ≤ t from bot_le) ω))
  refine martingale_iff_setIntegral_eq.2 ⟨fun t => (hm t).stronglyMeasurable, hi, ?_⟩
  intro s t hst H hH
  have hξ : Measurable[𝓕 s] (H.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hH
  have hξb : ∀ ω, |H.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ H
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  have hz := h.integral_mul_ito_eq_zero hF hC hF0 hD1 hD2 hLip hst hξ.stronglyMeasurable hξb
  have heq : ∀ ω, H.indicator (fun _ => (1 : ℝ)) ω * (F (X t ω) - F (X s ω) -
      ∫ u in (s : ℝ)..t, itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)) =
      H.indicator (itoProc F X b a t) ω - H.indicator (itoProc F X b a s) ω := by
    intro ω
    have hg : (∫ u in (s : ℝ)..t,
        itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)) =
        genInt F X b a 0 t ω - genInt F X b a 0 s ω :=
      (h.genInt_sub hF hC hD1 hD2 s t ω).symm
    by_cases hω : ω ∈ H
    · simp only [Set.indicator_of_mem hω, one_mul, itoProc, hg]
      ring
    · simp only [Set.indicator_of_notMem hω, zero_mul, sub_self]
  simp_rw [heq] at hz
  rw [integral_sub ((hi t).indicator (𝓕.le s H hH)) ((hi s).indicator (𝓕.le s H hH)),
    integral_indicator (𝓕.le s H hH), integral_indicator (𝓕.le s H hH), sub_eq_zero] at hz
  exact hz.symm

end ItoData

end IGBlueprint.Lib.Semimart
