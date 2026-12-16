import IGBlueprint.Lib.SemimartBrC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Brackets of Itô processes: the limit

* **`ItoData.integral_mul_bracket_eq_zero`**:
  `E[ξ (U_t V_t − U_s V_s − ∫ₛᵗ brGen F G X a)] = 0` for `U = itoProc F`, `V = itoProc G`;
* **`ItoData.martingale_bracket`**: `U V − ∫₀ᵗ brGen F G X a` is a martingale. -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

variable {s t : ℝ≥0}

theorem tendsto_integral_brMainSum {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F)
    (hG : ContDiff ℝ 3 G) {C : ℝ} (hC : 0 ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (hst : s ≤ t) {ξ : Ω → ℝ} (hξm : Measurable ξ)
    (hξb : ∀ ω, |ξ ω| ≤ 1) :
    Tendsto (fun n => ∫ ω, ξ ω * brMainSum F G X a s t n ω ∂P) atTop
      (𝓝 (∫ ω, ξ ω * brInt F G X a s t ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun _ => (Fintype.card ι : ℝ) ^ 2 * (K * ((t : ℝ) - s) * (C * C)))
    (fun n => (hξm.mul (h.measurable_brMainSum hF hG n)).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun ω => ?_) (.of_forall fun ω => ?_)
  · rw [Real.norm_eq_abs]
    exact abs_mul_le_of_le_one (hξb ω) (h.abs_brMainSum_le hC hD1 hD1' hst n ω)
  · exact (h.tendsto_brMainSum hF hG hst ω).const_mul (ξ ω)

theorem tendsto_integral_brErrSum {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F)
    (hG : ContDiff ℝ 3 G) {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (hD2' : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C)
    (hLip' : ∀ x y, ‖iteratedFDeriv ℝ 2 G x - iteratedFDeriv ℝ 2 G y‖ ≤ C * ‖x - y‖)
    (hst : s ≤ t) {ξ : Ω → ℝ} (hξb : ∀ ω, |ξ ω| ≤ 1) :
    Tendsto (fun n => ∫ ω, ξ ω * brErrSum F G X M b a s t n ω ∂P) atTop (𝓝 0) := by
  set T : ℝ := (t : ℝ) - s with hTdef
  have hT : (0 : ℝ) ≤ T := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  set c2 := (1 / 2) * C + C * (2 * K + K * T)
  set c4 := 2 * c2 * K ^ 2 * T + C * K * (1 + (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2)
  have hdet : Tendsto (fun n : ℕ => (n : ℝ) * (T / n) ^ 2) atTop (𝓝 0) := by
    have hl := (tendsto_mesh (s := s) (t := t)).const_mul T
    rw [mul_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp
    rw [← hTdef]
    ring
  have hc : ∀ n i, Integrable (cubeSum M s t i n) P := fun n i =>
    integrable_of_abs_le (h.measurable_cubeSum i n) (h.abs_cubeSum_le i n)
  have hv : ∀ n, Integrable (varSum M s t n) P := fun n =>
    integrable_of_abs_le (h.measurable_varSum n) (h.abs_varSum_le hst n)
  have hbound : ∀ n, ‖∫ ω, ξ ω * brErrSum F G X M b a s t n ω ∂P‖ ≤
      (4 * C * c2 + 16 * K * c2 ^ 2) * (Fintype.card ι : ℝ) ^ 2 *
          ∑ i, ∫ ω, cubeSum M s t i n ω ∂P +
        2 * C * c4 * ∫ ω, varSum M s t n ω ∂P + 2 * c4 ^ 2 * (n * (T / n) ^ 2) := by
    intro n
    have hA : Integrable (fun ω => (4 * C * c2 + 16 * K * c2 ^ 2) * (Fintype.card ι : ℝ) ^ 2 *
        ∑ i, cubeSum M s t i n ω) P :=
      (integrable_finsetSum _ fun i _ => hc n i).const_mul _
    have hB : Integrable (fun ω => 2 * C * c4 * varSum M s t n ω) P := (hv n).const_mul _
    have hAB : Integrable (fun ω => (4 * C * c2 + 16 * K * c2 ^ 2) * (Fintype.card ι : ℝ) ^ 2 *
        ∑ i, cubeSum M s t i n ω + 2 * C * c4 * varSum M s t n ω) P := hA.add hB
    have hR : Integrable (fun ω => (4 * C * c2 + 16 * K * c2 ^ 2) * (Fintype.card ι : ℝ) ^ 2 *
        ∑ i, cubeSum M s t i n ω + 2 * C * c4 * varSum M s t n ω +
        2 * c4 ^ 2 * (n * (T / n) ^ 2)) P := hAB.add (integrable_const _)
    refine (norm_integral_le_of_norm_le hR (.of_forall fun ω => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      exact abs_mul_le_of_le_one (hξb ω)
        (h.abs_brErrSum_le hF hG hC hD1 hD2 hLip hD1' hD2' hLip' hst n ω)
    · rw [integral_add hAB (integrable_const _), integral_add hA hB, integral_const_mul,
        integral_const_mul, integral_finsetSum _ fun i _ => hc n i, integral_const]
      simp
  refine squeeze_zero_norm hbound ?_
  have hlim := (((tendsto_finset_sum Finset.univ fun i _ =>
    h.tendsto_integral_cubeSum hst i).const_mul
      ((4 * C * c2 + 16 * K * c2 ^ 2) * (Fintype.card ι : ℝ) ^ 2)).add
    ((h.tendsto_integral_varSum hst).const_mul (2 * C * c4))).add (hdet.const_mul (2 * c4 ^ 2))
  simpa using hlim

/-- **The bracket of two Itô processes.** `d⟨F(X), G(X)⟩ = ∑ᵢⱼ aⁱʲ ∂ᵢF(X) ∂ⱼG(X) dt`, in
martingale-problem form. -/
theorem integral_mul_bracket_eq_zero {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F)
    (hG : ContDiff ℝ 3 G) {C : ℝ} (hC : 0 ≤ C) (hF0 : ∀ x, |F x| ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (hG0 : ∀ x, |G x| ≤ C)
    (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (hD2' : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C)
    (hLip' : ∀ x y, ‖iteratedFDeriv ℝ 2 G x - iteratedFDeriv ℝ 2 G y‖ ≤ C * ‖x - y‖)
    (hst : s ≤ t) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 s] ξ) (hξb : ∀ ω, |ξ ω| ≤ 1) :
    ∫ ω, ξ ω * (itoProc F X b a t ω * itoProc G X b a t ω -
        itoProc F X b a s ω * itoProc G X b a s ω - brInt F G X a s t ω) ∂P = 0 := by
  have hξm : Measurable ξ := (hξ.mono (𝓕.le s)).measurable
  have hU := h.martingale_itoProc (P := P) hF hC hF0 hD1 hD2 hLip
  have hV := h.martingale_itoProc (P := P) hG hC hG0 hD1' hD2' hLip'
  have hmU : ∀ r, Measurable (itoProc F X b a r) := fun r =>
    ((hU.stronglyAdapted r).mono (𝓕.le r)).measurable
  have hmV : ∀ r, Measurable (itoProc G X b a r) := fun r =>
    ((hV.stronglyAdapted r).mono (𝓕.le r)).measurable
  set B : ℝ := C + C * K * (t : ℝ) * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2)
  have hb : ∀ (H : (ι → ℝ) → ℝ), ContDiff ℝ 3 H → (∀ x, |H x| ≤ C) →
      (∀ x, ‖fderiv ℝ H x‖ ≤ C) → (∀ x, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ C) →
      ∀ r ≤ t, ∀ ω, |itoProc H X b a r ω| ≤ B := by
    intro H hH hH0 hH1 hH2 r hr ω
    refine (h.abs_itoProc_le hH hC hH0 hH1 hH2 r ω).trans ?_
    have h1 : (r : ℝ) ≤ t := NNReal.coe_le_coe.2 hr
    have h2 : 0 ≤ C * K := mul_nonneg hC h.K_nonneg
    have h3 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h3
    linarith
  have hUV : Integrable (fun ω => ξ ω * (itoProc F X b a t ω * itoProc G X b a t ω -
      itoProc F X b a s ω * itoProc G X b a s ω)) P := by
    refine integrable_of_abs_le (hξm.mul (((hmU t).mul (hmV t)).sub ((hmU s).mul (hmV s))))
      (B := B * B + B * B) fun ω => abs_mul_le_of_le_one (hξb ω) ?_
    have ht := hb F hF hF0 hD1 hD2 t le_rfl ω
    have hs := hb F hF hF0 hD1 hD2 s hst ω
    have ht' := hb G hG hG0 hD1' hD2' t le_rfl ω
    have hs' := hb G hG hG0 hD1' hD2' s hst ω
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul ht ht' (abs_nonneg _) ((abs_nonneg _).trans ht)
    · exact mul_le_mul hs hs' (abs_nonneg _) ((abs_nonneg _).trans hs)
  have hI : Integrable (fun ω => ξ ω * brInt F G X a s t ω) P :=
    integrable_of_abs_le (hξm.mul (h.measurable_brInt hF hG hst))
      (fun ω => abs_mul_le_of_le_one (hξb ω) (h.abs_brInt_le hF hG hC hD1 hD1' hst ω))
  have hlim := (h.tendsto_integral_brMainSum hF hG hC hD1 hD1' hst hξm hξb).add
    (h.tendsto_integral_brErrSum hF hG hC hD1 hD2 hLip hD1' hD2' hLip' hst hξb)
  rw [add_zero] at hlim
  have hconst : Tendsto (fun _ : ℕ => ∫ ω, ξ ω * (itoProc F X b a t ω * itoProc G X b a t ω -
      itoProc F X b a s ω * itoProc G X b a s ω) ∂P) atTop
      (𝓝 (∫ ω, ξ ω * brInt F G X a s t ω ∂P)) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (h.integral_br_decomp hF hG hC hF0 hD1 hD2 hLip hG0 hD1' hD2' hLip' hst hn hξ
      hξb).symm
  have heq := tendsto_nhds_unique tendsto_const_nhds hconst
  calc _ = ∫ ω, (ξ ω * (itoProc F X b a t ω * itoProc G X b a t ω -
        itoProc F X b a s ω * itoProc G X b a s ω) - ξ ω * brInt F G X a s t ω) ∂P :=
        integral_congr_ae (.of_forall fun ω => by ring)
    _ = 0 := by rw [integral_sub hUV hI, heq, sub_self]

theorem measurable_brMainSum_le {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F)
    (hG : ContDiff ℝ 3 G) (t : ℝ≥0) (n : ℕ) :
    Measurable[𝓕 t] (brMainSum F G X a 0 t n) := by
  unfold brMainSum
  refine Finset.measurable_sum _ fun k hk => ?_
  have hk1 : grid 0 t n (k + 1) ≤ t :=
    (grid_mem (show (0 : ℝ≥0) ≤ t from bot_le) (Finset.mem_range.1 hk)).2
  have hk0 : grid 0 t n k ≤ t := (grid_le_succ n k).trans hk1
  have hX := h.measurable_X_le hk0
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((h.measurable_Ab_le i j hk1).sub (h.measurable_Ab_le i j hk0)).mul
      (((continuous_D1 hF i).measurable.comp hX).mul ((continuous_D1 hG j).measurable.comp hX))

theorem measurable_brInt_le {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G)
    (t : ℝ≥0) : Measurable[𝓕 t] (brInt F G X a 0 t) :=
  @measurable_of_tendsto_metrizable Ω ℝ (𝓕 t) _ _ _ _ _ _
    (fun n => h.measurable_brMainSum_le hF hG t n)
    (tendsto_pi_nhds.2 fun ω => h.tendsto_brMainSum hF hG (show (0 : ℝ≥0) ≤ t from bot_le) ω)

theorem brInt_sub {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G) {C : ℝ}
    (hC : 0 ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C)
    (s t : ℝ≥0) (ω : Ω) :
    brInt F G X a 0 t ω - brInt F G X a 0 s ω = brInt F G X a s t ω := by
  have hm : Measurable fun u : ℝ => brGen F G (X u.toNNReal ω) (fun i j => a i j u ω) := by
    unfold brGen
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (h.a_meas i j ω).mul ((((continuous_D1 hF i).comp (h.continuous_X_real ω)).mul
        ((continuous_D1 hG j).comp (h.continuous_X_real ω))).measurable)
  have hb : ∀ u : ℝ, |brGen F G (X u.toNNReal ω) (fun i j => a i j u ω)| ≤
      (Fintype.card ι : ℝ) ^ 2 * (K * (C * C)) := fun u =>
    abs_brGen_le hC h.K_nonneg hD1 hD1' _ _ fun i j => h.a_bdd i j u ω
  unfold brInt
  simp only [NNReal.coe_zero]
  exact intervalIntegral.integral_interval_sub_left (intervalIntegrable_of_bdd hm hb _ _)
    (intervalIntegrable_of_bdd hm hb _ _)

/-- **The bracket martingale.** `itoProc F · itoProc G − ∫₀ᵗ brGen F G X a` is a martingale. -/
theorem martingale_bracket {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F)
    (hG : ContDiff ℝ 3 G) {C : ℝ} (hC : 0 ≤ C) (hF0 : ∀ x, |F x| ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (hG0 : ∀ x, |G x| ≤ C)
    (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (hD2' : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C)
    (hLip' : ∀ x y, ‖iteratedFDeriv ℝ 2 G x - iteratedFDeriv ℝ 2 G y‖ ≤ C * ‖x - y‖) :
    Martingale (fun t ω => itoProc F X b a t ω * itoProc G X b a t ω - brInt F G X a 0 t ω)
      𝓕 P := by
  have hU := h.martingale_itoProc (P := P) hF hC hF0 hD1 hD2 hLip
  have hV := h.martingale_itoProc (P := P) hG hC hG0 hD1' hD2' hLip'
  have hm : ∀ t, Measurable[𝓕 t]
      (fun ω => itoProc F X b a t ω * itoProc G X b a t ω - brInt F G X a 0 t ω) := fun t =>
    (((hU.stronglyAdapted t).measurable).mul ((hV.stronglyAdapted t).measurable)).sub
      (h.measurable_brInt_le hF hG t)
  have hi : ∀ t, Integrable
      (fun ω => itoProc F X b a t ω * itoProc G X b a t ω - brInt F G X a 0 t ω) P := by
    intro t
    set B : ℝ := C + C * K * (t : ℝ) * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2)
    refine integrable_of_abs_le ((hm t).mono (𝓕.le t) le_rfl)
      (B := B * B + (Fintype.card ι : ℝ) ^ 2 * (K * ((t : ℝ) - (0 : ℝ≥0)) * (C * C)))
      fun ω => ?_
    have h1 := h.abs_itoProc_le hF hC hF0 hD1 hD2 t ω
    have h2 := h.abs_itoProc_le hG hC hG0 hD1' hD2' t ω
    have h3 := h.abs_brInt_le hF hG hC hD1 hD1' (show (0 : ℝ≥0) ≤ t from bot_le) ω
    refine (abs_sub _ _).trans (add_le_add ?_ h3)
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  refine martingale_iff_setIntegral_eq.2 ⟨fun t => (hm t).stronglyMeasurable, hi, ?_⟩
  intro s t hst H hH
  have hξ : Measurable[𝓕 s] (H.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hH
  have hξb : ∀ ω, |H.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ H
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  have hz := h.integral_mul_bracket_eq_zero hF hG hC hF0 hD1 hD2 hLip hG0 hD1' hD2' hLip' hst
    hξ.stronglyMeasurable hξb
  have heq : ∀ ω, H.indicator (fun _ => (1 : ℝ)) ω * (itoProc F X b a t ω * itoProc G X b a t ω -
      itoProc F X b a s ω * itoProc G X b a s ω - brInt F G X a s t ω) =
      H.indicator (fun ω => itoProc F X b a t ω * itoProc G X b a t ω -
        brInt F G X a 0 t ω) ω -
      H.indicator (fun ω => itoProc F X b a s ω * itoProc G X b a s ω -
        brInt F G X a 0 s ω) ω := by
    intro ω
    have hg := h.brInt_sub hF hG hC hD1 hD1' s t ω
    by_cases hω : ω ∈ H
    · simp only [Set.indicator_of_mem hω, one_mul]
      rw [← hg]; ring
    · simp only [Set.indicator_of_notMem hω, zero_mul, sub_self]
  simp_rw [heq] at hz
  rw [integral_sub ((hi t).indicator (𝓕.le s H hH)) ((hi s).indicator (𝓕.le s H hH)),
    integral_indicator (𝓕.le s H hH), integral_indicator (𝓕.le s H hH), sub_eq_zero] at hz
  exact hz.symm

end ItoData

end IGBlueprint.Lib.Semimart
