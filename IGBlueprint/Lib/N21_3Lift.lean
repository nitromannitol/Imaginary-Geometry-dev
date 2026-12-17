import IGBlueprint.Lib.N21_3Wrap

set_option autoImplicit false
noncomputable section

open Complex Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Real NNReal ENNReal

/-! # Node 21.3: the real lift has Brownian increments

IG.tex 9184-9187: "The conditional increments are Brownian modulo `r`. Iteration on rationals
gives a continuous circle version whose real lift `N` has Brownian increments in this
filtration by lifting each future path."

Abstract form. A real process `N` (no path regularity) whose circle values are adapted to `𝓖`
has the conditional characters `E[1_A exp(iξ(N_t − N_s))] = P(A) e^{−ξ²(t−s)/2}` for
`ξ ∈ (2π/r)ℤ`, `A ∈ 𝓖_s`, `s ≤ t ≤ T`.

* `map_restrict_eq_wrapped`: the law of `N_t − N_s` mod `r` on `A` is `P(A)` times the wrapped
  Gaussian (Fourier uniqueness);
* `integral_mul_comp_increment`: hence `E[g F(N_t − N_s)] = E[g] ∫ F dwrapped` for bounded
  `𝓖_s`-measurable `g` and bounded measurable `F` on the circle;
* `integral_mul_prod_increment`: iterated along the grid `u_i = s + i(t−s)/m`;
* `eventually_sum_rep_eq`: for a continuous real path `L`, the sum of the representatives of the
  grid increments of `L` mod `r` is eventually `L_t − L_s` (uniform continuity);
* `setIntegral_exp_lift`: **for any continuous real lift `L` of `N` mod `r`, the conditional
  characters at all real frequencies are Gaussian**:
  `∫_A exp(iλ(L_t − L_s)) = P(A) e^{−λ²(t−s)/2}`. -/

namespace IGBlueprint.Lib.N21_3

variable {Ω : Type*} {r : ℝ} [hr : Fact (0 < r)]

section CondLaw

variable {G : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Ω → ℝ} {v : ℝ≥0}

/-- **The conditional law of a circle increment** from its Fourier characters. -/
theorem map_restrict_eq_wrapped (hD : AEMeasurable (fun x => (D x : AddCircle r)) P)
    (hchar : ∀ n : ℤ, ∀ A, MeasurableSet[G] A →
      ∫ x in A, cexp (I * ((2 * π * n / r * D x : ℝ) : ℂ)) ∂P =
        P.real A * ((Real.exp (-((2 * π * n / r) ^ 2 * v) / 2) : ℝ) : ℂ))
    {A : Set Ω} (hA : MeasurableSet[G] A) :
    (P.restrict A).map (fun x => (D x : AddCircle r)) = P A • wrapped r v := by
  haveI := isProbabilityMeasure_wrapped r v
  haveI : IsFiniteMeasure (P A • wrapped r v) :=
    ⟨by rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact measure_lt_top P A⟩
  refine measure_eq_of_fourier fun n => ?_
  rw [integral_map (hD.mono_measure Measure.restrict_le_self)
      (fourier n).continuous.aestronglyMeasurable, integral_smul_measure,
    integral_fourier_wrapped, ← measureReal_def, Complex.real_smul, ← hchar n A hA]
  simp_rw [fourier_coe_apply]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  congr 1; push_cast; ring

variable (hD : AEMeasurable (fun x => (D x : AddCircle r)) P)
  (hchar : ∀ n : ℤ, ∀ A, MeasurableSet[G] A →
      ∫ x in A, cexp (I * ((2 * π * n / r * D x : ℝ) : ℂ)) ∂P =
        P.real A * ((Real.exp (-((2 * π * n / r) ^ 2 * v) / 2) : ℝ) : ℂ))
  {F : AddCircle r → ℂ} (hF : Measurable F) (hF1 : ∀ z, ‖F z‖ ≤ 1)

include hD hchar hF in
theorem setIntegral_comp_increment {A : Set Ω} (hA : MeasurableSet[G] A) :
    ∫ x in A, F (D x) ∂P = P.real A * ∫ z, F z ∂(wrapped r v) := by
  rw [← integral_map (hD.mono_measure Measure.restrict_le_self) hF.aestronglyMeasurable,
    map_restrict_eq_wrapped hD hchar hA, integral_smul_measure, ← measureReal_def,
    Complex.real_smul]

include hD hchar hF hF1 in
theorem condExp_comp_increment (hG : G ≤ mΩ) :
    P[fun x => F (D x) | G] =ᵐ[P] fun _ => ∫ z, F z ∂(wrapped r v) := by
  have hFD : Integrable (fun x => F (D x)) P :=
    Integrable.of_bound (hF.comp_aemeasurable hD).aestronglyMeasurable 1
      (Eventually.of_forall fun x => hF1 _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG hFD (fun s _ _ => integrableOn_const)
    (fun s hs _ => ?_) aestronglyMeasurable_const).symm
  rw [setIntegral_const, setIntegral_comp_increment hD hchar hF hs, Complex.real_smul]

include hD hchar hF hF1 in
/-- **A bounded past factor and a function of the next circle increment are independent.** -/
theorem integral_mul_comp_increment (hG : G ≤ mΩ) {g : Ω → ℂ} (hg : AEStronglyMeasurable[G] g P)
    {C : ℝ} (hgC : ∀ᵐ x ∂P, ‖g x‖ ≤ C) :
    ∫ x, g x * F (D x) ∂P = (∫ z, F z ∂(wrapped r v)) * ∫ x, g x ∂P := by
  set H : Ω → ℂ := fun x => F (D x)
  have hHm : AEStronglyMeasurable H P := (hF.comp_aemeasurable hD).aestronglyMeasurable
  have hHi : Integrable H P := Integrable.of_bound hHm 1 (Eventually.of_forall fun x => hF1 _)
  have hgm : AEStronglyMeasurable g P := hg.mono hG
  have hgH : Integrable (fun x => ContinuousLinearMap.mul ℝ ℂ (g x) (H x)) P := by
    refine Integrable.of_bound (hgm.mul hHm) C ?_
    filter_upwards [hgC] with x hx
    simp only [ContinuousLinearMap.mul_apply', norm_mul]
    calc ‖g x‖ * ‖H x‖ ≤ C * 1 := by
          gcongr
          · exact (norm_nonneg _).trans hx
          · exact hF1 _
      _ = C := mul_one C
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := G)
    (ContinuousLinearMap.mul ℝ ℂ) hg hgH hHi
  have hinc := condExp_comp_increment hD hchar hF hF1 hG
  calc ∫ x, g x * H x ∂P
      = ∫ x, ContinuousLinearMap.mul ℝ ℂ (g x) (H x) ∂P := rfl
    _ = ∫ x, (P[fun x => ContinuousLinearMap.mul ℝ ℂ (g x) (H x) | G]) x ∂P :=
        (integral_condExp hG).symm
    _ = ∫ x, g x * ∫ z, F z ∂(wrapped r v) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hinc] with x h1 h2
        rw [h1, ContinuousLinearMap.mul_apply', h2]
    _ = _ := by rw [integral_mul_const, mul_comm]

end CondLaw

section Grid

variable {Ω : Type*}

/-- The grid `u_i = s + i(t − s)/m`. -/
def tgrid (s t : ℝ) (m i : ℕ) : ℝ := s + i * (t - s) / m

theorem tgrid_zero (s t : ℝ) (m : ℕ) : tgrid s t m 0 = s := by simp [tgrid]

theorem tgrid_top (s t : ℝ) {m : ℕ} (hm : 0 < m) : tgrid s t m m = t := by
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp only [tgrid]; field_simp; ring

theorem tgrid_succ_sub (s t : ℝ) (m i : ℕ) :
    tgrid s t m (i + 1) - tgrid s t m i = (t - s) / m := by
  simp only [tgrid]; push_cast; ring

theorem tgrid_mono (s t : ℝ) (hst : s ≤ t) (m : ℕ) : Monotone (tgrid s t m) := by
  intro i j hij
  simp only [tgrid]
  have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
  gcongr

theorem tgrid_le (s t : ℝ) (hst : s ≤ t) {m i : ℕ} (hi : i ≤ m) (hm : 0 < m) :
    tgrid s t m i ≤ t := by
  exact (tgrid_mono s t hst m hi).trans_eq (tgrid_top s t hm)

theorem tgrid_ge (s t : ℝ) (hst : s ≤ t) (m i : ℕ) : s ≤ tgrid s t m i := by
  exact (tgrid_zero s t m).symm.trans_le (tgrid_mono s t hst m (Nat.zero_le i))

/-- **The dyadic lift**: along fine grids, the representatives of the circle increments of a
continuous real path add up to its increment. -/
theorem eventually_sum_rep_eq {L : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hL : ContinuousOn L (Icc s t)) :
    ∀ᶠ m : ℕ in atTop, ∑ i ∈ Finset.range m,
      circRep r ((L (tgrid s t m (i + 1)) - L (tgrid s t m i) : ℝ) : AddCircle r) = L t - L s := by
  have hr0 : 0 < r := hr.out
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hL) (r / 2) (by positivity)
  have hsmall : ∀ᶠ m : ℕ in atTop, (t - s) / m < δ :=
    ((tendsto_const_nhds (x := t - s)).div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hδ)
  filter_upwards [hsmall, eventually_gt_atTop 0] with m hm hm0
  have hterm : ∀ i ∈ Finset.range m,
      circRep r ((L (tgrid s t m (i + 1)) - L (tgrid s t m i) : ℝ) : AddCircle r) =
        L (tgrid s t m (i + 1)) - L (tgrid s t m i) := by
    intro i hi
    have hi' : i + 1 ≤ m := Finset.mem_range.1 hi
    refine circRep_coe r ?_
    have hmem : ∀ j ≤ m, tgrid s t m j ∈ Icc s t := fun j hj =>
      ⟨tgrid_ge s t hst m j, tgrid_le s t hst hj hm0⟩
    have := hU _ (hmem (i + 1) hi') _ (hmem i (by omega)) (by
      rw [Real.dist_eq, tgrid_succ_sub, abs_of_nonneg (div_nonneg (by linarith)
        (Nat.cast_nonneg m))]
      exact hm)
    rwa [Real.dist_eq] at this
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun i => L (tgrid s t m i)),
    tgrid_top s t hm0, tgrid_zero]

end Grid

section Process

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {𝓖 : ℝ → MeasurableSpace Ω} (h𝓖 : Monotone 𝓖) (h𝓖le : ∀ u, 𝓖 u ≤ mΩ)
  {N : ℝ → Ω → ℝ} {T : ℝ}
  (hNm : ∀ u ≤ T, AEStronglyMeasurable[𝓖 u] (fun x => (N u x : AddCircle r)) P)
  (hchar : ∀ n : ℤ, ∀ s t, s ≤ t → t ≤ T → ∀ A, MeasurableSet[𝓖 s] A →
      ∫ x in A, cexp (I * ((2 * π * n / r * (N t x - N s x) : ℝ) : ℂ)) ∂P =
        P.real A * ((Real.exp (-((2 * π * n / r) ^ 2 * (t - s)) / 2) : ℝ) : ℂ))
  {F : AddCircle r → ℂ} (hF : Measurable F) (hF1 : ∀ z, ‖F z‖ ≤ 1)

include h𝓖 hNm hF in
theorem aestronglyMeasurable_comp_sub {u w : ℝ} (hu : u ≤ T) (hw : w ≤ T) {a : ℝ}
    (hua : u ≤ a) (hwa : w ≤ a) :
    AEStronglyMeasurable[𝓖 a] (fun x => F ((N u x - N w x : ℝ) : AddCircle r)) P := by
  have h1 := (hNm u hu).mono (h𝓖 hua)
  have h2 := (hNm w hw).mono (h𝓖 hwa)
  have h3 : AEStronglyMeasurable[𝓖 a]
      (fun x => ((N u x : AddCircle r) - (N w x : AddCircle r))) P := h1.sub h2
  have h4 : AEStronglyMeasurable[𝓖 a] (fun x => F (h3.mk _ x)) P :=
    (hF.comp h3.stronglyMeasurable_mk.measurable).stronglyMeasurable.aestronglyMeasurable
  refine h4.congr ?_
  filter_upwards [h3.ae_eq_mk] with x hx
  rw [← hx, AddCircle.coe_sub]

include h𝓖 h𝓖le hNm hchar hF hF1 in
/-- **One step**: a bounded past factor against a function of the next increment. -/
theorem integral_mul_comp_step {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) {v : ℝ≥0}
    (hv : (v : ℝ) = t - s) {g : Ω → ℂ} (hg : AEStronglyMeasurable[𝓖 s] g P) {C : ℝ}
    (hgC : ∀ᵐ x ∂P, ‖g x‖ ≤ C) :
    ∫ x, g x * F ((N t x - N s x : ℝ) : AddCircle r) ∂P =
      (∫ z, F z ∂(wrapped r v)) * ∫ x, g x ∂P := by
  have hD : AEMeasurable (fun x => ((N t x - N s x : ℝ) : AddCircle r)) P := by
    have h1 := ((hNm t htT).mono (h𝓖le t)).sub ((hNm s (hst.trans htT)).mono (h𝓖le s))
    refine h1.aemeasurable.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, AddCircle.coe_sub]
  refine integral_mul_comp_increment hD (fun n A hA => ?_) hF hF1 (h𝓖le s) hg hgC
  rw [hv]; exact hchar n s t hst htT A hA

include h𝓖 h𝓖le hNm hchar hF hF1 in
/-- **Iteration along the grid**. -/
theorem integral_mul_prod_increment {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) {m : ℕ} (hm : 0 < m)
    {v : ℝ≥0} (hv : (v : ℝ) * m = t - s) {g : Ω → ℂ} (hg : AEStronglyMeasurable[𝓖 s] g P)
    {C : ℝ} (hgC : ∀ᵐ x ∂P, ‖g x‖ ≤ C) :
    ∫ x, g x * ∏ i ∈ Finset.range m,
        F ((N (tgrid s t m (i + 1)) x - N (tgrid s t m i) x : ℝ) : AddCircle r) ∂P =
      (∫ z, F z ∂(wrapped r v)) ^ m * ∫ x, g x ∂P := by
  set u := tgrid s t m
  have huT : ∀ i ≤ m, u i ≤ T := fun i hi => (tgrid_le s t hst hi hm).trans htT
  have hsu : ∀ i, s ≤ u i := tgrid_ge s t hst m
  have hstep : ∀ i, (v : ℝ) = u (i + 1) - u i := fun i => by
    rw [tgrid_succ_sub]
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    field_simp; linarith
  -- the past factor at step `j` and its measurability
  have key : ∀ j ≤ m,
      AEStronglyMeasurable[𝓖 (u j)] (fun x => g x * ∏ i ∈ Finset.range j,
        F ((N (u (i + 1)) x - N (u i) x : ℝ) : AddCircle r)) P ∧
      (∀ᵐ x ∂P, ‖g x * ∏ i ∈ Finset.range j,
        F ((N (u (i + 1)) x - N (u i) x : ℝ) : AddCircle r)‖ ≤ C) ∧
      ∫ x, g x * ∏ i ∈ Finset.range j,
        F ((N (u (i + 1)) x - N (u i) x : ℝ) : AddCircle r) ∂P =
        (∫ z, F z ∂(wrapped r v)) ^ j * ∫ x, g x ∂P := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, pow_zero, one_mul]
      exact ⟨hg.mono (h𝓖 (hsu 0)), hgC, trivial⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have hF' := aestronglyMeasurable_comp_sub h𝓖 hNm hF (huT (j + 1) hj) (huT j (by omega))
        (le_refl (u (j + 1))) (tgrid_mono s t hst m (Nat.le_succ j))
      simp_rw [Finset.prod_range_succ, ← mul_assoc]
      refine ⟨(h1.mono (h𝓖 (tgrid_mono s t hst m (Nat.le_succ j)))).mul hF', ?_, ?_⟩
      · filter_upwards [h2] with x hx
        rw [norm_mul]
        calc _ ≤ C * 1 := by
              gcongr
              · exact (norm_nonneg _).trans hx
              · exact hF1 _
          _ = C := mul_one C
      · rw [integral_mul_comp_step h𝓖 h𝓖le hNm hchar hF hF1 (tgrid_mono s t hst m
            (Nat.le_succ j)) (huT (j + 1) hj) (hstep j) h1 h2, h3, pow_succ]
        ring
  exact (key m le_rfl).2.2

end Process

section Assembly

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {𝓖 : ℝ → MeasurableSpace Ω} (h𝓖 : Monotone 𝓖) (h𝓖le : ∀ u, 𝓖 u ≤ mΩ)
  {N : ℝ → Ω → ℝ} {T : ℝ}
  (hNm : ∀ u ≤ T, AEStronglyMeasurable[𝓖 u] (fun x => (N u x : AddCircle r)) P)
  (hchar : ∀ n : ℤ, ∀ s t, s ≤ t → t ≤ T → ∀ A, MeasurableSet[𝓖 s] A →
      ∫ x in A, cexp (I * ((2 * π * n / r * (N t x - N s x) : ℝ) : ℂ)) ∂P =
        P.real A * ((Real.exp (-((2 * π * n / r) ^ 2 * (t - s)) / 2) : ℝ) : ℂ))

include h𝓖 h𝓖le hNm hchar in
/-- **The real lift has Gaussian conditional characters at all frequencies** (IG.tex
9185-9187): if `L` has continuous paths on `[s, t]` and `L_u ≡ N_u` mod `r` a.s. for each `u`,
then `∫_A exp(iλ(L_t − L_s)) = P(A) e^{−λ²(t−s)/2}` for `A ∈ 𝓖_s`. -/
theorem setIntegral_exp_lift {L : ℝ → Ω → ℝ} (hLm : ∀ u, Measurable (L u)) {s t : ℝ}
    (hst : s ≤ t) (htT : t ≤ T) (hLc : ∀ ω, ContinuousOn (fun u => L u ω) (Icc s t))
    (hLN : ∀ u ∈ Icc s t, ∀ᵐ ω ∂P, (L u ω : AddCircle r) = N u ω) (l : ℝ) {A : Set Ω}
    (hA : MeasurableSet[𝓖 s] A) :
    ∫ ω in A, cexp (I * ((l * (L t ω - L s ω) : ℝ) : ℂ)) ∂P =
      P.real A * ((Real.exp (-(l ^ 2 * (t - s)) / 2) : ℝ) : ℂ) := by
  set c : ℝ≥0 := ⟨t - s, by linarith⟩
  set fm : ℕ → Ω → ℂ := fun m ω => ∏ i ∈ Finset.range m,
    repChar r l ((L (tgrid s t m (i + 1)) ω - L (tgrid s t m i) ω : ℝ) : AddCircle r)
  have hfm_m : ∀ m, AEStronglyMeasurable (fm m) (P.restrict A) := fun m =>
    (Finset.measurable_prod _ fun i _ => (measurable_repChar r l).comp
      (AddCircle.measurable_mk'.comp ((hLm _).sub (hLm _)))).aestronglyMeasurable
  have hfm_b : ∀ m ω, ‖fm m ω‖ ≤ 1 := fun m ω => by
    simp only [fm, norm_prod, norm_repChar, Finset.prod_const_one, le_refl]
  -- pointwise limit
  have hlim : ∀ ω, Tendsto (fun m => fm m ω) atTop
      (𝓝 (cexp (I * ((l * (L t ω - L s ω) : ℝ) : ℂ)))) := by
    intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_sum_rep_eq (r := r) hst (hLc ω)] with m hm
    simp only [fm, repChar]
    rw [← Complex.exp_sum, ← hm]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
  have hint : Tendsto (fun m => ∫ ω in A, fm m ω ∂P) atTop
      (𝓝 (∫ ω in A, cexp (I * ((l * (L t ω - L s ω) : ℝ) : ℂ)) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hfm_m (integrable_const _)
      (fun m => Eventually.of_forall fun ω => hfm_b m ω)
      (Eventually.of_forall hlim)
  -- each approximation is a product of independent wrapped characters
  have hval : ∀ m : ℕ, 0 < m → ∫ ω in A, fm m ω ∂P =
      (∫ z, repChar r l z ∂(wrapped r (c / m))) ^ m * P.real A := by
    intro m hm
    have hcm : ((c / m : ℝ≥0) : ℝ) * m = t - s := by
      have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      push_cast; field_simp; rfl
    have hg : AEStronglyMeasurable[𝓖 s] (A.indicator fun _ => (1 : ℂ)) P :=
      (stronglyMeasurable_const.indicator hA).aestronglyMeasurable
    have hgC : ∀ᵐ x ∂P, ‖A.indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 :=
      Eventually.of_forall fun x => by
        by_cases hx : x ∈ A <;> simp [hx]
    have h := integral_mul_prod_increment h𝓖 h𝓖le hNm hchar (measurable_repChar r l)
      (norm_repChar r l · |>.le) hst htT hm hcm hg hgC
    rw [integral_indicator_const _ (h𝓖le s A hA), Complex.real_smul, mul_one] at h
    rw [← h, ← integral_indicator (h𝓖le s A hA)]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ ω ∂P, ∀ i : ℕ, i ≤ m →
        (L (tgrid s t m i) ω : AddCircle r) = N (tgrid s t m i) ω := by
      refine ae_all_iff.2 fun i => ?_
      by_cases hi : i ≤ m
      · filter_upwards [hLN _ ⟨tgrid_ge s t hst m i, tgrid_le s t hst hi hm⟩] with ω h _
        exact h
      · exact Eventually.of_forall fun ω h => absurd h hi
    filter_upwards [hae] with ω hω
    by_cases hωA : ω ∈ A
    · simp only [indicator_of_mem hωA, one_mul, fm]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [AddCircle.coe_sub, AddCircle.coe_sub, hω i (by omega), hω (i + 1) (by omega)]
    · simp [indicator_of_notMem hωA]
  have hlim2 : Tendsto (fun m => ∫ ω in A, fm m ω ∂P) atTop
      (𝓝 (((Real.exp (-(l ^ 2 * c) / 2) : ℝ) : ℂ) * P.real A)) := by
    refine ((tendsto_pow_integral_repChar r l c).mul_const _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact (hval m hm).symm
  rw [tendsto_nhds_unique hint hlim2, mul_comm]
  rfl

end Assembly

end IGBlueprint.Lib.N21_3
