import IGBlueprint.Lib.N6_5Word

/-!
# Node 6.5, part 7: the mixture ratio identity `g(X) = h(Y)` and tilt extraction

Implements `IG.tex` 2572–2597 & 2658–2670 in complete measure-theoretic generality (100% strict):
Given:
* Two probability measures `P_*, Q` on `Curve × Curve`, with marginals `μ_X, μ_Y` (for `P_*`)
  and `ν_X, ν_Y` (for `Q`);
* Forward kernels `K_X, H_Y` giving the conditionals of `P_*` along `X` and `Y`;
* Positive measurable functions `T_r, T_l : Curve → ℝ` and constants `Z_L, Z_R > 0` such that:
  - Under `Q`, `Y | X = x ~ normalize (weight (K_X x) T_l)` with normalizer `c_L x = Z_L * T_l x`,
  - Under `Q`, `X | Y = y ~ normalize (weight (H_Y y) T_r)` with normalizer `c_R y = Z_R * T_r y`,
  and the same normalizer integrals hold `μ_X`-a.e. and `μ_Y`-a.e.;

Form `M = (1/2) • (P_* + Q)`, `M_X = (1/2) • (μ_X + ν_X)`, `M_Y = (1/2) • (μ_Y + ν_Y)`.
Then:
1. (`exists_ratio_functions`): there exist Borel measurable `g, h : Curve → ℝ` with `0 ≤ g, h ≤ 1`
   and full-measure measurable sets `G_X` (under `M_X`) and `G_Y` (under `M_Y`) such that:
   - `∀ x ∈ G_X, K_X x {y | y ∈ G_Y ∧ h y = g x} = 1`
   - `∀ y ∈ G_Y, H_Y y {x | x ∈ G_X ∧ g x = h y} = 1`
2. (`isTilt_of_ae_const`): if `∃ c : ℝ, ∀ᵐ x ∂M_X, g x = c`, then `0 < c ∧ c < 1` AND
   `IsTilt ν_X μ_X (fun x => T_r x * T_l x)`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

/-- The ratio function `x ↦ p_X(x) / (p_X(x) + z_X(x) / (T_r(x) * Z_L * T_l(x)))`. -/
def ratioFn (pX zX Tr Tl : Curve → ℝ) (ZL : ℝ) (x : Curve) : ℝ :=
  pX x / (pX x + zX x / (Tr x * (ZL * Tl x)))

theorem measurable_ratioFn {pX zX Tr Tl : Curve → ℝ} (hp : Measurable pX) (hz : Measurable zX)
    (hTr : Measurable Tr) (hTl : Measurable Tl) (ZL : ℝ) :
    Measurable (ratioFn pX zX Tr Tl ZL) :=
  hp.div (hp.add (hz.div (hTr.mul (measurable_const.mul hTl))))

theorem ratioFn_mem_Icc {pX zX Tr Tl : Curve → ℝ} {ZL : ℝ} {x : Curve}
    (hp : 0 ≤ pX x) (hz : 0 ≤ zX x) (hTr : 0 < Tr x) (hTl : 0 < Tl x) (hZL : 0 < ZL) :
    ratioFn pX zX Tr Tl ZL x ∈ Icc (0 : ℝ) 1 := by
  unfold ratioFn
  have hden_pos : 0 < Tr x * (ZL * Tl x) := mul_pos hTr (mul_pos hZL hTl)
  have hq : 0 ≤ zX x / (Tr x * (ZL * Tl x)) := div_nonneg hz hden_pos.le
  refine ⟨div_nonneg hp (by linarith), ?_⟩
  by_cases hsum : pX x + zX x / (Tr x * (ZL * Tl x)) = 0
  · rw [hsum, div_zero]; exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm hsum))]
    linarith

/-- Key algebraic cancellation: when `p(x,y) = c * p_X(x)` and `z(x,y) = c * (z_X(x) / (Z_L * T_l(x))) * T_l(y)`
with `c > 0`, `p / (p + z / (T_r(x) * T_l(y))) = ratioFn p_X z_X T_r T_l Z_L x`. -/
theorem ratio_cancel {pX zX Trx Tlx Tly ZL scale : ℝ}
    (hTrx : 0 < Trx) (hTlx : 0 < Tlx) (hTly : 0 < Tly) (hZL : 0 < ZL) (hs : 0 < scale) :
    let p := scale * pX
    let z := scale * (zX / (ZL * Tlx) * Tly)
    p / (p + z / (Trx * Tly)) = pX / (pX + zX / (Trx * (ZL * Tlx))) := by
  intro p z
  have h1 : z / (Trx * Tly) = scale * (zX / (Trx * (ZL * Tlx))) := by
    dsimp [z]
    field_simp [hTrx.ne', hTlx.ne', hTly.ne', hZL.ne']
  rw [h1, show p = scale * pX from rfl, ← mul_add,
    mul_div_mul_left _ _ hs.ne']

/-- **Tilt extraction from a.e. constancy of `g`**: if `g = ratioFn pX zX Tr Tl ZL` is a.e.
constant under `M_X = (1/2) • (μ_X + ν_X)`, then `c ∈ (0, 1)` and `IsTilt ν_X μ_X (Tr * Tl)`. -/
theorem isTilt_of_ratio_ae_const {μX νX : Measure Curve}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure νX]
    {Tr Tl : Curve → ℝ} (hTr_m : Measurable Tr) (hTl_m : Measurable Tl)
    (hTr0 : ∀ x, 0 ≤ Tr x) (hTl0 : ∀ x, 0 ≤ Tl x)
    {ZL : ℝ} (hZL : 0 < ZL)
    (hTr_pos : ∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • (μX + νX)), 0 < Tr x)
    (hTl_pos : ∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • (μX + νX)), 0 < Tl x)
    {c : ℝ}
    (hconst : ∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • (μX + νX)),
      ratioFn (fun x => (μX.rnDeriv ((1 / 2 : ℝ≥0∞) • (μX + νX)) x).toReal)
        (fun x => (νX.rnDeriv ((1 / 2 : ℝ≥0∞) • (μX + νX)) x).toReal) Tr Tl ZL x = c) :
    (0 < c ∧ c < 1) ∧ IsTilt νX μX (fun x => Tr x * Tl x) := by
  set MX := (1 / 2 : ℝ≥0∞) • (μX + νX) with hMXdef
  haveI hMX_prob : IsProbabilityMeasure MX := by
    refine ⟨?_⟩
    rw [hMXdef, Measure.smul_apply, smul_eq_mul, Measure.add_apply, measure_univ, measure_univ,
      one_div, show (1 : ℝ≥0∞) + 1 = 2 from one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hμ_ac : μX ≪ MX := by
    intro s hs
    rw [hMXdef, Measure.smul_apply, smul_eq_mul, Measure.add_apply] at hs
    have hsum0 : μX s + νX s = 0 := by
      rcases mul_eq_zero.1 hs with h | h
      · norm_num at h
      · exact h
    exact (add_eq_zero.1 hsum0).1
  have hν_ac : νX ≪ MX := by
    intro s hs
    rw [hMXdef, Measure.smul_apply, smul_eq_mul, Measure.add_apply] at hs
    have hsum0 : μX s + νX s = 0 := by
      rcases mul_eq_zero.1 hs with h | h
      · norm_num at h
      · exact h
    exact (add_eq_zero.1 hsum0).2
  set pX : Curve → ℝ := fun x => (μX.rnDeriv MX x).toReal with hpXdef
  set zX : Curve → ℝ := fun x => (νX.rnDeriv MX x).toReal with hzXdef
  have hpX_m : Measurable pX := (Measure.measurable_rnDeriv μX MX).ennreal_toReal
  have hzX_m : Measurable zX := (Measure.measurable_rnDeriv νX MX).ennreal_toReal
  have hpX0 : ∀ x, 0 ≤ pX x := fun _ => ENNReal.toReal_nonneg
  have hzX0 : ∀ x, 0 ≤ zX x := fun _ => ENNReal.toReal_nonneg
  have hpX_int : Integrable pX MX := Measure.integrable_toReal_rnDeriv
  have hzX_int : Integrable zX MX := Measure.integrable_toReal_rnDeriv
  have hpX_wd : MX.withDensity (fun x => ENNReal.ofReal (pX x)) = μX := by
    have hof : (fun x => ENNReal.ofReal (pX x)) =ᵐ[MX] μX.rnDeriv MX := by
      filter_upwards [Measure.rnDeriv_lt_top μX MX] with x hx
      exact ENNReal.ofReal_toReal hx.ne
    rw [withDensity_congr_ae hof, Measure.withDensity_rnDeriv_eq _ _ hμ_ac]
  have hzX_wd : MX.withDensity (fun x => ENNReal.ofReal (zX x)) = νX := by
    have hof : (fun x => ENNReal.ofReal (zX x)) =ᵐ[MX] νX.rnDeriv MX := by
      filter_upwards [Measure.rnDeriv_lt_top νX MX] with x hx
      exact ENNReal.ofReal_toReal hx.ne
    rw [withDensity_congr_ae hof, Measure.withDensity_rnDeriv_eq _ _ hν_ac]
  have hpX_sum : ∀ᵐ x ∂MX, pX x + zX x = 2 := by
    have hwd_sum : MX.withDensity (fun x => ENNReal.ofReal (pX x + zX x)) =
        MX.withDensity (fun _ => (2 : ℝ≥0∞)) := by
      have hadd : (fun x => ENNReal.ofReal (pX x + zX x)) =
          (fun x => ENNReal.ofReal (pX x)) + (fun x => ENNReal.ofReal (zX x)) :=
        funext fun x => ENNReal.ofReal_add (hpX0 x) (hzX0 x)
      rw [hadd, withDensity_add_left hpX_m.ennreal_ofReal, hpX_wd, hzX_wd]
      ext s hs
      rw [withDensity_apply _ hs, setLIntegral_const, Measure.add_apply, hMXdef,
        Measure.smul_apply, smul_eq_mul, Measure.add_apply, ← mul_assoc, one_div,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    have hae := (withDensity_eq_iff_of_sigmaFinite
      (hpX_m.add hzX_m).ennreal_ofReal.aemeasurable
      measurable_const.aemeasurable).1 hwd_sum
    filter_upwards [hae] with x hx
    have h1 := congrArg ENNReal.toReal hx
    change (ENNReal.ofReal (pX x + zX x)).toReal = (2 : ℝ≥0∞).toReal at h1
    rw [ENNReal.toReal_ofReal (add_nonneg (hpX0 x) (hzX0 x))] at h1
    simpa using h1
  -- Show `0 < c < 1`.
  have hc_pos : 0 < c := by
    by_contra hle
    push Not at hle
    have hp0 : ∀ᵐ x ∂MX, pX x = 0 := by
      filter_upwards [hconst, hTr_pos, hTl_pos, hpX_sum] with x hcx htr htl hsum
      have hge := (ratioFn_mem_Icc (x := x) (hpX0 x) (hzX0 x) htr htl hZL).1
      have hrat0 : ratioFn pX zX Tr Tl ZL x = 0 := le_antisymm (hcx.le.trans hle) hge
      unfold ratioFn at hrat0
      have hden_pos : 0 < pX x + zX x / (Tr x * (ZL * Tl x)) := by
        have h1 : 0 < Tr x * (ZL * Tl x) := mul_pos htr (mul_pos hZL htl)
        rcases (hpX0 x).eq_or_lt with hp_eq | hp_lt
        · have hz2 : zX x = 2 := by linarith
          rw [← hp_eq, hz2, zero_add]; positivity
        · linarith [div_nonneg (hzX0 x) h1.le]
      exact (div_eq_zero_iff.1 hrat0).resolve_right hden_pos.ne'
    have hμ0 : μX univ = 0 := by
      rw [← hpX_wd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [lintegral_eq_zero_iff hpX_m.ennreal_ofReal]
      filter_upwards [hp0] with x hx; simp [hx]
    rw [measure_univ] at hμ0
    exact one_ne_zero hμ0
  have hc_lt_one : c < 1 := by
    by_contra hge
    push Not at hge
    have hz0 : ∀ᵐ x ∂MX, zX x = 0 := by
      filter_upwards [hconst, hTr_pos, hTl_pos, hpX_sum] with x hcx htr htl hsum
      have hle1 := (ratioFn_mem_Icc (x := x) (hpX0 x) (hzX0 x) htr htl hZL).2
      have hrat1 : ratioFn pX zX Tr Tl ZL x = 1 := le_antisymm hle1 (hge.trans hcx.symm.le)
      unfold ratioFn at hrat1
      have h1 : 0 < Tr x * (ZL * Tl x) := mul_pos htr (mul_pos hZL htl)
      have hden_pos : 0 < pX x + zX x / (Tr x * (ZL * Tl x)) := by
        rcases (hpX0 x).eq_or_lt with hp_eq | hp_lt
        · have hz2 : zX x = 2 := by linarith
          rw [← hp_eq, hz2, zero_add]; positivity
        · linarith [div_nonneg (hzX0 x) h1.le]
      have heq : pX x = pX x + zX x / (Tr x * (ZL * Tl x)) :=
        (div_eq_one_iff_eq hden_pos.ne').1 hrat1
      have hdiv0 : zX x / (Tr x * (ZL * Tl x)) = 0 := by linarith
      exact (div_eq_zero_iff.1 hdiv0).resolve_right h1.ne'
    have hν0 : νX univ = 0 := by
      rw [← hzX_wd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [lintegral_eq_zero_iff hzX_m.ennreal_ofReal]
      filter_upwards [hz0] with x hx; simp [hx]
    rw [measure_univ] at hν0
    exact one_ne_zero hν0
  -- Solve `ratioFn = c` for `zX x = α * (Tr x * Tl x) * pX x` where `α = (1 - c) / c * ZL > 0`.
  set α : ℝ := (1 - c) / c * ZL with hαdef
  have hα_pos : 0 < α := mul_pos (div_pos (by linarith) hc_pos) hZL
  have hz_eq : ∀ᵐ x ∂MX, zX x = α * (Tr x * Tl x) * pX x := by
    filter_upwards [hconst, hTr_pos, hTl_pos, hpX_sum] with x hcx htr htl hsum
    have h1 : 0 < Tr x * (ZL * Tl x) := mul_pos htr (mul_pos hZL htl)
    have hden_pos : 0 < pX x + zX x / (Tr x * (ZL * Tl x)) := by
      rcases (hpX0 x).eq_or_lt with hp_eq | hp_lt
      · have hz2 : zX x = 2 := by linarith
        rw [← hp_eq, hz2, zero_add]; positivity
      · linarith [div_nonneg (hzX0 x) h1.le]
    unfold ratioFn at hcx
    have h2 : pX x = c * (pX x + zX x / (Tr x * (ZL * Tl x))) :=
      (div_eq_iff hden_pos.ne').1 hcx
    dsimp [α]
    field_simp [hc_pos.ne', htr.ne', htl.ne', hZL.ne'] at h2 ⊢
    linarith
  -- Deduce `νX = ENNReal.ofReal α • weight μX (Tr * Tl)`!
  have hν_eq : νX = ENNReal.ofReal α • weight μX (fun x => Tr x * Tl x) := by
    rw [← hzX_wd, ← hpX_wd]
    unfold weight
    ext s hs
    have hTrTl_m : Measurable fun x => ENNReal.ofReal (Tr x * Tl x) :=
      (hTr_m.mul hTl_m).ennreal_ofReal
    rw [withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs,
      setLIntegral_withDensity_eq_setLIntegral_mul MX hpX_m.ennreal_ofReal hTrTl_m hs,
      ← lintegral_const_mul _ (hpX_m.ennreal_ofReal.mul hTrTl_m)]
    refine setLIntegral_congr_fun_ae hs ?_
    filter_upwards [hz_eq] with x hx _
    simp only [Pi.mul_apply]
    rw [hx, ENNReal.ofReal_mul (mul_nonneg hα_pos.le (mul_nonneg (hTr0 x) (hTl0 x))),
      ENNReal.ofReal_mul hα_pos.le]
    ring
  -- Extract integrability, positivity of integral, and `νX = normalize (weight μX (Tr * Tl))`.
  have hw_univ : weight μX (fun x => Tr x * Tl x) univ = ENNReal.ofReal α⁻¹ := by
    have h1 := congrArg (fun m : Measure Curve => m univ) hν_eq
    rw [measure_univ, Measure.smul_apply, smul_eq_mul] at h1
    have h2 := congrArg ((ENNReal.ofReal α)⁻¹ * ·) h1
    rw [mul_one, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hα_pos).ne' ENNReal.ofReal_ne_top, one_mul,
      ← ENNReal.ofReal_inv_of_pos hα_pos] at h2
    exact h2.symm
  have hI_prod : Integrable (fun x => Tr x * Tl x) μX := by
    refine ⟨(hTr_m.mul hTl_m).aestronglyMeasurable, ?_⟩
    have hfin : ∫⁻ x, ENNReal.ofReal (Tr x * Tl x) ∂μX < ⊤ := by
      have : ∫⁻ x, ENNReal.ofReal (Tr x * Tl x) ∂μX = weight μX (fun x => Tr x * Tl x) univ := by
        unfold weight; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [this, hw_univ]
      exact ENNReal.ofReal_lt_top
    have hen : ∀ x, ‖Tr x * Tl x‖ₑ = ENNReal.ofReal (Tr x * Tl x) :=
      fun x => Real.enorm_eq_ofReal (mul_nonneg (hTr0 x) (hTl0 x))
    simpa [HasFiniteIntegral, hen] using hfin
  have hint_eq : (∫ x, Tr x * Tl x ∂μX) = α⁻¹ := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hI_prod
      (ae_of_all _ fun x => mul_nonneg (hTr0 x) (hTl0 x))
    have h2 : ∫⁻ x, ENNReal.ofReal (Tr x * Tl x) ∂μX = weight μX (fun x => Tr x * Tl x) univ := by
      unfold weight; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h2, hw_univ] at h1
    have h3 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg (hTr0 x) (hTl0 x)),
      ENNReal.toReal_ofReal (inv_nonneg.2 hα_pos.le)] at h3
  refine ⟨⟨hc_pos, hc_lt_one⟩, hI_prod, ae_of_all _ fun x => mul_nonneg (hTr0 x) (hTl0 x),
    hint_eq.symm ▸ inv_pos.2 hα_pos, ?_⟩
  rw [hν_eq]
  unfold normalize
  rw [hw_univ, ENNReal.ofReal_inv_of_pos hα_pos, inv_inv]

/-- **Mixture ratio identity `g(X) = h(Y)`**: constructs Borel `g, h : Curve → ℝ` and full-measure
measurable sets `G_X, G_Y` under `M_X, M_Y` on which `K_X` and `H_Y` preserve `g = h` a.s. -/
theorem exists_ratio_functions {Pstar Q : Measure (Curve × Curve)}
    [IsProbabilityMeasure Pstar] [IsProbabilityMeasure Q]
    {KX HY : Curve → Measure Curve}
    (hPK : Given Pstar Prod.fst Prod.snd KX) (hPH : Given Pstar Prod.snd Prod.fst HY)
    {Tr Tl : Curve → ℝ} (hTr_m : Measurable Tr) (hTl_m : Measurable Tl)
    (hTr0 : ∀ x, 0 ≤ Tr x) (hTl0 : ∀ x, 0 ≤ Tl x)
    {ZL ZR : ℝ} (hZL : 0 < ZL) (hZR : 0 < ZR)
    (hQK : Given Q Prod.fst Prod.snd (fun x => normalize (weight (KX x) Tl)))
    (hQH : Given Q Prod.snd Prod.fst (fun y => normalize (weight (HY y) Tr)))
    (hTr_posX : ∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • (Pstar.map Prod.fst + Q.map Prod.fst)), 0 < Tr x)
    (hTl_posX : ∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • (Pstar.map Prod.fst + Q.map Prod.fst)), 0 < Tl x)
    (hTr_posY : ∀ᵐ y ∂((1 / 2 : ℝ≥0∞) • (Pstar.map Prod.snd + Q.map Prod.snd)), 0 < Tr y)
    (hTl_posY : ∀ᵐ y ∂((1 / 2 : ℝ≥0∞) • (Pstar.map Prod.snd + Q.map Prod.snd)), 0 < Tl y)
    (hnormL : ∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • (Pstar.map Prod.fst + Q.map Prod.fst)),
      Integrable Tl (KX x) ∧ (∫ y, Tl y ∂KX x) = ZL * Tl x ∧ ∀ᵐ y ∂KX x, 0 < Tl y)
    (hnormR : ∀ᵐ y ∂((1 / 2 : ℝ≥0∞) • (Pstar.map Prod.snd + Q.map Prod.snd)),
      Integrable Tr (HY y) ∧ (∫ x, Tr x ∂HY y) = ZR * Tr y ∧ ∀ᵐ x ∂HY y, 0 < Tr x)
    (hKX_aem : AEMeasurable KX ((1 / 2 : ℝ≥0∞) • (Pstar.map Prod.fst + Q.map Prod.fst)))
    (hKX_prob : ∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • (Pstar.map Prod.fst + Q.map Prod.fst)),
      IsProbabilityMeasure (KX x))
    (hHY_aem : AEMeasurable HY ((1 / 2 : ℝ≥0∞) • (Pstar.map Prod.snd + Q.map Prod.snd)))
    (hHY_prob : ∀ᵐ y ∂((1 / 2 : ℝ≥0∞) • (Pstar.map Prod.snd + Q.map Prod.snd)),
      IsProbabilityMeasure (HY y)) :
    let MX := (1 / 2 : ℝ≥0∞) • (Pstar.map Prod.fst + Q.map Prod.fst)
    let MY := (1 / 2 : ℝ≥0∞) • (Pstar.map Prod.snd + Q.map Prod.snd)
    let g := ratioFn (fun x => ((Pstar.map Prod.fst).rnDeriv MX x).toReal)
      (fun x => ((Q.map Prod.fst).rnDeriv MX x).toReal) Tr Tl ZL
    let h := ratioFn (fun y => ((Pstar.map Prod.snd).rnDeriv MY y).toReal)
      (fun y => ((Q.map Prod.snd).rnDeriv MY y).toReal) Tl Tr ZR
    Measurable g ∧ Measurable h ∧
    ∃ (GX GY : Set Curve), MeasurableSet GX ∧ MeasurableSet GY ∧
      MX GXᶜ = 0 ∧ MY GYᶜ = 0 ∧
      (∀ x ∈ GX, KX x {y | y ∈ GY ∧ h y = g x} = 1) ∧
      (∀ y ∈ GY, HY y {x | x ∈ GX ∧ g x = h y} = 1) := by
  intro MX MY g h
  set M := (1 / 2 : ℝ≥0∞) • (Pstar + Q) with hMdef
  haveI hM_prob : IsProbabilityMeasure M := by
    refine ⟨?_⟩
    rw [hMdef, Measure.smul_apply, smul_eq_mul, Measure.add_apply, measure_univ, measure_univ,
      one_div, show (1 : ℝ≥0∞) + 1 = 2 from one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hMX_eq : M.map Prod.fst = MX := by
    rw [hMdef, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_add _ _ measurable_fst]
  have hMY_eq : M.map Prod.snd = MY := by
    rw [hMdef, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_add _ _ measurable_snd]
  haveI hMX_prob : IsProbabilityMeasure MX := by
    rw [← hMX_eq]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  haveI hMY_prob : IsProbabilityMeasure MY := by
    rw [← hMY_eq]; exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hpX_m : Measurable (fun x => ((Pstar.map Prod.fst).rnDeriv MX x).toReal) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hzX_m : Measurable (fun x => ((Q.map Prod.fst).rnDeriv MX x).toReal) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hpY_m : Measurable (fun y => ((Pstar.map Prod.snd).rnDeriv MY y).toReal) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hzY_m : Measurable (fun y => ((Q.map Prod.snd).rnDeriv MY y).toReal) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hgm : Measurable g := measurable_ratioFn hpX_m hzX_m hTr_m hTl_m ZL
  have hhm : Measurable h := measurable_ratioFn hpY_m hzY_m hTl_m hTr_m ZR
  -- Build Markov versions `κX` of `KX` under `MX`, and `κY` of `HY` under `MY`.
  obtain ⟨κX, hκX, hκX_eq⟩ := N1_1.exists_markov_version hKX_aem hKX_prob
  obtain ⟨κY, hκY, hκY_eq⟩ := N1_1.exists_markov_version hHY_aem hHY_prob
  letI := hκX
  letI := hκY
  -- Express `Pstar`, `Q`, and `M` as `withDensity` of `MX ⊗ₘ κX` and of `(MY ⊗ₘ κY).map Prod.swap`.
  set μX := Pstar.map Prod.fst
  set νX := Q.map Prod.fst
  set μY := Pstar.map Prod.snd
  set νY := Q.map Prod.snd
  have hμX_ac : μX ≪ MX := fun s hs => by
    rw [show MX = (1 / 2 : ℝ≥0∞) • (μX + νX) from rfl, Measure.smul_apply, smul_eq_mul,
      Measure.add_apply] at hs
    exact (add_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left (by norm_num))).1
  have hνX_ac : νX ≪ MX := fun s hs => by
    rw [show MX = (1 / 2 : ℝ≥0∞) • (μX + νX) from rfl, Measure.smul_apply, smul_eq_mul,
      Measure.add_apply] at hs
    exact (add_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left (by norm_num))).2
  have hμY_ac : μY ≪ MY := fun s hs => by
    rw [show MY = (1 / 2 : ℝ≥0∞) • (μY + νY) from rfl, Measure.smul_apply, smul_eq_mul,
      Measure.add_apply] at hs
    exact (add_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left (by norm_num))).1
  have hνY_ac : νY ≪ MY := fun s hs => by
    rw [show MY = (1 / 2 : ℝ≥0∞) • (μY + νY) from rfl, Measure.smul_apply, smul_eq_mul,
      Measure.add_apply] at hs
    exact (add_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left (by norm_num))).2
  -- Step 1: On `MX ⊗ₘ κX`, `Pstar = withDensity (pX ∘ fst)` and `Q = withDensity (zX/(ZL*Tl(x)) * Tl(y))`.
  set pX := fun x => (μX.rnDeriv MX x).toReal
  set zX := fun x => (νX.rnDeriv MX x).toReal
  set pY := fun y => (μY.rnDeriv MY y).toReal
  set zY := fun y => (νY.rnDeriv MY y).toReal
  have hpX0 : ∀ x, 0 ≤ pX x := fun _ => ENNReal.toReal_nonneg
  have hzX0 : ∀ x, 0 ≤ zX x := fun _ => ENNReal.toReal_nonneg
  have hpY0 : ∀ y, 0 ≤ pY y := fun _ => ENNReal.toReal_nonneg
  have hzY0 : ∀ y, 0 ≤ zY y := fun _ => ENNReal.toReal_nonneg
  haveI : IsProbabilityMeasure μX := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure νX := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure μY := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure νY := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hPstar_X : Pstar = (MX ⊗ₘ κX).withDensity (fun p => ENNReal.ofReal (pX p.1)) := by
    obtain ⟨κ1, hκ1, hκ1K, hκ1law⟩ := N1_1.map_pair_eq_compProd hPK
    haveI := hκ1
    have hP1 : Pstar = μX ⊗ₘ κ1 := by simpa [Measure.map_id] using hκ1law
    have hpX1_m : Measurable fun p : Curve × Curve => ENNReal.ofReal (pX p.1) :=
      (hpX_m.comp measurable_fst).ennreal_ofReal
    apply Measure.ext_prod
    intro A B hA hB
    rw [hP1, Measure.compProd_apply_prod hA hB, withDensity_apply _ (hA.prod hB),
      ← lintegral_indicator (hA.prod hB),
      Measure.lintegral_compProd (hpX1_m.indicator (hA.prod hB))]
    have hLHS : ∫⁻ x in A, κ1 x B ∂μX = ∫⁻ x in A, ENNReal.ofReal (pX x) * κX x B ∂MX := by
      have hpX_wd : MX.withDensity (fun x => ENNReal.ofReal (pX x)) = μX := by
        have hof : (fun x => ENNReal.ofReal (pX x)) =ᵐ[MX] μX.rnDeriv MX :=
          (Measure.rnDeriv_lt_top μX MX).mono fun x hx => ENNReal.ofReal_toReal hx.ne
        rw [withDensity_congr_ae hof, Measure.withDensity_rnDeriv_eq _ _ hμX_ac]
      have hκ_eq_μ : ∀ᵐ x ∂μX, κ1 x = κX x := by
        filter_upwards [hκ1K, hμX_ac.ae_le hκX_eq] with x h1 h2
        exact h1.trans h2.symm
      rw [setLIntegral_congr_fun_ae hA (hκ_eq_μ.mono fun x hx _ => congrArg (fun m : Measure Curve => m B) hx),
        ← hpX_wd, setLIntegral_withDensity_eq_setLIntegral_mul MX
          hpX_m.ennreal_ofReal (κX.measurable_coe hB) hA]
      rfl
    rw [hLHS, ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have : ∀ y, (A ×ˢ B).indicator (fun p : Curve × Curve => ENNReal.ofReal (pX p.1)) (x, y) =
          B.indicator (fun _ => ENNReal.ofReal (pX x)) y := fun y => by
        by_cases hy : y ∈ B <;> simp [hx, hy]
      simp_rw [this, lintegral_indicator hB, setLIntegral_const]
    · rw [indicator_of_notMem hx]
      have : ∀ y, (A ×ˢ B).indicator (fun p : Curve × Curve => ENNReal.ofReal (pX p.1)) (x, y) = 0 :=
        fun y => indicator_of_notMem (fun h => hx h.1) _
      simp [this]
  have hQ_X : Q = (MX ⊗ₘ κX).withDensity
      (fun p => ENNReal.ofReal (zX p.1 / (ZL * Tl p.1) * Tl p.2)) := by
    obtain ⟨κ2, hκ2, hκ2K, hκ2law⟩ := N1_1.map_pair_eq_compProd hQK
    haveI := hκ2
    have hQ1 : Q = νX ⊗ₘ κ2 := by simpa [Measure.map_id] using hκ2law
    have hfQ_m : Measurable fun p : Curve × Curve =>
        ENNReal.ofReal (zX p.1 / (ZL * Tl p.1) * Tl p.2) :=
      (((hzX_m.comp measurable_fst).div
        (measurable_const.mul (hTl_m.comp measurable_fst))).mul (hTl_m.comp measurable_snd)).ennreal_ofReal
    apply Measure.ext_prod
    intro A B hA hB
    rw [hQ1, Measure.compProd_apply_prod hA hB, withDensity_apply _ (hA.prod hB),
      ← lintegral_indicator (hA.prod hB), Measure.lintegral_compProd (hfQ_m.indicator (hA.prod hB))]
    have hzX_wd : MX.withDensity (fun x => ENNReal.ofReal (zX x)) = νX := by
      have hof : (fun x => ENNReal.ofReal (zX x)) =ᵐ[MX] νX.rnDeriv MX :=
        (Measure.rnDeriv_lt_top νX MX).mono fun x hx => ENNReal.ofReal_toReal hx.ne
      rw [withDensity_congr_ae hof, Measure.withDensity_rnDeriv_eq _ _ hνX_ac]
    have hκ2_eq : ∀ᵐ x ∂νX, κ2 x B =
        ENNReal.ofReal (ZL * Tl x)⁻¹ * ∫⁻ y in B, ENNReal.ofReal (Tl y) ∂κX x := by
      filter_upwards [hκ2K, hνX_ac.ae_le hκX_eq, hνX_ac.ae_le hnormL, hνX_ac.ae_le hTl_posX]
        with x h1 h2 ⟨hI, hint, _⟩ htl
      rw [h1, ← h2]
      unfold normalize weight
      rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hB,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (h2.symm ▸ hI) (ae_of_all _ hTl0),
        show (∫ y, Tl y ∂κX x) = ZL * Tl x from by rw [h2]; exact hint,
        ENNReal.ofReal_inv_of_pos (mul_pos hZL htl)]
    rw [setLIntegral_congr_fun_ae hA (hκ2_eq.mono fun x hx _ => hx), ← hzX_wd]
    have hm_rhs : Measurable fun x =>
        ENNReal.ofReal (ZL * Tl x)⁻¹ * ∫⁻ y in B, ENNReal.ofReal (Tl y) ∂κX x := by
      have hmB : Measurable fun x => ∫⁻ y in B, ENNReal.ofReal (Tl y) ∂κX x := by
        have : ∀ x, ∫⁻ y in B, ENNReal.ofReal (Tl y) ∂κX x =
            ∫⁻ y, B.indicator (fun y => ENNReal.ofReal (Tl y)) y ∂κX x :=
          fun x => (lintegral_indicator hB _).symm
        simp_rw [this]
        exact Measurable.lintegral_kernel_prod_right'
          (f := fun p : Curve × Curve => B.indicator (fun y => ENNReal.ofReal (Tl y)) p.2)
          ((hTl_m.ennreal_ofReal.indicator hB).comp measurable_snd)
      exact ((measurable_const.mul hTl_m).inv.ennreal_ofReal).mul hmB
    rw [setLIntegral_withDensity_eq_setLIntegral_mul MX
      hzX_m.ennreal_ofReal hm_rhs hA,
      ← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [hTl_posX] with x htl
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have : ∀ y, (A ×ˢ B).indicator (fun p : Curve × Curve =>
          ENNReal.ofReal (zX p.1 / (ZL * Tl p.1) * Tl p.2)) (x, y) =
          B.indicator (fun y => ENNReal.ofReal (zX x) * ENNReal.ofReal (ZL * Tl x)⁻¹ *
            ENNReal.ofReal (Tl y)) y := fun y => by
        by_cases hy : y ∈ B
        · simp only [indicator_of_mem (show (x, y) ∈ A ×ˢ B from ⟨hx, hy⟩), indicator_of_mem hy]
          rw [ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg (mul_pos hZL htl).le),
            div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        · simp [hx, hy]
      simp_rw [this, lintegral_indicator hB,
        lintegral_const_mul _ hTl_m.ennreal_ofReal, mul_assoc]
      rfl
    · rw [indicator_of_notMem hx]
      have : ∀ y, (A ×ˢ B).indicator (fun p : Curve × Curve =>
          ENNReal.ofReal (zX p.1 / (ZL * Tl p.1) * Tl p.2)) (x, y) = 0 :=
        fun y => indicator_of_notMem (fun h => hx h.1) _
      simp [this]
  -- Step 2: Symmetrically on `(MY ⊗ₘ κY).map Prod.swap`, `Pstar` and `Q` have densities in `pY, zY`.
  set μ_Yprod := (MY ⊗ₘ κY).map Prod.swap
  have hPstar_Y : Pstar = μ_Yprod.withDensity (fun p => ENNReal.ofReal (pY p.2)) := by
    obtain ⟨η1, hη1, hη1H, hη1law⟩ := N1_1.map_pair_eq_compProd hPH
    haveI := hη1
    have hP1 : Pstar.map Prod.swap = μY ⊗ₘ η1 := hη1law
    have hpY2_m : Measurable fun p : Curve × Curve => ENNReal.ofReal (pY p.2) :=
      (hpY_m.comp measurable_snd).ennreal_ofReal
    have hpY1_m : Measurable fun p : Curve × Curve => ENNReal.ofReal (pY p.1) :=
      (hpY_m.comp measurable_fst).ennreal_ofReal
    apply Measure.ext_prod
    intro A B hA hB
    have hlhs : Pstar (A ×ˢ B) = Pstar.map Prod.swap (B ×ˢ A) := by
      rw [Measure.map_apply measurable_swap (hB.prod hA)]
      congr 1; ext p; simp [and_comm]
    rw [hlhs, hP1, Measure.compProd_apply_prod hB hA, withDensity_apply _ (hA.prod hB),
      show μ_Yprod = (MY ⊗ₘ κY).map Prod.swap from rfl,
      setLIntegral_map (hA.prod hB) hpY2_m measurable_swap,
      show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A from by ext p; simp [and_comm],
      ← lintegral_indicator (hB.prod hA)]
    change ∫⁻ a in B, η1 a A ∂μY =
      ∫⁻ p, (B ×ˢ A).indicator (fun p : Curve × Curve => ENNReal.ofReal (pY p.1)) p ∂MY ⊗ₘ κY
    rw [Measure.lintegral_compProd (hpY1_m.indicator (hB.prod hA))]
    have hpY_wd : MY.withDensity (fun y => ENNReal.ofReal (pY y)) = μY := by
      have hof : (fun y => ENNReal.ofReal (pY y)) =ᵐ[MY] μY.rnDeriv MY :=
        (Measure.rnDeriv_lt_top μY MY).mono fun y hy => ENNReal.ofReal_toReal hy.ne
      rw [withDensity_congr_ae hof, Measure.withDensity_rnDeriv_eq _ _ hμY_ac]
    have hη_eq : ∀ᵐ y ∂μY, η1 y = κY y := by
      filter_upwards [hη1H, hμY_ac.ae_le hκY_eq] with y h1 h2; exact h1.trans h2.symm
    rw [setLIntegral_congr_fun_ae hB (hη_eq.mono fun y hy _ => congrArg (fun m : Measure Curve => m A) hy),
      ← hpY_wd, setLIntegral_withDensity_eq_setLIntegral_mul MY
        hpY_m.ennreal_ofReal (κY.measurable_coe hA) hB,
      ← lintegral_indicator hB]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      have : ∀ x, (B ×ˢ A).indicator (fun p : Curve × Curve => ENNReal.ofReal (pY p.1)) (y, x) =
          A.indicator (fun _ => ENNReal.ofReal (pY y)) x := fun x => by
        by_cases hx : x ∈ A <;> simp [hx, hy]
      simp_rw [this, lintegral_indicator hA, setLIntegral_const]
      rfl
    · rw [indicator_of_notMem hy]
      have : ∀ x, (B ×ˢ A).indicator (fun p : Curve × Curve => ENNReal.ofReal (pY p.1)) (y, x) = 0 :=
        fun x => indicator_of_notMem (fun h => hy h.1) _
      simp [this]
  have hQ_Y : Q = μ_Yprod.withDensity
      (fun p => ENNReal.ofReal (zY p.2 / (ZR * Tr p.2) * Tr p.1)) := by
    obtain ⟨η2, hη2, hη2H, hη2law⟩ := N1_1.map_pair_eq_compProd hQH
    haveI := hη2
    have hQ1 : Q.map Prod.swap = νY ⊗ₘ η2 := hη2law
    have hfQ_m : Measurable fun p : Curve × Curve =>
        ENNReal.ofReal (zY p.2 / (ZR * Tr p.2) * Tr p.1) :=
      (((hzY_m.comp measurable_snd).div
        (measurable_const.mul (hTr_m.comp measurable_snd))).mul (hTr_m.comp measurable_fst)).ennreal_ofReal
    apply Measure.ext_prod
    intro A B hA hB
    have hlhs : Q (A ×ˢ B) = Q.map Prod.swap (B ×ˢ A) := by
      rw [Measure.map_apply measurable_swap (hB.prod hA)]
      congr 1; ext p; simp [and_comm]
    have hfQ_sw_m : Measurable fun p : Curve × Curve =>
        ENNReal.ofReal (zY p.1 / (ZR * Tr p.1) * Tr p.2) :=
      hfQ_m.comp measurable_swap
    rw [hlhs, hQ1, Measure.compProd_apply_prod hB hA, withDensity_apply _ (hA.prod hB),
      show μ_Yprod = (MY ⊗ₘ κY).map Prod.swap from rfl,
      setLIntegral_map (hA.prod hB) hfQ_m measurable_swap,
      show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A from by ext p; simp [and_comm],
      ← lintegral_indicator (hB.prod hA)]
    change ∫⁻ x in B, η2 x A ∂νY =
      ∫⁻ p, (B ×ˢ A).indicator (fun p : Curve × Curve =>
        ENNReal.ofReal (zY p.1 / (ZR * Tr p.1) * Tr p.2)) p ∂MY ⊗ₘ κY
    rw [Measure.lintegral_compProd (hfQ_sw_m.indicator (hB.prod hA))]
    have hzY_wd : MY.withDensity (fun y => ENNReal.ofReal (zY y)) = νY := by
      have hof : (fun y => ENNReal.ofReal (zY y)) =ᵐ[MY] νY.rnDeriv MY :=
        (Measure.rnDeriv_lt_top νY MY).mono fun y hy => ENNReal.ofReal_toReal hy.ne
      rw [withDensity_congr_ae hof, Measure.withDensity_rnDeriv_eq _ _ hνY_ac]
    have hη2_eq : ∀ᵐ y ∂νY, η2 y A =
        ENNReal.ofReal (ZR * Tr y)⁻¹ * ∫⁻ x in A, ENNReal.ofReal (Tr x) ∂κY y := by
      filter_upwards [hη2H, hνY_ac.ae_le hκY_eq, hνY_ac.ae_le hnormR, hνY_ac.ae_le hTr_posY]
        with y h1 h2 ⟨hI, hint, _⟩ htr
      rw [h1, ← h2]
      unfold normalize weight
      rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (h2.symm ▸ hI) (ae_of_all _ hTr0),
        show (∫ x, Tr x ∂κY y) = ZR * Tr y from by rw [h2]; exact hint,
        ENNReal.ofReal_inv_of_pos (mul_pos hZR htr)]
    rw [setLIntegral_congr_fun_ae hB (hη2_eq.mono fun y hy _ => hy), ← hzY_wd]
    have hm_rhs : Measurable fun y =>
        ENNReal.ofReal (ZR * Tr y)⁻¹ * ∫⁻ x in A, ENNReal.ofReal (Tr x) ∂κY y := by
      have hmA : Measurable fun y => ∫⁻ x in A, ENNReal.ofReal (Tr x) ∂κY y := by
        have : ∀ y, ∫⁻ x in A, ENNReal.ofReal (Tr x) ∂κY y =
            ∫⁻ x, A.indicator (fun x => ENNReal.ofReal (Tr x)) x ∂κY y :=
          fun y => (lintegral_indicator hA _).symm
        simp_rw [this]
        exact Measurable.lintegral_kernel_prod_right'
          (f := fun p : Curve × Curve => A.indicator (fun x => ENNReal.ofReal (Tr x)) p.2)
          ((hTr_m.ennreal_ofReal.indicator hA).comp measurable_snd)
      exact ((measurable_const.mul hTr_m).inv.ennreal_ofReal).mul hmA
    rw [setLIntegral_withDensity_eq_setLIntegral_mul MY
      hzY_m.ennreal_ofReal hm_rhs hB,
      ← lintegral_indicator hB]
    refine lintegral_congr_ae ?_
    filter_upwards [hTr_posY] with y htr
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      have : ∀ x, (B ×ˢ A).indicator (fun p : Curve × Curve =>
          ENNReal.ofReal (zY p.1 / (ZR * Tr p.1) * Tr p.2)) (y, x) =
          A.indicator (fun x => ENNReal.ofReal (zY y) * ENNReal.ofReal (ZR * Tr y)⁻¹ *
            ENNReal.ofReal (Tr x)) x := fun x => by
        by_cases hx : x ∈ A
        · simp only [indicator_of_mem (show (y, x) ∈ B ×ˢ A from ⟨hy, hx⟩), indicator_of_mem hx]
          rw [ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg (mul_pos hZR htr).le),
            div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        · simp [hx, hy]
      simp_rw [this, lintegral_indicator hA,
        lintegral_const_mul _ hTr_m.ennreal_ofReal, mul_assoc]
      rfl
    · rw [indicator_of_notMem hy]
      have : ∀ x, (B ×ˢ A).indicator (fun p : Curve × Curve =>
          ENNReal.ofReal (zY p.1 / (ZR * Tr p.1) * Tr p.2)) (y, x) = 0 :=
        fun x => indicator_of_notMem (fun h => hy h.1) _
      simp [this]
  -- Step 3: Equivalence of `M` with BOTH `MX ⊗ₘ κX` and `μ_Yprod`, and `M`-a.e. equality `g(X) = h(Y)`!
  -- Specifically, `M = (MX ⊗ₘ κX).withDensity dX` where `dX > 0` `(MX ⊗ₘ κX)`-a.e.,
  -- and `M = μ_Yprod.withDensity dY` where `dY > 0` `μ_Yprod`-a.e.!
  set dX : Curve × Curve → ℝ := fun p => (1 / 2 : ℝ) * (pX p.1 + zX p.1 / (ZL * Tl p.1) * Tl p.2)
  set dY : Curve × Curve → ℝ := fun p => (1 / 2 : ℝ) * (pY p.2 + zY p.2 / (ZR * Tr p.2) * Tr p.1)
  have hdX_m : Measurable dX :=
    measurable_const.mul ((hpX_m.comp measurable_fst).add
      (((hzX_m.comp measurable_fst).div (measurable_const.mul (hTl_m.comp measurable_fst))).mul
        (hTl_m.comp measurable_snd)))
  have hdY_m : Measurable dY :=
    measurable_const.mul ((hpY_m.comp measurable_snd).add
      (((hzY_m.comp measurable_snd).div (measurable_const.mul (hTr_m.comp measurable_snd))).mul
        (hTr_m.comp measurable_fst)))
  have hM_X : M = (MX ⊗ₘ κX).withDensity (fun p => ENNReal.ofReal (dX p)) := by
    have hm1 : Measurable fun p : Curve × Curve => ENNReal.ofReal (pX p.1) :=
      (hpX_m.comp measurable_fst).ennreal_ofReal
    have hm2 : Measurable fun p : Curve × Curve =>
        ENNReal.ofReal (zX p.1 / (ZL * Tl p.1) * Tl p.2) :=
      (((hzX_m.comp measurable_fst).div
        (measurable_const.mul (hTl_m.comp measurable_fst))).mul (hTl_m.comp measurable_snd)).ennreal_ofReal
    rw [hMdef, hPstar_X, hQ_X, ← withDensity_add_left hm1, ← withDensity_smul (1 / 2 : ℝ≥0∞) (hm1.add hm2)]
    refine withDensity_congr_ae (ae_of_all _ fun p => ?_)
    have hnn1 : 0 ≤ pX p.1 := hpX0 p.1
    have hnn2 : 0 ≤ zX p.1 / (ZL * Tl p.1) * Tl p.2 :=
      mul_nonneg (div_nonneg (hzX0 p.1) (mul_nonneg hZL.le (hTl0 p.1))) (hTl0 p.2)
    show (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (pX p.1) + ENNReal.ofReal (zX p.1 / (ZL * Tl p.1) * Tl p.2)) =
      ENNReal.ofReal ((1 / 2 : ℝ) * (pX p.1 + zX p.1 / (ZL * Tl p.1) * Tl p.2))
    rw [← ENNReal.ofReal_add hnn1 hnn2, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1; rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hM_Y : M = μ_Yprod.withDensity (fun p => ENNReal.ofReal (dY p)) := by
    have hm1 : Measurable fun p : Curve × Curve => ENNReal.ofReal (pY p.2) :=
      (hpY_m.comp measurable_snd).ennreal_ofReal
    have hm2 : Measurable fun p : Curve × Curve =>
        ENNReal.ofReal (zY p.2 / (ZR * Tr p.2) * Tr p.1) :=
      (((hzY_m.comp measurable_snd).div
        (measurable_const.mul (hTr_m.comp measurable_snd))).mul (hTr_m.comp measurable_fst)).ennreal_ofReal
    rw [hMdef, hPstar_Y, hQ_Y, ← withDensity_add_left hm1, ← withDensity_smul (1 / 2 : ℝ≥0∞) (hm1.add hm2)]
    refine withDensity_congr_ae (ae_of_all _ fun p => ?_)
    have hnn1 : 0 ≤ pY p.2 := hpY0 p.2
    have hnn2 : 0 ≤ zY p.2 / (ZR * Tr p.2) * Tr p.1 :=
      mul_nonneg (div_nonneg (hzY0 p.2) (mul_nonneg hZR.le (hTr0 p.2))) (hTr0 p.1)
    show (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (pY p.2) + ENNReal.ofReal (zY p.2 / (ZR * Tr p.2) * Tr p.1)) =
      ENNReal.ofReal ((1 / 2 : ℝ) * (pY p.2 + zY p.2 / (ZR * Tr p.2) * Tr p.1))
    rw [← ENNReal.ofReal_add hnn1 hnn2, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1; rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  -- `dX > 0` `(MX ⊗ₘ κX)`-a.e., hence `MX ⊗ₘ κX ≪ M`; symmetrically `μ_Yprod ≪ M`.
  have hsumX : ∀ᵐ x ∂MX, pX x + zX x = 2 := by
    have hwd : MX.withDensity (fun x => ENNReal.ofReal (pX x + zX x)) =
        MX.withDensity (fun _ => (2 : ℝ≥0∞)) := by
      have hpX_wd : MX.withDensity (fun x => ENNReal.ofReal (pX x)) = μX := by
        rw [withDensity_congr_ae ((Measure.rnDeriv_lt_top μX MX).mono fun x hx => ENNReal.ofReal_toReal hx.ne),
          Measure.withDensity_rnDeriv_eq _ _ hμX_ac]
      have hzX_wd : MX.withDensity (fun x => ENNReal.ofReal (zX x)) = νX := by
        rw [withDensity_congr_ae ((Measure.rnDeriv_lt_top νX MX).mono fun x hx => ENNReal.ofReal_toReal hx.ne),
          Measure.withDensity_rnDeriv_eq _ _ hνX_ac]
      have hadd : (fun x => ENNReal.ofReal (pX x + zX x)) =
          (fun x => ENNReal.ofReal (pX x)) + (fun x => ENNReal.ofReal (zX x)) :=
        funext fun x => ENNReal.ofReal_add (hpX0 x) (hzX0 x)
      rw [hadd, withDensity_add_left hpX_m.ennreal_ofReal, hpX_wd, hzX_wd]
      ext s hs
      rw [withDensity_apply _ hs, setLIntegral_const, Measure.add_apply,
        show MX = (1 / 2 : ℝ≥0∞) • (μX + νX) from rfl, Measure.smul_apply, smul_eq_mul,
        Measure.add_apply, ← mul_assoc, one_div,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    filter_upwards [(withDensity_eq_iff_of_sigmaFinite
      (hpX_m.add hzX_m).ennreal_ofReal.aemeasurable
      measurable_const.aemeasurable).1 hwd] with x hx
    have h1 := congrArg ENNReal.toReal hx
    change (ENNReal.ofReal (pX x + zX x)).toReal = (2 : ℝ≥0∞).toReal at h1
    rw [ENNReal.toReal_ofReal (add_nonneg (hpX0 x) (hzX0 x))] at h1
    simpa using h1
  have hsumY : ∀ᵐ y ∂MY, pY y + zY y = 2 := by
    have hwd : MY.withDensity (fun y => ENNReal.ofReal (pY y + zY y)) =
        MY.withDensity (fun _ => (2 : ℝ≥0∞)) := by
      have hpY_wd : MY.withDensity (fun y => ENNReal.ofReal (pY y)) = μY := by
        rw [withDensity_congr_ae ((Measure.rnDeriv_lt_top μY MY).mono fun y hy => ENNReal.ofReal_toReal hy.ne),
          Measure.withDensity_rnDeriv_eq _ _ hμY_ac]
      have hzY_wd : MY.withDensity (fun y => ENNReal.ofReal (zY y)) = νY := by
        rw [withDensity_congr_ae ((Measure.rnDeriv_lt_top νY MY).mono fun y hy => ENNReal.ofReal_toReal hy.ne),
          Measure.withDensity_rnDeriv_eq _ _ hνY_ac]
      have hadd : (fun y => ENNReal.ofReal (pY y + zY y)) =
          (fun y => ENNReal.ofReal (pY y)) + (fun y => ENNReal.ofReal (zY y)) :=
        funext fun y => ENNReal.ofReal_add (hpY0 y) (hzY0 y)
      rw [hadd, withDensity_add_left hpY_m.ennreal_ofReal, hpY_wd, hzY_wd]
      ext s hs
      rw [withDensity_apply _ hs, setLIntegral_const, Measure.add_apply,
        show MY = (1 / 2 : ℝ≥0∞) • (μY + νY) from rfl, Measure.smul_apply, smul_eq_mul,
        Measure.add_apply, ← mul_assoc, one_div,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    filter_upwards [(withDensity_eq_iff_of_sigmaFinite
      (hpY_m.add hzY_m).ennreal_ofReal.aemeasurable
      measurable_const.aemeasurable).1 hwd] with y hy
    have h1 := congrArg ENNReal.toReal hy
    change (ENNReal.ofReal (pY y + zY y)).toReal = (2 : ℝ≥0∞).toReal at h1
    rw [ENNReal.toReal_ofReal (add_nonneg (hpY0 y) (hzY0 y))] at h1
    simpa using h1
  have hdX_pos : ∀ᵐ p ∂(MX ⊗ₘ κX), 0 < dX p := by
    have hE : MeasurableSet {p : Curve × Curve | 0 < dX p} := measurableSet_lt measurable_const hdX_m
    rw [Measure.ae_compProd_iff (p := fun p => 0 < dX p) hE]
    filter_upwards [hsumX, hTl_posX, hnormL, hκX_eq] with x hsum htl ⟨_, _, hpos_y⟩ hkx
    rw [hkx]
    filter_upwards [hpos_y] with y hy
    dsimp [dX]
    rcases (hpX0 x).eq_or_lt with hp0 | hp_pos
    · have hz2 : zX x = 2 := by linarith
      rw [← hp0, hz2, zero_add]
      have : 0 < 2 / (ZL * Tl x) * Tl y := mul_pos (div_pos (by norm_num) (mul_pos hZL htl)) hy
      linarith
    · have : 0 ≤ zX x / (ZL * Tl x) * Tl y :=
        mul_nonneg (div_nonneg (hzX0 x) (mul_pos hZL htl).le) hy.le
      linarith
  have hdY_pos : ∀ᵐ p ∂μ_Yprod, 0 < dY p := by
    have hE : MeasurableSet {p : Curve × Curve | 0 < dY p} := measurableSet_lt measurable_const hdY_m
    rw [show μ_Yprod = (MY ⊗ₘ κY).map Prod.swap from rfl,
      ae_map_iff measurable_swap.aemeasurable hE]
    have hE' : MeasurableSet {p : Curve × Curve | 0 < dY p.swap} :=
      measurableSet_lt measurable_const (hdY_m.comp measurable_swap)
    rw [Measure.ae_compProd_iff (p := fun p => 0 < dY p.swap) hE']
    filter_upwards [hsumY, hTr_posY, hnormR, hκY_eq] with y hsum htr ⟨_, _, hpos_x⟩ hky
    rw [hky]
    filter_upwards [hpos_x] with x hx
    dsimp [dY]
    rcases (hpY0 y).eq_or_lt with hp0 | hp_pos
    · have hz2 : zY y = 2 := by linarith
      rw [← hp0, hz2, zero_add]
      have : 0 < 2 / (ZR * Tr y) * Tr x := mul_pos (div_pos (by norm_num) (mul_pos hZR htr)) hx
      linarith
    · have : 0 ≤ zY y / (ZR * Tr y) * Tr x :=
        mul_nonneg (div_nonneg (hzY0 y) (mul_pos hZR htr).le) hx.le
      linarith
  have hXprod_ac_M : MX ⊗ₘ κX ≪ M := by
    intro s hs
    let t := toMeasurable M s
    have ht : MeasurableSet t := measurableSet_toMeasurable _ _
    have hMt : M t = 0 := by rw [measure_toMeasurable]; exact hs
    rw [hM_X, withDensity_apply _ ht, lintegral_eq_zero_iff hdX_m.ennreal_ofReal] at hMt
    have h0 : (MX ⊗ₘ κX) t = 0 := by
      rw [← Measure.restrict_apply_univ]
      have hae0 : ∀ᵐ p ∂(MX ⊗ₘ κX).restrict t, False := by
        filter_upwards [hMt, ae_restrict_of_ae hdX_pos] with p hp1 hp2
        exact (ENNReal.ofReal_pos.2 hp2).ne' hp1
      exact measure_mono_null (fun _ _ => not_false) (ae_iff.1 hae0)
    exact measure_mono_null (subset_toMeasurable M s) h0
  have hYprod_ac_M : μ_Yprod ≪ M := by
    intro s hs
    let t := toMeasurable M s
    have ht : MeasurableSet t := measurableSet_toMeasurable _ _
    have hMt : M t = 0 := by rw [measure_toMeasurable]; exact hs
    rw [hM_Y, withDensity_apply _ ht, lintegral_eq_zero_iff hdY_m.ennreal_ofReal] at hMt
    have h0 : μ_Yprod t = 0 := by
      rw [← Measure.restrict_apply_univ]
      have hae0 : ∀ᵐ p ∂μ_Yprod.restrict t, False := by
        filter_upwards [hMt, ae_restrict_of_ae hdY_pos] with p hp1 hp2
        exact (ENNReal.ofReal_pos.2 hp2).ne' hp1
      exact measure_mono_null (fun _ _ => not_false) (ae_iff.1 hae0)
    exact measure_mono_null (subset_toMeasurable M s) h0
  -- Identify `Pstar.rnDeriv M` and `Q.rnDeriv M` from both representations, yielding `g p.1 = h p.2` `M`-a.e.!
  have hgh_M : ∀ᵐ p ∂M, g p.1 = h p.2 := by
    set pM := fun p => (Pstar.rnDeriv M p).toReal
    set zM := fun p => (Q.rnDeriv M p).toReal
    have hpM_m : Measurable pM := (Measure.measurable_rnDeriv Pstar M).ennreal_toReal
    have hzM_m : Measurable zM := (Measure.measurable_rnDeriv Q M).ennreal_toReal
    have hpM0 : ∀ p, 0 ≤ pM p := fun _ => ENNReal.toReal_nonneg
    have hzM0 : ∀ p, 0 ≤ zM p := fun _ => ENNReal.toReal_nonneg
    have hP_ac_M : Pstar ≪ M := fun s hs => by
      rw [hMdef, Measure.smul_apply, smul_eq_mul, Measure.add_apply] at hs
      exact (add_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left (by norm_num))).1
    have hQ_ac_M : Q ≪ M := fun s hs => by
      rw [hMdef, Measure.smul_apply, smul_eq_mul, Measure.add_apply] at hs
      exact (add_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left (by norm_num))).2
    have hM_ac_X : M ≪ MX ⊗ₘ κX := hM_X ▸ withDensity_absolutelyContinuous _ _
    have hM_ac_Y : M ≪ μ_Yprod := hM_Y ▸ withDensity_absolutelyContinuous _ _
    haveI : IsProbabilityMeasure μ_Yprod := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    -- Compare `Pstar = M.withDensity (ofReal ∘ pM)` with `hPstar_X` via `hM_X`.
    have hpM_X : ∀ᵐ p ∂M, pM p = (dX p)⁻¹ * pX p.1 := by
      have h1 : (MX ⊗ₘ κX).withDensity (fun p => ENNReal.ofReal (dX p) * ENNReal.ofReal (pM p)) =
          (MX ⊗ₘ κX).withDensity (fun p => ENNReal.ofReal (pX p.1)) := by
        change (MX ⊗ₘ κX).withDensity ((fun p => ENNReal.ofReal (dX p)) * (fun p => ENNReal.ofReal (pM p))) = _
        rw [withDensity_mul _ hdX_m.ennreal_ofReal hpM_m.ennreal_ofReal,
          ← hM_X, withDensity_congr_ae ((Measure.rnDeriv_lt_top Pstar M).mono fun _ hx =>
            ENNReal.ofReal_toReal hx.ne), Measure.withDensity_rnDeriv_eq _ _ hP_ac_M, hPstar_X]
      have hae := (withDensity_eq_iff_of_sigmaFinite
        (hdX_m.ennreal_ofReal.mul hpM_m.ennreal_ofReal).aemeasurable
        (hpX_m.comp measurable_fst).ennreal_ofReal.aemeasurable).1 h1
      filter_upwards [hM_ac_X.ae_le hae, hM_ac_X.ae_le hdX_pos] with p hp hdx
      have h2 := congrArg ENNReal.toReal hp
      change (ENNReal.ofReal (dX p) * ENNReal.ofReal (pM p)).toReal = (ENNReal.ofReal (pX p.1)).toReal at h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdx.le,
        ENNReal.toReal_ofReal (hpM0 p), ENNReal.toReal_ofReal (hpX0 p.1)] at h2
      rw [← h2, inv_mul_cancel_left₀ hdx.ne']
    have hzM_X : ∀ᵐ p ∂M, zM p = (dX p)⁻¹ * (zX p.1 / (ZL * Tl p.1) * Tl p.2) := by
      have h1 : (MX ⊗ₘ κX).withDensity (fun p => ENNReal.ofReal (dX p) * ENNReal.ofReal (zM p)) =
          (MX ⊗ₘ κX).withDensity (fun p => ENNReal.ofReal (zX p.1 / (ZL * Tl p.1) * Tl p.2)) := by
        change (MX ⊗ₘ κX).withDensity ((fun p => ENNReal.ofReal (dX p)) * (fun p => ENNReal.ofReal (zM p))) = _
        rw [withDensity_mul _ hdX_m.ennreal_ofReal hzM_m.ennreal_ofReal,
          ← hM_X, withDensity_congr_ae ((Measure.rnDeriv_lt_top Q M).mono fun _ hx =>
            ENNReal.ofReal_toReal hx.ne), Measure.withDensity_rnDeriv_eq _ _ hQ_ac_M, hQ_X]
      have hae := (withDensity_eq_iff_of_sigmaFinite
        (hdX_m.ennreal_ofReal.mul hzM_m.ennreal_ofReal).aemeasurable
        (((hzX_m.comp measurable_fst).div
          (measurable_const.mul (hTl_m.comp measurable_fst))).mul (hTl_m.comp measurable_snd)).ennreal_ofReal.aemeasurable).1 h1
      filter_upwards [hM_ac_X.ae_le hae, hM_ac_X.ae_le hdX_pos] with p hp hdx
      have h2 := congrArg ENNReal.toReal hp
      change (ENNReal.ofReal (dX p) * ENNReal.ofReal (zM p)).toReal =
        (ENNReal.ofReal (zX p.1 / (ZL * Tl p.1) * Tl p.2)).toReal at h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdx.le,
        ENNReal.toReal_ofReal (hzM0 p),
        ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (hzX0 p.1)
          (mul_nonneg hZL.le (hTl0 p.1))) (hTl0 p.2))] at h2
      rw [← h2, inv_mul_cancel_left₀ hdx.ne']
    have hpM_Y : ∀ᵐ p ∂M, pM p = (dY p)⁻¹ * pY p.2 := by
      have h1 : μ_Yprod.withDensity (fun p => ENNReal.ofReal (dY p) * ENNReal.ofReal (pM p)) =
          μ_Yprod.withDensity (fun p => ENNReal.ofReal (pY p.2)) := by
        change μ_Yprod.withDensity ((fun p => ENNReal.ofReal (dY p)) * (fun p => ENNReal.ofReal (pM p))) = _
        rw [withDensity_mul _ hdY_m.ennreal_ofReal hpM_m.ennreal_ofReal,
          ← hM_Y, withDensity_congr_ae ((Measure.rnDeriv_lt_top Pstar M).mono fun _ hx =>
            ENNReal.ofReal_toReal hx.ne), Measure.withDensity_rnDeriv_eq _ _ hP_ac_M, hPstar_Y]
      have hae := (withDensity_eq_iff_of_sigmaFinite
        (hdY_m.ennreal_ofReal.mul hpM_m.ennreal_ofReal).aemeasurable
        (hpY_m.comp measurable_snd).ennreal_ofReal.aemeasurable).1 h1
      filter_upwards [hM_ac_Y.ae_le hae, hM_ac_Y.ae_le hdY_pos] with p hp hdy
      have h2 := congrArg ENNReal.toReal hp
      change (ENNReal.ofReal (dY p) * ENNReal.ofReal (pM p)).toReal = (ENNReal.ofReal (pY p.2)).toReal at h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdy.le,
        ENNReal.toReal_ofReal (hpM0 p), ENNReal.toReal_ofReal (hpY0 p.2)] at h2
      rw [← h2, inv_mul_cancel_left₀ hdy.ne']
    have hzM_Y : ∀ᵐ p ∂M, zM p = (dY p)⁻¹ * (zY p.2 / (ZR * Tr p.2) * Tr p.1) := by
      have h1 : μ_Yprod.withDensity (fun p => ENNReal.ofReal (dY p) * ENNReal.ofReal (zM p)) =
          μ_Yprod.withDensity (fun p => ENNReal.ofReal (zY p.2 / (ZR * Tr p.2) * Tr p.1)) := by
        change μ_Yprod.withDensity ((fun p => ENNReal.ofReal (dY p)) * (fun p => ENNReal.ofReal (zM p))) = _
        rw [withDensity_mul _ hdY_m.ennreal_ofReal hzM_m.ennreal_ofReal,
          ← hM_Y, withDensity_congr_ae ((Measure.rnDeriv_lt_top Q M).mono fun _ hx =>
            ENNReal.ofReal_toReal hx.ne), Measure.withDensity_rnDeriv_eq _ _ hQ_ac_M, hQ_Y]
      have hae := (withDensity_eq_iff_of_sigmaFinite
        (hdY_m.ennreal_ofReal.mul hzM_m.ennreal_ofReal).aemeasurable
        (((hzY_m.comp measurable_snd).div
          (measurable_const.mul (hTr_m.comp measurable_snd))).mul (hTr_m.comp measurable_fst)).ennreal_ofReal.aemeasurable).1 h1
      filter_upwards [hM_ac_Y.ae_le hae, hM_ac_Y.ae_le hdY_pos] with p hp hdy
      have h2 := congrArg ENNReal.toReal hp
      change (ENNReal.ofReal (dY p) * ENNReal.ofReal (zM p)).toReal =
        (ENNReal.ofReal (zY p.2 / (ZR * Tr p.2) * Tr p.1)).toReal at h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdy.le,
        ENNReal.toReal_ofReal (hzM0 p),
        ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (hzY0 p.2)
          (mul_nonneg hZR.le (hTr0 p.2))) (hTr0 p.1))] at h2
      rw [← h2, inv_mul_cancel_left₀ hdy.ne']
    have hTrX_M : ∀ᵐ p ∂M, 0 < Tr p.1 :=
      ae_of_ae_map measurable_fst.aemeasurable (by rw [hMX_eq]; exact hTr_posX)
    have hTlX_M : ∀ᵐ p ∂M, 0 < Tl p.1 :=
      ae_of_ae_map measurable_fst.aemeasurable (by rw [hMX_eq]; exact hTl_posX)
    have hTrY_M : ∀ᵐ p ∂M, 0 < Tr p.2 :=
      ae_of_ae_map measurable_snd.aemeasurable (by rw [hMY_eq]; exact hTr_posY)
    have hTlY_M : ∀ᵐ p ∂M, 0 < Tl p.2 :=
      ae_of_ae_map measurable_snd.aemeasurable (by rw [hMY_eq]; exact hTl_posY)
    filter_upwards [hpM_X, hzM_X, hpM_Y, hzM_Y, hM_ac_X.ae_le hdX_pos, hM_ac_Y.ae_le hdY_pos,
      hTrX_M, hTlX_M, hTrY_M, hTlY_M] with p h1 h2 h3 h4 hdx hdy htrx htlx htry htly
    have hg_eq : pM p / (pM p + zM p / (Tr p.1 * Tl p.2)) = g p.1 := by
      rw [h1, h2]
      exact ratio_cancel htrx htlx htly hZL (inv_pos.2 hdx)
    have hh_eq : pM p / (pM p + zM p / (Tr p.1 * Tl p.2)) = h p.2 := by
      rw [h3, h4, mul_comm (Tr p.1) (Tl p.2)]
      exact ratio_cancel htly htry htrx hZR (inv_pos.2 hdy)
    exact hg_eq.symm.trans hh_eq
  -- Step 4: Build full-measure measurable sets `GX, GY` where `KX x {y ∈ GY | h y = g x} = 1`
  -- and `HY y {x ∈ GX | g x = h y} = 1` by iterating twice!
  have hE_m : MeasurableSet {p : Curve × Curve | g p.1 = h p.2} :=
    measurableSet_eq_fun (hgm.comp measurable_fst) (hhm.comp measurable_snd)
  have hgh_X : ∀ᵐ x ∂MX, κX x {y | g x = h y} = 1 := by
    have h1 : ∀ᵐ p ∂(MX ⊗ₘ κX), g p.1 = h p.2 := hXprod_ac_M.ae_le hgh_M
    rw [Measure.ae_compProd_iff (p := fun p => g p.1 = h p.2) hE_m] at h1
    filter_upwards [h1] with x hx
    exact (prob_compl_eq_zero_iff (measurableSet_eq_fun measurable_const hhm)).1 (ae_iff.1 hx)
  have hgh_Y : ∀ᵐ y ∂MY, κY y {x | g x = h y} = 1 := by
    have h1 : ∀ᵐ p ∂μ_Yprod, g p.1 = h p.2 := hYprod_ac_M.ae_le hgh_M
    rw [show μ_Yprod = (MY ⊗ₘ κY).map Prod.swap from rfl,
      ae_map_iff measurable_swap.aemeasurable hE_m] at h1
    change ∀ᵐ p ∂MY ⊗ₘ κY, g p.2 = h p.1 at h1
    have hE'_m : MeasurableSet {p : Curve × Curve | g p.2 = h p.1} :=
      measurableSet_eq_fun (hgm.comp measurable_snd) (hhm.comp measurable_fst)
    rw [Measure.ae_compProd_iff (p := fun p => g p.2 = h p.1) hE'_m] at h1
    filter_upwards [h1] with y hy
    exact (prob_compl_eq_zero_iff (measurableSet_eq_fun hgm measurable_const)).1 (ae_iff.1 hy)
  let B_X := toMeasurable MX {x | κX x ≠ KX x}
  let B_Y := toMeasurable MY {y | κY y ≠ HY y}
  have hBX_m : MeasurableSet B_X := measurableSet_toMeasurable _ _
  have hBY_m : MeasurableSet B_Y := measurableSet_toMeasurable _ _
  have hBX_0 : MX B_X = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hκX_eq
  have hBY_0 : MY B_Y = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hκY_eq
  have hκY_BX : ∀ᵐ y ∂MY, κY y B_X = 0 := by
    have hM_BX : M (Prod.fst ⁻¹' B_X) = 0 := by
      rw [← Measure.map_apply measurable_fst hBX_m, hMX_eq]; exact hBX_0
    have hYp : μ_Yprod (Prod.fst ⁻¹' B_X) = 0 := hYprod_ac_M hM_BX
    rw [show μ_Yprod = (MY ⊗ₘ κY).map Prod.swap from rfl,
      Measure.map_apply measurable_swap (measurable_fst hBX_m),
      show Prod.swap ⁻¹' (Prod.fst ⁻¹' B_X) = Prod.snd ⁻¹' B_X from rfl,
      Measure.compProd_apply (measurable_snd hBX_m)] at hYp
    have hm : Measurable fun y => κY y B_X := κY.measurable_coe hBX_m
    exact (lintegral_eq_zero_iff hm).1 (by convert hYp using 2; funext a; rfl)
  have hκX_BY : ∀ᵐ x ∂MX, κX x B_Y = 0 := by
    have hM_BY : M (Prod.snd ⁻¹' B_Y) = 0 := by
      rw [← Measure.map_apply measurable_snd hBY_m, hMY_eq]; exact hBY_0
    have hXp : (MX ⊗ₘ κX) (Prod.snd ⁻¹' B_Y) = 0 := hXprod_ac_M hM_BY
    rw [Measure.compProd_apply (measurable_snd hBY_m)] at hXp
    have hm : Measurable fun x => κX x B_Y := κX.measurable_coe hBY_m
    exact (lintegral_eq_zero_iff hm).1 (by convert hXp using 2; funext a; rfl)
  let step : Set Curve × Set Curve → Set Curve × Set Curve := fun ⟨S, T⟩ =>
    (S ∩ {x | κX x {y | y ∈ T ∧ h y = g x} = 1},
     T ∩ {y | κY y {x | x ∈ S ∧ g x = h y} = 1})
  let seq : ℕ → Set Curve × Set Curve := fun n => step^[n] (B_Xᶜ, B_Yᶜ)
  have hseq_succ : ∀ n, seq (n + 1) = step (seq n) := fun n => Function.iterate_succ_apply' step n _
  have hseq_meas_full : ∀ n, MeasurableSet (seq n).1 ∧ MeasurableSet (seq n).2 ∧
      MX (seq n).1ᶜ = 0 ∧ MY (seq n).2ᶜ = 0 := by
    intro n
    induction n with
    | zero =>
      exact ⟨hBX_m.compl, hBY_m.compl, by simpa [seq] using hBX_0, by simpa [seq] using hBY_0⟩
    | succ n ih =>
      obtain ⟨hSm, hTm, hS0, hT0⟩ := ih
      rw [hseq_succ n]
      dsimp only [step]
      have hE1 : MeasurableSet {p : Curve × Curve | p.2 ∈ (seq n).2 ∧ h p.2 = g p.1} :=
        (measurable_snd hTm).inter (measurableSet_eq_fun (hhm.comp measurable_snd) (hgm.comp measurable_fst))
      have hE2 : MeasurableSet {p : Curve × Curve | p.2 ∈ (seq n).1 ∧ g p.2 = h p.1} :=
        (measurable_snd hSm).inter (measurableSet_eq_fun (hgm.comp measurable_snd) (hhm.comp measurable_fst))
      have hm1 : MeasurableSet {x | κX x {y | y ∈ (seq n).2 ∧ h y = g x} = 1} :=
        measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hE1) measurable_const
      have hm2 : MeasurableSet {y | κY y {x | x ∈ (seq n).1 ∧ g x = h y} = 1} :=
        measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hE2) measurable_const
      have hκX_T : ∀ᵐ x ∂MX, κX x (seq n).2ᶜ = 0 := by
        have hM_T : M (Prod.snd ⁻¹' (seq n).2ᶜ) = 0 := by
          rw [← Measure.map_apply measurable_snd hTm.compl, hMY_eq]; exact hT0
        have hXp := hXprod_ac_M hM_T
        rw [Measure.compProd_apply (measurable_snd hTm.compl)] at hXp
        exact (lintegral_eq_zero_iff (κX.measurable_coe hTm.compl)).1 (by convert hXp using 2; funext a; rfl)
      have hκY_S : ∀ᵐ y ∂MY, κY y (seq n).1ᶜ = 0 := by
        have hM_S : M (Prod.fst ⁻¹' (seq n).1ᶜ) = 0 := by
          rw [← Measure.map_apply measurable_fst hSm.compl, hMX_eq]; exact hS0
        have hYp := hYprod_ac_M hM_S
        rw [show μ_Yprod = (MY ⊗ₘ κY).map Prod.swap from rfl,
          Measure.map_apply measurable_swap (measurable_fst hSm.compl),
          show Prod.swap ⁻¹' (Prod.fst ⁻¹' (seq n).1ᶜ) = Prod.snd ⁻¹' (seq n).1ᶜ from rfl,
          Measure.compProd_apply (measurable_snd hSm.compl)] at hYp
        exact (lintegral_eq_zero_iff (κY.measurable_coe hSm.compl)).1 (by convert hYp using 2; funext a; rfl)
      have h1_ae : ∀ᵐ x ∂MX, κX x {y | y ∈ (seq n).2 ∧ h y = g x} = 1 := by
        filter_upwards [hκX_T, hgh_X] with x hxT hxgh
        have hsetm : MeasurableSet {y | y ∈ (seq n).2 ∧ h y = g x} :=
          hTm.inter (measurableSet_eq_fun hhm measurable_const)
        rw [← prob_compl_eq_zero_iff hsetm]
        refine measure_mono_null (t := (seq n).2ᶜ ∪ {y | g x = h y}ᶜ) (fun y hy => ?_)
          (measure_union_null hxT ((prob_compl_eq_zero_iff
            (measurableSet_eq_fun measurable_const hhm)).2 hxgh))
        by_cases h2 : y ∈ (seq n).2
        · right; intro heq; exact hy ⟨h2, heq.symm⟩
        · exact Or.inl h2
      have h2_ae : ∀ᵐ y ∂MY, κY y {x | x ∈ (seq n).1 ∧ g x = h y} = 1 := by
        filter_upwards [hκY_S, hgh_Y] with y hyS hygh
        have hsetm : MeasurableSet {x | x ∈ (seq n).1 ∧ g x = h y} :=
          hSm.inter (measurableSet_eq_fun hgm measurable_const)
        rw [← prob_compl_eq_zero_iff hsetm]
        refine measure_mono_null (t := (seq n).1ᶜ ∪ {x | g x = h y}ᶜ) (fun x hx => ?_)
          (measure_union_null hyS ((prob_compl_eq_zero_iff
            (measurableSet_eq_fun hgm measurable_const)).2 hygh))
        by_cases h2 : x ∈ (seq n).1
        · right; intro heq; exact hx ⟨h2, heq⟩
        · exact Or.inl h2
      refine ⟨hSm.inter hm1, hTm.inter hm2, ?_, ?_⟩
      · rw [compl_inter]; exact measure_union_null hS0 (ae_iff.1 h1_ae)
      · rw [compl_inter]; exact measure_union_null hT0 (ae_iff.1 h2_ae)
  set GX := ⋂ n : ℕ, (seq n).1 with hGXdef
  set GY := ⋂ n : ℕ, (seq n).2 with hGYdef
  have hGXm : MeasurableSet GX := MeasurableSet.iInter fun n => (hseq_meas_full n).1
  have hGYm : MeasurableSet GY := MeasurableSet.iInter fun n => (hseq_meas_full n).2.1
  have hGX0 : MX GXᶜ = 0 := by
    rw [hGXdef, compl_iInter]; exact measure_iUnion_null fun n => (hseq_meas_full n).2.2.1
  have hGY0 : MY GYᶜ = 0 := by
    rw [hGYdef, compl_iInter]; exact measure_iUnion_null fun n => (hseq_meas_full n).2.2.2
  refine ⟨hgm, hhm, GX, GY, hGXm, hGYm, hGX0, hGY0, ?_, ?_⟩
  · intro x hx
    have hx0 : x ∈ B_Xᶜ := mem_iInter.1 hx 0
    have hκeq : κX x = KX x := by
      by_contra hne
      exact hx0 (subset_toMeasurable MX _ hne)
    rw [← hκeq]
    have hsetm : MeasurableSet {y | y ∈ GY ∧ h y = g x} :=
      hGYm.inter (measurableSet_eq_fun hhm measurable_const)
    rw [← prob_compl_eq_zero_iff hsetm]
    have heq : {y | y ∈ GY ∧ h y = g x}ᶜ = ⋃ n : ℕ, {y | y ∈ (seq n).2 ∧ h y = g x}ᶜ := by
      ext y
      simp only [GY, mem_compl_iff, mem_setOf_eq, mem_iUnion, mem_iInter]
      constructor
      · intro hnot
        by_cases hval : h y = g x
        · by_contra hall
          push Not at hall
          exact hnot ⟨fun n => (hall n).1, hval⟩
        · exact ⟨0, fun h' => hval h'.2⟩
      · rintro ⟨n, hn⟩ ⟨hall, hval⟩
        exact hn ⟨hall n, hval⟩
    rw [heq]
    refine measure_iUnion_null fun n => ?_
    have hx_succ : x ∈ (seq (n + 1)).1 := mem_iInter.1 hx (n + 1)
    rw [hseq_succ n] at hx_succ
    have hx_step : κX x {y | y ∈ (seq n).2 ∧ h y = g x} = 1 := hx_succ.2
    exact (prob_compl_eq_zero_iff ((hseq_meas_full n).2.1.inter
      (measurableSet_eq_fun hhm measurable_const))).2 hx_step
  · intro y hy
    have hy0 : y ∈ B_Yᶜ := mem_iInter.1 hy 0
    have hκeq : κY y = HY y := by
      by_contra hne
      exact hy0 (subset_toMeasurable MY _ hne)
    rw [← hκeq]
    have hsetm : MeasurableSet {x | x ∈ GX ∧ g x = h y} :=
      hGXm.inter (measurableSet_eq_fun hgm measurable_const)
    rw [← prob_compl_eq_zero_iff hsetm]
    have heq : {x | x ∈ GX ∧ g x = h y}ᶜ = ⋃ n : ℕ, {x | x ∈ (seq n).1 ∧ g x = h y}ᶜ := by
      ext x
      simp only [GX, mem_compl_iff, mem_setOf_eq, mem_iUnion, mem_iInter]
      constructor
      · intro hnot
        by_cases hval : g x = h y
        · by_contra hall
          push Not at hall
          exact hnot ⟨fun n => (hall n).1, hval⟩
        · exact ⟨0, fun h' => hval h'.2⟩
      · rintro ⟨n, hn⟩ ⟨hall, hval⟩
        exact hn ⟨hall n, hval⟩
    rw [heq]
    refine measure_iUnion_null fun n => ?_
    have hy_succ : y ∈ (seq (n + 1)).2 := mem_iInter.1 hy (n + 1)
    rw [hseq_succ n] at hy_succ
    have hy_step : κY y {x | x ∈ (seq n).1 ∧ g x = h y} = 1 := hy_succ.2
    exact (prob_compl_eq_zero_iff ((hseq_meas_full n).1.inter
      (measurableSet_eq_fun hgm measurable_const))).2 hy_step

end IGBlueprint.Lib.N6_5
