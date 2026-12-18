import IGBlueprint.Lib.N21_1PairFixedPoint
import IGBlueprint.Lib.N21_1PairBesselForce
import IGBlueprint.Lib.N21_1PairForcedCompare

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A bounded continuous adapted drift can be supplied directly to the
half-line Bessel solver. -/
theorem exists_bessel_response {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q p C : ℝ} (hq : 0 < q) (hp : 0 < p)
    {Z : Ω → ℝ} (hZm : Measurable[F 0] Z) (hZ : ∀ ω, 0 ≤ Z ω)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {D : ℝ≥0 → Ω → ℝ} (hDm : ∀ t, Measurable[F t] (D t))
    (hDc : ∀ ω, Continuous (D · ω)) (hC : 0 ≤ C)
    (hD : ∀ t ω, |D t ω| ≤ C) (T : ℝ≥0) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[F t] (X t)) ∧
      (∀ ω, Continuous (X · ω)) ∧ (∀ ω t, 0 ≤ X t ω) ∧
      (∀ ω, X 0 ω = Z ω) ∧
      ∀ᵐ ω ∂P, volume {u : ℝ | 0 ≤ u ∧ X u.toNNReal ω = 0} = 0 ∧
        (∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => (X u.toNNReal ω)⁻¹) volume 0 t) ∧
        ∀ t ≤ T, X t ω = Z ω + Real.sqrt q * B t ω +
          p * (∫ u in (0 : ℝ)..t, (X u.toNNReal ω)⁻¹) + ∫ u in (0 : ℝ)..t, D u.toNNReal ω := by
  let G (y : ℝ) := max (-C) (min C y)
  have hGc : Continuous G := continuous_const.max (continuous_const.min continuous_id)
  have hG (y : ℝ) : |G y| ≤ C := abs_le.2 ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  obtain ⟨X,hXm,hXc,hXn,hX0,hX⟩ := exists_forced_bessel_gap hq hp hZm hZ hnull hB hBc hB₀ hDm hDc hGc hG T
  refine ⟨X,hXm,hXc,hXn,hX0,hX.mono fun ω hw => ⟨hw.1,hw.2.1,fun t ht => ?_⟩⟩
  have he := hw.2.2 t ht
  have hI : (∫ u in (0 : ℝ)..t, G (D u.toNNReal ω)) = ∫ u in (0 : ℝ)..t, D u.toNNReal ω := by
    apply intervalIntegral.integral_congr
    intro u _
    have hu := abs_le.1 (hD u.toNNReal ω)
    simp only [G,min_eq_right hu.2,max_eq_right hu.1]
  rw [hI,show (fun u : ℝ => p / X u.toNNReal ω) = fun u => p * (X u.toNNReal ω)⁻¹ by
    funext u; rw [div_eq_mul_inv],intervalIntegral.integral_const_mul] at he
  exact he

/-- Integrating a Lipschitz response costs at most its Lipschitz constant
times the integrated norm of the difference of the inputs. -/
theorem integral_lipschitz_norm {A E : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : A → E} {L : ℝ≥0} (hG : LipschitzWith L G)
    {V V' : ℝ → A} (hV : Continuous V) (hV' : Continuous V') {t : ℝ} (ht : 0 ≤ t) :
    ‖(∫ u in (0 : ℝ)..t, G (V u))-(∫ u in (0 : ℝ)..t, G (V' u))‖ ≤
      (L : ℝ) * ∫ u in (0 : ℝ)..t, ‖V u-V' u‖ := by
  have h₁ : IntervalIntegrable (fun u => G (V u)) volume 0 t := (hG.continuous.comp hV).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun u => G (V' u)) volume 0 t := (hG.continuous.comp hV').intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub h₁ h₂, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
  apply intervalIntegral.integral_mono_on ht (h₁.sub h₂).norm
    ((continuous_const.mul ((hV.sub hV').norm)).intervalIntegrable _ _)
  intro u _
  simpa only [dist_eq_norm,Pi.mul_apply,Pi.sub_apply] using hG.dist_le_mul (V u) (V' u)

/-- All nonsingular coordinates may be included in the Picard construction
at once. In these coordinates the singular drift has been canceled out
except for the first nonnegative gap. The other coordinates are the
linear contribution of that gap plus an ordinary bounded-horizon integral.
The result preserves the original Brownian clock. -/
theorem exists_bessel_vector_window {Ω : Type} {E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q p C : ℝ} (hq : 0 < q) (hp : 0 < p) (hC : 0 ≤ C)
    {z : Ω → ℝ × E} (hzm : Measurable[F 0] z) (hz : ∀ ω, 0 ≤ (z ω).1)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    (a b : E) {G : ℝ × E → ℝ} {H : ℝ × E → E} {L₁ L₂ : ℝ≥0}
    (hG : LipschitzWith L₁ G) (hGb : ∀ v, |G v| ≤ C) (hH : LipschitzWith L₂ H) (T : ℝ≥0) :
    ∃ U : IterPaths F z, ∀ᵐ ω ∂P,
      (∀ t, 0 ≤ (U.1 t ω).1) ∧
      volume {u : ℝ | 0 ≤ u ∧ (U.1 u.toNNReal ω).1 = 0} = 0 ∧
      (∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => ((U.1 u.toNNReal ω).1)⁻¹) volume 0 t) ∧
      ∀ t ≤ T,
        (U.1 t ω).1 = (z ω).1 + Real.sqrt q * B t ω +
          p * (∫ u in (0 : ℝ)..t, ((U.1 u.toNNReal ω).1)⁻¹) + ∫ u in (0 : ℝ)..t, G (U.1 u.toNNReal ω) ∧
        (U.1 t ω).2 = (z ω).2 + (B t ω) • b + ((U.1 t ω).1-(z ω).1) • a +
          ∫ u in (0 : ℝ)..t, H (U.1 u.toNNReal ω) := by
  let Good (V U : IterPaths F z) (ω : Ω) :=
    (∀ t, 0 ≤ (U.1 t ω).1) ∧
    volume {u : ℝ | 0 ≤ u ∧ (U.1 u.toNNReal ω).1 = 0} = 0 ∧
    (∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => ((U.1 u.toNNReal ω).1)⁻¹) volume 0 t) ∧
    ∀ t ≤ T,
      (U.1 t ω).1 = (z ω).1 + Real.sqrt q * B t ω +
        p * (∫ u in (0 : ℝ)..t, ((U.1 u.toNNReal ω).1)⁻¹) + ∫ u in (0 : ℝ)..t, G (V.1 u.toNNReal ω) ∧
      (U.1 t ω).2 = (z ω).2 + (B t ω) • b + ((U.1 t ω).1-(z ω).1) • a +
        ∫ u in (0 : ℝ)..t, H (V.1 u.toNNReal ω)
  have hExists (V : IterPaths F z) : ∃ U, ∀ᵐ ω ∂P, Good V U ω := by
    obtain ⟨X,hXm,hXc,hXn,hX0,hX⟩ := exists_bessel_response (D := fun t ω => G (V.1 t ω)) hq hp hzm.fst hz hnull hB hBc hB₀
      (fun t => hG.continuous.measurable.comp (V.2.1 t))
      (fun ω => hG.continuous.comp (V.2.2.1 ω)) hC (fun t ω => hGb (V.1 t ω)) T
    let Y (t : ℝ≥0) (ω : Ω) := (z ω).2 + (B t ω) • b + (X t ω-(z ω).1) • a +
      ∫ u in (0 : ℝ)..t, H (V.1 u.toNNReal ω)
    have hYm (t : ℝ≥0) : Measurable[F t] (Y t) := by
      exact (((hzm.snd.mono (F.mono zero_le) le_rfl).add ((hB.2.1 t).smul measurable_const)).add
        (((hXm t).sub (hzm.fst.mono (F.mono zero_le) le_rfl)).smul measurable_const)).add
        (measurable_adapted_integral_normed V.2.1 V.2.2.1 hH.continuous t)
    have hYc (ω : Ω) : Continuous (Y · ω) :=
      (((continuous_const.add ((hBc ω).smul continuous_const)).add
        (((hXc ω).sub continuous_const).smul continuous_const)).add
        (continuous_adapted_integral_normed V.2.2.1 hH.continuous ω))
    have hY0 (ω : Ω) : Y 0 ω = (z ω).2 := by simp [Y,hB₀,hX0]
    let U : IterPaths F z := ⟨fun t ω => (X t ω,Y t ω),fun t => (hXm t).prodMk (hYm t),
      fun ω => (hXc ω).prodMk (hYc ω),fun ω => Prod.ext (hX0 ω) (hY0 ω)⟩
    exact ⟨U,hX.mono fun ω hw => ⟨hXn ω,hw.1,hw.2.1,fun t ht => ⟨hw.2.2 t ht,rfl⟩⟩⟩
  let L : ℝ := (1+‖a‖)*(L₁:ℝ)+(L₂:ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLip (V V' U U' : IterPaths F z) (ω : Ω) (hU : Good V U ω) (hU' : Good V' U' ω)
      (t : ℝ≥0) (ht : t ≤ T) :
      ‖U.1 t ω-U'.1 t ω‖ ≤ L * ∫ u in (0 : ℝ)..t, ‖V.1 u.toNNReal ω-V'.1 u.toNNReal ω‖ := by
    have hpos (Q R : IterPaths F z) (h : Good Q R ω) :
        ∀ᵐ u ∂volume.restrict (Icc 0 (T : ℝ)), 0 < (R.1 u.toNNReal ω).1 := by
      have hn : ∀ᵐ u : ℝ ∂volume, ¬(0 ≤ u ∧ (R.1 u.toNNReal ω).1 = 0) := by
        rw [ae_iff]
        simpa only [not_not] using h.2.1
      filter_upwards [ae_restrict_of_ae hn,ae_restrict_mem measurableSet_Icc] with u hu hI
      exact lt_of_le_of_ne (h.1 u.toNNReal) (fun he => hu ⟨hI.1,he.symm⟩)
    have hcmp := forced_bessel_comparison hp.le ((U.2.2.1 ω).fst) ((U'.2.2.1 ω).fst)
      (hG.continuous.comp (V.2.2.1 ω)) (hG.continuous.comp (V'.2.2.1 ω))
      (hU.2.2.1 T) (hU'.2.2.1 T) (hpos V U hU) (hpos V' U' hU')
      (B := fun t => Real.sqrt q * B t ω) (fun t ht => (hU.2.2.2 t ht).1)
      (fun t ht => (hU'.2.2.2 t ht).1) t ht
    simp only [sub_self,abs_zero,zero_add] at hcmp
    let I := ∫ u in (0 : ℝ)..t, ‖V.1 u.toNNReal ω-V'.1 u.toNNReal ω‖
    have hI : 0 ≤ I := intervalIntegral.integral_nonneg t.2 fun _ _ => norm_nonneg _
    have hX : |(U.1 t ω).1-(U'.1 t ω).1| ≤ (L₁:ℝ)*I := by
      refine hcmp.trans ?_
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on t.2
        (((hG.continuous.comp (V.2.2.1 ω)).comp continuous_real_toNNReal |>.sub
          ((hG.continuous.comp (V'.2.2.1 ω)).comp continuous_real_toNNReal)).abs.intervalIntegrable _ _)
        ((continuous_const.mul ((((V.2.2.1 ω).comp continuous_real_toNNReal).sub
          ((V'.2.2.1 ω).comp continuous_real_toNNReal)).norm)).intervalIntegrable _ _)
      intro u _
      simpa only [dist_eq_norm,Real.norm_eq_abs,Function.comp_apply,Pi.sub_apply,Pi.mul_apply] using hG.dist_le_mul (V.1 u.toNNReal ω) (V'.1 u.toNNReal ω)
    have hHI := integral_lipschitz_norm hH ((V.2.2.1 ω).comp continuous_real_toNNReal)
      ((V'.2.2.1 ω).comp continuous_real_toNNReal) (show 0 ≤ (t:ℝ) from t.2)
    have he : (U.1 t ω).2-(U'.1 t ω).2 = ((U.1 t ω).1-(U'.1 t ω).1) • a +
        ((∫ u in (0 : ℝ)..t, H (V.1 u.toNNReal ω))-(∫ u in (0 : ℝ)..t, H (V'.1 u.toNNReal ω))) := by
      rw [show (U.1 t ω).2 = _ from (hU.2.2.2 t ht).2,
        show (U'.1 t ω).2 = _ from (hU'.2.2.2 t ht).2]
      simp only [sub_smul]
      abel
    have hY : ‖(U.1 t ω).2-(U'.1 t ω).2‖ ≤ (‖a‖*(L₁:ℝ)+(L₂:ℝ))*I := by
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_right hX (norm_nonneg a)
      change ‖(∫ u in (0 : ℝ)..t, H (V.1 u.toNNReal ω)) -
        (∫ u in (0 : ℝ)..t, H (V'.1 u.toNNReal ω))‖ ≤ (L₂:ℝ)*I at hHI
      nlinarith [add_le_add hmul hHI]
    rw [norm_prod_le_iff]
    constructor
    · change |(U.1 t ω).1-(U'.1 t ω).1| ≤ _
      exact hX.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; nlinarith [norm_nonneg a,L₁.2,L₂.2]) hI)
    · exact hY.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; nlinarith [L₁.2]) hI)
  obtain ⟨V,U,he⟩ := exists_adapted_fixed_point hzm hnull hL Good hExists hLip
  refine ⟨U,he.mono fun ω hw => ⟨hw.1.1,hw.1.2.1,hw.1.2.2.1,fun t ht => ?_⟩⟩
  have hIG : (∫ u in (0 : ℝ)..t, G (V.1 u.toNNReal ω)) = ∫ u in (0 : ℝ)..t, G (U.1 u.toNNReal ω) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
    change _ = _
    exact congrArg _ (hw.2 u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht))
  have hIH : (∫ u in (0 : ℝ)..t, H (V.1 u.toNNReal ω)) = ∫ u in (0 : ℝ)..t, H (U.1 u.toNNReal ω) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
    change _ = _
    exact congrArg _ (hw.2 u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht))
  rw [← hIG,← hIH]
  exact hw.1.2.2.2 t ht

end IGBlueprint.Lib.N21_1Pair
