import IGBlueprint.Lib.N20_0GapProcess
import IGBlueprint.Lib.RadTransfer

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real ProbabilityTheory

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS

/-- Independent Wiener paths provide a bilateral noise without a choice of
modification at the splice. -/
def bilateralNoise (t : ℝ) (ω : CPath × CPath) : ℝ :=
  RadTransfer.canonBM0 (-t).toNNReal ω.1 + RadTransfer.canonBM0 t.toNNReal ω.2

theorem measurable_bilateralNoise (t : ℝ) : Measurable (bilateralNoise t) :=
  ((RadTransfer.measurable_canonBM0 _).comp measurable_fst).add
    ((RadTransfer.measurable_canonBM0 _).comp measurable_snd)

theorem continuous_bilateralNoise (ω : CPath × CPath) : Continuous (fun t => bilateralNoise t ω) :=
  ((RadTransfer.continuous_canonBM0 ω.1).comp (continuous_real_toNNReal.comp continuous_neg)).add
    ((RadTransfer.continuous_canonBM0 ω.2).comp continuous_real_toNNReal)

/-- A finite window shifted from `-n`: one reversed difference from the negative
path and one forward reading from the independent positive path. -/
private theorem toNNReal_sub_coe (s t : ℝ≥0) :
    ((s : ℝ) - (t : ℝ)).toNNReal = s - t := by
  by_cases h : t ≤ s
  · apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 h)), NNReal.coe_sub h]
  · have hst : s ≤ t := le_of_not_ge h
    rw [Real.toNNReal_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hst)), tsub_eq_zero_of_le hst]

theorem entranceIncrement_bilateralNoise (n : ℕ) (t : ℝ≥0) (ω : CPath × CPath) :
    entranceIncrement bilateralNoise n t ω =
      (RadTransfer.canonBM0 ((n : ℝ≥0) - t) ω.1 - RadTransfer.canonBM0 n ω.1) +
      RadTransfer.canonBM0 (t - (n : ℝ≥0)) ω.2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hp : (-(n : ℝ) + (t : ℝ)).toNNReal = t - (n : ℝ≥0) := by
    simpa only [sub_eq_add_neg, add_comm, NNReal.coe_natCast] using toNNReal_sub_coe t n
  have hm : (-(-(n : ℝ) + (t : ℝ))).toNNReal = (n : ℝ≥0) - t := by
    rw [show -(-(n : ℝ) + (t : ℝ)) = n - (t : ℝ) by ring]
    simpa only [NNReal.coe_natCast] using toNNReal_sub_coe n t
  unfold entranceIncrement bilateralNoise
  rw [hp, hm, neg_neg, Real.toNNReal_of_nonpos (neg_nonpos.2 hn), RadTransfer.canonBM0_zero]
  simp only [Real.toNNReal_natCast, add_zero]
  ring

private theorem gaussian_sum_product {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : ℝ≥0 → Ω₁ → ℝ} {Y : ℝ≥0 → Ω₂ → ℝ}
    (hX : IsGaussianProcess X P₁) (hY : IsGaussianProcess Y P₂)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t)) :
    IsGaussianProcess (fun t (ω : Ω₁ × Ω₂) => X t ω.1 + Y t ω.2) (P₁.prod P₂) := by
  refine ⟨fun I => ?_⟩
  let f (ω : Ω₁) (i : I) := X i ω
  let g (ω : Ω₂) (i : I) := Y i ω
  have hf : Measurable f := Measurable.of_eval fun i => hXm i
  have hg : Measurable g := Measurable.of_eval fun i => hYm i
  have h₁ : HasGaussianLaw (fun ω : Ω₁ × Ω₂ => f ω.1) (P₁.prod P₂) := by
    refine ⟨(hf.comp measurable_fst).aemeasurable, ?_⟩
    rw [show (fun ω : Ω₁ × Ω₂ => f ω.1) = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf measurable_fst, measurePreserving_fst.map_eq]
    exact (hX.hasGaussianLaw I).isGaussian_map
  have h₂ : HasGaussianLaw (fun ω : Ω₁ × Ω₂ => g ω.2) (P₁.prod P₂) := by
    refine ⟨(hg.comp measurable_snd).aemeasurable, ?_⟩
    rw [show (fun ω : Ω₁ × Ω₂ => g ω.2) = g ∘ Prod.snd from rfl,
      ← Measure.map_map hg measurable_snd, measurePreserving_snd.map_eq]
    exact (hY.hasGaussianLaw I).isGaussian_map
  exact iIndepFun.hasGaussianLaw_fun_add h₁ h₂ (indepFun_prod hf hg)

private theorem integral_bilateral_components {P : Measure CPath} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal RadTransfer.canonBM0 P) (c t : ℝ≥0) :
    (∫ ω, (RadTransfer.canonBM0 (c - t) ω.1 - RadTransfer.canonBM0 c ω.1) +
      RadTransfer.canonBM0 (t - c) ω.2 ∂(P.prod P)) = 0 := by
  let X : CPath → ℝ := fun ω => RadTransfer.canonBM0 (c - t) ω - RadTransfer.canonBM0 c ω
  let Y := RadTransfer.canonBM0 (t - c)
  have hX : Integrable X P := (hB.integrable_eval (c - t)).sub (hB.integrable_eval c)
  have hY : Integrable Y P := hB.integrable_eval (t - c)
  change (∫ ω, X ω.1 + Y ω.2 ∂(P.prod P)) = 0
  rw [integral_add (hX.comp_fst P) (hY.comp_snd P), integral_fun_fst, integral_fun_snd]
  dsimp [X, Y]
  rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
    hB.integral_eval, hB.integral_eval, hB.integral_eval]
  simp

/-- Each window of the bilateral noise starting at an integer in the past is
an ordinary Brownian motion. -/
theorem isBrownianReal_entranceIncrement {P : Measure CPath} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal RadTransfer.canonBM0 P) (n : ℕ) :
    IsBrownianReal (entranceIncrement bilateralNoise n) (P.prod P) := by
  let c : ℝ≥0 := n
  let X (t : ℝ≥0) (ω : CPath) := RadTransfer.canonBM0 (c - t) ω - RadTransfer.canonBM0 c ω
  let Y (t : ℝ≥0) := RadTransfer.canonBM0 (t - c)
  have hX : IsGaussianProcess X P := by
    simpa only [X, Function.comp_apply, zero_add, tsub_zero] using
      ((hB.isGaussianProcess.comp_right (fun t : ℝ≥0 => c - t)).shift 0)
  have hY : IsGaussianProcess Y P := hB.isGaussianProcess.comp_right (fun t => t - c)
  have hXm (t : ℝ≥0) : Measurable (X t) :=
    (RadTransfer.measurable_canonBM0 _).sub (RadTransfer.measurable_canonBM0 _)
  have hYm (t : ℝ≥0) : Measurable (Y t) := RadTransfer.measurable_canonBM0 _
  have hEq : entranceIncrement bilateralNoise n = fun t ω => X t ω.1 + Y t ω.2 := by
    funext t ω
    exact entranceIncrement_bilateralNoise n t ω
  refine ⟨?_, ae_of_all _ fun ω => ?_⟩
  · rw [hEq]
    refine (gaussian_sum_product hX hY hXm hYm).isPreBrownianReal_of_covariance
      (fun t => integral_bilateral_components hB c t) (fun s t hst => ?_)
    have hmem (t : ℝ≥0) := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    have hXmem (t : ℝ≥0) : MemLp (X t) 2 P := (hmem (c - t)).sub (hmem c)
    have hYmem (t : ℝ≥0) : MemLp (Y t) 2 P := hmem (t - c)
    have hXp (t : ℝ≥0) := (hXmem t).comp_fst P
    have hYp (t : ℝ≥0) := (hYmem t).comp_snd P
    let Xp (t : ℝ≥0) (ω : CPath × CPath) := X t ω.1
    let Yp (t : ℝ≥0) (ω : CPath × CPath) := Y t ω.2
    have hcx : cov[Xp s, Xp t; P.prod P] = cov[X s, X t; P] := by
      have hmp : MeasurePreserving (Prod.fst : CPath × CPath → CPath) (P.prod P) P :=
        measurePreserving_fst
      have hx (u : ℝ≥0) : AEStronglyMeasurable (X u) ((P.prod P).map Prod.fst) := by
        rw [hmp.map_eq]; exact (hXm u).aestronglyMeasurable
      simpa only [Xp, hmp.map_eq] using
        (covariance_map_fun (hx s) (hx t) hmp.measurable.aemeasurable).symm
    have hcy : cov[Yp s, Yp t; P.prod P] = cov[Y s, Y t; P] := by
      have hmp : MeasurePreserving (Prod.snd : CPath × CPath → CPath) (P.prod P) P :=
        measurePreserving_snd
      have hy (u : ℝ≥0) : AEStronglyMeasurable (Y u) ((P.prod P).map Prod.snd) := by
        rw [hmp.map_eq]; exact (hYm u).aestronglyMeasurable
      simpa only [Yp, hmp.map_eq] using
        (covariance_map_fun (hy s) (hy t) hmp.measurable.aemeasurable).symm
    have hxy : cov[Xp s, Yp t; P.prod P] = 0 := covariance_fst_snd_prod (hXmem s) (hYmem t)
    have hyx : cov[Yp s, Xp t; P.prod P] = 0 := by
      rw [covariance_comm]
      exact covariance_fst_snd_prod (hXmem t) (hYmem s)
    change cov[Xp s + Yp s, Xp t + Yp t; P.prod P] = s
    rw [covariance_add_left (hXp s) (hYp s) ((hXp t).add (hYp t)),
      covariance_add_right (hXp s) (hXp t) (hYp t),
      covariance_add_right (hYp s) (hXp t) (hYp t), hcx, hcy, hxy, hyx, add_zero, zero_add]
    dsimp only [X, Y]
    rw [covariance_fun_sub_fun_sub (hmem _) (hmem _) (hmem _) (hmem _),
      hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval,
      hB.covariance_eval, min_eq_right (tsub_le_tsub_left hst c),
      min_eq_left tsub_le_self, min_eq_right tsub_le_self, min_self,
      min_eq_left (tsub_le_tsub_right hst c)]
    rcases le_total s c with h | h
    · rw [tsub_eq_zero_of_le h, NNReal.coe_zero, add_zero, NNReal.coe_sub h]
      ring
    · rw [tsub_eq_zero_of_le h, NNReal.coe_zero, NNReal.coe_sub h]
      ring
  · unfold entranceIncrement
    exact ((continuous_bilateralNoise ω).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const

/-- A Wiener product provides the continuous two-sided noise used by the
stationary gap pullback. -/
theorem exists_bilateral_wiener :
    ∃ P : Measure (CPath × CPath), IsProbabilityMeasure P ∧
      ∀ n : ℕ, IsBrownianReal (entranceIncrement bilateralNoise n) P := by
  obtain ⟨P, hP, hB, -⟩ := RadTransfer.exists_wiener
  exact ⟨P.prod P, inferInstance, isBrownianReal_entranceIncrement hB.toIsPreBrownianReal⟩

end IGBlueprint.Lib.N20_0
