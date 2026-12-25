import MoT.S03A9BA

/-!
# A9b, part D: the limit argument

`J j` and `J' j` are the averaged Wick exponentials, `M` and `M'` the limit masses. Kahane's inequality for `(y + δ)^{-p}`, then Fatou on one
side and the reverse Fatou lemma on the other, then `δ → 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S03A9B

open MoT.S03A5

theorem mul_rpow_neg {a : ℝ≥0∞} (h0 : a ≠ 0) (ht : a ≠ ⊤) (x : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (a * x) ^ (-p) = a ^ (-p) * x ^ (-p) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) ht).ne') (Or.inl (ENNReal.rpow_ne_top_of_nonneg hp.le ht))]

theorem rpow_neg_anti {p : ℝ} (hp : 0 < p) {x y : ℝ≥0∞} (h : x ≤ y) : y ^ (-p) ≤ x ^ (-p) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]; exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hp.le)

/-- The exponential moment of the constant Gaussian factor. -/
theorem gauss_factor (p : ℝ) (c : ℝ≥0) :
    ∫⁻ x, ex (x - c / 2) ^ (-p) ∂gaussianReal 0 c = ex (p * (p + 1) * c / 2) := by
  have h1 : ∀ x : ℝ, ex (x - c / 2) ^ (-p) = ENNReal.ofReal (Real.exp (-p * x)) * ex (p * c / 2) := fun x => by
    rw [ex_rpow, show (x - c / 2) * -p = -p * x + p * c / 2 by ring, ex_add]; rfl
  simp only [h1]
  rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal _)
    (ae_of_all _ fun x => (Real.exp_pos _).le)]
  have h2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := c)) (-p)
  simp only [mgf, id] at h2
  rw [h2, show ENNReal.ofReal (Real.exp (0 * -p + c * (-p) ^ 2 / 2)) = ex (0 * -p + c * (-p) ^ 2 / 2) from rfl, ← ex_add]
  congr 1; ring

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {J : ℕ → Ω → ℝ≥0∞} {J' : ℕ → Ω' → ℝ≥0∞} {p : ℝ} {c : ℝ≥0}

theorem limit_delta (hp : 0 < p) (mJ : ∀ j, Measurable (J j)) (mJ' : ∀ j, Measurable (J' j)) {δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ᶠ j in atTop, ∫⁻ ω, Ph p δ (J j ω) ∂P ≤ ∫⁻ z, Ph p δ (ex (z.2 - c / 2) * J' j z.1) ∂(P'.prod (gaussianReal 0 c))) :
    ∫⁻ ω, Ph p δ (limsup (fun j => J j ω) atTop) ∂P ≤
      ex (p * (p + 1) * c / 2) * ∫⁻ ω, (liminf (fun j => J' j ω) atTop) ^ (-p) ∂P' := by
  have cP := Ph_cont p δ
  have mE : Measurable fun x : ℝ => ex (x - c / 2) := measurable_ex.comp (measurable_id.sub_const _)
  have mF : ∀ j, Measurable fun z : Ω' × ℝ => Ph p δ (ex (z.2 - c / 2) * J' j z.1) := fun j =>
    cP.measurable.comp ((mE.comp measurable_snd).mul ((mJ' j).comp measurable_fst))
  calc ∫⁻ ω, Ph p δ (limsup (fun j => J j ω) atTop) ∂P = ∫⁻ ω, liminf (fun j => Ph p δ (J j ω)) atTop ∂P :=
        lintegral_congr fun ω => (Ph_anti hp).map_limsup_of_continuousAt _ cP.continuousAt
    _ ≤ liminf (fun j => ∫⁻ ω, Ph p δ (J j ω) ∂P) atTop := lintegral_liminf_le fun j => cP.measurable.comp (mJ j)
    _ ≤ liminf (fun j => ∫⁻ z, Ph p δ (ex (z.2 - c / 2) * J' j z.1) ∂(P'.prod (gaussianReal 0 c))) atTop := liminf_le_liminf hK
    _ ≤ limsup (fun j => ∫⁻ z, Ph p δ (ex (z.2 - c / 2) * J' j z.1) ∂(P'.prod (gaussianReal 0 c))) atTop := liminf_le_limsup
    _ ≤ ∫⁻ z, limsup (fun j => Ph p δ (ex (z.2 - c / 2) * J' j z.1)) atTop ∂(P'.prod (gaussianReal 0 c)) := by
        refine limsup_lintegral_le (fun _ => ENNReal.ofReal δ ^ (-p)) mF (fun j => ae_of_all _ fun z => Ph_le hp _) ?_
        rw [lintegral_const, measure_univ, mul_one]; exact Ph_bd_top hδ
    _ ≤ ∫⁻ z, (liminf (fun j => J' j z.1) atTop) ^ (-p) * ex (z.2 - c / 2) ^ (-p) ∂(P'.prod (gaussianReal 0 c)) := by
        refine lintegral_mono fun z => ?_
        have e1 : limsup (fun j => Ph p δ (ex (z.2 - c / 2) * J' j z.1)) atTop =
            Ph p δ (liminf (fun j => ex (z.2 - c / 2) * J' j z.1) atTop) :=
          ((Ph_anti hp).map_liminf_of_continuousAt _ cP.continuousAt).symm
        have e2 : liminf (fun j => ex (z.2 - c / 2) * J' j z.1) atTop = ex (z.2 - c / 2) * liminf (fun j => J' j z.1) atTop :=
          ENNReal.liminf_const_mul_of_ne_top (ex_ne_top _)
        simp only
        rw [e1, e2, mul_comm (_ ^ (-p)), ← mul_rpow_neg (ex_ne_zero _) (ex_ne_top _) _ hp]
        exact rpow_neg_anti hp le_self_add
    _ = _ := by
        rw [lintegral_prod_mul ((Measurable.liminf mJ').pow_const _).aemeasurable (mE.pow_const _).aemeasurable, gauss_factor, mul_comm]

/-- **The comparison of the limits.** -/
theorem limit_step (hp : 0 < p) (mJ : ∀ j, Measurable (J j)) (mJ' : ∀ j, Measurable (J' j)) {α β : ℝ≥0∞} (hα0 : α ≠ 0) (hα : α ≠ ⊤)
    (hβ0 : β ≠ 0) (hβ : β ≠ ⊤) {M : Ω → ℝ≥0∞} {M' : Ω' → ℝ≥0∞} (hM : ∀ᵐ ω ∂P, limsup (fun j => α * J j ω) atTop ≤ M ω)
    (hM' : ∀ᵐ ω ∂P', M' ω ≤ liminf (fun j => β * J' j ω) atTop)
    (hK : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      ∫⁻ ω, Ph p δ (J j ω) ∂P ≤ ∫⁻ z, Ph p δ (ex (z.2 - c / 2) * J' j z.1) ∂(P'.prod (gaussianReal 0 c))) :
    ∫⁻ ω, M ω ^ (-p) ∂P ≤ α ^ (-p) * (ex (p * (p + 1) * c / 2) * (β ^ p * ∫⁻ ω, M' ω ^ (-p) ∂P')) := by
  have hαp : α ^ (-p) ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hα0 hα
  have hβp : β ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hβ0 hβ
  have s1 : ∫⁻ ω, M ω ^ (-p) ∂P ≤ α ^ (-p) * ∫⁻ ω, (limsup (fun j => J j ω) atTop) ^ (-p) ∂P := by
    rw [← lintegral_const_mul' _ _ hαp]
    refine lintegral_mono_ae (hM.mono fun ω hω => ?_)
    rw [← mul_rpow_neg hα0 hα _ hp, ← ENNReal.limsup_const_mul_of_ne_top hα]
    exact rpow_neg_anti hp hω
  have s2 : ∫⁻ ω, (liminf (fun j => J' j ω) atTop) ^ (-p) ∂P' ≤ β ^ p * ∫⁻ ω, M' ω ^ (-p) ∂P' := by
    rw [← lintegral_const_mul' _ _ hβp]
    refine lintegral_mono_ae (hM'.mono fun ω hω => ?_)
    rw [ENNReal.liminf_const_mul_of_ne_top hβ] at hω
    calc _ = β ^ p * (β * liminf (fun j => J' j ω) atTop) ^ (-p) := by
          rw [mul_rpow_neg hβ0 hβ _ hp, ← mul_assoc, ← ENNReal.rpow_add _ _ hβ0 hβ, add_neg_cancel, ENNReal.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl (rpow_neg_anti hp hω)
  refine s1.trans (mul_le_mul' le_rfl (le_trans ?_ (mul_le_mul' le_rfl s2)))
  set L : Ω → ℝ≥0∞ := fun ω => limsup (fun j => J j ω) atTop
  have mL : Measurable L := Measurable.limsup mJ
  have hlim : ∀ ω, L ω ^ (-p) = liminf (fun n : ℕ => Ph p (1 / ((n : ℝ) + 1)) (L ω)) atTop := fun ω => by
    refine (Tendsto.liminf_eq ?_).symm
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h1 : Tendsto (fun n : ℕ => L ω + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 (L ω)) := by
      simpa using tendsto_const_nhds.add h0
    exact ((ENNReal.continuous_rpow_const (y := -p)).tendsto _).comp h1
  calc ∫⁻ ω, L ω ^ (-p) ∂P = ∫⁻ ω, liminf (fun n : ℕ => Ph p (1 / ((n : ℝ) + 1)) (L ω)) atTop ∂P := lintegral_congr hlim
    _ ≤ liminf (fun n : ℕ => ∫⁻ ω, Ph p (1 / ((n : ℝ) + 1)) (L ω) ∂P) atTop :=
        lintegral_liminf_le fun n => (Ph_cont _ _).measurable.comp mL
    _ ≤ _ := by
        refine liminf_le_of_le (by isBoundedDefault) fun x hx => ?_
        obtain ⟨n, hn⟩ := hx.exists
        exact hn.trans (limit_delta hp mJ mJ' (by positivity) (hK _ (by positivity)))

end MoT.S03A9B
