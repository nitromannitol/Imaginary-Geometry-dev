import IGBlueprint.Lib.N11_1FinAffB

/-!
# Node 11.1: Gaussian vectors by their characters, and the affinity of two unit shifts

* `Gs P m Q`: `P` is the Gaussian law on `ι → ℝ` with mean `m` and variance form `Q`;
  `Gs.unique`, `Gs.map`, `exists_gs`;
* `aff_gaussian`: `aff N(a,1) N(b,1) ≥ exp (-(a-b)²/8)`; `aff_pi`: the same for product laws.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N11_1FinAff

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The Gaussian law with mean `m` and variance form `Q`. -/
def Gs (P : Measure (ι → ℝ)) (m : ι → ℝ) (Q : (ι → ℝ) → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ ∀ u : ι → ℝ, ∫ x, cexp (((∑ j, u j * x j : ℝ) : ℂ)*I) ∂P =
    cexp (((∑ j, u j * m j : ℝ) : ℂ)*I - ((Q u : ℝ) : ℂ)/2)

theorem measurable_cis (u : ι → ℝ) :
    Measurable fun x : ι → ℝ => cexp (((∑ j, u j * x j : ℝ) : ℂ)*I) := by
  have h : Continuous fun x : ι → ℝ => cexp (((∑ j, u j * x j : ℝ) : ℂ)*I) := by
    refine continuous_exp.comp ((continuous_ofReal.comp ?_).mul continuous_const)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  exact h.measurable

theorem ext_char {P P' : Measure (ι → ℝ)} [IsFiniteMeasure P] [IsFiniteMeasure P']
    (h : ∀ u : ι → ℝ, ∫ x, cexp (((∑ j, u j * x j : ℝ) : ℂ)*I) ∂P =
      ∫ x, cexp (((∑ j, u j * x j : ℝ) : ℂ)*I) ∂P') : P = P' := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply]
  have hL : ∀ x : ι → ℝ, L x = ∑ j, L (Pi.single j 1) * x j := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (Pi.single j (x j) : ι → ℝ) = x j • Pi.single j 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have he : ∀ (ν : Measure (ι → ℝ)), ∫ x, cexp ((L x : ℂ)*I) ∂ν =
      ∫ x, cexp (((∑ j, L (Pi.single j 1) * x j : ℝ) : ℂ)*I) ∂ν := fun ν =>
    integral_congr_ae (ae_of_all _ fun x => by
      change cexp ((L x : ℂ)*I) = cexp (((∑ j, L (Pi.single j 1) * x j : ℝ) : ℂ)*I)
      rw [← hL])
  rw [he, he]
  exact h fun j => L (Pi.single j 1)

theorem Gs.unique {P P' : Measure (ι → ℝ)} {m : ι → ℝ} {Q : (ι → ℝ) → ℝ} (h : Gs P m Q)
    (h' : Gs P' m Q) : P = P' := by
  have := h.1
  have := h'.1
  exact ext_char fun u => (h.2 u).trans (h'.2 u).symm

/-- The linear map with the rows `v`. -/
def rows (v : κ → ι → ℝ) (x : ι → ℝ) : κ → ℝ := fun k => ∑ j, v k j * x j

theorem measurable_rows (v : κ → ι → ℝ) : Measurable (rows v) := by
  unfold rows
  fun_prop

theorem rows_dot (v : κ → ι → ℝ) (x : ι → ℝ) (a : κ → ℝ) :
    ∑ k, a k * rows v x k = ∑ j, (∑ k, a k * v k j) * x j := by
  unfold rows
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem Gs.map {P : Measure (ι → ℝ)} {m : ι → ℝ} {Q : (ι → ℝ) → ℝ} (h : Gs P m Q) (v : κ → ι → ℝ) :
    Gs (P.map (rows v)) (rows v m) (fun a => Q (fun j => ∑ k, a k * v k j)) := by
  have := h.1
  refine ⟨inferInstance, fun a => ?_⟩
  rw [integral_map (measurable_rows v).aemeasurable (measurable_cis a).aestronglyMeasurable]
  simp only [rows_dot]
  exact h.2 _

/-- Gaussian laws with a given nonnegative symmetric form exist, with the usual moments. -/
theorem exists_gs [DecidableEq ι] (m : ι → ℝ) (K : LinearMap.BilinForm ℝ (ι → ℝ)) (hs : ∀ u v, K u v = K v u)
    (h0 : ∀ u, 0 ≤ K u u) :
    ∃ P : Measure (ι → ℝ), Gs P m (fun u => K u u) ∧ ∀ j, Integrable (fun x => x j) P ∧
      Integrable (fun x => (x j)^2) P ∧ ∫ x, x j ∂P = m j ∧
        ∫ x, (x j - m j)^2 ∂P = K (Pi.single j (1:ℝ)) (Pi.single j (1:ℝ)) := by
  classical
  let S : Matrix ι ι ℝ := fun i j => K (Pi.single i 1) (Pi.single j 1)
  have hform : ∀ u : ι → ℝ, K u u = ∑ i, ∑ j, u i * u j * S i j := by
    intro u
    have hu : u = ∑ i, u i • (Pi.single i (1:ℝ) : ι → ℝ) := by
      conv_lhs => rw [← Finset.univ_sum_single u]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_lhs => rw [hu]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, S]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs (Pi.single j 1)]
    ring
  have hS : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
    · ext i j
      exact hs _ _
    · have := h0 u
      rw [hform] at this
      refine this.trans (le_of_eq ?_)
      change _ = ∑ i, u i * ∑ j, S i j * u j
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  let ν := multivariateGaussian (WithLp.toLp 2 m) S
  have hT : Measurable (fun x : EuclideanSpace ℝ ι => fun j => x j) := by fun_prop
  have hP : IsProbabilityMeasure (ν.map (fun x : EuclideanSpace ℝ ι => fun j => x j)) :=
    inferInstance
  refine ⟨ν.map (fun x => fun j => x j), ⟨hP, fun u => ?_⟩, fun j => ?_⟩
  · rw [integral_map hT.aemeasurable (measurable_cis u).aestronglyMeasurable]
    have h := charFun_multivariateGaussian (μ := WithLp.toLp 2 m) hS (WithLp.toLp 2 u)
    rw [charFun_apply] at h
    have e1 : ∀ x : EuclideanSpace ℝ ι, inner ℝ x (WithLp.toLp 2 u) = ∑ j, u j * x j := by
      intro x
      simp [PiLp.inner_apply]
    simp only [e1] at h
    rw [h]
    congr 1
    congr 1
    · congr 2
      simp [PiLp.inner_apply, mul_comm]
    · congr 2
      change _ = K u u
      rw [hform]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  · have hmp := measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 m) hS (i := j)
    have e : (ν.map (fun x : EuclideanSpace ℝ ι => fun j => x j)).map (fun x : ι → ℝ => x j) =
        gaussianReal (m j) (S j j).toNNReal := by
      rw [Measure.map_map (measurable_pi_apply j) hT]
      exact hmp.map_eq
    have hmj : AEMeasurable (fun x : ι → ℝ => x j) (ν.map (fun x : EuclideanSpace ℝ ι => fun j => x j)) :=
      (measurable_pi_apply j).aemeasurable
    have hL : MemLp (fun x : ℝ => x) 2 (gaussianReal (m j) (S j j).toNNReal) :=
      memLp_id_gaussianReal 2
    refine ⟨?_,?_,?_,?_⟩
    · have : Integrable (fun x : ℝ => x) (gaussianReal (m j) (S j j).toNNReal) := hL.integrable (by norm_num)
      rw [← e] at this
      exact this.comp_aemeasurable hmj
    · have : Integrable (fun x : ℝ => x^2) (gaussianReal (m j) (S j j).toNNReal) := hL.integrable_sq
      rw [← e] at this
      exact this.comp_aemeasurable hmj
    · have h := integral_map (f := fun x : ℝ => x) hmj (by fun_prop)
      rw [← h, e, integral_id_gaussianReal]
    · have h := integral_map (f := fun x : ℝ => (x - m j)^2) hmj (by fun_prop)
      rw [← h, e]
      have hv := variance_id_gaussianReal (μ := m j) (v := (S j j).toNNReal)
      rw [variance_eq_integral (by fun_prop)] at hv
      simp only [id, integral_id_gaussianReal] at hv
      rw [hv, Real.coe_toNNReal _ (h0 _)]

/-- The lower half of `aff_density` needs no finiteness. -/
theorem le_aff_density {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ≥0}
    (hp : Measurable p) (hq : Measurable q) :
    ∫⁻ x, (NNReal.sqrt (p x * q x) : ℝ≥0∞) ∂μ ≤
      aff (μ.withDensity fun x => (p x : ℝ≥0∞)) (μ.withDensity fun x => (q x : ℝ≥0∞)) := by
  have hp' : Measurable fun x => (p x : ℝ≥0∞) := hp.coe_nnreal_ennreal
  have hq' : Measurable fun x => (q x : ℝ≥0∞) := hq.coe_nnreal_ennreal
  refine le_aff fun f hf => ?_
  rw [lintegral_withDensity_eq_lintegral_mul μ hp' hf.1,
    lintegral_withDensity_eq_lintegral_mul μ hq' hf.inv.1]
  rw [← lintegral_add_left (hp'.mul hf.1), ENNReal.div_eq_inv_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun x => ?_
  have h := sqrt_le_half (p x) (q x) (f x).toNNReal
    (by rw [Ne, ENNReal.toNNReal_eq_zero_iff]; simp [hf.2 x])
  rw [ENNReal.coe_toNNReal (hf.2 x).2] at h
  refine h.trans (le_of_eq ?_)
  simp only [Pi.mul_apply]
  rw [ENNReal.div_eq_inv_mul, mul_comm (f x), mul_comm (f x)⁻¹]

/-- The affinity of two unit Gaussians. -/
theorem aff_gaussian (a b : ℝ) :
    ENNReal.ofReal (Real.exp (-(a-b)^2/8)) ≤ aff (gaussianReal a 1) (gaussianReal b 1) := by
  have hd : ∀ a : ℝ, gaussianReal a 1 =
      volume.withDensity fun x => ((gaussianPDFReal a 1 x).toNNReal : ℝ≥0∞) := by
    intro a
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    rfl
  have hm : ∀ a : ℝ, Measurable fun x => (gaussianPDFReal a 1 x).toNNReal := fun a =>
    (measurable_gaussianPDFReal a 1).real_toNNReal
  rw [hd a, hd b]
  refine le_trans (le_of_eq ?_) (le_aff_density (hm a) (hm b))
  have he : ∀ x, (NNReal.sqrt ((gaussianPDFReal a 1 x).toNNReal * (gaussianPDFReal b 1 x).toNNReal) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-(a-b)^2/8)) * gaussianPDF ((a+b)/2) 1 x := by
    intro x
    rw [gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal, ENNReal.coe_inj]
    rw [NNReal.sqrt_eq_iff_eq_sq]
    rw [← NNReal.coe_inj]
    push_cast
    rw [Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _), Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _),
      Real.coe_toNNReal _ (mul_nonneg (Real.exp_nonneg _) (gaussianPDFReal_nonneg _ _ _))]
    simp only [gaussianPDFReal]
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    rw [show ∀ c u v : ℝ, c*Real.exp u*(c*Real.exp v) = c^2*Real.exp (u+v) by
      intro c u v; rw [Real.exp_add]; ring]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast
    ring
  simp only [he]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ one_ne_zero, mul_one]

theorem aff_self (P : Measure ℝ) [IsProbabilityMeasure P] : 1 ≤ aff P P := by
  refine le_aff fun f hf => ?_
  rw [← lintegral_add_left hf.1, ENNReal.div_eq_inv_mul, ← lintegral_const_mul' _ _ (by simp)]
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P := by simp
    _ ≤ _ := by
      refine lintegral_mono fun x => ?_
      have h := sqrt_le_half 1 1 (f x).toNNReal
        (by rw [Ne, ENNReal.toNNReal_eq_zero_iff]; simp [hf.2 x])
      rw [ENNReal.coe_toNNReal (hf.2 x).2] at h
      simpa [ENNReal.div_eq_inv_mul] using h

/-- The affinity of two product laws of unit or degenerate Gaussians. -/
theorem aff_pi {n : ℕ} (a b : Fin n → ℝ) (s : Fin n → ℝ≥0) (hs : ∀ i, s i = 1 ∨ s i = 0 ∧ a i = b i) :
    ENNReal.ofReal (Real.exp (-(∑ i, (a i - b i)^2)/8)) ≤
      aff (Measure.pi fun i => gaussianReal (a i) (s i)) (Measure.pi fun i => gaussianReal (b i) (s i)) := by
  induction n with
  | zero =>
    have h : (Measure.pi fun i : Fin 0 => gaussianReal (a i) (s i)) =
        Measure.pi fun i => gaussianReal (b i) (s i) := by
      congr 1; ext i; exact i.elim0
    rw [h]
    refine le_aff fun f hf => ?_
    simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one]
    rw [← lintegral_add_left hf.1, ENNReal.div_eq_inv_mul, ← lintegral_const_mul' _ _ (by simp)]
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂(Measure.pi fun i : Fin 0 => gaussianReal (b i) (s i)) := by simp
      _ ≤ _ := by
        refine lintegral_mono fun x => ?_
        have h := sqrt_le_half 1 1 (f x).toNNReal
          (by rw [Ne, ENNReal.toNNReal_eq_zero_iff]; simp [hf.2 x])
        rw [ENNReal.coe_toNNReal (hf.2 x).2] at h
        simpa [ENNReal.div_eq_inv_mul] using h
  | succ n ih =>
    have ha := (measurePreserving_piFinSuccAbove (fun i => gaussianReal (a i) (s i)) 0).symm
    have hb := (measurePreserving_piFinSuccAbove (fun i => gaussianReal (b i) (s i)) 0).symm
    rw [← ha.map_eq, ← hb.map_eq]
    refine le_trans ?_ (aff_map (MeasurableEquiv.measurable _))
    rw [aff_prod]
    have h0 : ENNReal.ofReal (Real.exp (-(a 0 - b 0)^2/8)) ≤
        aff (gaussianReal (a 0) (s 0)) (gaussianReal (b 0) (s 0)) := by
      rcases hs 0 with h | ⟨h,h'⟩
      · rw [h]; exact aff_gaussian _ _
      · rw [h']; simpa using aff_self _
    have h1 := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => s i.succ) (fun i => hs i.succ)
    refine le_trans (le_of_eq ?_) (mul_le_mul' h0 h1)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, Fin.sum_univ_succ]
    congr 2
    ring

end IGBlueprint.Lib.N11_1FinAff
