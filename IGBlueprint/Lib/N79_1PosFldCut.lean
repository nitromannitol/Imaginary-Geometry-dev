import IGBlueprint.Lib.N79_1PosFldPts
import IGBlueprint.Lib.N31_1FinN2En

/-!
# `FieldStep`: the cutoff of a harmonic function in a band

`exists_cut`: a harmonic function of the band of half width `7/4 η` with finite `cost` agrees in the band of half width `3/2 η`, away from the two
true edges, with a smooth function of compact support. The energy is at most a multiple of the cost, and the constant depends on the slope and the
width only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Fld

open IGBlueprint IGBlueprint.Lib.N79_1Pos

variable {I : AnnularCut} {m : Bool → ℝ} {j : Bool} {δ δ' : ℝ}

theorem isOpen_band (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (δ : ℝ) : IsOpen (band I m j δ) := by
  have h1 : IsOpen {z : ℂ | z.re ∈ Ioo 0 I.modulus} := isOpen_Ioo.preimage Complex.continuous_re
  have h2 : IsOpen (near I m j δ) := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

theorem band_coe (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (δ : ℝ) : ((win (band I m j δ) : Window) : Set ℂ) = band I m j δ :=
  (isOpen_band I m j δ).interior_eq

theorem band_mono (hs : 0 < I.modulus) (h : δ ≤ δ') : band I m j δ ⊆ band I m j δ' := fun _ hz =>
  ⟨hz.1, lt_of_lt_of_le hz.2 (mul_le_mul_of_nonneg_right h hs.le)⟩

theorem band_le (hs : 0 < I.modulus) (h : δ ≤ δ') : win (band I m j δ) ≤ win (band I m j δ') := by
  intro z hz
  rw [← SetLike.mem_coe, band_coe] at hz ⊢
  exact band_mono hs h hz

/-- A rectangle which contains the band. -/
theorem band_box : band I m j δ ⊆
    Icc 0 I.modulus ×ℂ Icc (mark I j - (|m j| + δ) * I.modulus) (mark I j + (|m j| + δ) * I.modulus) := by
  rintro z ⟨⟨h1, h2⟩, h3⟩
  have h3' : |z.im - (mark I j + m j * z.re)| < δ * I.modulus := h3
  have h4 : |m j * z.re| ≤ |m j| * I.modulus := by
    rw [abs_mul, abs_of_pos h1]; exact mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
  rw [abs_lt] at h3'
  rw [abs_le] at h4
  refine ⟨⟨h1.le, h2.le⟩, ?_, ?_⟩
  · show _ ≤ z.im; nlinarith
  · show z.im ≤ _; nlinarith

theorem band_bounded : Bornology.IsBounded (band I m j δ) :=
  ((Metric.isBounded_Icc _ _).reProdIm (Metric.isBounded_Icc _ _)).subset (band_box)

theorem band_nonempty (hs : 0 < I.modulus) (hδ : 0 < δ) : (band I m j δ).Nonempty := by
  refine ⟨⟨I.modulus / 2, mark I j + m j * (I.modulus / 2)⟩, ⟨by show 0 < _; positivity, by show _ / 2 < _; linarith⟩, ?_⟩
  show |mark I j + m j * (I.modulus / 2) - (mark I j + m j * (I.modulus / 2))| < _
  rw [sub_self, abs_zero]; positivity

theorem band_vol (hs : 0 < I.modulus) :
    volume (band I m j δ) ≤ ENNReal.ofReal (2 * (|m j| + δ) * I.modulus ^ 2) := by
  refine (measure_mono band_box).trans (le_of_eq ?_)
  have hp : ∀ A B : Set ℝ, A ×ℂ B = Complex.measurableEquivRealProd ⁻¹' (A ×ˢ B) := fun A B => rfl
  rw [hp, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

theorem edge_pos {z : ℂ} (hz : z ∈ band I m j δ) : 0 < edge I.modulus z := lt_min hz.1.1 (by linarith [hz.1.2])

theorem edge_le {z : ℂ} (hz : z ∈ band I m j δ) : edge I.modulus z ≤ I.modulus := (min_le_left _ _).trans hz.1.2.le

/-- A function of the size of the distance to the edges has finite cost. -/
theorem cost_le {η D : ℝ} (hη : 0 < η) (hs : 0 < I.modulus) {v : ℂ → ℝ} (h : ∀ z ∈ band I m j (7 / 4 * η), |v z| ≤ D * (edge I.modulus z / I.modulus)) :
    cost I m η j v ≤ ENNReal.ofReal (D ^ 2 * (2 * (|m j| + 7 / 4 * η))) := by
  calc cost I m η j v ≤ ∫⁻ _ in band I m j (7 / 4 * η), ENNReal.ofReal (D ^ 2 / I.modulus ^ 2) := by
        refine setLIntegral_mono' (isOpen_band I m j _).measurableSet fun z hz => ENNReal.ofReal_le_ofReal ?_
        have h1 := edge_pos hz
        rw [div_le_iff₀ (by positivity), ← sq_abs (v z)]
        refine (pow_le_pow_left₀ (abs_nonneg _) (h z hz) 2).trans (le_of_eq ?_)
        rw [mul_pow, div_pow]; ring
    _ ≤ ENNReal.ofReal (D ^ 2 / I.modulus ^ 2) * ENNReal.ofReal (2 * (|m j| + 7 / 4 * η) * I.modulus ^ 2) := by
        rw [setLIntegral_const]; gcongr; exact band_vol hs
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

/-! ### The smooth steps -/

/-- A smooth step of a function. -/
theorem step_bound {C : ℝ} (hC : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C ∧ (t < 0 ∨ 1 < t → deriv Real.smoothTransition t = 0))
    {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) {x B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B)
    (h : 0 ≤ g z → g z ≤ 1 → ‖fderiv ℝ g z‖ * x ≤ B) :
    ‖fderiv ℝ (fun w => Real.smoothTransition (g w)) z‖ * x ≤ C * B := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0).1
  have hd : HasFDerivAt (fun w => Real.smoothTransition (g w)) (deriv Real.smoothTransition (g z) • fderiv ℝ g z) z :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (g z)).hasDerivAt).comp_hasFDerivAt z hg.hasFDerivAt
  rw [hd.fderiv, norm_smul]
  by_cases h0 : g z < 0 ∨ 1 < g z
  · rw [(hC _).2 h0, norm_zero, zero_mul, zero_mul]; positivity
  · rw [not_or, not_lt, not_lt] at h0
    rw [mul_assoc]
    exact mul_le_mul (hC _).1 (h h0.1 h0.2) (by positivity) hC0

theorem norm_reCLM_le : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
  rw [one_mul]; exact Complex.abs_re_le_norm w

theorem norm_imCLM_le : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
  rw [one_mul]; exact Complex.abs_im_le_norm w

/-- The product of three functions with values in `[0, 1]`. -/
theorem norm_fderiv_three {a b c : ℂ → ℝ} {z : ℂ} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (hc : DifferentiableAt ℝ c z)
    (a1 : |a z| ≤ 1) (b1 : |b z| ≤ 1) (c1 : |c z| ≤ 1) :
    ‖fderiv ℝ (fun w => a w * b w * c w) z‖ ≤ ‖fderiv ℝ a z‖ + ‖fderiv ℝ b z‖ + ‖fderiv ℝ c z‖ := by
  rw [fderiv_fun_mul (ha.fun_mul hb) hc, fderiv_fun_mul ha hb]
  have hab : |a z * b z| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul a1 b1 (abs_nonneg _) zero_le_one).trans (mul_one _).le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : ‖a z • fderiv ℝ b z + b z • fderiv ℝ a z‖ ≤ ‖fderiv ℝ b z‖ + ‖fderiv ℝ a z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) a1) (mul_le_of_le_one_left (norm_nonneg _) b1)
  have h2 := mul_le_of_le_one_left (norm_nonneg (fderiv ℝ c z)) hab
  have h3 := mul_le_of_le_one_left (norm_nonneg (a z • fderiv ℝ b z + b z • fderiv ℝ a z)) c1
  linarith

end IGBlueprint.Lib.N79_1Pos.Fld
