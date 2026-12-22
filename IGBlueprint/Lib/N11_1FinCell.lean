import IGBlueprint.Lib.N11_1FinTrC
import InteractingSLE.GFF.LocalSets.PointVariance

/-! # Node 11.1: rectangles

The rectangles are placed side by side: the `i`-th one is centred at `10 i`. A function which is
zero on the horizontal sides is controlled by its gradient, also at one point if it is a limit of
such functions and harmonic. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

/-! ### One variable -/

theorem sq_le_int {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g') {e t : ℝ}
    (het : e ≤ t) (h0 : g e = 0 ∨ g t = 0) (hs : ℝ) (he : hs = g t ∨ hs = g e) :
    hs ^ 2 ≤ (t - e) * ∫ r in e..t, g' r ^ 2 := by
  have h1 : ∫ r in e..t, g' r = g t - g e :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hg r) (hc.intervalIntegrable _ _)
  have h2 : hs ^ 2 ≤ (g t - g e) ^ 2 := by
    rcases h0 with h | h <;> rcases he with rfl | rfl <;> rw [h] <;> nlinarith [sq_nonneg (g t), sq_nonneg (g e)]
  refine h2.trans ?_
  rcases het.eq_or_lt with rfl | hlt
  · simp
  set c := (g t - g e) / (t - e) with hcd
  have h3 : 0 ≤ ∫ r in e..t, (g' r - c) ^ 2 :=
    intervalIntegral.integral_nonneg het fun r _ => sq_nonneg _
  have h4 : ∫ r in e..t, (g' r - c) ^ 2 =
      (∫ r in e..t, g' r ^ 2) - 2 * c * (g t - g e) + c ^ 2 * (t - e) := by
    have i1 : IntervalIntegrable (fun r => g' r ^ 2) volume e t := (hc.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun r => 2 * c * g' r) volume e t :=
      (hc.const_mul _).intervalIntegrable _ _
    have : ∀ r, (g' r - c) ^ 2 = g' r ^ 2 - 2 * c * g' r + c ^ 2 := fun r => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (i1.sub i2) (by simp), intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, h1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h5 : 0 < t - e := sub_pos.2 hlt
  have h6 : g t - g e = c * (t - e) := by rw [hcd]; field_simp
  rw [h4, h6] at h3
  rw [h6]
  nlinarith

/-- The Poincaré inequality on an interval. -/
theorem poinc_one {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g') {p q : ℝ}
    (hpq : p ≤ q) (h0 : g p = 0 ∨ g q = 0) :
    ∫⁻ t in Ioo p q, ENNReal.ofReal (g t ^ 2) ≤
      ENNReal.ofReal ((q - p) ^ 2) * ∫⁻ t in Ioo p q, ENNReal.ofReal (g' t ^ 2) := by
  have hI : ∫⁻ t in Ioo p q, ENNReal.ofReal (g' t ^ 2) =
      ENNReal.ofReal (∫ r in p..q, g' r ^ 2) := by
    rw [intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal _ (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ((hc.pow 2).integrableOn_Icc (a := p) (b := q)).mono_set Ioo_subset_Icc_self
  have hi : ∀ a b, IntervalIntegrable (fun r => g' r ^ 2) volume a b := fun a b =>
    (hc.pow 2).intervalIntegrable _ _
  have hb : ∀ t ∈ Ioo p q, g t ^ 2 ≤ (q - p) * ∫ r in p..q, g' r ^ 2 := by
    intro t ht
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi p t) (hi t q)
    have n1 : 0 ≤ ∫ r in p..t, g' r ^ 2 :=
      intervalIntegral.integral_nonneg ht.1.le fun r _ => sq_nonneg _
    have n2 : 0 ≤ ∫ r in t..q, g' r ^ 2 :=
      intervalIntegral.integral_nonneg ht.2.le fun r _ => sq_nonneg _
    rcases h0 with h0 | h0
    · refine (sq_le_int hg hc ht.1.le (Or.inl h0) (g t) (Or.inl rfl)).trans ?_
      exact mul_le_mul (by linarith [ht.2]) (by linarith) n1 (by linarith)
    · refine (sq_le_int hg hc ht.2.le (Or.inr h0) (g t) (Or.inr rfl)).trans ?_
      exact mul_le_mul (by linarith [ht.1]) (by linarith) n2 (by linarith)
  rw [hI]
  calc ∫⁻ t in Ioo p q, ENNReal.ofReal (g t ^ 2)
      ≤ ∫⁻ t in Ioo p q, ENNReal.ofReal ((q - p) * ∫ r in p..q, g' r ^ 2) :=
        setLIntegral_mono' measurableSet_Ioo fun t ht => ENNReal.ofReal_le_ofReal (hb t ht)
    _ = ENNReal.ofReal ((q - p) * ∫ r in p..q, g' r ^ 2) * ENNReal.ofReal (q - p) := by
        rw [setLIntegral_const, Real.volume_Ioo]
    _ = _ := by
        rw [sq, ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (by linarith)]
        ring

/-! ### Boxes -/

/-- The box over a set of the real line. -/
def box (A : Set ℝ) (p q : ℝ) : Set ℂ := {z | z.re ∈ A ∧ z.im ∈ Ioo p q}

theorem lintegral_box {A : Set ℝ} (_hA : MeasurableSet A) (p q : ℝ) {F : ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z in box A p q, F z = ∫⁻ x in A, ∫⁻ y in Ioo p q, F (x + y * Complex.I) := by
  have h1 := (Complex.volume_preserving_equiv_real_prod.symm).setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding F (box A p q)
  rw [← h1]
  have h2 : Complex.measurableEquivRealProd.symm ⁻¹' box A p q = A ×ˢ Ioo p q := by
    ext ⟨x, y⟩
    simp [box, Complex.measurableEquivRealProd]
  rw [h2, Measure.volume_eq_prod, setLIntegral_prod
    (fun z => F (Complex.measurableEquivRealProd.symm z))
    ((hF.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable)]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  congr 1
  apply Complex.ext <;> simp [Complex.measurableEquivRealProd]

theorem box_le {u : ℂ → ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (hu : ∀ x ∈ A, ∀ y : ℝ, ContDiffAt ℝ 1 u (x + y * Complex.I)) (hum : Measurable u) {p q : ℝ}
    (hpq : p ≤ q) (h0 : ∀ x ∈ A, u (x + p * Complex.I) = 0 ∨ u (x + q * Complex.I) = 0) :
    ∫⁻ z in box A p q, ENNReal.ofReal (u z ^ 2) ≤ ENNReal.ofReal ((q - p) ^ 2) *
      ∫⁻ z in box A p q, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  rw [lintegral_box hA p q (hum.pow_const 2).ennreal_ofReal,
    lintegral_box hA p q ((measurable_fderiv ℝ u).norm.pow_const 2).ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hA fun x hx => ?_
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (x + t * Complex.I))
      (fderiv ℝ u (x + t * Complex.I) Complex.I) t := fun t => by
    have h1 := ((hu x hx t).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (x : ℂ) + t * Complex.I) Complex.I t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (x : ℂ)
      simpa using this
    exact h1.comp_hasDerivAt t h2
  have hc : Continuous fun t : ℝ => fderiv ℝ u (x + t * Complex.I) Complex.I := by
    rw [continuous_iff_continuousAt]
    intro t
    have h1 : ContinuousAt (fderiv ℝ u) (x + t * Complex.I) :=
      (hu x hx t).continuousAt_fderiv one_ne_zero
    exact ((h1.comp (f := fun t : ℝ => (x : ℂ) + t * Complex.I)
      (by fun_prop : Continuous fun t : ℝ => (x : ℂ) + t * Complex.I).continuousAt).clm_apply
        continuousAt_const)
  refine (poinc_one hd hc hpq (h0 x hx)).trans ?_
  gcongr ENNReal.ofReal _ * ∫⁻ y in _, ENNReal.ofReal ?_ with t
  have h1 := (fderiv ℝ u (x + t * Complex.I)).le_opNorm Complex.I
  rw [Complex.norm_I, mul_one, Real.norm_eq_abs] at h1
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-! ### One point -/

open InteractingSLE.GFF (bumpFun bumpMass) in
/-- The value of a harmonic function is controlled by its square mean on a disk. -/
theorem exists_mean : ∃ K : ℝ, 0 < K ∧ ∀ (O : Set ℂ) (g : ℂ → ℝ), IsOpen O →
    InnerProductSpace.HarmonicOnNhd g O → ∀ (x : ℂ) (δ : ℝ), 0 < δ → Metric.closedBall x δ ⊆ O →
    ENNReal.ofReal (g x ^ 2) ≤ ENNReal.ofReal (K / δ ^ 2) *
      ∫⁻ z in Metric.closedBall x δ, ENNReal.ofReal (g z ^ 2) := by
  have hm := InteractingSLE.GFF.bumpMass_pos
  set A := expNegInvGlue 1 with hA
  have hA0 : 0 < A := expNegInvGlue.pos_of_pos one_pos
  refine ⟨A ^ 2 * Real.pi / bumpMass ^ 2, by positivity, fun O g hO hg x δ hδ hB => ?_⟩
  set B := Metric.closedBall x δ
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBv : volume B = ENNReal.ofReal (Real.pi * δ ^ 2) := by
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hδ.le, mul_comm, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]
    rfl
  have hgc : ContinuousOn g B := fun z hz => (hg z (hB hz)).1.continuousAt.continuousWithinAt
  have hgi : IntegrableOn (fun z => g z ^ 2) B :=
    (hgc.pow 2).integrableOn_compact (isCompact_closedBall x δ)
  have h1 := InteractingSLE.GFF.integral_mul_bumpFun_of_harmonic hO hg hδ hB
  have h2 : ∫ y, g y * bumpFun x δ y = ∫ y in B, g y * bumpFun x δ y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [InteractingSLE.GFF.bumpFun_eq_zero hδ (not_le.1 hz).le, mul_zero]).symm
  have hbc : Continuous (bumpFun x δ) := (InteractingSLE.GFF.contDiff_bumpFun x δ).continuous
  have h3 : (∫ y in B, g y * bumpFun x δ y) ^ 2 ≤
      (∫ y in B, g y ^ 2) * (A ^ 2 * (Real.pi * δ ^ 2)) := by
    have hL1 : MemLp g 2 (volume.restrict B) :=
      (memLp_two_iff_integrable_sq (hgc.aestronglyMeasurable hBm)).2 hgi
    have hbi : IntegrableOn (fun z => bumpFun x δ z ^ 2) B :=
      (hbc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall x δ)
    have hL2 : MemLp (bumpFun x δ) 2 (volume.restrict B) :=
      (memLp_two_iff_integrable_sq hbc.aestronglyMeasurable).2 hbi
    have h4 : (∫ y in B, g y * bumpFun x δ y) ^ 2 ≤
        (∫ y in B, g y ^ 2) * ∫ y in B, bumpFun x δ y ^ 2 := by
      have e1 : ∀ (u v : ℂ → ℝ) (hu : MemLp u 2 (volume.restrict B))
          (hv : MemLp v 2 (volume.restrict B)),
          inner ℝ (hu.toLp u) (hv.toLp v) = ∫ y in B, u y * v y := fun u v hu hv => by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with z hz hz'
        rw [hz, hz', real_inner_eq_re_inner]
        simp [mul_comm]
      have e2 := real_inner_mul_inner_self_le (hL1.toLp g) (hL2.toLp (bumpFun x δ))
      rw [e1, e1, e1] at e2
      simpa [sq] using e2
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => sq_nonneg _))
    have h5 : ∫ y in B, bumpFun x δ y ^ 2 ≤ ∫ y in B, A ^ 2 :=
      setIntegral_mono_on hbi (integrableOn_const (by rw [hBv]; exact ENNReal.ofReal_ne_top)) hBm
        fun y _ => pow_le_pow_left₀ (InteractingSLE.GFF.bumpFun_nonneg _ _ _)
          (InteractingSLE.GFF.bumpFun_le _ _ _) 2
    refine h5.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, hBv, ENNReal.toReal_ofReal (by positivity)]
    ring
  have h6 : g x ^ 2 ≤ A ^ 2 * Real.pi / bumpMass ^ 2 / δ ^ 2 * ∫ y in B, g y ^ 2 := by
    rw [← h2, h1] at h3
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h7 : (g x * (δ ^ 2 * bumpMass)) ^ 2 = g x ^ 2 * (bumpMass ^ 2 * δ ^ 2) * δ ^ 2 := by ring
    have h8 : (∫ y in B, g y ^ 2) * (A ^ 2 * (Real.pi * δ ^ 2)) =
        A ^ 2 * Real.pi * (∫ y in B, g y ^ 2) * δ ^ 2 := by ring
    rw [h7, h8] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h6

end IGBlueprint.Lib.N11_1FinCov
