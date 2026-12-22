import IGBlueprint.Lib.N22_1KernSplit

/-!
# Node 22.1, the conditional law of the ray: locality for the proper field

* `ae_zero_of_char`: the characters `cis (h φ)` are total for a finite law on fields;
* `cv_total`: the centred characters, as vectors of `L²`, are total. They are used in `N22_1KernLocB`
  for the locality of the proper field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Kern

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin LQGMetric.MarkovHarm QuantumZipper QuantumZipper.K3

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

theorem measurable_cisp (φ : Test U) : Measurable fun g : Fld U => cis (g φ) :=
  N21_2Fin.measurable_cis_pair φ

/-- **The characters are total.** -/
theorem ae_zero_of_char {W : Measure (Fld U)} [IsFiniteMeasure W] {f : Fld U → ℂ}
    (hfi : Integrable f W) (h1 : ∀ φ : Test U, ∫ x, cis (x φ) * f x ∂W = 0) :
    ∀ᵐ x ∂W, f x = 0 := by
  have hci : ∀ φ : Test U, ∀ g : Fld U → ℂ, Integrable g W →
      Integrable (fun x => cis (x φ) * g x) W := fun φ g hg =>
    hg.bdd_mul (measurable_cisp φ).aestronglyMeasurable
      (Eventually.of_forall fun x => (N22_1Fin.norm_cis _).le)
  have h2 : ∀ φ : Test U, ∫ x, cis (x φ) * starRingEnd ℂ (f x) ∂W = 0 := fun φ => by
    have h := congrArg (starRingEnd ℂ) (h1 (-φ))
    rw [← integral_conj, map_zero] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show _ = starRingEnd ℂ (cis (x (-φ)) * f x)
    rw [map_mul, map_neg, cis_neg', Complex.conj_conj]
  -- a real integrable function with vanishing coefficients vanishes
  have key : ∀ u : Fld U → ℝ, Integrable u W →
      (∀ φ : Test U, ∫ x, cis (x φ) * (u x : ℂ) ∂W = 0) → u =ᵐ[W] 0 := by
    intro u hu h
    have hp : ∀ v : Fld U → ℝ, Integrable v W → IsFiniteMeasure
        (W.withDensity fun x => ENNReal.ofReal (v x)) := fun v hv =>
      isFiniteMeasure_withDensity_ofReal hv.2
    have hun : Integrable (fun x => -u x) W := hu.neg
    have := hp u hu
    have := hp (fun x => -u x) hun
    have hint : ∀ v : Fld U → ℝ, Integrable v W → ∀ φ : Test U,
        ∫ x, cis (x φ) ∂(W.withDensity fun x => ENNReal.ofReal (v x)) =
          ∫ x, cis (x φ) * ((max (v x) 0 : ℝ) : ℂ) ∂W := fun v hv φ => by
      have e : (W.withDensity fun x => ENNReal.ofReal (v x)) =
          W.withDensity fun x => ((v x).toNNReal : ℝ≥0∞) := rfl
      rw [e, integral_withDensity_eq_integral_smul₀ hv.1.aemeasurable.real_toNNReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show (v x).toNNReal • _ = _
      rw [NNReal.smul_def, Real.coe_toNNReal', Complex.real_smul, mul_comm]
    have he : (W.withDensity fun x => ENNReal.ofReal (u x)) =
        W.withDensity fun x => ENNReal.ofReal (-u x) := by
      refine N21_2Fin.finite_law_fld fun φ => ?_
      have i1 : Integrable (fun x => ((max (u x) 0 : ℝ) : ℂ)) W := hu.pos_part.ofReal
      have i2 : Integrable (fun x => ((max (-u x) 0 : ℝ) : ℂ)) W := hun.pos_part.ofReal
      rw [hint u hu φ, hint _ hun φ, ← sub_eq_zero, ← integral_sub
        (hci φ _ i1) (hci φ _ i2), ← h φ]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show _ * ((max (u x) 0 : ℝ) : ℂ) - _ * ((max (-u x) 0 : ℝ) : ℂ) = _
      rw [← mul_sub, ← Complex.ofReal_sub]
      congr 2
      have := max_zero_sub_max_neg_zero_eq_self (u x)
      linarith
    have hae := (withDensity_eq_iff hu.1.aemeasurable.ennreal_ofReal
      hun.1.aemeasurable.ennreal_ofReal hu.lintegral_lt_top.ne).1 he
    filter_upwards [hae] with x hx
    show u x = 0
    rcases le_total 0 (u x) with h0 | h0
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h0)] at hx
      exact le_antisymm (ENNReal.ofReal_eq_zero.1 hx) h0
    · rw [ENNReal.ofReal_of_nonpos h0] at hx
      have := ENNReal.ofReal_eq_zero.1 hx.symm
      linarith
  have hconj : Integrable (fun x => starRingEnd ℂ (f x)) W :=
    (LinearIsometryEquiv.integrable_comp_iff (Complex.conjLIE)).2 hfi
  have hre := key (fun x => (f x).re) hfi.re fun φ => by
    have e : ∀ x : Fld U, cis (x φ) * (((f x).re : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (cis (x φ) * f x + cis (x φ) * starRingEnd ℂ (f x)) := fun x => by
      rw [Complex.re_eq_add_conj]; ring
    simp only [e]
    rw [integral_const_mul, integral_add (hci φ _ hfi) (hci φ _ hconj), h1 φ, h2 φ,
      add_zero, mul_zero]
  have him := key (fun x => (f x).im) hfi.im fun φ => by
    have e : ∀ x : Fld U, cis (x φ) * (((f x).im : ℝ) : ℂ) =
        (1 / (2 * Complex.I) : ℂ) * (cis (x φ) * f x - cis (x φ) * starRingEnd ℂ (f x)) :=
      fun x => by
        rw [Complex.im_eq_sub_conj]; ring
    simp only [e]
    rw [integral_const_mul, integral_sub (hci φ _ hfi) (hci φ _ hconj), h1 φ, h2 φ,
      sub_zero, mul_zero]
  filter_upwards [hre, him] with x hx hx'
  exact Complex.ext hx hx'

/-! ### Centred characters as vectors -/

/-- the centred character of a test -/
def cc (m : ℂ → ℝ) (φ : Test U) (g : Fld U) : ℂ := cis ((g - regular U m) φ)

theorem norm_cc (φ : Test U) (g : Fld U) : ‖cc m φ g‖ = 1 := N22_1Fin.norm_cis _

theorem cc_add (φ ψ : Test U) (g : Fld U) : cc m (φ + ψ) g = cc m φ g * cc m ψ g := by
  unfold cc; rw [map_add, cis_add']

theorem cc_neg (φ : Test U) (g : Fld U) : cc m (-φ) g = starRingEnd ℂ (cc m φ g) := by
  unfold cc; rw [map_neg, cis_neg']

theorem cc_eq (φ : Test U) (g : Fld U) : cc m φ g = cis (g φ) * cis (-(regular U m φ)) := by
  rw [← cis_add']; rfl

theorem measurable_cc (φ : Test U) : Measurable (cc (U := U) m φ) := by
  have : cc (U := U) m φ = fun g => cis (g φ) * cis (-(regular U m φ)) := funext (cc_eq φ)
  rw [this]; exact (measurable_cisp φ).mul_const _

section Law

variable {W : Measure (Fld U)} [IsFiniteMeasure W]

theorem memLp_cc (φ : Test U) : MemLp (cc m φ) 2 W :=
  MemLp.of_bound (measurable_cc φ).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (norm_cc φ x).le)

/-- a centred character as a vector of `L²` -/
def cv (m : ℂ → ℝ) (W : Measure (Fld U)) [IsFiniteMeasure W] (φ : Test U) : Lp ℂ 2 W :=
  (memLp_cc (m := m) (W := W) φ).toLp _

theorem inner_cv_toLp (φ : Test U) {b : Fld U → ℂ} (hb : MemLp b 2 W) :
    inner ℂ (cv m W φ) (hb.toLp b) = ∫ x, cc m (-φ) x * b x ∂W := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cc (m := m) (W := W) φ).coeFn_toLp, hb.coeFn_toLp] with x hx hx'
  rw [RCLike.inner_apply]
  show hb.toLp b x * starRingEnd ℂ ((memLp_cc (m := m) (W := W) φ).toLp _ x) = _
  rw [hx, hx', cc_neg, mul_comm]

theorem inner_cv (φ ψ : Test U) :
    inner ℂ (cv m W φ) (cv m W ψ) = ∫ x, cc m (ψ + -φ) x ∂W := by
  refine (inner_cv_toLp φ (memLp_cc ψ)).trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  show cc m (-φ) x * cc m ψ x = _
  rw [cc_add, mul_comm]

theorem cv_total (f : Lp ℂ 2 W) (hf : ∀ φ, inner ℂ (cv m W φ) f = 0) : f = 0 := by
  have hfi : Integrable f W := (Lp.memLp f).integrable (by norm_num)
  have h := ae_zero_of_char hfi fun φ => by
    have h1 := hf (-φ)
    rw [← Lp.toLp_coeFn f (Lp.memLp f), inner_cv_toLp, neg_neg] at h1
    simp only [cc_eq] at h1
    have e : ∀ x : Fld U, cis (x φ) * cis (-(regular U m φ)) * f x =
        cis (-(regular U m φ)) * (cis (x φ) * f x) := fun x => by ring
    simp only [e] at h1
    rw [integral_const_mul] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun h0 => ?_
    have := N22_1Fin.norm_cis (-(regular U m φ))
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact h

end Law

end IGBlueprint.Lib.N22_1Kern
