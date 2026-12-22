import IGBlueprint.Lib.N22_1UniMom

/-!
# Node 22.1, uniqueness of the lift: linearization and the two-time identity

* `lin_lim`: the derivative at zero of Gaussian characters in the mean, under an integral.
* `green_lim`: the Green form of `ε φ + ξ ψ` as `ε` tends to zero.
* `two_times`: the characters of the flat field tested at two stopped times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Uni

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N22_1Noise

theorem charGaussian_shift (x N v : ℝ) :
    charGaussian (x + N) v = charGaussian N v * Complex.exp (Complex.I * (x : ℝ)) := by
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

theorem exp_diff_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℝ)) - Complex.exp (Complex.I * (y : ℝ))‖ ≤ |x - y| := by
  have e : Complex.exp (Complex.I * (x : ℝ)) - Complex.exp (Complex.I * (y : ℝ)) =
      Complex.exp ((y : ℝ) * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    · push_cast; ring
    · ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem slope_exp (x y : ℝ) : Tendsto (fun ε : ℝ => ε⁻¹ •
    (Complex.exp (Complex.I * ((ε * x : ℝ) : ℂ)) - Complex.exp (Complex.I * ((ε * y : ℝ) : ℂ))))
      (𝓝[≠] 0) (𝓝 (Complex.I * ((x - y : ℝ) : ℂ))) := by
  have h : ∀ x : ℝ, HasDerivAt (fun ε : ℝ => Complex.exp (Complex.I * ((ε * x : ℝ) : ℂ)))
      (Complex.I * x) 0 := fun x => by
    have h1 : HasDerivAt (fun ε : ℝ => Complex.I * ((ε * x : ℝ) : ℂ)) (Complex.I * x) 0 := by
      have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const x).ofReal_comp.const_mul Complex.I
      simpa using h2
    simpa using h1.cexp
  have h3 := ((h x).sub (h y)).tendsto_slope_zero
  have e : Complex.I * ((x - y : ℝ) : ℂ) = Complex.I * x - Complex.I * y := by push_cast; ring
  rw [e]
  refine h3.congr fun ε => ?_
  simp

/-- **The derivative of Gaussian characters in the mean, under an integral.** -/
theorem lin_lim {α : Type} [MeasurableSpace α] {P : Measure α} {W : α → ℂ} {m m' N g : α → ℝ}
    {G : ℝ → α → ℝ} (hW : Integrable W P) (hm : Measurable m) (hm' : Measurable m')
    (hN : Measurable N) (hG : ∀ ε, AEMeasurable (G ε) P) (hG0 : ∀ ε, ∀ᵐ x ∂P, 0 ≤ G ε x)
    (hGl : ∀ᵐ x ∂P, Tendsto (fun ε => G ε x) (𝓝 0) (𝓝 (g x)))
    (hi : Integrable (fun x => W x * ((m' x - m x : ℝ) : ℂ)) P) :
    Tendsto (fun ε : ℝ => ε⁻¹ • (∫ x, W x * charGaussian (ε * m' x + N x) (G ε x) ∂P -
        ∫ x, W x * charGaussian (ε * m x + N x) (G ε x) ∂P)) (𝓝[≠] 0)
      (𝓝 (∫ x, Complex.I * (W x * ((m' x - m x : ℝ) : ℂ) * charGaussian (N x) (g x)) ∂P)) := by
  have hcm : ∀ (ε : ℝ) (u : α → ℝ), Measurable u →
      AEStronglyMeasurable (fun x => charGaussian (ε * u x + N x) (G ε x)) P := fun ε u hu =>
    (continuous_charGaussian.measurable.comp_aemeasurable
      (((hu.const_mul ε).add hN).aemeasurable.prodMk (hG ε))).aestronglyMeasurable
  have hint : ∀ (ε : ℝ) (u : α → ℝ), Measurable u →
      Integrable (fun x => W x * charGaussian (ε * u x + N x) (G ε x)) P := fun ε u hu =>
    hW.mul_bdd (c := 1) (hcm ε u hu) ((hG0 ε).mono fun x hx => norm_charGaussian_le hx)
  have e : ∀ ε : ℝ, ε⁻¹ • (∫ x, W x * charGaussian (ε * m' x + N x) (G ε x) ∂P -
        ∫ x, W x * charGaussian (ε * m x + N x) (G ε x) ∂P) =
      ∫ x, W x * charGaussian (N x) (G ε x) * (ε⁻¹ • (Complex.exp (Complex.I * ((ε * m' x : ℝ) : ℂ))
        - Complex.exp (Complex.I * ((ε * m x : ℝ) : ℂ)))) ∂P := fun ε => by
    rw [← integral_sub (hint ε _ hm') (hint ε _ hm), ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [charGaussian_shift, charGaussian_shift, mul_smul_comm]
    congr 1; ring
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖W x * ((m' x - m x : ℝ) : ℂ)‖) ?_ ?_ hi.norm ?_
  · refine Eventually.of_forall fun ε => ?_
    have h1 : AEStronglyMeasurable (fun x => charGaussian (N x) (G ε x)) P :=
      (continuous_charGaussian.measurable.comp_aemeasurable
        (hN.aemeasurable.prodMk (hG ε))).aestronglyMeasurable
    refine (hW.aestronglyMeasurable.mul h1).mul (Measurable.aestronglyMeasurable ?_)
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [hG0 ε] with x hx
    rw [norm_mul, norm_mul, norm_mul, norm_smul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 := exp_diff_le (ε * m' x) (ε * m x)
    have h2 : ‖ε⁻¹‖ * ‖Complex.exp (Complex.I * ((ε * m' x : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((ε * m x : ℝ) : ℂ))‖ ≤ ‖((m' x - m x : ℝ) : ℂ)‖ := by
      refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (le_of_eq ?_)
      rw [Real.norm_eq_abs, ← abs_mul, Complex.norm_real, Real.norm_eq_abs]
      congr 1
      have : ε ≠ 0 := hε
      field_simp
    refine (mul_le_mul (norm_charGaussian_le hx) h2 (by positivity) zero_le_one).trans
      (one_mul _).le
  · filter_upwards [hGl] with x hx
    have h1 : Tendsto (fun ε => charGaussian (N x) (G ε x)) (𝓝[≠] 0) (𝓝 (charGaussian (N x) (g x))) :=
      ((continuous_charGaussian.tendsto (N x, g x)).comp
        (tendsto_const_nhds.prodMk_nhds hx)).mono_left nhdsWithin_le_nhds
    have h2 := (h1.const_mul (W x)).mul (slope_exp (m' x) (m x))
    convert h2 using 2
    ring

/-- **The Green form of `ε φ + ξ ψ` as `ε` tends to zero.** -/
theorem green_lim {A : Set ℂ} (hA : Pit A) (φ ψ : TestC) (ξ : ℝ) :
    Tendsto (fun ε : ℝ => greenCov A (ε • φ + ξ • ψ : TestC) (ε • φ + ξ • ψ : TestC)) (𝓝 0)
      (𝓝 (ξ ^ 2 * greenCov A ψ ψ)) := by
  have e : ∀ ε : ℝ, greenCov A (ε • φ + ξ • ψ : TestC) (ε • φ + ξ • ψ : TestC) =
      ‖ε • rz hA.op φ + ξ • rz hA.op ψ‖ ^ 2 := fun ε => by
    refine (gc_self (A := hA.op) hA.anch _).trans ?_
    rw [rz_add hA.anch hA.ne, rz_smul hA.anch hA.ne, rz_smul hA.anch hA.ne]
  have e0 : ξ ^ 2 * greenCov A ψ ψ = ‖(0 : ℝ) • rz hA.op φ + ξ • rz hA.op ψ‖ ^ 2 := by
    rw [zero_smul, zero_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact congrArg (ξ ^ 2 * ·) (gc_self (A := hA.op) hA.anch ψ)
  simp only [e]
  rw [e0]
  exact Continuous.tendsto (by fun_prop :
    Continuous fun ε : ℝ => ‖ε • rz hA.op φ + ξ • rz hA.op ψ‖ ^ 2) 0

variable {V : Window} {p : Seed} {Q : Measure (RayPath × Fld ⊤)}
  {Mh : ℝ → TestC → ℝ × PlaneRay → ℝ} {S₀ T₀ : ℝ}

/-- the Green form off the stopped trace -/
def gr (V : Window) (t : ℝ) (χ : TestC) (s : RayPath) : ℝ := greenCov (outP V t s) χ χ

theorem ae_gr {P : Measure RayPath} (hadm : ∀ᵐ s ∂P, Adm p V (rayDecode s)) (t : ℝ) (χ : TestC) :
    AEMeasurable (gr V t χ) P := by
  obtain ⟨Gr, hGr, hGe⟩ := exists_green p V t χ
  refine ⟨fun s => Gr (recP V t s), hGr.comp (measurable_recP V t), ?_⟩
  filter_upwards [hadm] with s hs
  exact (hGe _ hs).symm

/-- The characters of the flat field as integrals over the law of the ray. -/
theorem char_ray (h : PlaneChar p V Q Mh) (hN : NoiseLaw p V S₀ T₀ (Q.map Prod.fst)) (t : ℝ)
    (χ : TestC) {w : ℝ × PlaneRay → ℂ} (hw : Measurable w) (hb : ∃ C, ∀ y, ‖w y‖ ≤ C)
    (hi : Integrable (fun s => w (recP V t s)) (Q.map Prod.fst)) :
    ∫ y, w (recP V t y.1) * cis (y.2 χ) ∂Q =
      ∫ s, w (recP V t s) * charGaussian (Mh t χ (recP V t s)) (gr V t χ s) ∂(Q.map Prod.fst) := by
  have hr := measurable_recP V t
  have hi' : Integrable (fun y : RayPath × Fld ⊤ => w (recP V t y.1)) Q :=
    (integrable_map_measure (hw.comp hr).aestronglyMeasurable measurable_fst.aemeasurable).1 hi
  rw [h.char t χ w hw hb hi', integral_map measurable_fst.aemeasurable]
  · rfl
  · exact (hw.comp hr).aestronglyMeasurable.mul (continuous_charGaussian.measurable.comp_aemeasurable
      (((h.meas t χ).comp hr).aemeasurable.prodMk (ae_gr hN.adm t χ))).aestronglyMeasurable

/-- **The characters of the flat field, tested at two stopped times.** -/
theorem two_times (h : PlaneChar p V Q Mh) (hN : NoiseLaw p V S₀ T₀ (Q.map Prod.fst)) {a b : ℝ}
    (hab : a ≤ b) (χ : TestC) {w : ℝ × PlaneRay → ℂ} (hw : Measurable w)
    (hb : ∃ C, ∀ y, ‖w y‖ ≤ C) (hi : Integrable (fun s => w (recP V a s)) (Q.map Prod.fst)) :
    ∫ s, w (recP V a s) * charGaussian (Mh a χ (recP V a s)) (gr V a χ s) ∂(Q.map Prod.fst) =
      ∫ s, w (recP V a s) * charGaussian (Mh b χ (recP V b s)) (gr V b χ s) ∂(Q.map Prod.fst) := by
  obtain ⟨C, hC⟩ := hb
  have h1 := char_ray h hN a χ hw ⟨C, hC⟩ hi
  have h2 := char_ray h hN b χ (w := fun r => w (down a r)) (hw.comp (measurable_down a))
    ⟨C, fun r => hC _⟩ (by simpa only [down_rec V hab] using hi)
  simp only [down_rec V hab] at h2
  exact h1.symm.trans h2

theorem measurable_capN (p : Seed) (V : Window) (t : ℝ) :
    Measurable fun s => capN p V t (rayDecode s) :=
  measurable_Nv_at p (measurable_const.min (measurable_Tx V)) measurable_id

/-- An almost sure property of the ray, with a measurable event, holds under the law of the ray. -/
theorem ae_ray {q : RayPath → Prop} (hq : MeasurableSet {s | q s}) (h : ∀ᵐ y ∂Q, q y.1) :
    ∀ᵐ s ∂(Q.map Prod.fst), q s := (ae_map_iff measurable_fst.aemeasurable hq).2 h

/-- The centre test reads the centre value. -/
theorem mean_centre (h : PlaneChar p V Q Mh) (hN : NoiseLaw p V S₀ T₀ (Q.map Prod.fst))
    {ψ : TestC} {κ : ℝ} (hψ : ∀ (V : Window) (e : PlaneRay), Adm p V e → ∀ u ≤ e.exitTime V,
      u ≤ T₀ → N22_1Lev.Reads p ψ κ e u) (t : ℝ) :
    ∀ᵐ s ∂(Q.map Prod.fst), Mh t ψ (recP V t s) = capN p V t (rayDecode s) := by
  refine ae_ray (measurableSet_eq_fun ((h.meas t ψ).comp (measurable_recP V t))
    (measurable_capN p V t)) ?_
  filter_upwards [h.off t ψ, h.adm, ae_exit hN] with y h1 h2 h3
  have h4 := hψ V _ h2 _ (cap_le V t _) ((cap_le V t _).trans h3.2)
  rw [h1 h4.off, h4.mean]
  rfl

theorem mean_lin (h : PlaneChar p V Q Mh) (t a b : ℝ) (φ χ : TestC) :
    ∀ᵐ s ∂(Q.map Prod.fst), Mh t (a • φ + b • χ) (recP V t s) =
      a * Mh t φ (recP V t s) + b * Mh t χ (recP V t s) := by
  have hr := measurable_recP V t
  exact ae_ray (measurableSet_eq_fun ((h.meas t _).comp hr)
    ((((h.meas t φ).comp hr).const_mul a).add (((h.meas t χ).comp hr).const_mul b)))
    (h.lin t a b φ χ)

end IGBlueprint.Lib.N22_1Uni
