import IGBlueprint.Lib.N30_2FinDefs
import IGBlueprint.Lib.N25_4FinGood
import IGBlueprint.Lib.N22_1UniCG
import IGBlueprint.Lib.N22_1FinCGB
import IGBlueprint.Lib.N26_2L
import IGBlueprint.Lib.N30_2SplitConditional

/-!
# Node 30.2, step C1: moments of the conditional mean in the plane

`Pl G P r h M A` bundles the hypotheses of `PlaneMean`. On a test of mass zero the mean is the conditional
expectation of the field (`Pl.condExp`); its second and exponential moments are bounded by the covariance of the
plane field (`Pl.sq`, `Pl.expo`). `nf T` is `T` with the constant fixed by the unit test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N30_2FinC1
open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  LQGMetric.MarkovExt LQGMetric.MarkovGerm

/-! ### Normalization -/

theorem top_ne : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩

/-- The part of mass zero of a test. -/
def ctr (φ : TestC) : TestC0 :=
  ⟨φ - mass φ • unitTest ⊤, by
    show ∫ z, (φ z - mass φ * unitTest ⊤ z) = 0
    rw [integral_sub (integrable_testC φ) ((integrable_testC (unitTest ⊤)).const_mul _), integral_const_mul]
    have h : ∫ z, unitTest ⊤ z = 1 := N25_2Pin.mass_unitTest top_ne
    rw [h, mul_one]; exact sub_self (mass φ)⟩

theorem ctr_val (φ : TestC) : (ctr φ).1 = φ - mass φ • unitTest ⊤ := rfl

/-- The representative which vanishes on the unit test. -/
def nf (T : PlaneField) : PlaneField := shift T (-T (unitTest ⊤))

theorem nf_apply (T : PlaneField) (φ : TestC) : nf T φ = T (ctr φ).1 := by
  rw [ctr_val, map_sub, map_smul, smul_eq_mul]
  unfold nf
  rw [N25_2Pin.shift_apply]; ring

theorem pin_apply0 {r : ℝ} (hr : 0 < r) (T : PlaneField) (χ : TestC0) : (Gauge.turns r).pin T χ.1 = T χ.1 := by
  have h : mass χ.1 = 0 := χ.2
  rw [N25_2Pin.pin_turns top_ne hr]; unfold N25_2Pin.canon
  rw [N25_2Pin.shift_apply, h, mul_zero, add_zero]

theorem rv_le_pr {W : Opens ℂ} (hW : ZBAdmissible W) (χ : TestC0) : ‖rv W χ.1‖ ≤ ‖pr χ‖ := by
  have h3 : ‖rv W χ.1‖ * ‖rv W χ.1‖ ≤ ‖pr χ‖ * ‖rv W χ.1‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, ← inner_pr_of_mem hW χ (rv_mem _ _)]; exact real_inner_le_norm _ _
  rcases (norm_nonneg (rv W χ.1)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h3 h0

theorem green_le {W : Window} (hW : ZBAdmissible W) (χ : TestC0) :
    greenCov (points W) χ.1 χ.1 ≤ planeCov χ.1 χ.1 := by
  have h := norm_rv_sq hW χ.1
  rw [planeCov_eq_norm]
  show greenCov (W : Set ℂ) χ.1 χ.1 ≤ _
  rw [← h]
  exact pow_le_pow_left₀ (norm_nonneg _) (rv_le_pr hW χ) 2

theorem planeCov_nonneg (χ : TestC0) : 0 ≤ planeCov χ.1 χ.1 := by
  rw [planeCov_eq_norm]; positivity

/-! ### The hypotheses -/

/-- The hypotheses of `PlaneMean`. -/
structure Pl {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (h M : Ω → PlaneField) (A : Ω → Window) : Prop where
  hr : 0 < r
  hG : G ≤ mΩ
  hh : HasLawOn P h (Background.plane r).law
  hA : ∀ᵐ x ∂P, ZBAdmissible (A x)
  hs : SplitMean (.plane r) P G h A M

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {r : ℝ} {h M : Ω → PlaneField} {A : Ω → Window}

omit [IsProbabilityMeasure P] in
theorem Pl.char (H : Pl G P r h M A) : PlaneChar r P (H.hh.1.mk h) :=
  planeChar_of_law H.hr H.hh.1.measurable_mk ((Measure.map_congr H.hh.1.ae_eq_mk).symm.trans H.hh.2)

theorem Pl.gauss (H : Pl G P r h M A) (χ : TestC0) :
    HasGaussianLaw (fun x => H.hh.1.mk h x χ.1) P ∧ ∫ x, H.hh.1.mk h x χ.1 ∂P = 0 ∧
      Var[fun x => H.hh.1.mk h x χ.1; P] = planeCov χ.1 χ.1 := by
  have hm : Measurable fun x => H.hh.1.mk h x χ.1 := (measurable_distOn_apply χ.1).comp H.hh.1.measurable_mk
  have hl := plane_map H.hh.1.measurable_mk H.char χ
  have h0 : HasLaw (fun x => H.hh.1.mk h x χ.1) (gaussianReal 0 ((‖pr χ‖ ^ 2).toNNReal)) P := ⟨hm.aemeasurable, hl⟩
  refine ⟨h0.hasGaussianLaw, ?_, ?_⟩
  · rw [h0.integral_eq, integral_id_gaussianReal]
  · rw [h0.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _), planeCov_eq_norm]

omit [IsProbabilityMeasure P] in
theorem Pl.dif (H : Pl G P r h M A) : AEMeasurable (fun x => h x - M x) P := by
  refine ⟨fun x => H.hh.1.mk h x - H.hs.2.1.mk M x, InteractingSLE.Sobolev.measurable_distOn_iff.2 fun φ => ?_, ?_⟩
  · exact ((measurable_distOn_apply φ).comp H.hh.1.measurable_mk).sub
      ((measurable_distOn_apply φ).comp H.hs.2.1.measurable_mk)
  · filter_upwards [H.hh.1.ae_eq_mk, H.hs.2.1.ae_eq_mk] with x h1 h2
    rw [← h1]; exact congrArg (h x - ·) h2

theorem Pl.cg (H : Pl G P r h M A) (χ : TestC0) :
    CG P G (fun x => h x χ.1 - M x χ.1) fun x => greenCov (points (A x)) χ.1 χ.1 :=
  N25_4Fin.cg_local H.hG (X := fun x => h x - M x) H.dif H.hA H.hs.2.2.2.2 χ.1

/-- **On tests of mass zero the mean is the conditional expectation.** -/
theorem Pl.condExp (H : Pl G P r h M A) (χ : TestC0) :
    MeasureTheory.condExp G P (fun x => H.hh.1.mk h x χ.1 + 0) =ᵐ[P] fun x => M x χ.1 := by
  have hG := H.hG
  have hcg := H.cg χ
  set Y : Ω → ℝ := fun x => h x χ.1 - M x χ.1 with hY
  have hYm : AEMeasurable Y P := hcg.meas
  have hc : ∀ t : ℝ, MeasureTheory.condExp G P (fun x => Complex.exp (Complex.I * ((t * hYm.mk Y x : ℝ) : ℂ))) =ᵐ[P]
      fun x => ((Real.exp (-(1 / 2) * (t ^ 2 * greenCov (points (A x)) χ.1 χ.1)) : ℝ) : ℂ) := fun t => by
    have e : (fun x => Complex.exp (Complex.I * ((t * hYm.mk Y x : ℝ) : ℂ))) =ᵐ[P] fun x => cis (t * Y x) := by
      filter_upwards [hYm.ae_eq_mk] with x hx
      rw [← hx]; unfold cis; rw [mul_comm]
    refine (condExp_congr_ae (m := G) e).trans ((hcg.condExp hG t).trans (ae_of_all _ fun x => ?_))
    show ((Real.exp _ : ℝ) : ℂ) = ((Real.exp _ : ℝ) : ℂ)
    congr 2; ring
  have hv : ∀ᵐ x ∂P, 0 ≤ greenCov (points (A x)) χ.1 χ.1 ∧ greenCov (points (A x)) χ.1 χ.1 ≤ planeCov χ.1 χ.1 := by
    filter_upwards [hcg.nn, H.hA] with x h1 h2 using ⟨h1, green_le h2 χ⟩
  obtain ⟨hi, h0⟩ := InteractingSLE.Sec6.condExp_eq_zero_of_condCharFun hG hYm.measurable_mk hv hc
  have hYi : Integrable Y P := hi.congr hYm.ae_eq_mk.symm
  have hY0 : MeasureTheory.condExp G P Y =ᵐ[P] 0 := (condExp_congr_ae (m := G) hYm.ae_eq_mk).trans h0
  have hX : Integrable (fun x => H.hh.1.mk h x χ.1) P := ((H.gauss χ).1.memLp_two).integrable one_le_two
  have hsum : (fun x => H.hh.1.mk h x χ.1 + 0) =ᵐ[P] (fun x => M x χ.1) + Y := by
    filter_upwards [H.hh.1.ae_eq_mk] with x hx
    rw [Pi.add_apply, ← hx, add_zero]; simp only [hY]; ring
  have hMi : Integrable (fun x => M x χ.1) P := by
    refine (hX.sub hYi).congr ?_
    filter_upwards [H.hh.1.ae_eq_mk] with x hx
    rw [Pi.sub_apply, ← hx]; simp only [hY]; ring
  have hknown : ∀ q : ℚ, Known P G {x | M x χ.1 < (q : ℝ)} := fun q => by
    have hB : MeasurableSet {T : PlaneField | T χ.1 < (q : ℝ)} :=
      measurableSet_lt (measurable_distOn_apply χ.1) measurable_const
    have hK := H.hs.2.2.1.2 _ hB
    have e : ((Background.plane r).gauge.pin ∘ M) ⁻¹' {T : PlaneField | T χ.1 < (q : ℝ)} = {x | M x χ.1 < (q : ℝ)} := by
      ext x
      show (Gauge.turns r).pin (M x) χ.1 < _ ↔ _
      rw [pin_apply0 H.hr]; rfl
    exact e ▸ hK
  obtain ⟨g, hgm, hge⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hknown
  have hMs : AEStronglyMeasurable[G] (fun x => M x χ.1) P :=
    hgm.stronglyMeasurable.aestronglyMeasurable.congr hge.symm
  refine (condExp_congr_ae (m := G) hsum).trans ?_
  filter_upwards [condExp_add hMi hYi G, condExp_of_aestronglyMeasurable' hG hMs hMi, hY0] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero]

/-- **Exponential moments of the mean.** -/
theorem Pl.expo (H : Pl G P r h M A) (φ : TestC) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp |t * nf (M x) φ|) ∂P ≤
      2 * ENNReal.ofReal (Real.exp (t ^ 2 * planeCov (ctr φ).1 (ctr φ).1 / 2)) := by
  obtain ⟨h1, h2, h3⟩ := H.gauss (ctr φ)
  have h4 := N26_2.lintegral_exp_abs_condExp_le H.hG h1 h2 0 t (H.condExp (ctr φ))
  rw [h3, mul_zero, abs_zero, zero_add] at h4
  simp_rw [nf_apply]; exact h4

/-- **Second moments of the mean.** -/
theorem Pl.sq (H : Pl G P r h M A) (φ : TestC) :
    ∫⁻ x, ENNReal.ofReal (nf (M x) φ ^ 2) ∂P ≤ ENNReal.ofReal (4 * planeCov (ctr φ).1 (ctr φ).1) := by
  set χ := ctr φ
  obtain ⟨h1, h2, h3⟩ := H.gauss χ
  have hV := planeCov_nonneg χ
  have hYm := (H.cg χ).meas
  have hX : ∫⁻ x, ENNReal.ofReal (h x χ.1 ^ 2) ∂P = ENNReal.ofReal (planeCov χ.1 χ.1) := by
    rw [lintegral_congr_ae (g := fun x => ENNReal.ofReal (H.hh.1.mk h x χ.1 ^ 2))
      (H.hh.1.ae_eq_mk.mono fun x hx => by simp only [hx]),
      ← ofReal_integral_eq_lintegral_ofReal h1.memLp_two.integrable_sq (ae_of_all _ fun x => sq_nonneg _),
      ← h3, variance_of_integral_eq_zero h1.aemeasurable h2]
  have hB := N22_1Uni.cg_bdd H.hG (H.cg χ) (H.hA.mono fun x hx => green_le hx χ)
  have hm : AEMeasurable (fun x => ENNReal.ofReal (h x χ.1 ^ 2)) P :=
    (((measurable_distOn_apply χ.1).comp_aemeasurable H.hh.1).pow_const 2).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal (nf (M x) φ ^ 2) ∂P
      ≤ ∫⁻ x, (2 * ENNReal.ofReal (h x χ.1 ^ 2) + 2 * ENNReal.ofReal ((h x χ.1 - M x χ.1) ^ 2)) ∂P := by
        refine lintegral_mono fun x => ?_
        have h5 := N22_1Uni.sq_split (M x χ.1) (h x χ.1)
        rw [show (M x χ.1 - h x χ.1) ^ 2 = (h x χ.1 - M x χ.1) ^ 2 by ring] at h5
        simpa only [nf_apply] using h5
    _ = 2 * ∫⁻ x, ENNReal.ofReal (h x χ.1 ^ 2) ∂P + 2 * ∫⁻ x, ENNReal.ofReal ((h x χ.1 - M x χ.1) ^ 2) ∂P := by
        rw [lintegral_add_left' (hm.const_mul 2), lintegral_const_mul'' _ hm,
          lintegral_const_mul'' _ ((hYm.pow_const 2).ennreal_ofReal)]
    _ ≤ 2 * ENNReal.ofReal (planeCov χ.1 χ.1) + 2 * ENNReal.ofReal (planeCov χ.1 χ.1) := by
        rw [hX]; gcongr
    _ = ENNReal.ofReal (4 * planeCov χ.1 χ.1) := by
        rw [ENNReal.ofReal_mul (by norm_num), ← add_mul]; norm_num

end IGBlueprint.Lib.N30_2FinC1
