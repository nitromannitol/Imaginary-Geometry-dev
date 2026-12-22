import IGBlueprint.Lib.N22_1LevCenter
import IGBlueprint.Lib.N22_1FinCharDef
import IGBlueprint.Lib.N22_1FinRelift

/-!
# Node 22.1, uniqueness: the character of the centre test at a stopped time

The record at the time `a` is a function of the record at a later time `b` (`stopR_recP`), and the
stopped centre value is a function of the record (`centerRead_recP`). Under `PlaneChar` the
characters of the centre test at a stopped time are Gaussian, with the stopped centre value as mean
and the variance `κ - y.1` (`char_center`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Lev

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin

variable {V : Window} {p : Seed}

/-! ### Functions of the record -/

/-- the record at the time `a` read from a later record -/
def stopR (a : ℝ) (y : ℝ × PlaneRay) : ℝ × PlaneRay :=
  (min a y.1, (N20_0.planeContinuous y.2).absolute (min a y.1))

open scoped Classical in
theorem measurable_stopR (a : ℝ) : Measurable (stopR a) := by
  have hτ : Measurable fun y : ℝ × PlaneRay => min a y.1 := measurable_const.min measurable_fst
  have hR : Measurable fun y : ℝ × PlaneRay => N20_0.planeContinuous y.2 :=
    N20_0.measurable_planeContinuous.comp measurable_snd
  have hc : ∀ y : ℝ × PlaneRay, N20_0.planeContinuous y.2 ∈ N20_0.planeCont := fun y =>
    N20_0.planeContinuous_cont _
  have hev := fun u : ℝ => N20_0.measurable_planeEval hR hc (hτ.min (measurable_const (a := u)))
  have hm : ∀ y : ℝ × PlaneRay, Continuous (min (min a y.1)) := fun y =>
    continuous_const.min continuous_id
  refine hτ.prodMk (measurable_planeRay_of (fun u => (hev u).1) (fun u => (hev u).2.1)
    (fun u => (hev u).2.2) ?_ ?_)
  · have : (fun y : ℝ × PlaneRay =>
        decide (Continuous ((N20_0.planeContinuous y.2).absolute (min a y.1)).U ∧
          Continuous ((N20_0.planeContinuous y.2).absolute (min a y.1)).η)) = fun _ => true :=
      funext fun y => decide_eq_true ⟨(hc y).1.1.comp (hm y), (hc y).1.2.comp (hm y)⟩
    rw [this]; exact measurable_const
  · have : (fun y : ℝ × PlaneRay =>
        decide (Continuous ((N20_0.planeContinuous y.2).absolute (min a y.1)).X)) = fun _ => true :=
      funext fun y => decide_eq_true ((hc y).2.comp (hm y))
    rw [this]; exact measurable_const

theorem planeContinuous_absolute (s : RayPath) (t : ℝ) :
    N20_0.planeContinuous ((rayDecode s).absolute t) = (rayDecode s).absolute t := by
  have := good_absolute (rayDecode_good s) t
  unfold N20_0.planeContinuous
  exact ite_eq_left ⟨⟨this.1, this.2.1⟩, this.2.2⟩

/-- **The record at an earlier time is a function of the record.** -/
theorem stopR_recP {a b : ℝ} (hab : a ≤ b) (s : RayPath) : stopR a (recP V b s) = recP V a s := by
  have h1 : min a (cap V b (rayDecode s)) = cap V a (rayDecode s) := by
    unfold cap; rw [← min_assoc, min_eq_left hab]
  have h2 : cap V a (rayDecode s) ≤ cap V b (rayDecode s) := min_le_min_right _ hab
  unfold stopR recP capRec
  simp only
  rw [planeContinuous_absolute, h1, absolute_absolute _ h2]

/-- **The stopped centre value is a function of the record.** -/
theorem centerRead_recP (t : ℝ) (s : RayPath) :
    centerRead p (recP V t s) = capN p V t (rayDecode s) := by
  unfold centerRead recP capRec capN
  simp only
  rw [planeContinuous_absolute, centerValue_eq]
  simp only [PlaneRay.absolute, Function.comp_apply, min_self]

theorem measurable_centerAt (p : Seed) (t : ℝ) :
    Measurable fun s : RayPath => centerValue (rayDecode s) p t := by
  have hU : Measurable fun s : RayPath => (rayDecode s).U t :=
    (measurable_rayU t).comp measurable_rayDecode
  have hX : Measurable fun s : RayPath => (rayDecode s).X t :=
    (measurable_rayX t).comp measurable_rayDecode
  simp only [centerValue_eq]
  exact (((measurable_const.add (hU.const_mul _)).add (hX.const_mul _)).add_const _).sub_const _

/-! ### The character of the centre test -/

/-- the character of the centre test at the time of the record -/
def cg (p : Seed) (κ ξ : ℝ) (y : ℝ × PlaneRay) : ℂ :=
  charGaussian (ξ * centerRead p y) (ξ ^ 2 * (κ - y.1))

theorem measurable_cg (p : Seed) (κ ξ : ℝ) : Measurable (cg p κ ξ) := by
  have h1 := measurable_centerRead p
  have h2 : Measurable fun y : ℝ × PlaneRay => y.1 := measurable_fst
  unfold cg charGaussian
  fun_prop

/-- the centre test is read at all stopped times -/
def ReadsAll (p : Seed) (V : Window) (ψ : TestC) (κ : ℝ) : Prop :=
  ∀ e : PlaneRay, Adm p V e → ∀ u ≤ e.exitTime V, Reads p ψ κ e u

variable {Q : Measure (RayPath × Fld ⊤)} {Mh : ℝ → TestC → ℝ × PlaneRay → ℝ} {ψ : TestC} {κ : ℝ}

/-- **The character of the centre test at a stopped time.** -/
theorem char_center (hQ : PlaneChar p V Q Mh) (hψ : ReadsAll p V ψ κ) (t ξ : ℝ)
    {w : ℝ × PlaneRay → ℂ} (hw : Measurable w) (hC : ∃ C, ∀ y, ‖w y‖ ≤ C)
    (hi : Integrable (fun y => w (recP V t y.1)) Q) :
    ∫ y, w (recP V t y.1) * cis (ξ * y.2 ψ) ∂Q =
      ∫ y, w (recP V t y.1) * cg p κ ξ (recP V t y.1) ∂Q := by
  have h1 := hQ.char t (ξ • ψ) w hw hC hi
  have e1 : ∀ y : RayPath × Fld ⊤, y.2 (ξ • ψ) = ξ * y.2 ψ := fun y => by
    rw [map_smul, smul_eq_mul]
  simp only [e1] at h1
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [hQ.adm, hQ.off t (ξ • ψ)] with y ha ho
  have hr := hψ _ ha _ (cap_le V t (rayDecode y.1))
  have hsub : tsupport (ξ • ψ : TestC) ⊆ outP V t y.1 :=
    (closure_mono (Function.support_const_smul_subset ξ (ψ : ℂ → ℝ))).trans hr.off
  have hm : ∫ z, (rayDecode y.1).mean p (cap V t (rayDecode y.1)) z * (ξ • ψ : TestC) z =
      ξ * centerRead p (recP V t y.1) := by
    rw [centerRead_recP]
    unfold capN
    rw [← hr.mean, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show _ * (ξ * ψ z) = _
    ring
  have hv : greenCov (outP V t y.1) (ξ • ψ : TestC) (ξ • ψ : TestC) =
      ξ ^ 2 * (κ - (recP V t y.1).1) :=
    (gc_smul' (ha.pit (cap_le V t _)) ξ ψ).trans (congrArg (ξ ^ 2 * ·) hr.var)
  show _ * charGaussian _ _ = _ * charGaussian _ _
  rw [ho hsub, hm, hv]

/-! ### The Brownian exponentials -/

/-- the inverse character, with the time cut below -/
def cgInv (p : Seed) (κ ξ m : ℝ) (y : ℝ × PlaneRay) : ℂ :=
  Complex.exp (-(Complex.I * (ξ * centerRead p y : ℝ)) + (ξ ^ 2 * (κ - max m y.1) : ℝ) / 2)

theorem measurable_cgInv (p : Seed) (κ ξ m : ℝ) : Measurable (cgInv p κ ξ m) := by
  have h1 := measurable_centerRead p
  have h2 : Measurable fun y : ℝ × PlaneRay => y.1 := measurable_fst
  unfold cgInv
  fun_prop

theorem norm_cgInv_le (p : Seed) (κ ξ m : ℝ) (y : ℝ × PlaneRay) :
    ‖cgInv p κ ξ m y‖ ≤ Real.exp (ξ ^ 2 * (κ - m) / 2) := by
  unfold cgInv
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have h1 : (-(Complex.I * ((ξ * centerRead p y : ℝ) : ℂ)) +
      ((ξ ^ 2 * (κ - max m y.1) : ℝ) : ℂ) / 2).re = ξ ^ 2 * (κ - max m y.1) / 2 := by
    rw [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_re]
    ring
  rw [h1]
  have h2 := le_max_left m y.1
  have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_left h2 κ) (sq_nonneg ξ)
  linarith

theorem measurable_capExp (p : Seed) (V : Window) (ξ a b : ℝ) :
    Measurable fun s : RayPath => capExp p V ξ a b (rayDecode s) := by
  have hN : ∀ t, Measurable fun s : RayPath => capN p V t (rayDecode s) := fun t => by
    have h := (measurable_centerRead p).comp (measurable_recP V t)
    rwa [show centerRead p ∘ recP V t = fun s => capN p V t (rayDecode s) from
      funext fun s => centerRead_recP t s] at h
  have hc : ∀ t, Measurable fun s : RayPath => cap V t (rayDecode s) := fun t =>
    measurable_fst.comp (measurable_recP V t)
  have h1 := hN a
  have h2 := hN b
  have h3 := hc a
  have h4 := hc b
  unfold capExp
  fun_prop

/-- **The stopped increments of the centre value have Brownian exponentials.** -/
theorem noise_center (hQ : PlaneChar p V Q Mh) (hψ : ReadsAll p V ψ κ) {S₀ : ℝ}
    (hS : ∀ᵐ y ∂Q, S₀ ≤ (rayDecode y.1).exitTime V) {a b : ℝ} (hab : a ≤ b) (ξ : ℝ)
    {w : ℝ × PlaneRay → ℂ} (hw : Measurable w) (hC : ∃ C, ∀ y, ‖w y‖ ≤ C)
    (hi : Integrable (fun y => w (recP V a y.1)) Q) :
    ∫ y, w (recP V a y.1) * capExp p V ξ a b (rayDecode y.1) ∂Q = ∫ y, w (recP V a y.1) ∂Q := by
  obtain ⟨C, hC⟩ := hC
  set m := min a S₀ with hm
  set W : ℝ × PlaneRay → ℂ := fun y => w y * cgInv p κ ξ m y with hW
  have hWm : Measurable W := hw.mul (measurable_cgInv p κ ξ m)
  have hWC : ∀ y, ‖W y‖ ≤ C * Real.exp (ξ ^ 2 * (κ - m) / 2) := fun y => by
    rw [hW, norm_mul]
    exact mul_le_mul (hC y) (norm_cgInv_le _ _ _ _ _) (norm_nonneg _) ((norm_nonneg _).trans (hC y))
  have hWi : Integrable (fun y => W (recP V a y.1)) Q :=
    hi.mul_bdd (c := Real.exp (ξ ^ 2 * (κ - m) / 2))
      (((measurable_cgInv p κ ξ m).comp ((measurable_recP V a).comp measurable_fst)).aestronglyMeasurable)
      (Eventually.of_forall fun y => norm_cgInv_le _ _ _ _ _)
  have hmax : ∀ᵐ y ∂Q, max m (recP V a y.1).1 = (recP V a y.1).1 := hS.mono fun y hy =>
    max_eq_right (min_le_min_left a hy)
  -- the character at the time `a`
  have h1 := char_center hQ hψ a ξ hWm ⟨_, hWC⟩ hWi
  have e1 : ∫ y, W (recP V a y.1) * cg p κ ξ (recP V a y.1) ∂Q = ∫ y, w (recP V a y.1) ∂Q := by
    refine integral_congr_ae ?_
    filter_upwards [hmax] with y hy
    simp only [hW, cgInv, cg, charGaussian, hy]
    rw [mul_assoc, ← Complex.exp_add]
    have : -(Complex.I * ((ξ * centerRead p (recP V a y.1) : ℝ) : ℂ)) +
        ((ξ ^ 2 * (κ - (recP V a y.1).1) : ℝ) : ℂ) / 2 +
        (Complex.I * ((ξ * centerRead p (recP V a y.1) : ℝ) : ℂ) -
          ((ξ ^ 2 * (κ - (recP V a y.1).1) : ℝ) : ℂ) / 2) = 0 := by ring
    rw [this, Complex.exp_zero, mul_one]
  -- the character at the time `b`
  have hst : ∀ y : RayPath × Fld ⊤, (W ∘ stopR a) (recP V b y.1) = W (recP V a y.1) := fun y => by
    rw [Function.comp_apply, stopR_recP hab]
  have h2 := char_center hQ hψ b ξ (w := W ∘ stopR a) (hWm.comp (measurable_stopR a))
    ⟨_, fun y => hWC _⟩ (by simp only [hst]; exact hWi)
  simp only [hst] at h2
  rw [← e1, ← h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [hmax] with y hy
  simp only [hW, cgInv, cg, charGaussian, hy]
  rw [mul_assoc, ← Complex.exp_add]
  unfold capExp
  rw [centerRead_recP, centerRead_recP]
  congr 2
  show _ = -(Complex.I * ((ξ * capN p V a (rayDecode y.1) : ℝ) : ℂ)) +
        ((ξ ^ 2 * (κ - cap V a (rayDecode y.1)) : ℝ) : ℂ) / 2 +
        (Complex.I * ((ξ * capN p V b (rayDecode y.1) : ℝ) : ℂ) -
          ((ξ ^ 2 * (κ - cap V b (rayDecode y.1)) : ℝ) : ℂ) / 2)
  push_cast
  ring

end IGBlueprint.Lib.N22_1Lev
