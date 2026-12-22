import IGBlueprint.Lib.N22_1FinLocalB
import IGBlueprint.Lib.N22_1FinAC
import IGBlueprint.Lib.N25_2GffLaw

/-!
# Node 22.1: invariance under a Cameron--Martin direction, from characters

Let `W` be the law of the whole-plane field modulo `r` and `b` a bounded function of it. If the
characters weighted by `b` transform under the tests `t Lθ` as those of the field itself, then `b`
is unchanged by the shifts `x ↦ x + s θ` (`shift_invariant`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB

/-! ### Shifts of a field modulo `r` -/

section Shift

variable {V : Window} {r : ℝ} [hV : Fact (points V).Nonempty]

/-- add `g` to a field modulo `r` -/
def slide (g : Fld V) (x : ModField V r) : ModField V r := reduceField r (x.rep + g)

omit hV in
theorem shift_add (g k : Fld V) (c : ℝ) : shift (g + k) c = shift g c + k := by
  unfold shift; abel

theorem slide_reduce (hr : 0 < r) (g k : Fld V) :
    slide g (reduceField r k) = reduceField r (k + g) := by
  unfold slide
  rw [N21_2Fin.reduce_eq_iff]
  have h := N21_2Fin.reduce_rep hr (reduceField r k)
  rw [N21_2Fin.reduce_eq_iff] at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, (congrArg (· + g) hj).trans (shift_add _ _ _).symm⟩

theorem slide_slide (hr : 0 < r) (g k : Fld V) (x : ModField V r) :
    slide g (slide k x) = slide (k + g) x := by
  show slide g (reduceField r _) = _
  rw [slide_reduce hr, add_assoc]; rfl

theorem slide_zero (hr : 0 < r) (x : ModField V r) : slide 0 x = x := by
  unfold slide; rw [add_zero, N21_2Fin.reduce_rep hr]

theorem measurable_slide (hr : 0 < r) (g : Fld V) : Measurable (slide (r := r) g) :=
  (N21_2Fin.measurable_reduce r).comp ((N25_2.measurable_add_fld g).comp
    (N21_2Fin.measurable_rep hr))

theorem cis_add' (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

theorem character_slide (hr : 0 < r) (g : Fld V) (x : ModField V r) {φ : Test V}
    (hφ : resonant r φ) : (slide g x).character φ = cis (g φ) * x.character φ := by
  unfold slide
  rw [N21_2Fin.character_reduce hr hφ]
  show cis (x.rep φ + g φ) = _
  rw [cis_add', mul_comm]; rfl

/-- A bounded function all of whose resonant coefficients vanish is zero. -/
theorem ae_zero_of_characters (hr : 0 < r) (W : Measure (ModField V r)) [IsFiniteMeasure W]
    {f : ModField V r → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (h : ∀ φ : Test V, resonant r φ → ∫ x, x.character φ * f x ∂W = 0) : ∀ᵐ x ∂W, f x = 0 := by
  have hm : MemLp f 2 W := MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  have h0 : hm.toLp f = 0 := chv_total hr W _ fun φ => by
    rw [L2.inner_def, ← h (-φ.1) (resonant_neg φ.2)]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_character hr W φ.2).coeFn_toLp, hm.coeFn_toLp] with x hx hx'
    rw [RCLike.inner_apply]
    show hm.toLp f x * starRingEnd ℂ ((memLp_character hr W φ.2).toLp _ x) = _
    rw [hx, hx', character_neg, mul_comm]
  have h1 := hm.coeFn_toLp
  rw [h0] at h1
  filter_upwards [h1, Lp.coeFn_zero ℂ 2 W] with x hx hx'
  rw [← hx, hx']; rfl

end Shift

/-! ### The direction `θ` -/

variable {r : ℝ} {U : Opens ℂ}

/-- the coordinate of the field in the direction `θ` -/
def dirCoord (θ : zsSub (U : Set ℂ)) (x : WPField r) : ℝ := x.rep (lapT θ)

theorem measurable_dirCoord (hr : 0 < r) (θ : zsSub (U : Set ℂ)) :
    Measurable (dirCoord (r := r) θ) :=
  (measurable_distOn_apply _).comp (N21_2Fin.measurable_rep hr)

theorem character_dir (θ : zsSub (U : Set ℂ)) (t : ℝ) (x : WPField r) :
    x.character (t • lapT θ) = cis (t * dirCoord θ x) := by
  unfold ModField.character dirCoord
  rw [map_smul, smul_eq_mul]

theorem gradEnergy_smul' (t : ℝ) (θ : zsSub (U : Set ℂ)) :
    gradEnergy (t • θ).1 = t ^ 2 * gradEnergy θ.1 := gradEnergy_smul t θ.1

/-- weighted characters transform as those of the field -/
def DirInv (W : Measure (WPField r)) (b : WPField r → ℂ) (θ : zsSub (U : Set ℂ)) : Prop :=
  ∀ (t : ℝ) (χ : TestC), resonant r χ →
    ∫ x, x.character (χ + t • lapT θ) * b x ∂W =
      (Real.exp (-(t ^ 2 * gradEnergy θ.1 / 2) - t * ∫ z, χ z * θ.1 z) : ℂ) *
        ∫ x, x.character χ * b x ∂W

theorem dirInv_one (hr : 0 < r) (θ : zsSub (U : Set ℂ)) :
    DirInv (wpField r) (fun _ => 1) θ := fun t χ hχ => by
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  have h1 := farInv_one hh.1 (isWPField_wpField hr) U (t • θ) χ hχ
  rw [lapT_smul, gradEnergy_smul'] at h1
  refine h1.trans ?_
  congr 3
  rw [← integral_const_mul]
  have : (∫ z, χ z * (t • θ).1 z) = ∫ z, t * (χ z * θ.1 z) :=
    integral_congr_ae (Eventually.of_forall fun z => by
      show χ z * (t * θ.1 z) = _
      ring)
  rw [this]

section Main

variable (hr : 0 < r) (θ : zsSub (U : Set ℂ))
include hr

theorem integrable_exp_dir (a : ℝ) :
    Integrable (fun x => Real.exp (a * dirCoord θ x)) (wpField r) := by
  have hW := (isWPField_wpField hr).1
  have hm := measurable_dirCoord (r := r) hr θ
  have hp : IsProbabilityMeasure ((wpField r).map (dirCoord θ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hE : 0 ≤ gradEnergy θ.1 := gradEnergy_nonneg _
  have hlaw : (wpField r).map (dirCoord θ) = gaussianReal 0 (gradEnergy θ.1).toNNReal := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_gaussianReal, charFun_apply_real, integral_map hm.aemeasurable
      (by fun_prop)]
    have h1 := dirInv_one hr θ t 0 (resonant_of_mass (by
      show ∫ z, (0 : TestC) z = 0; simp))
    simp only [zero_add, mul_one, character_dir] at h1
    have h2 : ∀ x : WPField r, x.character 0 = 1 := fun x => by
      unfold ModField.character cis; rw [map_zero]; simp
    have h3 : (∫ z, (0 : TestC) z * θ.1 z) = 0 := by simp
    rw [h3] at h1
    simp only [h2, integral_const, probReal_univ, one_smul, mul_one, mul_zero,
      sub_zero] at h1
    have e : ∀ x : WPField r, Complex.exp (t * (dirCoord θ x : ℂ) * Complex.I) =
        cis (t * dirCoord θ x) := fun x => by unfold cis; push_cast; rfl
    simp only [e, h1]
    rw [Complex.ofReal_exp]
    congr 1
    rw [Real.coe_toNNReal _ hE]
    push_cast; ring
  have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := (gradEnergy θ.1).toNNReal) a
  rw [← hlaw] at h2
  exact h2.comp_measurable hm

variable {b : WPField r → ℂ} (hb : Measurable b) {C : ℝ} (hC : ∀ x, ‖b x‖ ≤ C)
include hb hC

/-- the real direction -/
theorem dir_exp (h : DirInv (wpField r) b θ) (s : ℝ) {χ : TestC} (hχ : resonant r χ) :
    ∫ x, x.character χ * b x * Real.exp (s * dirCoord θ x) ∂wpField r =
      (∫ x, x.character χ * b x ∂wpField r) *
        Complex.exp (gradEnergy θ.1 / 2 * (s : ℂ) ^ 2 +
          Complex.I * (∫ z, χ z * θ.1 z : ℝ) * s) := by
  have hW := (isWPField_wpField hr).1
  have hcm := N21_2Fin.measurable_character (V := ⊤) hr hχ
  have h1 := exp_of_imag (μ := wpField r) (X := dirCoord θ)
    (f := fun x => x.character χ * b x) (measurable_dirCoord hr θ).aemeasurable
    (integrable_exp_dir hr θ) (hcm.mul hb).aestronglyMeasurable (C := C)
    (Eventually.of_forall fun x => by
      rw [norm_mul, norm_character, one_mul]; exact hC x)
    (c := ∫ x, x.character χ * b x ∂wpField r) (a := gradEnergy θ.1 / 2)
    (b := Complex.I * (∫ z, χ z * θ.1 z : ℝ)) (fun t => ?_) s
  · refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h1
    show _ = _
    push_cast; rfl
  · have h2 := h t χ hχ
    rw [mul_comm] at h2
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h2.trans ?_)
    · show x.character χ * b x * Complex.exp (t * Complex.I * dirCoord θ x) = _
      rw [character_add, character_dir]
      have e : Complex.exp (t * Complex.I * dirCoord θ x) = cis (t * dirCoord θ x) := by
        unfold cis; congr 1; push_cast; ring
      rw [e]; ring
    · congr 1
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring_nf
      rw [Complex.I_sq]; ring

omit hb hC in
theorem lintegral_dir (s : ℝ) : ∫ x, Real.exp (s * dirCoord θ x - s ^ 2 * gradEnergy θ.1 / 2)
    ∂wpField r = 1 := by
  have hW := (isWPField_wpField hr).1
  have h1 := dir_exp hr θ (b := fun _ => 1) measurable_const (C := 1) (fun x => by simp)
    (dirInv_one hr θ) s (χ := 0) (resonant_of_mass (by show ∫ z, (0 : TestC) z = 0; simp))
  have h2 : ∀ x : WPField r, x.character 0 = 1 := fun x => by
    unfold ModField.character cis; rw [map_zero]; simp
  have h3 : (∫ z, (0 : TestC) z * θ.1 z) = 0 := by simp
  rw [h3] at h1
  simp only [h2, mul_one, one_mul, integral_const, probReal_univ, one_smul] at h1
  have h4 : ∫ x, Real.exp (s * dirCoord θ x) ∂wpField r = Real.exp (s ^ 2 * gradEnergy θ.1 / 2) := by
    have e : ∫ x, ((Real.exp (s * dirCoord θ x) : ℝ) : ℂ) ∂wpField r =
      ((∫ x, Real.exp (s * dirCoord θ x) ∂wpField r : ℝ) : ℂ) := integral_ofReal
    rw [e] at h1
    refine Complex.ofReal_injective (h1.trans ?_)
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  simp only [Real.exp_sub]
  rw [integral_div, h4, div_self (Real.exp_pos _).ne']

/-- the tilted law -/
def tiltW (θ : zsSub (U : Set ℂ)) (s : ℝ) : Measure (WPField r) :=
  (wpField r).withDensity fun x =>
    ENNReal.ofReal (Real.exp (s * dirCoord θ x - s ^ 2 * gradEnergy θ.1 / 2))

omit hb hC in
theorem measurable_tilt (s : ℝ) : Measurable fun x : WPField r =>
    Real.exp (s * dirCoord θ x - s ^ 2 * gradEnergy θ.1 / 2) :=
  Real.measurable_exp.comp (((measurable_dirCoord hr θ).const_mul s).sub_const _)

omit hb hC in
theorem tiltW_prob (s : ℝ) : IsFiniteMeasure (tiltW (r := r) θ s) := by
  have hW := (isWPField_wpField hr).1
  refine isFiniteMeasure_withDensity_ofReal ?_
  have h := (integrable_exp_dir hr θ s).mul_const (Real.exp (-(s ^ 2 * gradEnergy θ.1 / 2)))
  refine (h.congr (Eventually.of_forall fun x => ?_)).2
  show _ * _ = _
  rw [← Real.exp_add]; ring_nf

omit hb hC in
theorem integral_tiltW (s : ℝ) {f : WPField r → ℂ} :
    ∫ x, f x ∂tiltW θ s = (∫ x, f x * Real.exp (s * dirCoord θ x) ∂wpField r) *
      Real.exp (-(s ^ 2 * gradEnergy θ.1 / 2)) := by
  have hm := measurable_tilt (r := r) hr θ s
  have e : tiltW (r := r) θ s = (wpField r).withDensity fun x =>
      ((Real.exp (s * dirCoord θ x - s ^ 2 * gradEnergy θ.1 / 2)).toNNReal : ℝ≥0∞) := rfl
  rw [e, integral_withDensity_eq_integral_smul hm.real_toNNReal, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (Real.exp _).toNNReal • f x = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, Complex.real_smul, sub_eq_add_neg,
    Real.exp_add]
  push_cast; ring

/-- `s θ` as a distribution -/
def dirFld (V : Window) (θ : zsSub (U : Set ℂ)) (s : ℝ) : Fld V := s • regular V θ.1

omit hb hC hr in
theorem dirFld_apply {V : Window} (θ : zsSub (U : Set ℂ)) (s : ℝ) (φ : Test V) :
    dirFld V θ s φ = s * ∫ z, φ z * θ.1 z := by
  show s * regular V θ.1 φ = _
  rw [N25_2.regular_apply (θ.2.1.continuous.locallyIntegrable.locallyIntegrableOn _)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

theorem char_tilt (h : DirInv (wpField r) b θ) (s : ℝ) {χ : TestC} (hχ : resonant r χ) :
    ∫ x, x.character χ * b x ∂tiltW θ s =
      cis (dirFld ⊤ θ s χ) * ∫ x, x.character χ * b x ∂wpField r := by
  rw [integral_tiltW hr, dir_exp hr θ hb hC h s hχ, dirFld_apply, Complex.ofReal_exp, mul_assoc,
    ← Complex.exp_add, mul_comm]
  congr 1
  unfold cis
  congr 1
  push_cast; ring

omit hb hC in
/-- **Cameron--Martin for the field modulo `r`.** -/
theorem map_slide (s : ℝ) : (wpField r).map (slide (dirFld ⊤ θ s)) = tiltW θ s := by
  have hW := (isWPField_wpField hr).1
  have := tiltW_prob (r := r) hr θ s
  have hS := measurable_slide (V := ⊤) hr (dirFld ⊤ θ s)
  refine N21_2Fin.finite_law hr fun χ hχ => ?_
  have h1 := char_tilt hr θ (b := fun _ => 1) measurable_const (C := 1) (fun x => by simp)
    (dirInv_one hr θ) s hχ
  simp only [mul_one] at h1
  rw [h1, integral_map hS.aemeasurable
    (N21_2Fin.measurable_character hr hχ).aestronglyMeasurable, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => character_slide hr _ x hχ)

omit hb hC in
theorem ac_tiltW (s : ℝ) : wpField r ≪ tiltW θ s := by
  refine withDensity_absolutelyContinuous' (measurable_tilt hr θ s).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => ?_)
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- **Invariance under the shifts by `s θ`.** -/
theorem shift_invariant (h : DirInv (wpField r) b θ) (s : ℝ) :
    ∀ᵐ x ∂wpField r, b (slide (dirFld ⊤ θ s) x) = b x := by
  have hW := (isWPField_wpField hr).1
  have hfin := tiltW_prob (r := r) hr θ (-s)
  have hS := measurable_slide (V := ⊤) hr (dirFld ⊤ θ s)
  have hS' := measurable_slide (V := ⊤) hr (dirFld ⊤ θ (-s))
  have hinv : ∀ x : WPField r, slide (dirFld ⊤ θ s) (slide (dirFld ⊤ θ (-s)) x) = x := fun x => by
    rw [slide_slide hr]
    have : dirFld ⊤ θ (-s) + dirFld ⊤ θ s = 0 := by
      unfold dirFld; rw [← add_smul, neg_add_cancel, zero_smul]
    rw [this, slide_zero hr]
  have hbS : Measurable fun x => b (slide (dirFld ⊤ θ s) x) := hb.comp hS
  have h0 := ae_zero_of_characters hr (tiltW θ (-s))
    (f := fun x => b (slide (dirFld ⊤ θ s) x) - b x) (hbS.sub hb) (C := C + C)
    (fun x => (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))) fun χ hχ => ?_
  · filter_upwards [(ac_tiltW hr θ (-s)).ae_le h0] with x hx
    exact sub_eq_zero.1 hx
  · have hcm := N21_2Fin.measurable_character (V := ⊤) hr hχ
    have hi : ∀ g : WPField r → ℂ, Measurable g → (∀ x, ‖g x‖ ≤ C) →
        Integrable (fun x => x.character χ * g x) (tiltW θ (-s)) := fun g hg hgC =>
      Integrable.of_bound (hcm.mul hg).aestronglyMeasurable C (Eventually.of_forall fun x => by
        rw [norm_mul, norm_character, one_mul]; exact hgC x)
    simp only [mul_sub]
    rw [integral_sub (hi _ hbS fun x => hC _) (hi _ hb hC), char_tilt hr θ hb hC h (-s) hχ,
      ← map_slide hr, integral_map hS'.aemeasurable (f := fun x : WPField r => x.character χ *
        b (slide (dirFld ⊤ θ s) x)) (hcm.mul hbS).aestronglyMeasurable, sub_eq_zero, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (slide _ x).character χ * b (slide _ (slide _ x)) = _
    rw [character_slide hr _ x hχ, hinv, mul_assoc]

end Main

end IGBlueprint.Lib.N22_1Fin
