import IGBlueprint.Lib.ExtMillerWuGood

/-!
# Miller–Wu, interior dimension: optional sampling for the one- and two-point functions

`sample_one`, `sample_two`: along the reverse SLE flow, the one-point function `rsTest` and the
two-point function `twoF` decrease in mean between stopping times. `rsTest_val`, `twoF_val` give
their values as products of powers.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
open IGBlueprint.Lib.ExtBeffara
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- The exponent `g = κ r² / 2`. -/
def gg (κ r : ℝ) : ℝ := κ * r ^ 2 / 2

theorem gg_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (r : ℝ) : 0 ≤ gg κ r := by unfold gg; positivity

theorem rsZeta_sub (κ r : ℝ) : rsZeta κ r - 2 * r = -gg κ r := by simp only [rsZeta, gg]; ring

/-- `x ^ (2r)` from the square. -/
theorem sq_rpow {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ 2) ^ r = x ^ (2 * r) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; norm_num

theorem rsTest_val (κ r : ℝ) (Z : ℂ) (L : ℝ) : rsTest κ r (Z, L) =
    Real.exp (rsLam κ r * L) * Z.im ^ (-gg κ r) * ‖Z‖ ^ (2 * r) := by
  rw [rsTest_eq_genTest, genTest, ← normSq_re_im, sq_rpow (norm_nonneg _), rsZeta_sub]

theorem twoF_val (κ r : ℝ) {Z Z' : ℂ} (hY : 0 < Z.im) (hV : 0 < Z'.im) (hne : Z ≠ Z') (L L' : ℝ) :
    twoF κ r ((Z, L), (Z', L')) = rsTest κ r (Z, L) * rsTest κ r (Z', L') *
      (‖Z' - Z‖ ^ (-(2 * gg κ r)) * ‖Z' - (starRingEnd ℂ) Z‖ ^ (-(2 * gg κ r))) := by
  have n1 : 0 < ‖Z‖ := hY.trans_le (Complex.im_le_norm _)
  have n2 : 0 < ‖Z'‖ := hV.trans_le (Complex.im_le_norm _)
  have n3 : 0 < ‖Z' - Z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have e4 : (Z'.re - Z.re) ^ 2 + (Z'.im + Z.im) ^ 2 = ‖Z' - (starRingEnd ℂ) Z‖ ^ 2 := by
    rw [normSq_re_im]; simp
  have e3 : (Z'.re - Z.re) ^ 2 + (Z'.im - Z.im) ^ 2 = ‖Z' - Z‖ ^ 2 := by rw [normSq_re_im]; simp
  have n4 : 0 < ‖Z' - (starRingEnd ℂ) Z‖ := by
    have : 0 < ‖Z' - (starRingEnd ℂ) Z‖ ^ 2 := by rw [← e4]; positivity
    by_contra h
    have h0 : ‖Z' - (starRingEnd ℂ) Z‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0] at this; norm_num at this
  rw [rsTest_val, rsTest_val, twoF, twoL]
  simp only [e3, e4, ← normSq_re_im]
  rw [Real.rpow_def_of_pos hY, Real.rpow_def_of_pos hV, Real.rpow_def_of_pos n1,
    Real.rpow_def_of_pos n2, Real.rpow_def_of_pos n3, Real.rpow_def_of_pos n4]
  simp only [← Real.exp_add, Real.log_pow, gg]
  congr 1
  push_cast
  ring

section prob

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {κ : ℝ}

/-- A Brownian motion with good paths. -/
structure Gb (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Prop where
  bm : IsPreBrownianReal B P
  c : ∀ ω, Continuous (B · ω)
  m : ∀ t, Measurable (B t)
  z : ∀ ω, B 0 ω = 0

/-- The past of the Brownian motion. -/
def Gb.fl (h : Gb P B) : Filtration ℝ≥0 mΩ := NonSwallow.bmFilt h.m

theorem Gb.dc (h : Gb P B) (κ : ℝ) (ω : Ω) : Continuous (drive κ B ω) :=
  NonSwallow.continuous_drive_ns h.c κ ω

theorem Gb.d0 (h : Gb P B) (κ : ℝ) (ω : Ω) : drive κ B ω 0 = 0 := drive_zero (h.z ω)

theorem Gb.dyn_one (h : Gb P B) (κ : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Dyn P h.fl B (rsDrift z.im) (z, 0) (rsNoise κ) (rsProc κ B z) where
  bm := h.bm
  Bc := h.c
  ad := NonSwallow.bmFilt_adapted h.m
  past := NonSwallow.bmFilt_le_past h.m
  lip := ⟨_, lipschitz_rsDrift hz⟩
  bdd := ⟨_, norm_rsDrift_le hz⟩
  eq := rsProc_integralEq h.c κ hz

/-- The state of two points. -/
def twoProc (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (z w : ℂ) (t : ℝ≥0) (ω : Ω) : St :=
  (rsProc κ B z t ω, rsProc κ B w t ω)

theorem Gb.dyn_two (h : Gb P B) (κ : ℝ) {z w : ℂ} (hz : 0 < z.im) (hw : w.im = z.im) :
    Dyn P h.fl B (twoDrift z.im) ((z, 0), (w, 0)) (twoNoise κ) (twoProc κ B z w) where
  bm := h.bm
  Bc := h.c
  ad := NonSwallow.bmFilt_adapted h.m
  past := NonSwallow.bmFilt_le_past h.m
  lip := ⟨_, ((lipschitz_rsDrift hz).comp LipschitzWith.prod_fst).prodMk
    ((lipschitz_rsDrift hz).comp LipschitzWith.prod_snd)⟩
  bdd := ⟨2 / z.im + 2 / z.im ^ 2, fun x => norm_prod_le_iff.2
    ⟨norm_rsDrift_le hz x.1, norm_rsDrift_le hz x.2⟩⟩
  eq := fun ω t => by
    have hz' : 0 < w.im := hw ▸ hz
    have e1 := rsProc_integralEq h.c κ hz ω t
    have e2 := rsProc_integralEq h.c κ hz' ω t
    rw [hw] at e2
    have d1 := h.dyn_one κ hz
    have d2 := h.dyn_one κ hz'
    have c1 : Continuous fun r : ℝ => rsDrift z.im (rsProc κ B z r.toNNReal ω) :=
      (lipschitz_rsDrift hz).continuous.comp ((d1.cont ω).comp continuous_real_toNNReal)
    have c2 : Continuous fun r : ℝ => rsDrift z.im (rsProc κ B w r.toNNReal ω) :=
      (lipschitz_rsDrift hz).continuous.comp ((d2.cont ω).comp continuous_real_toNNReal)
    have e3 : ∫ r in (0 : ℝ)..t, twoDrift z.im (twoProc κ B z w r.toNNReal ω) =
        (∫ r in (0 : ℝ)..t, rsDrift z.im (rsProc κ B z r.toNNReal ω),
          ∫ r in (0 : ℝ)..t, rsDrift z.im (rsProc κ B w r.toNNReal ω)) := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg,
        intervalIntegral.integral_of_le t.coe_nonneg]
      exact integral_pair (c1.integrableOn_Ioc) (c2.integrableOn_Ioc)
    rw [e3]
    refine Prod.ext ?_ ?_
    · exact e1
    · exact e2

theorem Gb.one_zero (h : Gb P B) (κ : ℝ) {z : ℂ} (hz : z ∈ H) (ω : Ω) : rsProc κ B z 0 ω = (z, 0) := by
  simp [rsProc, revMap_zero' (h.dc κ ω) (h.d0 κ ω) hz]

theorem measurable_rsTest (κ r : ℝ) : Measurable (rsTest κ r) := by unfold rsTest; fun_prop

theorem measurable_twoF (κ r : ℝ) : Measurable (twoF κ r) := by unfold twoF twoL; fun_prop

variable {N : ℝ≥0} {σ τ : Ω → ℝ≥0}

/-- **Optional sampling for the one-point function.** -/
theorem Gb.sample_one (h : Gb P B) (hκ : 0 ≤ κ) (r : ℝ) {z : ℂ} (hz : 0 < z.im)
    (hσ : IsStoppingTime h.fl fun ω => (σ ω : WithTop ℝ≥0))
    (hτ : IsStoppingTime h.fl fun ω => (τ ω : WithTop ℝ≥0)) (hστ : ∀ ω, σ ω ≤ τ ω)
    (hτN : ∀ ω, τ ω ≤ N) {ζ : Ω → ℝ≥0∞} (hζ : Measurable[hσ.measurableSpace] ζ) :
    ∫⁻ ω, ζ ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z (τ ω) ω)) ∂P ≤
      ∫⁻ ω, ζ ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z (σ ω) ω)) ∂P := by
  have him : ∀ ω (t : ℝ≥0), z.im ≤ (rsProc κ B z t ω).1.im := fun ω t =>
    im_le_im_revMap _ (h.dc κ ω) z hz t.coe_nonneg
  exact (h.dyn_one κ hz).super_mul (K := {x : ℂ × ℝ | z.im ≤ x.1.im}) (h.one_zero κ hz) isOpen_rsDom
    (isClosed_le continuous_const (Complex.continuous_im.comp continuous_fst))
    (fun x hx => hz.trans_le hx) (contDiffOn_rsTest κ r) (fun ω t _ => him ω t) hσ hτ hστ hτN
    (fun ω t _ _ => genTest_nonneg _ _ _ (hz.trans_le (him ω t)))
    (fun ω t _ _ => (dynkinGen_rsTest hκ r (hz.trans_le (him ω t)) (him ω t)).le)
    (measurable_rsTest κ r) hζ

/-- **Optional sampling for the two-point function.** -/
theorem Gb.sample_two (h : Gb P B) (hκ : 0 ≤ κ) (r : ℝ) {z w : ℂ} (hz : 0 < z.im) (hw : w.im = z.im)
    (hne : z ≠ w) (hσ : IsStoppingTime h.fl fun ω => (σ ω : WithTop ℝ≥0))
    (hτ : IsStoppingTime h.fl fun ω => (τ ω : WithTop ℝ≥0)) (hστ : ∀ ω, σ ω ≤ τ ω)
    (hτN : ∀ ω, τ ω ≤ N) {ζ : Ω → ℝ≥0∞} (hζ : Measurable[hσ.measurableSpace] ζ) :
    ∫⁻ ω, ζ ω * ENNReal.ofReal (twoF κ r (twoProc κ B z w (τ ω) ω)) ∂P ≤
      ∫⁻ ω, ζ ω * ENNReal.ofReal (twoF κ r (twoProc κ B z w (σ ω) ω)) ∂P := by
  have hz' : 0 < w.im := hw ▸ hz
  have him : ∀ ω (t : ℝ≥0), z.im ≤ (rsProc κ B z t ω).1.im := fun ω t =>
    im_le_im_revMap _ (h.dc κ ω) z hz t.coe_nonneg
  have him' : ∀ ω (t : ℝ≥0), z.im ≤ (rsProc κ B w t ω).1.im := fun ω t =>
    hw ▸ im_le_im_revMap _ (h.dc κ ω) w hz' t.coe_nonneg
  set d := ‖w - z‖ * Real.exp (-(2 / z.im ^ 2 * N)) with hd
  have hd0 : 0 < d := mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hne.symm)) (Real.exp_pos _)
  have hdist : ∀ ω (t : ℝ≥0), t ≤ N →
      d ≤ ‖(rsProc κ B w t ω).1 - (rsProc κ B z t ω).1‖ := by
    intro ω t ht
    show d ≤ ddl (drive κ B ω) z w t
    rw [dl_eq (h.dc κ ω) hz hz' t.coe_nonneg, hd]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h1 : ‖∫ q in (0 : ℝ)..t, (2 : ℂ) / (revMap (drive κ B ω) q w * revMap (drive κ B ω) q z)‖ ≤
        2 / z.im ^ 2 * N := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / z.im ^ 2) fun s hs => ?_).trans ?_
      · rw [uIoc_of_le t.coe_nonneg] at hs
        have a1 : z.im ≤ ‖revMap (drive κ B ω) s z‖ :=
          (im_le_im_revMap _ (h.dc κ ω) z hz hs.1.le).trans (Complex.im_le_norm _)
        have a2 : z.im ≤ ‖revMap (drive κ B ω) s w‖ :=
          (hw ▸ im_le_im_revMap _ (h.dc κ ω) w hz' hs.1.le).trans (Complex.im_le_norm _)
        rw [norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        rw [sq]; exact mul_le_mul a2 a1 hz.le (hz.le.trans a2)
      · rw [sub_zero, abs_of_nonneg t.coe_nonneg]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
    exact this
  have hmem : ∀ ω (t : ℝ≥0), t ≤ N → twoProc κ B z w t ω ∈ twoDom := fun ω t ht =>
    ⟨hz.trans_le (him ω t), hz.trans_le (him' ω t), fun he => by
      have := hdist ω t ht
      have he' : (rsProc κ B z t ω).1 = (rsProc κ B w t ω).1 := he
      rw [he', sub_self, norm_zero] at this
      linarith⟩
  refine (h.dyn_two κ hz hw).super_mul
    (K := {x : St | z.im ≤ x.1.1.im ∧ z.im ≤ x.2.1.im ∧ d ≤ ‖x.2.1 - x.1.1‖})
    (fun ω => Prod.ext (h.one_zero κ hz ω) (h.one_zero κ hz' ω)) isOpen_twoDom ?_ ?_
    (contDiffOn_twoF κ r) (fun ω t ht => ⟨him ω t, him' ω t, hdist ω t ht⟩) hσ hτ hστ hτN
    (fun ω t _ _ => (Real.exp_pos _).le)
    (fun ω t _ ht => (dynkinGen_twoF hκ r (hmem ω t (ht.le.trans (hτN ω))) (him ω t) (him' ω t)).le)
    (measurable_twoF κ r) hζ
  · exact (isClosed_le continuous_const (Complex.continuous_im.comp (continuous_fst.comp continuous_fst))).inter
      ((isClosed_le continuous_const (Complex.continuous_im.comp (continuous_fst.comp continuous_snd))).inter
        (isClosed_le continuous_const ((continuous_fst.comp continuous_snd).sub
          (continuous_fst.comp continuous_fst)).norm))
  · rintro x ⟨h1, h2, h3⟩
    refine ⟨hz.trans_le h1, hz.trans_le h2, fun he => ?_⟩
    rw [he, sub_self, norm_zero] at h3
    linarith

end prob

end IGBlueprint.Lib.ExtMillerWu
