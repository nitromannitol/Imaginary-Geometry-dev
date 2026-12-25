import MoT.S04L3E

/-!
# L3, part G: the law `Lev.bridgeLaw`

Its integrals in the form of part E, its total mass, and its symmetry under reversal and sign.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open QuantumZipper.Williams (occVar)

namespace MoT.S04L3

open MoT.Lev MoT.S04L1

theorem density_eq {v d : ℝ} (hv : 0 < v) (hd : 0 < d) (t : ℝ≥0) :
    ENNReal.ofReal (d / √(2 * π * v * t) * Real.exp (-d ^ 2 * t / (2 * v))) = ENNReal.ofReal d * (dens v d t 0 : ℝ≥0∞) := by
  show _ = ENNReal.ofReal d * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul hd.le, QuantumZipper.Williams.gaussianPDFReal_occVar_eq _ _ (NNReal.coe_nonneg t), Real.sq_sqrt hv.le,
    div_eq_mul_inv, mul_assoc d, ← mul_assoc (2 * π) v]
  have h : -(0 - d * (t : ℝ)) ^ 2 / (2 * (v * t)) = -d ^ 2 * t / (2 * v) := by
    rcases eq_or_ne (t : ℝ) 0 with h | h
    · simp [h]
    · field_simp
      ring
  rw [h]

theorem measurable_brr0 (v : ℝ) : Measurable fun q : ℝ≥0 × HalfPath => brr v q.1 0 q.2 :=
  (measurable_brr v).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

theorem lintegral_bridgeLaw {v d : ℝ} (hv : 0 < v) (hd : 0 < d) {Φ : ℝ≥0 × HalfPath → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, Φ q ∂bridgeLaw v d = ENNReal.ofReal d * brg v d Φ := by
  have hdm : Measurable fun t => (dens v d t 0 : ℝ≥0∞) := ((measurable_dens v d).comp measurable_prodMk_right).coe_nnreal_ennreal
  have hm : Measurable fun q : ℝ≥0 × HalfPath => (q.1, brr v q.1 0 q.2) := measurable_fst.prodMk (measurable_brr0 v)
  have hΦm : Measurable fun q : ℝ≥0 × HalfPath => Φ (q.1, brr v q.1 0 q.2) := hΦ.comp hm
  have e : (fun q : ℝ≥0 × HalfPath => (q.1, toC fun u => √v * (q.2 (min u q.1) - (min u q.1 : ℝ≥0) / q.1 * q.2 q.1))) =
      fun q => (q.1, brr v q.1 0 q.2) := by
    funext q
    refine Prod.ext rfl ?_
    ext u
    dsimp only
    rw [toC_apply (by fun_prop)]
    simp [brr]
  have hin : Measurable fun t => ∫⁻ w, Φ (t, brr v t 0 w) ∂Lev.wiener := hΦm.lintegral_prod_right'
  rw [bridgeLaw, e, lintegral_map hΦ hm, lintegral_prod _ hΦm.aemeasurable]
  simp only [density_eq hv hd]
  rw [lintegral_withDensity_eq_lintegral_mul _ (hdm.const_mul _) hin, brg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply, mul_assoc]

theorem isProbabilityMeasure_bridgeLaw {v d : ℝ} (hv : 0 < v) (hd : 0 < d) : IsProbabilityMeasure (bridgeLaw v d) := by
  constructor
  rw [← lintegral_one, lintegral_bridgeLaw hv hd measurable_const, brg_one hv hd, ← ENNReal.ofReal_mul hd.le,
    mul_one_div_cancel hd.ne', ENNReal.ofReal_one]

/-! ## Reversal -/

/-- The Brownian path read backwards from the time `t`, with the sign which makes it start in the same way. -/
def rv (t : ℝ≥0) (w : HalfPath) : HalfPath := ⟨fun u => w (max u t) - w (t - min u t), by fun_prop⟩

theorem measurable_rv (t : ℝ≥0) : Measurable (rv t) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (measurable_eval _).sub (measurable_eval _)

theorem map_rv (t : ℝ≥0) : Lev.wiener.map (rv t) = Lev.wiener := by
  refine ext_of_preBrownian ?_ isPreBrownianReal_wiener
  have hB : IsBrownianReal (fun t (w : HalfPath) => w t) Lev.wiener := ⟨isPreBrownianReal_wiener, ae_of_all _ fun w => w.continuous⟩
  have h := (QuantumZipper.Thm14FromThm13.isBrownianReal_revBM hB t).toIsPreBrownianReal.neg
  refine ⟨fun I => ⟨(measurable_pi_iff.2 fun i => measurable_eval _).aemeasurable, ?_⟩⟩
  have hr : Measurable fun b : HalfPath => I.restrict fun t => b t := measurable_pi_iff.2 fun i => measurable_eval _
  rw [← (h.hasLaw I).map_eq, Measure.map_map hr (measurable_rv t)]
  congr 1
  funext w
  ext u
  simp [rv, QuantumZipper.Thm14FromThm13.revBM]

/-- A path of the duration `t` read backwards, with the other sign. -/
def flip (q : ℝ≥0 × HalfPath) : ℝ≥0 × HalfPath := (q.1, ⟨fun u => -q.2 (q.1 - u), by fun_prop⟩)

theorem measurable_flip : Measurable flip := by
  refine measurable_fst.prodMk (ContinuousMap.measurable_iff_eval.2 fun u => ?_)
  exact (show Continuous fun q : ℝ≥0 × HalfPath => -q.2 (q.1 - u) by fun_prop).measurable

theorem flip_brr (v : ℝ) {t : ℝ≥0} (ht : 0 < t) {w : HalfPath} (h0 : w 0 = 0) :
    flip (t, brr v t 0 w) = (t, brr v t 0 (rv t w)) := by
  refine Prod.ext rfl ?_
  ext u
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : t - u = t - min u t := by
    rcases le_total u t with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, tsub_eq_zero_of_le h, tsub_self]
  have h1 : ((t - min u t : ℝ≥0) : ℝ) = t - (min u t : ℝ≥0) := NNReal.coe_sub (min_le_right u t)
  simp only [flip, brr, rv, ContinuousMap.coe_mk, e, min_eq_left (tsub_le_self : t - min u t ≤ t), min_eq_left (min_le_right u t),
    max_eq_right (min_le_right u t), max_self, min_self, tsub_self, h0, h1]
  field_simp
  ring

theorem map_flip {v d : ℝ} (hv : 0 < v) (hd : 0 < d) : (bridgeLaw v d).map flip = bridgeLaw v d := by
  refine Measure.ext_of_lintegral _ fun Φ hΦ => ?_
  have hc : Measurable fun q => Φ (flip q) := hΦ.comp measurable_flip
  rw [lintegral_map hΦ measurable_flip, lintegral_bridgeLaw hv hd hc, lintegral_bridgeLaw hv hd hΦ, brg, brg]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_leb_pos] with t ht
  congr 1
  have hm : Measurable fun w => Φ (t, brr v t 0 w) := hΦ.comp (measurable_prodMk_left.comp ((measurable_brr0 v).comp measurable_prodMk_left))
  calc ∫⁻ w, Φ (flip (t, brr v t 0 w)) ∂Lev.wiener = ∫⁻ w, Φ (t, brr v t 0 (rv t w)) ∂Lev.wiener := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_wiener_zero] with w hw
        rw [flip_brr v ht hw]
    _ = ∫⁻ w, Φ (t, brr v t 0 w) ∂(Lev.wiener.map (rv t)) := (lintegral_map hm (measurable_rv t)).symm
    _ = _ := by rw [map_rv]

end MoT.S04L3
