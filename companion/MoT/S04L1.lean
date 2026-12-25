import MoT.S04L1L

/-!
# Node L1: the motion `R^{v,d}` (text §4.1, 06-levels lines 10 to 57)

The statement is cut into the theorems below, for all `v > 0`, `d ≥ 0` (the last for `d > 0`), and nothing is left out:
(a) `markov`, `fdd`; (b) `continuous_condPosFrom`; (c) `ae_tendsto_atTop`, `ae_pos`; (d) `map_after_lastZero`.
`Lev.condPosLaw v d` is the law of `R^{v,d}` from zero, `condPosFrom v d x` the law started at `x ≥ 0`; they agree at `x = 0`
(`condPosFrom_zero`), and `condPos` of `SrfRad` has this law (`map_condPos`).

Differences from the plan. (b) is joint continuity in the drift and the starting point, which is more. (c) holds for every starting point. (a) holds for every real drift.
In (a), `qKer` is the entrance density at `x = 0` and the transition density at `x > 0`; `qChain` is the product along the times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L1

/-- The two Wiener measures of the project agree. -/
theorem wiener_eq : MoT.wiener = Lev.wiener := wiener_eq'

/-- The process `condPos` of `SrfRad` has the law `Lev.condPosLaw`. -/
theorem map_condPos (v d : ℝ) :
    (Measure.pi fun _ : Fin 3 => MoT.wiener).map (fun b => (⟨condPos v d b, continuous_condPos v d b⟩ : HalfPath)) =
      Lev.condPosLaw v d := by
  have he : MeasurePreserving (fun b : Fin 3 → HalfPath => (b 0, b 1, b 2)) (Measure.pi fun _ : Fin 3 => Lev.wiener) W3 :=
    ((MeasurePreserving.id Lev.wiener).prod (measurePreserving_finTwoArrow Lev.wiener)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => Lev.wiener) 0)
  have hf : Measurable fun w : HalfPath × HalfPath × HalfPath =>
      Lev.toC fun t => √((√v * w.1 t + d * t) ^ 2 + v * w.2.1 t ^ 2 + v * w.2.2 t ^ 2) := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have h : (fun w : HalfPath × HalfPath × HalfPath =>
        (Lev.toC fun t => √((√v * w.1 t + d * t) ^ 2 + v * w.2.1 t ^ 2 + v * w.2.2 t ^ 2)) t) =
        fun w => √((√v * w.1 t + d * t) ^ 2 + v * w.2.1 t ^ 2 + v * w.2.2 t ^ 2) :=
      funext fun w => toC_apply (by fun_prop) t
    have h1 : Measurable fun w : HalfPath × HalfPath × HalfPath => w.1 t := (measurable_eval t).comp measurable_fst
    have h2 : Measurable fun w : HalfPath × HalfPath × HalfPath => w.2.1 t := (measurable_eval t).comp measurable_snd.fst
    have h3 : Measurable fun w : HalfPath × HalfPath × HalfPath => w.2.2 t := (measurable_eval t).comp measurable_snd.snd
    rw [h]
    fun_prop
  unfold Lev.condPosLaw
  rw [wiener_eq, show Lev.wiener.prod (Lev.wiener.prod Lev.wiener) = W3 from rfl, ← he.map_eq, Measure.map_map hf he.measurable]
  congr 1
  funext b
  ext t
  exact (toC_apply (f := condPos v d b) (continuous_condPos v d b) t).symm

/-- Started at zero, the motion `condPosFrom` is `R^{v,d}`. -/
theorem condPosFrom_zero {v : ℝ} (hv : 0 ≤ v) (d : ℝ) : condPosFrom v d 0 = Lev.condPosLaw v d := by
  have hd : dirLaw v d 0 univ = 1 := by
    have h := lintegral_dirLaw v d 0 (K := fun _ => 1) measurable_const
    have hs := shc_pos (d * 0 / v)
    have hpi := Real.pi_pos
    simp only [lintegral_const, one_mul, mul_one] at h
    rw [h, dirInt_axis, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hp : Measurable (pth v d 0) := (measurable_pth v d).comp measurable_prodMk_left
  have e1 : (fun q : (ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => pth v d ((0 : ℝ) • dir q.1) q.2) = pth v d 0 ∘ Prod.snd := by
    funext q; simp
  have e2 : Lev.condPosLaw v d = W3.map (pth v d 0) := by
    unfold Lev.condPosLaw
    congr 1
    funext w
    ext t
    rw [toC_apply (by fun_prop)]
    simp only [pth, nrm, ContinuousMap.coe_mk, Prod.fst_zero, Prod.snd_zero, zero_add, mul_pow, Real.sq_sqrt hv]
  rw [condPosFrom_eq, e1, ← Measure.map_map hp measurable_snd, Measure.map_snd_prod, hd, one_smul, e2]

theorem isProbabilityMeasure_condPosFrom (v d x : ℝ) : IsProbabilityMeasure (condPosFrom v d x) :=
  isProbabilityMeasure' v d x

/-- `condPosFrom` as a point of the space of probability measures with the weak topology. -/
def condPosPM (v d x : ℝ) : ProbabilityMeasure HalfPath := ⟨condPosFrom v d x, isProbabilityMeasure_condPosFrom v d x⟩

/-- The motion started at `x` starts at `x`. -/
theorem ae_condPosFrom_zero (v d : ℝ) {x : ℝ} (hx : 0 ≤ x) : ∀ᵐ w ∂condPosFrom v d x, w 0 = x :=
  ae_zero' v d hx

/-- **L1(a)** in the form of the Markov property: at the time `t > 0` the motion started at `x ≥ 0` has the density `q_t(x,·)` on
`(0,∞)`, and given the value `y` it goes on as the motion started at `y`. -/
theorem markov {v d : ℝ} (hv : 0 < v) {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t)
    {Φ : ℝ × HalfPath → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w, Φ (w t, shiftPath t w) ∂condPosFrom v d x =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (qKer v d t x y) * ∫⁻ w, Φ (y, w) ∂condPosFrom v d y := markov' hv hx ht hΦ

/-- **L1(a)**, the finite-dimensional laws: entrance density `(2/v) u_t(y) s(y)` (or, from `x > 0`, the transition density) and transition
densities `p_t^d(x,y) s(y)/s(x)`. -/
theorem fdd {v d : ℝ} (hv : 0 < v) {x : ℝ} (hx : 0 ≤ x) {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : StrictMono t) (ht0 : 0 < t 0) :
    (condPosFrom v d x).map (fun w i => w (t i)) =
      (volume.restrict {y : Fin (n + 1) → ℝ | ∀ i, 0 < y i}).withDensity fun y => ENNReal.ofReal (qChain v d x t y) :=
  fdd' hv hx ht ht0

/-- **L1(c)**, first part: the motion tends to infinity. -/
theorem ae_tendsto_atTop {v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ w ∂condPosFrom v d x, Tendsto (fun t => w t) atTop atTop := ae_tendsto_atTop' hv hd hx

/-- **L1(c)**, second part: the motion is positive at all positive times. -/
theorem ae_pos {v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ w ∂condPosFrom v d x, ∀ t : ℝ≥0, 0 < t → 0 < w t := ae_pos' hv hd hx

/-- **L1(d)**: for `d > 0` the motion `√v B + d t` after its last zero has the law `R^{v,d}`. -/
theorem map_after_lastZero {v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    (Lev.driftLaw v d 0).map (fun w : HalfPath => shiftPath (Lev.lastVisit w 0) w) = Lev.condPosLaw v d := by
  rw [map_after_lastZero' hv hd, condPosFrom_zero hv.le]

end MoT.S04L1
