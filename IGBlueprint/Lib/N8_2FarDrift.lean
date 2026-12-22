import IGBlueprint.Lib.N6_1Theta
import IGBlueprint.Lib.N8_2Up

/-!
# Node 8.2, C1: the removal drift of a far left mark (TiltData 10T.2 in the 6.1 form)

* `drift_thDrift_eq_of_energy` is Lib `N6_1Theta.drift_thDrift_eq` with its one use of the box
  comparison (the energy bound `N6_1Word.energy_le`) turned into an explicit premise. It was
  generated from the verified Lib proof; only the energy constant changes (`e` with energy bound
  `e * q` in place of `4 K massTot² δ² / q`).
* `msum_append_single`, `wdrift_sub_farLeft`: the drift difference of a far left mark is
  `-(c (g - limg g x)⁻¹)`;
* `farLeft_energy_le`: with gap at least `d > 0` on `(0, t]`, the energy is at most `t (c / d)²`.
  With `t ≤ R²/2` and `d = -7R - x_n` (`N8_2FarGap.driver_time_of_hull`, `limg_le_start`) this is
  the energy `e_n * q` of TiltData, and `e_n → 0` as `x_n → -∞`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2FarDrift

open IGBlueprint InteractingSLE InteractingSLE.Girsanov MartChar MartChar.RealFlow
open IGBlueprint.Lib.N6_1

section Drift

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {X : Ω → Drive} {q : ℝ} {w v : Word}

/-- **The cut drift is the raw drift** while the raw energy stays below the cut. -/
theorem drift_thDrift_eq_of_energy (hq : 0 < q) {e : ℝ} (he : 0 ≤ e)
    (hXc : ∀ ω, Continuous (X ω).W) {ω : Ω} {a : Stage}
    (ha : a.toDrive = X ω) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hen : ∫⁻ s in Ioc (0 : ℝ) t,
      ENNReal.ofReal ((wdrift w a.realDriver s - wdrift v a.realDriver s) ^ 2) ≤
        ENNReal.ofReal (e * q)) :
    drift (thDrift q w v X e) t ω = ∫ s in (0 : ℝ)..t, thetaRaw q w v a.realDriver s := by
  have hr : a.realDriver = (X ω).realDriver := by
    show a.toDrive.realDriver = _; rw [ha]
  have hlife : a.life = (X ω).life := by
    show a.toDrive.life = _; rw [ha]
  have hae := ae_gridLim_eq (q := q) (w := w) (v := v) hXc ω (hlife ▸ ht)
  rw [← hr] at hae
  -- the energy before `t` is at most `e`
  have hE : eAcc (gridLim (thInt q w v X)) t ω ≤ ENNReal.ofReal e := by
    unfold eAcc
    rw [setLIntegral_congr_fun_ae measurableSet_Ioc (hae.mono fun u hu hu' => by rw [hu hu'])]
    have e1 : ∀ u, ENNReal.ofReal (thetaRaw q w v a.realDriver u ^ 2) =
        ENNReal.ofReal ((wdrift w a.realDriver u - wdrift v a.realDriver u) ^ 2) *
          (ENNReal.ofReal q)⁻¹ := fun u => by
      rw [thetaRaw, div_pow, Real.sq_sqrt hq.le, ENNReal.ofReal_div_of_pos hq, div_eq_mul_inv]
    simp only [e1]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hq).ne')]
    calc _ ≤ ENNReal.ofReal (e * q) * (ENNReal.ofReal q)⁻¹ :=
          mul_le_mul_left hen _
      _ = ENNReal.ofReal e := by
          rw [ENNReal.ofReal_mul he, mul_assoc,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top, mul_one]
  unfold drift
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le t.coe_nonneg]
  filter_upwards [hae] with u hu hut
  have hle : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hut.2
  rw [thDrift, eCut_eq (mem_univ ω) hE hle, hu hut]

end Drift

/-! ### The far left mark -/

/-- Appending one mark to a list of marks adds its term. -/
theorem msum_append_single (l : Marks) (x c : ℝ) (f : ℝ → ℝ) :
    msum (l ++ [(x, c)]) f = msum l f + c * f x := by
  unfold msum
  rw [N8_2Wall.sum_get (l ++ [(x, c)]) (fun p => p.2 * f p.1),
    N8_2Wall.sum_get l (fun p => p.2 * f p.1)]
  simp

/-- **The drift difference of a far left mark.** -/
theorem wdrift_sub_farLeft (w : Word) (x c : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    wdrift w g s - wdrift (N8_2Up.farLeft w x c) g s = -(c * (g s - limg g x s)⁻¹) := by
  have e : wdrift (N8_2Up.farLeft w x c) g s =
      msum (w.left ++ [(x, c)]) (fun y => (g s - limg g y s)⁻¹) +
        msum w.right (fun y => gapInv g y s) := rfl
  rw [e, msum_append_single]
  simp only [wdrift]
  ring

/-- **The energy of the far drift**, with the far image at distance at least `d` from the driver. -/
theorem farLeft_energy_le (w : Word) {g : ℝ → ℝ} {x c : ℝ} {t : ℝ≥0} {d : ℝ} (hd : 0 < d)
    (hgap : ∀ s ∈ Ioc (0 : ℝ) t, d ≤ g s - limg g x s) :
    ∫⁻ s in Ioc (0 : ℝ) t,
        ENNReal.ofReal ((wdrift w g s - wdrift (N8_2Up.farLeft w x c) g s) ^ 2) ≤
      ENNReal.ofReal (t * (c / d) ^ 2) := by
  calc ∫⁻ s in Ioc (0 : ℝ) t,
        ENNReal.ofReal ((wdrift w g s - wdrift (N8_2Up.farLeft w x c) g s) ^ 2)
      ≤ ∫⁻ _ in Ioc (0 : ℝ) t, ENNReal.ofReal ((c / d) ^ 2) := by
        refine setLIntegral_mono measurable_const fun s hs => ENNReal.ofReal_le_ofReal ?_
        rw [wdrift_sub_farLeft, neg_sq, mul_pow, div_pow, inv_pow, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (pow_pos hd 2) (pow_le_pow_left₀ hd.le (hgap s hs) 2)) (sq_nonneg c)
    _ = ENNReal.ofReal (t * (c / d) ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        exact (mul_comm _ _).trans (ENNReal.ofReal_mul (NNReal.coe_nonneg t)).symm

end IGBlueprint.Lib.N8_2FarDrift
