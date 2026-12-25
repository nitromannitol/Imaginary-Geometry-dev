import MoT.S04L3D

/-!
# L3, part E: the side of the past

`dens` is the density of `X_t` at `y`; near `y = 0` the path up to `t` is the bridge. Result: `tendsto_past`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real BoundedContinuousFunction
open QuantumZipper.Williams (occVar occConst occWeight)

namespace MoT.S04L3

open MoT.Lev MoT.S04L1

/-- The density of `√v B_t + d t`. -/
def dens (v d : ℝ) (t : ℝ≥0) (y : ℝ) : ℝ≥0 := (gaussianPDFReal (d * t) (occVar (√v) t) y).toNNReal

theorem measurable_dens (v d : ℝ) : Measurable fun p : ℝ≥0 × ℝ => dens v d p.1 p.2 := by
  have h1 : Measurable fun p : ℝ≥0 × ℝ => (p.1 : ℝ) := measurable_coe_nnreal_real.comp measurable_fst
  have h2 : Measurable fun p : ℝ≥0 × ℝ => d * (p.1 : ℝ) := h1.const_mul d
  have h3 : Measurable fun p : ℝ≥0 × ℝ => occVar (√v) (p.1 : ℝ) := (measurable_real_toNNReal.comp h1).const_mul _
  have h4 := measurable_uncurry_gaussianPDFReal.comp (h2.prodMk (h3.prodMk measurable_snd))
  exact measurable_real_toNNReal.comp h4

theorem ae_leb_pos : ∀ᵐ t ∂leb, 0 < t := by
  have h : leb {0} = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    calc leb {0} ≤ leb (Ico 0 ε) := measure_mono (singleton_subset_iff.2 ⟨le_rfl, hε⟩)
      _ = 0 + ε := by rw [leb_Ico, tsub_zero, zero_add]
  rw [ae_iff]
  convert h using 2
  ext t; simp

/-- The integral of `Φ` for the bridge of length `t`, against the density at zero. -/
def brg (v d : ℝ) (Φ : ℝ≥0 × HalfPath → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t, (dens v d t 0 : ℝ≥0∞) * ∫⁻ w, Φ (t, brr v t 0 w) ∂Lev.wiener ∂leb

section

attribute [local irreducible] dens tent cut brr

/-- The integrand of the past, in the variables time, level divided by `ε`, Brownian path. -/
def pastFun (v d : ℝ) (Φ : ℝ≥0 × HalfPath →ᵇ ℝ≥0) (ε : ℝ) (q : ℝ≥0 × ℝ × HalfPath) : ℝ≥0 :=
  tent q.2.1 * (dens v d q.1 (ε * q.2.1) * (cut (ε * q.1) * Φ (q.1, brr v q.1 (ε * q.2.1) q.2.2)))

theorem measurable_pastFun (v d : ℝ) (Φ : ℝ≥0 × HalfPath →ᵇ ℝ≥0) (ε : ℝ) :
    Measurable fun q => (pastFun v d Φ ε q : ℝ≥0∞) := by
  have h0 : Measurable fun q : ℝ≥0 × ℝ × HalfPath => ε * q.2.1 := measurable_snd.fst.const_mul ε
  have h1 : Measurable fun q : ℝ≥0 × ℝ × HalfPath => tent q.2.1 := continuous_tent.measurable.comp measurable_snd.fst
  have h2 : Measurable fun q : ℝ≥0 × ℝ × HalfPath => dens v d q.1 (ε * q.2.1) :=
    (measurable_dens v d).comp (measurable_fst.prodMk h0)
  have h3 : Measurable fun q : ℝ≥0 × ℝ × HalfPath => cut (ε * q.1) :=
    continuous_cut.measurable.comp ((measurable_coe_nnreal_real.comp measurable_fst).const_mul ε)
  have h5 : Measurable fun q : ℝ≥0 × ℝ × HalfPath => brr v q.1 (ε * q.2.1) q.2.2 :=
    (measurable_brr v).comp (measurable_fst.prodMk (h0.prodMk measurable_snd.snd))
  have h4 : Measurable fun q : ℝ≥0 × ℝ × HalfPath => Φ (q.1, brr v q.1 (ε * q.2.1) q.2.2) :=
    Φ.continuous.measurable.comp (measurable_fst.prodMk h5)
  have h6 : Measurable fun q : ℝ≥0 × ℝ × HalfPath =>
      tent q.2.1 * (dens v d q.1 (ε * q.2.1) * (cut (ε * q.1) * Φ (q.1, brr v q.1 (ε * q.2.1) q.2.2))) :=
    h1.mul (h2.mul (h3.mul h4))
  exact h6.coe_nnreal_ennreal

end

/-- The measure for `pastFun`. -/
def pastM : Measure (ℝ≥0 × ℝ × HalfPath) := leb.prod ((volume : Measure ℝ).prod Lev.wiener)

theorem lintegral_pastFun (v d : ℝ) (Φ : ℝ≥0 × HalfPath →ᵇ ℝ≥0) (ε : ℝ) :
    ∫⁻ q, (pastFun v d Φ ε q : ℝ≥0∞) ∂pastM = ∫⁻ t, (∫⁻ s : ℝ, (tent s : ℝ≥0∞) * ((dens v d t (ε * s) : ℝ≥0∞) *
      ∫⁻ w, ((cut (ε * t) * Φ (t, brr v t (ε * s) w) : ℝ≥0) : ℝ≥0∞) ∂Lev.wiener)) ∂leb := by
  have hN := measurable_pastFun v d Φ ε
  rw [pastM, lintegral_prod _ hN.aemeasurable]
  refine lintegral_congr fun t => ?_
  have hNt : Measurable fun p => (pastFun v d Φ ε (t, p) : ℝ≥0∞) := hN.comp measurable_prodMk_left
  rw [lintegral_prod _ hNt.aemeasurable]
  refine lintegral_congr fun s => ?_
  simp only [pastFun, ENNReal.coe_mul (tent s), ENNReal.coe_mul (dens v d t (ε * s))]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top]

theorem past_psi {v : ℝ} (hv : 0 < v) (d : ℝ) (Φ : ℝ≥0 × HalfPath →ᵇ ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    past v d (psi ε Φ) = ∫⁻ q, (pastFun v d Φ ε q : ℝ≥0∞) ∂pastM := by
  rw [lintegral_pastFun, past]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_leb_pos] with t ht
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hm : Measurable fun x => psi ε Φ (t, x) := (nice_psi hε Φ).cont.measurable.comp measurable_prodMk_left
  rw [lintegral_stop hv d ht hm]
  refine Eq.trans ?_ (lintegral_tent hε fun y => (dens v d t y : ℝ≥0∞) *
    ∫⁻ w, ((cut (ε * t) * Φ (t, brr v t y w) : ℝ≥0) : ℝ≥0∞) ∂Lev.wiener)
  refine lintegral_congr fun y => ?_
  have h1 : ∀ w, psi ε Φ (t, brr v t y w) =
      ((ε⁻¹.toNNReal * tent (y / ε) : ℝ≥0) : ℝ≥0∞) * ((cut (ε * t) * Φ (t, brr v t y w) : ℝ≥0) : ℝ≥0∞) := fun w => by
    have : brr v t y w t = y := by simp [brr, ht']
    rw [psi, this, ENNReal.coe_mul]
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  show (dens v d t y : ℝ≥0∞) * _ = _
  rw [mul_left_comm]

theorem past_zero (v d : ℝ) (Φ : ℝ≥0 × HalfPath →ᵇ ℝ≥0) :
    c₀ * brg v d (fun q => Φ q) = ∫⁻ q, (pastFun v d Φ 0 q : ℝ≥0∞) ∂pastM := by
  rw [lintegral_pastFun, brg, ← lintegral_const_mul' _ _ c₀_ne_top]
  refine lintegral_congr fun t => ?_
  simp only [zero_mul]
  rw [lintegral_mul_const _ measurable_tent]
  simp [c₀, cut]

/-- The dominating function of the time. -/
def occB (v d : ℝ) (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (occConst (√v) d 1 * occWeight (√v) d r)

theorem measurable_occB (v d : ℝ) : Measurable (occB v d) := by unfold occB occWeight; fun_prop

theorem pastFun_le {v d : ℝ} (hv : 0 < v) (hd : 0 < d) (Φ : ℝ≥0 × HalfPath →ᵇ ℝ≥0) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    {q : ℝ≥0 × ℝ × HalfPath} (hq : 0 < q.1) :
    (pastFun v d Φ ε q : ℝ≥0∞) ≤ occB v d q.1 * ((tent q.2.1 : ℝ≥0∞) * (nndist Φ 0 : ℝ≥0∞)) := by
  by_cases hs : q.2.1 ∈ Ioo (0 : ℝ) 1
  · have h1 : (dens v d q.1 (ε * q.2.1) : ℝ≥0∞) ≤ occB v d q.1 := by
      refine ENNReal.ofReal_le_ofReal
        (QuantumZipper.Williams.gaussianPDFReal_le_occBound (Real.sqrt_pos.2 hv) hd 1 _ _ ?_ (by exact_mod_cast hq))
      rw [abs_of_pos (mul_pos hε.1 hs.1)]
      nlinarith [hε.1, hε.2, hs.1, hs.2]
    have h2 : ((cut (ε * q.1) * Φ (q.1, brr v q.1 (ε * q.2.1) q.2.2) : ℝ≥0) : ℝ≥0∞) ≤ (nndist Φ 0 : ℝ≥0∞) := by
      refine ENNReal.coe_le_coe.2 ((mul_le_mul' (cut_le (mul_nonneg hε.1.le (NNReal.coe_nonneg _))) (bcf_le Φ _)).trans ?_)
      rw [one_mul]
    rw [pastFun, ENNReal.coe_mul, ENNReal.coe_mul (dens v d q.1 (ε * q.2.1)), mul_left_comm (occB v d q.1)]
    exact mul_le_mul_right (mul_le_mul' h1 h2) _
  · simp [pastFun, tent_zero hs]

theorem tendsto_past {v d : ℝ} (hv : 0 < v) (hd : 0 < d) (Φ : ℝ≥0 × HalfPath →ᵇ ℝ≥0) :
    Tendsto (fun ε => past v d (psi ε Φ)) (𝓝[>] 0) (𝓝 (c₀ * brg v d fun q => Φ q)) := by
  rw [past_zero]
  refine Tendsto.congr' (f₁ := fun ε => ∫⁻ q, (pastFun v d Φ ε q : ℝ≥0∞) ∂pastM) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε using (past_psi hv d Φ hε).symm
  have hpos : ∀ᵐ q ∂pastM, 0 < q.1 := Measure.quasiMeasurePreserving_fst.ae ae_leb_pos
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun q => occB v d q.1 * ((tent q.2.1 : ℝ≥0∞) * (nndist Φ 0 : ℝ≥0∞))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (measurable_pastFun v d Φ)
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
    filter_upwards [hpos] with q hq using pastFun_le hv hd Φ hε hq
  · have hBm : Measurable fun t : ℝ≥0 => occB v d t := (measurable_occB v d).comp measurable_coe_nnreal_real
    have hBi : ∫⁻ t : ℝ≥0, occB v d t ∂leb < ∞ := by
      rw [lintegral_leb (measurable_occB v d)]
      exact (QuantumZipper.Williams.integrable_occBound (Real.sqrt_pos.2 hv) hd 1).lintegral_lt_top
    have hm1 : Measurable fun p : ℝ × HalfPath => (tent p.1 : ℝ≥0∞) * (nndist Φ 0 : ℝ≥0∞) :=
      (measurable_tent.comp measurable_fst).mul_const _
    rw [pastM, lintegral_prod_mul hBm.aemeasurable hm1.aemeasurable, lintegral_prod _ hm1.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [lintegral_mul_const _ measurable_tent]
    exact ENNReal.mul_ne_top hBi.ne (ENNReal.mul_ne_top c₀_ne_top ENNReal.coe_ne_top)
  · refine Eventually.of_forall fun q => ENNReal.tendsto_coe.2 ?_
    have h1 : Continuous fun ε : ℝ => dens v d q.1 (ε * q.2.1) :=
      continuous_real_toNNReal.comp
        ((QuantumZipper.Williams.continuous_gaussianPDFReal_apply _ _).comp (continuous_mul_const q.2.1))
    have h2 : Continuous fun ε : ℝ => Φ (q.1, brr v q.1 (ε * q.2.1) q.2.2) :=
      Φ.continuous.comp (continuous_const.prodMk ((continuous_brr v q.1 q.2.2).comp (continuous_mul_const q.2.1)))
    have h4 : Continuous fun ε : ℝ => cut (ε * q.1) := continuous_cut.comp (continuous_mul_const _)
    have h3 : Continuous fun ε => pastFun v d Φ ε q := continuous_const.mul (h1.mul (h4.mul h2))
    exact (h3.tendsto 0).mono_left nhdsWithin_le_nhds

theorem brg_one {v d : ℝ} (hv : 0 < v) (hd : 0 < d) : brg v d (fun _ => 1) = ENNReal.ofReal (1 / d) := by
  have hσ : 0 < √v := Real.sqrt_pos.2 hv
  simp only [brg, lintegral_const, measure_univ, mul_one]
  rw [← QuantumZipper.Williams.occDens_zero_eq_inv_mu hσ hd, QuantumZipper.Williams.occDens,
    ofReal_integral_eq_lintegral_ofReal (QuantumZipper.Williams.integrable_occDens_integrand hσ hd 0)
      (Eventually.of_forall fun _ => gaussianPDFReal_nonneg _ _ _),
    ← lintegral_leb (QuantumZipper.Williams.measurable_occDens_integrand (√v) d 0).ennreal_ofReal]
  rfl

end MoT.S04L3
