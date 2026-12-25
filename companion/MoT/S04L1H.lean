import MoT.S04L1A
import MoT.LevDriftDef

/-!
# L1, part H: Brownian motion with drift on the line: Markov property, survival, change of drift
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L1

/-- The path `y + √v w + d t`. -/
def lin (v d y : ℝ) (w : HalfPath) : HalfPath := ⟨fun t => y + √v * w t + d * t, by fun_prop⟩

theorem measurable_lin (v d : ℝ) : Measurable fun p : ℝ × HalfPath => lin v d p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h : Measurable fun p : ℝ × HalfPath => p.2 t := (measurable_eval t).comp measurable_snd
  exact (measurable_fst.add (h.const_mul _)).add_const _

theorem measurable_lin_right (v d y : ℝ) : Measurable (lin v d y) := (measurable_lin v d).comp measurable_prodMk_left

theorem driftLaw_eq (v d y : ℝ) : Lev.driftLaw v d y = Lev.wiener.map (lin v d y) := by
  unfold Lev.driftLaw
  congr 1
  funext w
  ext t
  rw [toC_apply (by fun_prop)]
  rfl

/-- Expectation for the motion with drift from `y`. -/
def E1 (v d y : ℝ) (G : HalfPath → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ w, G (lin v d y w) ∂Lev.wiener

theorem measurable_E1 (v d : ℝ) {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f)
    {G : α × HalfPath → ℝ≥0∞} (hG : Measurable G) : Measurable fun a => E1 v d (f a) fun w => G (a, w) := by
  have h1 : Measurable fun p : α × HalfPath => lin v d (f p.1) p.2 :=
    (measurable_lin v d).comp ((hf.comp measurable_fst).prodMk measurable_snd)
  have : Measurable fun p : α × HalfPath => G (p.1, lin v d (f p.1) p.2) := hG.comp (measurable_fst.prodMk h1)
  exact this.lintegral_prod_right'

/-- The Markov property at a fixed time, with the stopped path. -/
theorem E1_markov (v d y : ℝ) (t : ℝ≥0) {F : HalfPath × HalfPath → ℝ≥0∞} (hF : Measurable F) :
    E1 v d y (fun w => F (stopPath t w, shiftPath t w)) =
      E1 v d y fun w => E1 v d (w t) fun w' => F (stopPath t w, w') := by
  let S : HalfPath → HalfPath := fun s => ⟨fun u => y + √v * s u + d * (min u t : ℝ≥0), by fun_prop⟩
  have hS : Measurable S := ContinuousMap.measurable_iff_eval.2 fun u =>
    (((measurable_eval u).const_mul _).const_add _).add_const _
  have h1 : ∀ w, stopPath t (lin v d y w) = S (stopPath t w) := fun w => by ext u; rfl
  have h2 : ∀ w, lin v d y w t = S (stopPath t w) t := fun w => by simp [lin, S, stopPath]
  have h3 : ∀ w, shiftPath t (lin v d y w) = lin v d (S (stopPath t w) t) (incr t w) := fun w => by
    ext u
    simp only [shiftPath, lin, S, stopPath, incr, ContinuousMap.coe_mk, min_self, NNReal.coe_add]
    ring
  have hG : Measurable fun p : HalfPath × HalfPath => F (S p.1, lin v d (S p.1 t) p.2) := by
    have h4 : Measurable fun p : HalfPath × HalfPath => S p.1 := hS.comp measurable_fst
    have h5 : Measurable fun p : HalfPath × HalfPath => S p.1 t := (measurable_eval t).comp h4
    exact hF.comp (h4.prodMk ((measurable_lin v d).comp (h5.prodMk measurable_snd)))
  have h6 := lintegral_stop_incr t hG
  unfold E1
  simp only [h1, h2, h3]
  exact h6

/-! ## Survival -/

/-- The paths which are positive up to the time `r`. -/
def alive (r : ℝ≥0) : Set HalfPath := {w | ∀ t ≤ r, 0 < w t}

/-- The paths which are positive at all times. -/
def aliveInf : Set HalfPath := {w | ∀ t, 0 < w t}

theorem measurableSet_alive (r : ℝ≥0) : MeasurableSet (alive r) := by
  have : alive r = (fun (w : HalfPath) (t : ℝ≥0) => w t) ⁻¹' QuantumZipper.Williams.posSet r := by
    ext w
    exact (QuantumZipper.Williams.mem_posSet_iff w.continuous r).symm
  rw [this]
  exact measurable_coe (QuantumZipper.Williams.measurableSet_posSet r)

theorem measurableSet_aliveInf : MeasurableSet aliveInf := by
  have : aliveInf = (fun (w : HalfPath) (t : ℝ≥0) => w t) ⁻¹' QuantumZipper.Williams.posAllSet := by
    ext w
    exact (QuantumZipper.Williams.mem_posAllSet_iff w.continuous).symm
  rw [this]
  exact measurable_coe QuantumZipper.Williams.measurableSet_posAllSet

theorem mem_aliveInf_iff (t : ℝ≥0) (w : HalfPath) : w ∈ aliveInf ↔ stopPath t w ∈ alive t ∧ shiftPath t w ∈ aliveInf := by
  constructor
  · exact fun h => ⟨fun s _ => h _, fun s => h _⟩
  · rintro ⟨h1, h2⟩ s
    rcases le_total s t with h | h
    · have := h1 s h
      simpa [stopPath, min_eq_left h] using this
    · have := h2 (s - t)
      simpa [shiftPath, add_tsub_cancel_of_le h] using this

theorem stop_mem_alive (t : ℝ≥0) (w : HalfPath) : stopPath t w ∈ alive t ↔ w ∈ alive t := by
  refine forall₂_congr fun s hs => ?_
  simp [stopPath, min_eq_left hs]

/-- A version of Brownian motion which starts at zero for every path. -/
theorem goodBM : QuantumZipper.Williams.GoodBM (fun t (w : HalfPath) => w t - w 0) Lev.wiener where
  pre := isPreBrownianReal_wiener.congr fun t => by
    filter_upwards [ae_wiener_zero] with w hw
    rw [hw, sub_zero]
  meas t := (measurable_eval t).sub (measurable_eval 0)
  cont w := w.continuous.sub continuous_const
  zero w := sub_self _

theorem E1_aliveInf {v d y : ℝ} (hv : 0 < v) (hd : 0 < d) (hy : 0 < y) :
    E1 v d y (aliveInf.indicator 1) = ENNReal.ofReal (1 - Real.exp (-2 * d * y / v)) := by
  have hσ : 0 < √v := Real.sqrt_pos.2 hv
  have h := LQGMetric.KilledHeat.prob_hit_neg_eq goodBM hσ hd (neg_lt_zero.2 hy)
  set B := {w : HalfPath | ∃ t, QuantumZipper.Williams.dpath √v d (fun t (w : HalfPath) => w t - w 0) w t = -y} with hB
  have hBm : MeasurableSet B := QuantumZipper.Williams.measurableSet_exists_dpath_eq goodBM _ _ _
  have h1 : E1 v d y (aliveInf.indicator 1) = Lev.wiener Bᶜ := by
    rw [← lintegral_indicator_one hBm.compl]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_wiener_zero] with w hw
    have hiff : lin v d y w ∈ aliveInf ↔ w ∈ Bᶜ := by
      have hdp : ∀ t, QuantumZipper.Williams.dpath √v d (fun t (w : HalfPath) => w t - w 0) w t = lin v d y w t - y := fun t => by
        simp only [QuantumZipper.Williams.dpath, lin, ContinuousMap.coe_mk, hw]; ring
      constructor
      · rintro h1 ⟨t, ht⟩
        rw [hdp] at ht
        have := h1 t
        linarith
      · intro h1 t
        have := QuantumZipper.Williams.lt_of_never_hit_neg (QuantumZipper.Williams.continuous_dpath goodBM √v d w)
          (by simp [QuantumZipper.Williams.dpath]) (neg_lt_zero.2 hy) h1 t
        rw [hdp] at this
        linarith
    by_cases hw2 : w ∈ Bᶜ
    · rw [indicator_of_mem (hiff.2 hw2), indicator_of_mem hw2]; rfl
    · rw [indicator_of_notMem (fun h => hw2 (hiff.1 h)), indicator_of_notMem hw2]
  rw [h1, ← ofReal_measureReal, probReal_compl_eq_one_sub hBm, h, Real.sq_sqrt hv.le]
  congr 3; ring

/-! ## Change of drift -/

/-- The factor for the change from drift zero to the drift `m`, at the time `t` with the value `z`, from `y`. -/
def tilt (v m t y z : ℝ) : ℝ := Real.exp (m * (z - y) / v - m ^ 2 * t / (2 * v))

theorem E1_tilt {v : ℝ} (hv : 0 < v) (m y : ℝ) (t : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    E1 v m y (fun w => (alive t).indicator (fun w => f (w t)) w) =
      E1 v 0 y fun w => (alive t).indicator (fun w => ENNReal.ofReal (tilt v m t y (w t)) * f (w t)) w := by
  have hσ : 0 < √v := Real.sqrt_pos.2 hv
  have hσ2 : √v ^ 2 = v := Real.sq_sqrt hv.le
  have hB := isPreBrownianReal_wiener
  let σ : ℝ≥0 →₀ ℝ := Finsupp.single t (m / √v)
  let Φ : (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p => (QuantumZipper.Williams.posSet t).indicator (fun q => f (q t)) fun u => y + √v * p u
  have hin : Measurable fun (p : ℝ≥0 → ℝ) (u : ℝ≥0) => y + √v * p u :=
    measurable_pi_iff.2 fun u => ((measurable_pi_apply u).const_mul _).const_add _
  have hf2 : Measurable fun q : ℝ≥0 → ℝ => f (q t) := hf.comp (measurable_pi_apply t)
  have hΦ : Measurable Φ := (hf2.indicator (QuantumZipper.Williams.measurableSet_posSet t)).comp hin
  have H := QuantumZipper.PalmNorm.lintegral_mul_tiltDensity hB.isGaussianProcess measurable_eval hB.integral_eval σ Φ hΦ
  have hcov : ∀ j, QuantumZipper.CameronMartin.covK (fun t (w : HalfPath) => w t) Lev.wiener j t = (min j t : ℝ≥0) := fun j => by
    rw [QuantumZipper.CameronMartin.covK]
    exact hB.covariance_eval j t
  have hsh : ∀ j, QuantumZipper.CameronMartin.covShift (fun t (w : HalfPath) => w t) Lev.wiener σ j = m / √v * (min j t : ℝ≥0) := by
    intro j
    rw [QuantumZipper.CameronMartin.covShift]
    by_cases hm : m / √v = 0
    · simp [σ, hm]
    · rw [Finsupp.support_single _ hm]
      simp [σ, hcov]
  have hden : ∀ w : HalfPath, QuantumZipper.CameronMartin.tiltDensity (fun t (w : HalfPath) => w t) Lev.wiener σ w =
      tilt v m t y (lin v 0 y w t) := by
    intro w
    rw [QuantumZipper.CameronMartin.tiltDensity, QuantumZipper.CameronMartin.covNorm, tilt]
    congr 1
    by_cases hm : m / √v = 0
    · have : m = 0 := by simpa [hσ.ne'] using hm
      simp [σ, this, QuantumZipper.CameronMartin.comb]
    · rw [QuantumZipper.CameronMartin.comb, Finsupp.support_single _ hm]
      simp only [Finset.sum_singleton, hsh, min_self, σ, Finsupp.single_eq_same, lin, ContinuousMap.coe_mk]
      rw [← hσ2]
      field_simp
      rw [Real.sqrt_sq hσ.le]
      ring
  have hmem : ∀ q : HalfPath, (QuantumZipper.Williams.posSet t).indicator (fun q => f (q t)) (fun u => q u) =
      (alive t).indicator (fun w => f (w t)) q := by
    intro q
    have h1 := QuantumZipper.Williams.mem_posSet_iff q.continuous t
    by_cases hq : q ∈ alive t
    · rw [indicator_of_mem hq, indicator_of_mem (h1.2 hq)]
    · rw [indicator_of_notMem hq, indicator_of_notMem (fun h => hq (h1.1 h))]
  have hR : ∀ w : HalfPath, Φ (fun j => w j + QuantumZipper.CameronMartin.covShift (fun t (w : HalfPath) => w t) Lev.wiener σ j) =
      (alive t).indicator (fun w => f (w t)) (lin v m y w) := by
    intro w
    let q : HalfPath := ⟨fun u => y + √v * (w u + m / √v * (min u t : ℝ≥0)), by fun_prop⟩
    have hq : ∀ u ≤ t, q u = lin v m y w u := fun u hu => by
      simp only [q, lin, ContinuousMap.coe_mk, min_eq_left hu]
      field_simp
      ring
    have h2 : q ∈ alive t ↔ lin v m y w ∈ alive t := forall₂_congr fun u hu => by rw [hq u hu]
    simp only [Φ, hsh]
    refine (hmem q).trans ?_
    by_cases h3 : lin v m y w ∈ alive t
    · rw [indicator_of_mem h3, indicator_of_mem (h2.2 h3), hq t le_rfl]
    · rw [indicator_of_notMem h3, indicator_of_notMem (fun h => h3 (h2.1 h))]
  have hL : ∀ w : HalfPath, Φ (fun j => w j) = (alive t).indicator (fun w => f (w t)) (lin v 0 y w) := by
    intro w
    refine Eq.trans ?_ (hmem (lin v 0 y w))
    simp only [Φ, lin, ContinuousMap.coe_mk, zero_mul, add_zero]
  unfold E1
  simp only [hR, hL, hden] at H
  rw [← H]
  refine lintegral_congr fun w => ?_
  dsimp only
  by_cases h3 : lin v 0 y w ∈ alive t
  · simp only [indicator_of_mem h3, mul_comm]
  · simp only [indicator_of_notMem h3, zero_mul]

end MoT.S04L1
