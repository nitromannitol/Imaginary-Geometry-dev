import MoT.S03A5B
import MoT.S03A2A

/-!
# A5, part C: moments of small balls, for area and length together

`Kit`: random densities `dens ω s t` on an open set `A` of a space `X` of dimension `d` which are locally Wick exponentials of a
log-correlated field times a bounded weight with a limit `R`. `Lim`: the measures `M ω` are the vague limits of the averages over `2^j < s < 2^{j+1}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A5

open MoT.S03A2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

structure Kit (P : Measure Ω) (dens : Ω → ℝ → X → ℝ) (A : Set X) (ν : Measure X) (R : X → ℝ) (b d : ℝ) : Prop where
  prob : IsProbabilityMeasure P
  openA : IsOpen A
  b0 : 0 ≤ b
  d0 : 0 < d
  sub : b < 2 * d
  vol : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ∀ r > 0, ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c * r ^ d)
  loc : ∀ K ⊆ A, IsCompact K → ∃ (Y : ℝ × X → Ω → ℝ) (m : ℝ × X → ℝ) (s₀ C : ℝ), LF P Y K s₀ b C ∧ Measurable m ∧
    (∀ i, 0 ≤ m i ∧ m i ≤ C) ∧
    (∀ s ≥ s₀, ∀ t ∈ K, ∀ ω, ENNReal.ofReal (dens ω s t) = ENNReal.ofReal (m (s, t)) * wk Y P (s, t) ω) ∧
    ∀ t ∈ K, Tendsto (fun s => m (s, t)) atTop (𝓝 (R t))

/-- The scales `2^j < s < 2^{j+1}` with equal weight. -/
def kap (j : ℕ) : Measure ℝ := ENNReal.ofReal ((2 ^ j : ℝ)⁻¹) • volume.restrict (Ioc (2 ^ j : ℝ) (2 * 2 ^ j))

instance (j : ℕ) : IsProbabilityMeasure (kap j) := ⟨by
  have h : (0 : ℝ) < 2 ^ j := by positivity
  rw [kap, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    show (2 ^ j : ℝ)⁻¹ * (2 * 2 ^ j - 2 ^ j) = 1 by field_simp; ring, ENNReal.ofReal_one]⟩

theorem kap_ae (j : ℕ) : ∀ᵐ s ∂kap j, (2 : ℝ) ^ j ≤ s :=
  Measure.ae_smul_measure (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hs.1.le) _

/-- `M ω` is the vague limit on `A` of the averaged densities. -/
def Lim (P : Measure Ω) (dens : Ω → ℝ → X → ℝ) (A : Set X) (ν : Measure X) (M : Ω → Measure X) : Prop :=
  ∃ seq : Ω → ℕ → Measure X, (∀ ω j, ∀ B ⊆ A, MeasurableSet B →
      (seq ω j).restrict B = (ν.restrict B).withDensity fun t => ENNReal.ofReal ((2 ^ j : ℝ)⁻¹ * ∫ s in (2 ^ j : ℝ)..(2 * 2 ^ j), dens ω s t)) ∧
    ∀ᵐ ω ∂P, Vg A (seq ω) (M ω)

/-- The critical order. -/
def qmax (b d : ℝ) : ℝ := 1 + min 1 ((2 * d - b) / (b + 1))

/-- The exponent `d q + (b/2) q (1-q)`. -/
def expo (b d q : ℝ) : ℝ := d * q + b / 2 * q * (1 - q)

/-- Jensen. -/
theorem jensen {κ : Measure ℝ} [IsProbabilityMeasure κ] {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f κ) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ s, f s ∂κ) ^ q ≤ ∫⁻ s, f s ^ q ∂κ := by
  have hq0 : 0 < q := by linarith
  have h1 : 1 / q ≤ 1 := (div_le_one hq0).2 hq
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := κ) (hf.pow_const q) (g := fun _ => 1) aemeasurable_const (p := 1 / q) (q := 1 - 1 / q)
    (by positivity) (by linarith) (by ring)
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at h
  calc _ ≤ ((∫⁻ s, f s ^ q ∂κ) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow h hq0.le
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

variable {dens : Ω → ℝ → X → ℝ} {A : Set X} {ν : Measure X} [IsLocallyFiniteMeasure ν] {R : X → ℝ} {b d : ℝ}

theorem Kit.qmax_gt (H : Kit P dens A ν R b d) : 1 < qmax b d := by
  have := H.b0; have := H.sub
  unfold qmax
  have : 0 < min 1 ((2 * d - b) / (b + 1)) := lt_min one_pos (div_pos (by linarith) (by linarith))
  linarith

theorem Kit.atomless (H : Kit P dens A ν R b d) (x : X) : ν {x} = 0 := by
  obtain ⟨c, hc, hν⟩ := H.vol
  have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (c * r ^ d)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ => c * r ^ d) (𝓝[>] 0) (𝓝 (c * 0 ^ d)) :=
      ((Real.continuousAt_rpow_const 0 d (Or.inr H.d0.le)).tendsto.mono_left nhdsWithin_le_nhds).const_mul c
    rw [Real.zero_rpow H.d0.ne', mul_zero] at h2
    have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
    rwa [ENNReal.ofReal_zero] at h3
  refine le_antisymm (ge_of_tendsto h1 ?_) zero_le
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.2 (Metric.mem_closedBall_self (le_of_lt hr)))).trans (hν x r hr)

/-- The averaged mass of `B`, written with the field. -/
def mass (Y : ℝ × X → Ω → ℝ) (m : ℝ × X → ℝ) (P : Measure Ω) (ν : Measure X) (κ : Measure ℝ) (B : Set X) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s, ∫⁻ t in B, ENNReal.ofReal (m (s, t)) * wk Y P (s, t) ω ∂ν ∂κ

theorem LF.meas_mass {Y : ℝ × X → Ω → ℝ} {K : Set X} {s₀ C : ℝ} (H : LF P Y K s₀ b C) {m : ℝ × X → ℝ} (hm : Measurable m)
    (κ : Measure ℝ) [SFinite κ] (B : Set X) : Measurable (mass Y m P ν κ B) := by
  have h1 : Measurable fun p : (Ω × ℝ) × X => ENNReal.ofReal (m (p.1.2, p.2)) * wk Y P (p.1.2, p.2) p.1.1 :=
    (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal.mul
      (H.meas_wk.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact (h1.lintegral_prod_right' (ν := ν.restrict B)).lintegral_prod_right' (ν := κ)

/-- **Moments of the averaged mass of a ball.** -/
theorem Kit.moment (H : Kit P dens A ν R b d) {q : ℝ} (hq : q ∈ Ioo 0 (qmax b d)) {Y : ℝ × X → Ω → ℝ} {K : Set X} {s₀ C : ℝ}
    (hY : LF P Y K s₀ b C) {m : ℝ × X → ℝ} (hm : Measurable m) (hmC : ∀ i, 0 ≤ m i ∧ m i ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ ρ, s₀ + 1 ≤ ρ → ∀ z, Metric.closedBall z (Real.exp (-ρ)) ⊆ K → ∀ κ : Measure ℝ, IsProbabilityMeasure κ →
      (∀ᵐ s ∂κ, ρ ≤ s) → ∫⁻ ω, mass Y m P ν κ (Metric.ball z (Real.exp (-ρ))) ω ^ q ∂P ≤ ENNReal.ofReal (C' * Real.exp (-ρ) ^ expo b d q) := by
  have hP := H.prob
  obtain ⟨c, hc, hν⟩ := H.vol
  have hb := H.b0
  suffices h : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ρ, s₀ + 1 ≤ ρ → ∀ z, Metric.closedBall z (Real.exp (-ρ)) ⊆ K → ∀ κ : Measure ℝ, IsProbabilityMeasure κ →
      (∀ᵐ s ∂κ, ρ ≤ s) → ∫⁻ ω, (∫⁻ s, ∫⁻ t in Metric.ball z (Real.exp (-ρ)), wk Y P (s, t) ω ∂ν ∂κ) ^ q ∂P ≤
        ENNReal.ofReal (C₁ * Real.exp (-ρ) ^ expo b d q) by
    obtain ⟨C₁, h1, h2⟩ := h
    refine ⟨|C| ^ q * C₁, by positivity, fun ρ hρ z hz κ hκ hκs => ?_⟩
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (|C| ^ q) * (∫⁻ s, ∫⁻ t in Metric.ball z (Real.exp (-ρ)), wk Y P (s, t) ω ∂ν ∂κ) ^ q ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg C) hq.1.le, ← ENNReal.mul_rpow_of_nonneg _ _ hq.1.le]
          refine ENNReal.rpow_le_rpow ?_ hq.1.le
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun s => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono fun t => mul_le_mul' (ENNReal.ofReal_le_ofReal ((hmC _).2.trans (le_abs_self C))) le_rfl
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc, ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul' le_rfl (h2 ρ hρ z hz κ hκ hκs)
  have hB : ∀ ρ z, ν (Metric.ball z (Real.exp (-ρ))) ≤ ENNReal.ofReal (c * Real.exp (-ρ) ^ d) := fun ρ z =>
    (measure_mono Metric.ball_subset_closedBall).trans (hν z _ (Real.exp_pos _))
  have hG : ∀ (κ : Measure ℝ) [IsProbabilityMeasure κ] (B : Set X) (ω : Ω), ∫⁻ s, ∫⁻ t in B, wk Y P (s, t) ω ∂ν ∂κ =
      ∫⁻ i, wk Y P i ω ∂(κ.prod (ν.restrict B)) := fun κ _ B ω =>
    (lintegral_prod _ (hY.meas_wk.comp measurable_prodMk_left).aemeasurable).symm
  have hu : ∀ (κ : Measure ℝ) [IsProbabilityMeasure κ] (B : Set X), (κ.prod (ν.restrict B)) univ = ν B := fun κ _ B => by
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ]
  rcases lt_trichotomy q 1 with hq1 | hq1 | hq1
  · refine ⟨c ^ q * Real.exp (3 / 2 * |C|), by positivity, fun ρ hρ z hz κ hκ hκs => ?_⟩
    simp only [hG]
    have hzK : z ∈ K := hz (Metric.mem_closedBall_self (Real.exp_pos _).le)
    have h := hY.small hq.1 hq1 (ρ := ρ) (by linarith) hzK (m := κ.prod (ν.restrict (Metric.ball z (Real.exp (-ρ))))) (by
      have a1 : ∀ᵐ i ∂κ.prod (ν.restrict (Metric.ball z (Real.exp (-ρ)))), ρ ≤ i.1 := Measure.quasiMeasurePreserving_fst.ae hκs
      have a2 : ∀ᵐ i ∂κ.prod (ν.restrict (Metric.ball z (Real.exp (-ρ)))), i.2 ∈ Metric.ball z (Real.exp (-ρ)) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
      filter_upwards [a1, a2] with i h1 h2
      exact ⟨h1, hz (Metric.ball_subset_closedBall h2), (Metric.mem_ball.1 h2).le⟩)
    refine h.trans ?_
    rw [hu]
    refine (mul_le_mul' (ENNReal.rpow_le_rpow (hB ρ z) hq.1.le) le_rfl).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.1.le, ex, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.mul_rpow hc (by positivity), ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, mul_assoc, mul_assoc (c ^ q), ← Real.exp_add,
      ← Real.exp_add]
    congr 2; unfold expo; ring
  · refine ⟨c, hc, fun ρ hρ z hz κ hκ hκs => ?_⟩
    simp only [hG, hq1, ENNReal.rpow_one]
    rw [hY.mean, hu]
    refine (hB ρ z).trans (le_of_eq ?_)
    simp [expo]
  · set p := q - 1 with hp
    have hp0 : 0 < p := by linarith
    have hp1 : p < min 1 ((2 * d - b) / (b + 1)) := by have := hq.2; unfold qmax at this; linarith
    have hp2 : p < 1 := hp1.trans_le (min_le_left _ _)
    have hp3 : p * (b + 1) < 2 * d - b := (lt_div_iff₀ (by linarith)).1 (hp1.trans_le (min_le_right _ _))
    have hθ : 0 < p * (d - b * (1 + p) / 2) := mul_pos hp0 (by nlinarith)
    obtain ⟨C₂, hC₂⟩ := hY.large hp0 hp2 hc hθ rfl hν H.atomless
    refine ⟨c * |C₂|, by positivity, fun ρ hρ z hz κ hκ hκs => ?_⟩
    set B := Metric.ball z (Real.exp (-ρ)) with hBd
    have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have mJ : Measurable fun p : Ω × ℝ => ∫⁻ t in B, wk Y P (p.2, t) p.1 ∂ν := by
      have h1 : Measurable fun p : (Ω × ℝ) × X => wk Y P (p.1.2, p.2) p.1.1 :=
        hY.meas_wk.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact h1.lintegral_prod_right'
    calc _ ≤ ∫⁻ ω, ∫⁻ s, (∫⁻ t in B, wk Y P (s, t) ω ∂ν) ^ q ∂κ ∂P :=
          lintegral_mono fun ω => jensen (mJ.comp measurable_prodMk_left).aemeasurable hq1.le
      _ = ∫⁻ s, ∫⁻ ω, (∫⁻ t in B, wk Y P (s, t) ω ∂ν) ^ q ∂P ∂κ := lintegral_lintegral_swap (mJ.pow_const q).aemeasurable
      _ ≤ ∫⁻ _, ν B * ENNReal.ofReal (|C₂| * Real.exp (-(p * (d - b * (1 + p) / 2) * ρ))) ∂κ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hκs] with s hs
          have h := hC₂ ρ hρ s hs B (Metric.ball_subset_closedBall.trans hz) hBm fun x hx y hy => by
            have := dist_triangle_right x y z
            linarith [Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
          rw [show 1 + p = q by rw [hp]; ring] at h
          refine h.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
          rw [show 1 + p = q by rw [hp]; ring]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ _ := by
          rw [lintegral_const, measure_univ, mul_one]
          refine (mul_le_mul' (hB ρ z) le_rfl).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [show c * Real.exp (-ρ) ^ d * (|C₂| * Real.exp (-(p * (d - b * (1 + p) / 2) * ρ))) =
            c * |C₂| * (Real.exp (-ρ) ^ d * Real.exp (-(p * (d - b * (1 + p) / 2) * ρ))) by ring, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
          congr 2; unfold expo; rw [show q = 1 + p by rw [hp]; ring]; ring

end MoT.S03A5
