import IGBlueprint.Lib.ExtZhanGirB
import MathFin.Probability.Brownian.ExpMartingaleBrownian

/-! # The tilted measure and its Brownian motion -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open InteractingSLE (IsFilteredBrownianReal)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {κ l : ℝ} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℝ → ℝ}

/-- The density of the tilt. -/
def dens (κ l : ℝ) (B : ℝ≥0 → Ω → ℝ) (a b : ι) (x : ι → ℝ) (ω : Ω) : ℝ :=
  Real.exp (-Lam (drive κ B ω) (sg a b (pl κ l)) x) * Fl κ l 1 / hh κ l (x a / x b)

/-- The tilted measure. -/
def Qm (κ l : ℝ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (a b : ι) (x : ι → ℝ) : Measure Ω :=
  P.withDensity fun ω => ENNReal.ofReal (dens κ l B a b x ω)

/-- The density at a finite time. -/
def densT (κ l : ℝ) (B : ℝ≥0 → Ω → ℝ) (a b : ι) (x : ι → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  disc (drive κ B ω) x (lamR (sg a b (pl κ l))) (fun y => hh κ l (y a / y b)) t / hh κ l (x a / x b)

variable {a b : ι} {x : ι → ℝ}

theorem dens_pos (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (hx : x ∈ Cfg a b) (ω : Ω) :
    0 < dens κ l B a b x ω :=
  div_pos (mul_pos (Real.exp_pos _) (Fl_pos hκ hκ4 hl 1 (right_mem_Icc.2 zero_le_one)))
    (hh_pos' hκ hκ4 hl hx (self_mem_Ord (Cfg.pos hx)))

theorem densT_nonneg (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (hx : x ∈ Cfg a b)
    (fr : Frame κ P 𝓕 B) (t : ℝ≥0) (ω : Ω) : 0 ≤ densT κ l B a b x t ω :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le
    (hh_pos' hκ hκ4 hl hx ((fr.alive ω).Xv_mem_Ord (Cfg.pos hx) t.coe_nonneg)).le)
    (hh_pos' hκ hκ4 hl hx (self_mem_Ord (Cfg.pos hx))).le

theorem TFrame.dens_props (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l)
    (hx : x ∈ Cfg a b) (t : ℝ≥0) :
    Integrable (dens κ l B a b x) P ∧ Integrable (densT κ l B a b x t) P ∧
    Measurable[𝓕 t] (densT κ l B a b x t) ∧
    ∀ A, MeasurableSet[𝓕 t] A → ∫ ω in A, densT κ l B a b x t ω ∂P = ∫ ω in A, dens κ l B a b x ω ∂P := by
  have h := fun A (hA : MeasurableSet[𝓕 t] A) => tf.mass hκ hκ4 hl hx t hA
  refine ⟨(h univ MeasurableSet.univ).1.div_const _, (h univ MeasurableSet.univ).2.1.div_const _, ?_,
    fun A hA => ?_⟩
  · exact (tf.toFrame.measurable_disc (Cfg.pos hx) (contOn_lamR _)
      (contDiffOn_ratio (Ord_ratio.Ord_subset_Cfg' hx)
        (contDiffOn_hh (conv_cf hκ hκ4 hl.le) 0)).continuousOn t).div_const _
  · simp only [densT, dens, integral_div]
    rw [(h A hA).2.2]

theorem TFrame.isProb (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l)
    (hx : x ∈ Cfg a b) : IsProbabilityMeasure (Qm κ l P B a b x) := by
  obtain ⟨h1, -, -, h4⟩ := tf.dens_props hκ hκ4 hl hx 0
  have hP := tf.bm.isProbabilityMeasure'
  refine isProbabilityMeasure_withDensity_ofReal ?_ h1
  have h5 := h4 univ MeasurableSet.univ
  simp only [Measure.restrict_univ, densT, NNReal.coe_zero, (tf.alive _).disc_zero (Cfg.pos hx)] at h5
  rw [← h5, div_self (hh_pos' hκ hκ4 hl hx (self_mem_Ord (Cfg.pos hx))).ne']
  simp
where
  isProbabilityMeasure_withDensity_ofReal {f : Ω → ℝ} (h : ∫ ω, f ω ∂P = 1) (hi : Integrable f P)
      (h0 : ∀ ω, 0 ≤ f ω := by exact fun ω => (dens_pos (by assumption) (by assumption) (by assumption)
        (by assumption) ω).le) : IsProbabilityMeasure (P.withDensity fun ω => ENNReal.ofReal (f ω)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), h, ENNReal.ofReal_one]

/-- Integrals under the tilt. -/
theorem TFrame.integral_Q (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l)
    (hx : x ∈ Cfg a b) (g : Ω → ℝ) :
    ∫ ω, g ω ∂Qm κ l P B a b x = ∫ ω, dens κ l B a b x ω * g ω ∂P := by
  have h1 := (tf.dens_props hκ hκ4 hl hx 0).1
  rw [Qm, integral_withDensity_eq_integral_toReal_smul₀ h1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp [ENNReal.toReal_ofReal (dens_pos hκ hκ4 hl hx ω).le]

/-- Integrals of past-measurable functions under the tilt. -/
theorem TFrame.integral_Q_past (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l)
    (hx : x ∈ Cfg a b) (t : ℝ≥0) {g : Ω → ℝ} (hg : Measurable[𝓕 t] g) :
    ∫ ω, g ω ∂Qm κ l P B a b x = ∫ ω, densT κ l B a b x t ω * g ω ∂P := by
  obtain ⟨h1, h2, h3, h4⟩ := tf.dens_props hκ hκ4 hl hx t
  have hP := tf.bm.isProbabilityMeasure'
  set Q' := P.withDensity fun ω => ENNReal.ofReal (densT κ l B a b x t ω) with hQ'
  have hQp := tf.isProb hκ hκ4 hl hx
  have h0 := fun ω => densT_nonneg hκ hκ4 hl hx tf.toFrame t ω
  have hle := 𝓕.le t
  have htr : (Qm κ l P B a b x).trim hle = Q'.trim hle := by
    refine @Measure.ext _ (𝓕 t) _ _ fun A hA => ?_
    rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA, Qm, hQ',
      withDensity_apply _ (hle _ hA), withDensity_apply _ (hle _ hA),
      ← ofReal_integral_eq_lintegral_ofReal h1.integrableOn (ae_of_all _ fun ω =>
        (dens_pos hκ hκ4 hl hx ω).le), ← ofReal_integral_eq_lintegral_ofReal h2.integrableOn
          (ae_of_all _ h0), h4 A hA]
  have hgs : StronglyMeasurable[𝓕 t] g := hg.stronglyMeasurable
  rw [integral_trim hle hgs, htr, ← integral_trim hle hgs, hQ',
    integral_withDensity_eq_integral_toReal_smul₀ h2.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp [ENNReal.toReal_ofReal (h0 ω)]

/-- The Brownian motion of the tilt. -/
def Bh (κ l : ℝ) (a b : ι) (x : ι → ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Wh κ l a b x (drive κ B ω) t / √κ

theorem Bh_zero (fr : Frame κ P 𝓕 B) (ω : Ω) : Bh κ l a b x B 0 ω = 0 := by
  simp [Bh, Wh, acc, (fr.alive ω).zero]

theorem Bh_cont (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (hx : x ∈ Cfg a b) (fr : Frame κ P 𝓕 B)
    (ω : Ω) : Continuous (Bh κ l a b x B · ω) := by
  have h := fr.alive ω
  exact ((h.cont.comp NNReal.continuous_coe).add (continuous_const.mul
    (continuous_nn (h.contOn_acc' (Cfg.pos hx) (contOn_Dr hκ hκ4 hl hx))))).div_const _

theorem Bh_meas (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (hx : x ∈ Cfg a b) (fr : Frame κ P 𝓕 B)
    (t : ℝ≥0) : Measurable[𝓕 t] (Bh κ l a b x B t) :=
  ((fr.measurable_drive le_rfl).add (measurable_const.mul
    (fr.measurable_acc' (Cfg.pos hx) (contOn_Dr hκ hκ4 hl hx) t))).div_const _

/-- **Girsanov's theorem for the tilt.** -/
theorem TFrame.girsanov (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l)
    (hx : x ∈ Cfg a b) :
    IsFilteredBrownianReal 𝓕 (Bh κ l a b x B) (Qm κ l P B a b x) := by
  have hP := tf.bm.isProbabilityMeasure'
  have hQ := tf.isProb hκ hκ4 hl hx
  have hs := Real.sqrt_pos.2 hκ
  have hm := fun t => Bh_meas hκ hκ4 hl hx tf.toFrame t
  have hall : ∀ T, MathFin.IsExpQMartingale (Qm κ l P B a b x) 𝓕 (Bh κ l a b x B) T := by
    intro T
    refine ⟨fun t => (hm t).stronglyMeasurable, ae_of_all _ fun ω => Bh_zero tf.toFrame ω,
      fun r s t hst _ A hA => ?_⟩
    have key : ∀ u : ℝ≥0, s ≤ u → ∫ ω in A, Real.exp (r * Bh κ l a b x B u ω - r ^ 2 * (u : ℝ) / 2)
        ∂Qm κ l P B a b x = (∫ ω in A, disc (drive κ B ω) x (lamR (sg a b (pl κ l)))
          (fun y => hh κ l (y a / y b)) u * Real.exp (r / √κ * Wh κ l a b x (drive κ B ω) u -
            κ * (r / √κ) ^ 2 * u / 2) ∂P) / hh κ l (x a / x b) := by
      intro u hu
      have hAu : MeasurableSet[𝓕 u] A := 𝓕.mono hu _ hA
      have hA' := 𝓕.le s _ hA
      have hgm : Measurable[𝓕 u] (A.indicator fun ω =>
          Real.exp (r * Bh κ l a b x B u ω - r ^ 2 * (u : ℝ) / 2)) :=
        (Real.measurable_exp.comp (((hm u).const_mul r).sub_const _)).indicator hAu
      rw [← integral_indicator hA', tf.integral_Q_past hκ hκ4 hl hx u hgm, ← integral_div,
        ← integral_indicator hA']
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ A
      · simp only [indicator_of_mem hω, densT, Bh]
        have e1 : κ * (r / √κ) ^ 2 = r ^ 2 := by rw [div_pow, Real.sq_sqrt hκ.le]; field_simp
        rw [e1, show r * (Wh κ l a b x (drive κ B ω) u / √κ) = r / √κ * Wh κ l a b x (drive κ B ω) u by ring]
        ring
      · simp [indicator_of_notMem hω]
    rw [key t hst, key s le_rfl, tf.exp_mart hκ hκ4 hl hx (r / √κ) hst hA]
  exact ⟨MathFin.isBrownianReal_of_expMartingale hall (ae_of_all _ (Bh_cont hκ hκ4 hl hx tf.toFrame)),
    fun t => hm t, (MathFin.isFilteredPreBrownian_of_expMartingale hall).indep⟩

end IGBlueprint.Lib.ExtZhan
