import IGBlueprint.Lib.N20_0PastNoise
import IGBlueprint.Lib.OneStrong

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_0

open OneLaw OneStrong GapLimit InteractingSLE.Bessel

variable {Ω : Type} [MeasurableSpace Ω]

/-- A finite Wiener input obtained entirely from the recorded past, with both
endpoints of the observation window held constant outside it. -/
def pastGapNoise (B : ℝ → Ω → ℝ) (s : ℝ) (n : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  entrancePast B s n ω (-(n : ℝ) + u) - entrancePast B s n ω (-(n : ℝ))

theorem continuous_pastGapNoise {B : ℝ → Ω → ℝ} (hBc : ∀ ω, Continuous (fun t => B t ω))
    (s : ℝ) (n : ℕ) (ω : Ω) : Continuous (fun u => pastGapNoise B s n u ω) := by
  have hC : Continuous (entrancePast B s n ω) :=
    ((hBc ω).comp (continuous_const.max (continuous_const.min continuous_id))).sub continuous_const
  exact (hC.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const

theorem measurable_pastGapNoise (B : ℝ → Ω → ℝ) (s : ℝ) (n : ℕ) (u : ℝ≥0) :
    Measurable[entrancePastSpace B s] (pastGapNoise B s n u) := by
  letI : MeasurableSpace Ω := entrancePastSpace B s
  have hm : Measurable (entrancePast B s n) :=
    Measurable.of_comap_le (le_iSup (fun k => observed (entrancePast B s k)) n)
  exact ((measurable_pi_apply (-(n : ℝ) + (u : ℝ))).comp hm).sub
    ((measurable_pi_apply (-(n : ℝ))).comp hm)

/-- Before the retained cut, the truncated noise agrees with the actual
increment after the finite start. -/
theorem pastGapNoise_eq {B : ℝ → Ω → ℝ} {s : ℝ} {n : ℕ} (hs : -(n : ℝ) ≤ s)
    {u : ℝ≥0} (hu : u ≤ (s + (n : ℝ)).toNNReal) (ω : Ω) :
    pastGapNoise B s n u ω = entranceIncrement B n u ω := by
  have hco : (↑(s + (n : ℝ)).toNNReal : ℝ) = s + n := Real.coe_toNNReal _ (by linarith)
  have hu' : (u : ℝ) ≤ s + n := hco ▸ NNReal.coe_le_coe.2 hu
  have hsu : -(n : ℝ) + u ≤ s := by linarith
  have hnu : -(n : ℝ) ≤ -(n : ℝ) + u := by linarith [u.2]
  simp only [pastGapNoise, entrancePast, entranceIncrement, min_eq_right hs, min_eq_right hsu,
    max_eq_right hnu, max_self]
  ring

/-- The causal representative of the real-time gap at a cut. -/
def pastGapRead (q ρ μ : ℝ) (B : ℝ → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  limUnder atTop fun n : ℕ => gapPath q ρ μ π (pastGapNoise B s n) ω (s + (n : ℝ)).toNNReal

theorem measurable_pastGapRead {q ρ μ : ℝ} (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (s : ℝ) :
    Measurable[entrancePastSpace B s] (pastGapRead q ρ μ B s) := by
  letI : MeasurableSpace Ω := entrancePastSpace B s
  apply (StronglyMeasurable.limUnder (l := atTop) (fun n => ?_)).measurable
  have ha : 0 < (ρ + 2) / 2 := by linarith
  let F := natFilt (measurable_pastGapNoise B s n)
  have h := (gLim_measurable (m := q * μ) (e := -Real.sqrt q) (x := π) F
    (natFilt_adapted (measurable_pastGapNoise B s n)) (continuous_pastGapNoise hBc s n) ha
      (s + (n : ℝ)).toNNReal).mono (F.le _) le_rfl
  exact h.stronglyMeasurable

/-- The measurable finite-window construction agrees almost surely with its
causal representative at every fixed real cut. -/
theorem ae_pastGapRead_eq {P : Measure Ω} [IsProbabilityMeasure P] {q ρ μ : ℝ}
    (hρ : -2 < ρ) {B : ℝ → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (s : ℝ) :
    pastGapRead q ρ μ B s =ᵐ[P] fun ω => entranceGap q ρ μ B ω s := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  have hπ : π ∈ Icc (0 : ℝ) (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hBnm (n : ℕ) (u : ℝ≥0) : Measurable (entranceIncrement B n u) := (hBm _).sub (hBm _)
  have hBnc (n : ℕ) (ω : Ω) : Continuous (fun u => entranceIncrement B n u ω) :=
    ((hBc ω).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hfin : ∀ᵐ ω ∂P, ∀ n, Fin q ρ μ π (entranceIncrement B n) ω :=
    ae_all_iff.2 fun n => measure_not_fin (hB n) (hBnm n) (hBnc n) hρ hπ
  filter_upwards [hfin, ae_entranceGap_uniform (q := q) (μ := μ) hρ hBm hBc hB] with ω hω hlim
  obtain ⟨N, hN⟩ := exists_nat_ge (-s)
  unfold pastGapRead
  apply Tendsto.limUnder_eq
  apply ((hlim.2.2 s).tendsto_at (mem_Ici.2 le_rfl)).congr'
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hs : -(n : ℝ) ≤ s := by linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]
  have he : gapPath q ρ μ π (pastGapNoise B s n) ω (s + (n : ℝ)).toNNReal =
      gapPath q ρ μ π (entranceIncrement B n) ω (s + (n : ℝ)).toNNReal := by
    exact gLim_congr (continuous_pastGapNoise hBc s n) (hBnc n) ha
      (fun u hu => pastGapNoise_eq hs hu ω) le_rfl
  change entranceGapApprox q ρ μ B n s ω = gapPath q ρ μ π (pastGapNoise B s n) ω (s + (n : ℝ)).toNNReal
  rw [he]
  simp [entranceGapApprox, radProc, hω n, Radial.oneGap, OneRad.build]

/-- The limiting sided gap at the cut is independent of future Brownian
increments, using the causal representative. -/
theorem indep_entranceGap_future {P : Measure Ω} [IsProbabilityMeasure P] {q ρ μ : ℝ}
    (hρ : -2 < ρ) {B : ℝ → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (s : ℝ) :
    IndepFun (fun ω => entranceGap q ρ μ B ω s) (fun ω t => entranceFuture B s t ω) P := by
  have hc := measurable_pastGapRead (q := q) (μ := μ) hρ hBc s
  have hi := indep_entranceFuture_past hBm hB s
  have hd : IndepFun (pastGapRead q ρ μ B s) (fun ω t => entranceFuture B s t ω) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hi hc.comap_le
  exact hd.congr (ae_pastGapRead_eq hρ hBm hBc hB s) (EventuallyEq.rfl)

end IGBlueprint.Lib.N20_0
