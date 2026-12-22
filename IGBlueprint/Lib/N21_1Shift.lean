import IGBlueprint.Lib.N21_1PartsDefs
import IGBlueprint.Lib.N21_1ShiftPath
import IGBlueprint.Lib.N21_1ShiftApprox

/-!
# Node 21.1, Fact 5: restarting a stochastic integral at a stopping time

`main` proves `N21_1Parts.ShiftLemma`. For the `m`-th step function of the integrand the restarted
sums converge, for every sample, to the difference of the `m`-th sums stopped at `ℓ` and at `T ∧ ℓ`
(`tendsto_shift_step`): this is only the continuity of the path. The error made by replacing the
integrand by its `m`-th step function is small in `L²`, uniformly in the grid, by the isometry for
the restarted Brownian motion in the restarted filtration.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Shift

open IGBlueprint.Lib.N2_2Avg IGBlueprint.Lib.N2_2Ito
open InteractingSLE InteractingSLE.Sec2.Restart QuantumZipper.StrongMarkov
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ}

/-! ### Stopped paths -/

theorem stopped_apply (B : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess B σ t ω = B (min (t : ℝ≥0∞) (σ ω)).toNNReal ω := by
  rw [toNNReal_eq_untopA (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
  rfl

theorem continuous_stopped {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB : Continuous (B · ω))
    (σ : Ω → ℝ≥0∞) : Continuous (stoppedProcess B σ · ω) := by
  simp_rw [stopped_apply]
  refine hB.comp (continuous_iff_continuousAt.2 fun t => ?_)
  exact (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp
    (ENNReal.continuous_coe.min continuous_const).continuousAt

/-- The restarted stopped path at the shifted time is a difference of two stopped paths. -/
theorem stopped_shift (B : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0) (ℓ : Ω → ℝ≥0∞) {ω : Ω}
    (h : (T ω : ℝ≥0∞) < ℓ ω) (t : ℝ≥0) :
    stoppedProcess (smShift B T) (fun ω => ℓ ω - (T ω : ℝ≥0∞)) (t - T ω) ω =
      stoppedProcess B ℓ t ω - stoppedProcess B (fun ω => min (T ω : ℝ≥0∞) (ℓ ω)) t ω := by
  refine (stopped_apply (smShift B T) (fun ω => ℓ ω - (T ω : ℝ≥0∞)) (t - T ω) ω).trans
    (Eq.trans ?_ (congrArg₂ (· - ·) (stopped_apply B ℓ t ω)
      (stopped_apply B (fun ω => min (T ω : ℝ≥0∞) (ℓ ω)) t ω)).symm)
  show B (T ω + (min ((t - T ω : ℝ≥0) : ℝ≥0∞) (ℓ ω - (T ω : ℝ≥0∞))).toNNReal) ω - B (T ω) ω =
    B (min (t : ℝ≥0∞) (ℓ ω)).toNNReal ω -
      B (min (t : ℝ≥0∞) (min (T ω : ℝ≥0∞) (ℓ ω))).toNNReal ω
  rw [min_eq_left h.le]
  rcases le_total t (T ω) with ht | ht
  · have ht' : (t : ℝ≥0∞) ≤ T ω := ENNReal.coe_le_coe.2 ht
    rw [tsub_eq_zero_of_le ht, min_eq_left ht', min_eq_left (ht'.trans h.le)]
    simp
  · have ht' : (T ω : ℝ≥0∞) ≤ t := ENNReal.coe_le_coe.2 ht
    obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ≥0∞) = min (t : ℝ≥0∞) (ℓ ω) :=
      ⟨_, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))⟩
    have hTa : T ω ≤ a := ENNReal.coe_le_coe.1 (ha ▸ le_min ht' h.le)
    have e : min (((t - T ω : ℝ≥0) : ℝ≥0∞)) (ℓ ω - (T ω : ℝ≥0∞)) = ((a - T ω : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_sub, ENNReal.coe_sub, ha]
      have hmono : Monotone fun x : ℝ≥0∞ => x - (T ω : ℝ≥0∞) := fun _ _ hxy =>
        tsub_le_tsub_right hxy _
      exact hmono.map_min.symm
    rw [e, min_eq_right ht', ← ha, ENNReal.toNNReal_coe, ENNReal.toNNReal_coe, ENNReal.toNNReal_coe,
      add_tsub_cancel_of_le hTa]

/-! ### The restarted Brownian motion -/

theorem isStoppingTime_rest {T : Ω → ℝ≥0} {ℓ : Ω → ℝ≥0∞}
    (hT : IsStoppingTime 𝓗 fun ω => (T ω : WithTop ℝ≥0)) (hℓ : IsStoppingTime 𝓗 ℓ) :
    IsStoppingTime (restartFiltration 𝓗 T hT) fun ω => ℓ ω - (T ω : ℝ≥0∞) := by
  intro s
  have h := hℓ.measurableSet_stopping_time_le (isStoppingTime_add_const hT s)
  rw [restartFiltration_apply]
  convert h using 1
  ext ω
  show ℓ ω - (T ω : ℝ≥0∞) ≤ (s : ℝ≥0∞) ↔ ℓ ω ≤ ((T ω + s : ℝ≥0) : ℝ≥0∞)
  rw [ENNReal.coe_add, tsub_le_iff_left]

theorem isSqMart_restart [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) {T : Ω → ℝ≥0}
    {ℓ : Ω → ℝ≥0∞} (hT : IsStoppingTime (filt F P) fun ω => (T ω : WithTop ℝ≥0))
    (hℓ : IsStoppingTime (filt F P) ℓ) :
    IsSqMart (restartFiltration (filt F P) T hT) P
      (stoppedProcess (smShift B T) fun ω => ℓ ω - (T ω : ℝ≥0∞))
      (clockA fun ω => ℓ ω - (T ω : ℝ≥0∞)) := by
  have hB' := N21_1Pair.filteredBrownian_restart
    (Ito.isFilteredBrownianReal_usualAugmentation hB) hBc hT
  have hnull : ∀ t (N : Set Ω), MeasurableSet N → P N = 0 →
      MeasurableSet[restartFiltration (filt F P) T hT t] N := fun t N hN h0 =>
    (restartFiltration (filt F P) T hT).mono bot_le _ (N21_1Pair.null_restart hT
      (fun A hA hA0 => Ito.measurableSet_usualAugmentation_of_null hA hA0 0) N hN h0)
  have hc : ∀ ω, Continuous (smShift B T · ω) := fun ω =>
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hX := isSqMart_stoppedNoise hB' hnull (G := univ) MeasurableSet.univ (by simp)
    (fun ω _ => hc ω) (isStoppingTime_rest hT hℓ)
  have he : WholeField.noiseOn (smShift B T) univ = smShift B T := by
    funext t ω; simp [WholeField.noiseOn]
  rwa [he] at hX

/-! ### Step functions -/

/-- **For the `m`-th step function the restarted sums converge at every sample.** -/
theorem tendsto_shift_step {B : ℝ≥0 → Ω → ℝ} (hBc : ∀ ω, Continuous (B · ω)) (T : Ω → ℝ≥0)
    (ℓ : Ω → ℝ≥0∞) (g : Ω → ℝ → ℝ) (m : ℕ) (ω : Ω) :
    Tendsto (fun n => predSum (stoppedProcess (smShift B T) fun ω => ℓ ω - (T ω : ℝ≥0∞))
        (shiftI T ℓ fun ω => stepF m (g ω)) n ω) atTop
      (𝓝 (predSum (stoppedProcess B ℓ) g m ω -
        predSum (stoppedProcess B fun ω => min (T ω : ℝ≥0∞) (ℓ ω)) g m ω)) := by
  have hc : Continuous (smShift B T · ω) :=
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  by_cases h : (T ω : ℝ≥0∞) < ℓ ω
  · have e : shiftI T ℓ (fun ω => stepF m (g ω)) ω = fun u => stepF m (g ω) (T ω + u) := by
      funext u; simp [shiftI, h]
    have ht := tendsto_detSum_shift
      (continuous_stopped hc fun ω => ℓ ω - (T ω : ℝ≥0∞)) (T ω) m (g ω)
    rw [← e] at ht
    have hv : (∑ j ∈ Finset.range ((m + 1) ^ 2), avgB m (g ω) j *
        (stoppedProcess (smShift B T) (fun ω => ℓ ω - (T ω : ℝ≥0∞)) (gridT m (j + 1) - T ω) ω -
          stoppedProcess (smShift B T) (fun ω => ℓ ω - (T ω : ℝ≥0∞)) (gridT m j - T ω) ω)) =
        predSum (stoppedProcess B ℓ) g m ω -
          predSum (stoppedProcess B fun ω => min (T ω : ℝ≥0∞) (ℓ ω)) g m ω := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_sub_distrib _ _)
      refine (congrArg (avgB m (g ω) j * ·) (congrArg₂ (· - ·)
        (stopped_shift B T ℓ h (gridT m (j + 1))) (stopped_shift B T ℓ h (gridT m j)))).trans ?_
      simp only [coef]
      ring
    exact hv ▸ ht
  · have e : shiftI T ℓ (fun ω => stepF m (g ω)) ω = fun _ => 0 := by funext u; simp [shiftI, h]
    have e1 : ∀ t, stoppedProcess B (fun ω => min (T ω : ℝ≥0∞) (ℓ ω)) t ω =
        stoppedProcess B ℓ t ω := fun t =>
      ((stopped_apply B (fun ω => min (T ω : ℝ≥0∞) (ℓ ω)) t ω).trans (congrArg
        (fun a : ℝ≥0∞ => B (min (t : ℝ≥0∞) a).toNNReal ω) (min_eq_right (not_lt.1 h)))).trans
        (stopped_apply B ℓ t ω).symm
    have e2 : ∀ n, predSum (stoppedProcess (smShift B T) fun ω => ℓ ω - (T ω : ℝ≥0∞))
        (shiftI T ℓ fun ω => stepF m (g ω)) n ω = 0 := fun n => by
      simp only [predSum, elemSum, coef, e]
      exact Finset.sum_eq_zero fun i _ => by simp [avgB]
    simp_rw [e2]
    simp only [predSum, elemSum, coef, e1, sub_self]
    exact tendsto_const_nhds

theorem avgB_shift_split {K : ℝ} {g : Ω → ℝ → ℝ} (hg : IsIntegrand 𝓗 g K) (T : Ω → ℝ≥0)
    (ℓ : Ω → ℝ≥0∞) (m n i : ℕ) (ω : Ω) :
    avgB n (shiftI T ℓ g ω) i = avgB n (shiftI T ℓ (fun ω => stepF m (g ω)) ω) i -
      avgB n (shiftI T ℓ (stepErr m g) ω) i := by
  have e : shiftI T ℓ (stepErr m g) ω =
      fun u => shiftI T ℓ (fun ω => stepF m (g ω)) ω u - shiftI T ℓ g ω u := by
    funext u; unfold shiftI stepErr; split_ifs <;> simp
  have hle := grid_mono n (Nat.sub_le i 1)
  have h1 : MemLp (shiftI T ℓ (fun ω => stepF m (g ω)) ω) 2 (volume.restrict (Ioi 0)) :=
    memLp_shiftI (g := fun ω => stepF m (g ω)) (memLp_stepF m (g ω))
  have h2 := memLp_shiftI (T := T) (ℓ := ℓ) (hg.memLp ω)
  rw [e]
  unfold avgB
  rw [intervalIntegral.integral_sub (intervalIntegrable_of_memLp h1 (grid_nonneg n _) hle)
    (intervalIntegrable_of_memLp h2 (grid_nonneg n _) hle)]
  ring

/-! ### The theorem -/

/-- **Fact 5 of node 21.1: restarting a stochastic integral at a stopping time.** -/
theorem main : N21_1Parts.ShiftLemma := by
  intro Ω mΩ P _ F B hB hBc ℓ T hℓ hT g K hg I J hI hJ
  have hT' : IsStoppingTime (filt F P) fun ω => (T ω : WithTop ℝ≥0) := hT
  set X := stoppedProcess (smShift B T) fun ω => ℓ ω - (T ω : ℝ≥0∞) with hXdef
  have hX := isSqMart_restart hB hBc hT' hℓ
  have hτm : Measurable fun ω => ℓ ω - (T ω : ℝ≥0∞) := (isStoppingTime_rest hT' hℓ).measurable'
  have hgs := isIntegrand_shift hg hT' hℓ
  have hes := fun m => isIntegrand_shift (isIntegrand_stepErr hg m) hT' hℓ
  have hZ2 : ∀ n, MemLp (predSum X (shiftI T ℓ g) n) 2 P := fun n =>
    hX.memLp_elemSum (hgs.adapted n) (hgs.abs_coef_le n)
  have hV2 : ∀ m n, MemLp (predSum X (shiftI T ℓ (stepErr m g)) n) 2 P := fun m n =>
    hX.memLp_elemSum ((hes m).adapted n) ((hes m).abs_coef_le n)
  have hsplit : ∀ m n ω, predSum X (shiftI T ℓ g) n ω =
      predSum X (shiftI T ℓ fun ω => stepF m (g ω)) n ω -
        predSum X (shiftI T ℓ (stepErr m g)) n ω := fun m n ω => by
    simp only [predSum, elemSum, coef]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [avgB_shift_split hg T ℓ m n i ω, sub_mul]
  have hU : ∀ m, TendstoInMeasure P (fun n => predSum X (shiftI T ℓ fun ω => stepF m (g ω)) n) atTop
      (fun ω => predSum (stoppedProcess B ℓ) g m ω -
        predSum (stoppedProcess B fun ω => min (T ω : ℝ≥0∞) (ℓ ω)) g m ω) := fun m => by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_)
      (Eventually.of_forall fun ω => tendsto_shift_step hBc T ℓ g m ω)
    refine ((hZ2 n).add (hV2 m n)).aestronglyMeasurable.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply]
    rw [hsplit m n ω, sub_add_cancel]
  have hVa : ∀ m n, ∫ ω, predSum X (shiftI T ℓ (stepErr m g)) n ω ^ 2 ∂P ≤
      ∫ ω, (∫ u in Ioi 0, stepErr m g ω u ^ 2) ∂P := fun m n =>
    integral_sq_predSum_le hX hτm (hes m) (integrable_errEnergy hg m)
      (fun ω => integral_shiftI_sq_le ((isIntegrand_stepErr hg m).memLp ω)) n
  exact tendstoInMeasure_of_approx hsplit hU (tendstoInMeasure_sub hI hJ) hV2 hVa (tendsto_errEnergy hg)

end IGBlueprint.Lib.N21_1Shift
