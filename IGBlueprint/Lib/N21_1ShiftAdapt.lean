import IGBlueprint.Lib.N2_2Ito3
import IGBlueprint.Lib.N21_1PairRestartGlue

/-!
# Node 21.1, Fact 5: the restarted integrand is admissible

For an admissible integrand `g` of a filtration `𝓗` (`IsIntegrand`), the primitive of `g` is adapted
(`stronglyMeasurable_prim`). Hence `g` read after a stopping time `T` and killed on `{ℓ ≤ T}` is
admissible for the restarted filtration, with the same energy bound (`isIntegrand_shift`). The error
of the `m`-th step function is admissible too (`isIntegrand_stepErr`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Shift

open IGBlueprint.Lib.N2_2Avg IGBlueprint.Lib.N2_2Ito
open InteractingSLE InteractingSLE.Sec2.Restart

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}
  {g : Ω → ℝ → ℝ} {K : ℝ}

/-- The primitive of the integrand. -/
def prim (g : Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := ∫ u in (0 : ℝ)..t, g ω u

theorem prim_gridT (hg : IsIntegrand 𝓗 g K) (n M : ℕ) (ω : Ω) :
    prim g (gridT n M) ω = ∑ i ∈ Finset.range (M + 1), avgB n (g ω) i * mesh n := by
  have hδ := (mesh_pos n).ne'
  unfold prim
  rw [coe_gridT]
  induction M with
  | zero => simp [grid_zero, avgB_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih, avgB, Nat.add_sub_cancel, div_mul_cancel₀ _ hδ]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_memLp (hg.memLp ω) le_rfl (grid_nonneg n M))
      (intervalIntegrable_of_memLp (hg.memLp ω) (grid_nonneg n M) (grid_mono n (Nat.le_succ M)))).symm

theorem continuous_prim (hg : IsIntegrand 𝓗 g K) (ω : Ω) : Continuous (prim g · ω) := by
  -- extend by zero to a locally integrable function on the line
  set f : ℝ → ℝ := (Ioi 0).indicator (g ω) with hf
  have hfi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => by
    have h0 : ∀ c : ℝ, 0 ≤ c → IntegrableOn (g ω) (Ioc 0 c) := fun c hc =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).1
        (intervalIntegrable_of_memLp (hg.memLp ω) le_rfl hc)
    have h1 : IntegrableOn f (uIoc a b) := by
      have hsub : uIoc a b ∩ Ioi 0 ⊆ Ioc 0 (max 0 (max a b)) := fun u hu =>
        ⟨hu.2, hu.1.2.trans (le_max_right _ _)⟩
      rw [hf, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi, inter_comm]
      exact (h0 _ (le_max_left _ _)).mono_set hsub
    exact intervalIntegrable_iff.2 h1
  have he : (prim g · ω) = fun t : ℝ≥0 => ∫ u in (0 : ℝ)..t, f u := by
    funext t
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le t.coe_nonneg] at hu
    exact (indicator_of_mem (mem_Ioi.2 hu.1) _).symm
  rw [he]
  exact (intervalIntegral.continuous_primitive hfi 0).comp NNReal.continuous_coe

/-- **The primitive of an admissible integrand is adapted.** -/
theorem stronglyMeasurable_prim (hg : IsIntegrand 𝓗 g K) (t : ℝ≥0) :
    StronglyMeasurable[𝓗 t] (prim g t) := by
  set N : ℕ → ℕ := fun n => ⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ with hN
  have hp : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hm : ∀ n, mesh n * ((n : ℝ) + 1) = 1 := fun n => inv_mul_cancel₀ (hp n).ne'
  have h1 : ∀ n, grid n (N n) ≤ t := fun n => by
    have := Nat.floor_le (mul_nonneg t.2 (hp n).le)
    calc grid n (N n) ≤ (t : ℝ) * ((n : ℝ) + 1) * mesh n :=
          mul_le_mul_of_nonneg_right this (mesh_pos n).le
      _ = t := by rw [mul_assoc, mul_comm ((n : ℝ) + 1), hm, mul_one]
  have h2 : ∀ n, (t : ℝ) ≤ grid n (N n) + mesh n := fun n => by
    have := (Nat.lt_floor_add_one ((t : ℝ) * ((n : ℝ) + 1))).le
    calc (t : ℝ) = (t : ℝ) * ((n : ℝ) + 1) * mesh n := by
          rw [mul_assoc, mul_comm ((n : ℝ) + 1), hm, mul_one]
      _ ≤ ((N n : ℝ) + 1) * mesh n := mul_le_mul_of_nonneg_right this (mesh_pos n).le
      _ = _ := by simp only [grid]; ring
  have hmesh : Tendsto mesh atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simp only [one_div] at this
    exact this
  have hlim : Tendsto (fun n => gridT n (N n)) atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    simp only [coe_gridT]
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hmesh
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h1 n, h2 n, mesh_pos n]
  refine @stronglyMeasurable_of_tendsto _ _ _ (𝓗 t) _ _ atTop _ _
    (fun n => prim g (gridT n (N n))) _ (fun n => ?_)
    (tendsto_pi_nhds.2 fun ω => ((continuous_prim hg ω).tendsto t).comp hlim)
  have hle : gridT n (N n) ≤ t := h1 n
  have e : prim g (gridT n (N n)) =
      fun ω => ∑ i ∈ Finset.range (N n + 1), avgB n (g ω) i * mesh n :=
    funext fun ω => prim_gridT hg n (N n) ω
  rw [e]
  refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
  have hi' : gridT n i ≤ t :=
    (gridT_mono n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).trans hle
  exact ((hg.adapted n i).mono (𝓗.mono hi')).mul_const _

theorem isStronglyProgressive_prim (hg : IsIntegrand 𝓗 g K) : IsStronglyProgressive 𝓗 (prim g) :=
  isStronglyProgressive_of_rightContinuous (stronglyMeasurable_prim hg)
    fun ω _ => (continuous_prim hg ω).continuousWithinAt

/-! ### Reading after `T` -/

/-- The integrand after `T`, killed on `{ℓ ≤ T}`. -/
def shiftI (T : Ω → ℝ≥0) (ℓ : Ω → ℝ≥0∞) (g : Ω → ℝ → ℝ) (ω : Ω) (u : ℝ) : ℝ :=
  if (T ω : ℝ≥0∞) < ℓ ω then g ω (T ω + u) else 0

theorem shiftI_sq (T : Ω → ℝ≥0) (ℓ : Ω → ℝ≥0∞) (g : Ω → ℝ → ℝ) (ω : Ω) (u : ℝ) :
    shiftI T ℓ g ω u ^ 2 = shiftI T ℓ (fun ω u => g ω u ^ 2) ω u := by
  unfold shiftI; split_ifs <;> simp

theorem map_shift (a : ℝ) :
    MeasurePreserving (fun u : ℝ => a + u) (volume.restrict (Ioi 0)) (volume.restrict (Ioi a)) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) a).restrict_preimage
    (measurableSet_Ioi (a := a))
  have e : (fun u : ℝ => a + u) ⁻¹' Ioi a = Ioi 0 := by ext u; simp
  rwa [e] at h

theorem memLp_shiftI {T : Ω → ℝ≥0} {ℓ : Ω → ℝ≥0∞} {ω : Ω}
    (hg : MemLp (g ω) 2 (volume.restrict (Ioi 0))) :
    MemLp (shiftI T ℓ g ω) 2 (volume.restrict (Ioi 0)) := by
  by_cases h : (T ω : ℝ≥0∞) < ℓ ω
  · have e : shiftI T ℓ g ω = g ω ∘ fun u => (T ω : ℝ) + u := by funext u; simp [shiftI, h]
    rw [e]
    exact (hg.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (T ω).2)
      le_rfl)).comp_measurePreserving (map_shift _)
  · have e : shiftI T ℓ g ω = fun _ => 0 := by funext u; simp [shiftI, h]
    rw [e]; exact MemLp.zero'

theorem integral_shiftI_sq_le {T : Ω → ℝ≥0} {ℓ : Ω → ℝ≥0∞} {ω : Ω}
    (hg : MemLp (g ω) 2 (volume.restrict (Ioi 0))) :
    ∫ u in Ioi 0, shiftI T ℓ g ω u ^ 2 ≤ ∫ u in Ioi 0, g ω u ^ 2 := by
  by_cases h : (T ω : ℝ≥0∞) < ℓ ω
  · have e : (fun u => shiftI T ℓ g ω u ^ 2) = fun u => (fun v => g ω v ^ 2) ((T ω : ℝ) + u) := by
      funext u; simp [shiftI, h]
    rw [e]
    refine ((map_shift (T ω : ℝ)).integral_comp (measurableEmbedding_addLeft _)
      (fun v => g ω v ^ 2)).trans_le ?_
    exact setIntegral_mono_set hg.integrable_sq (Eventually.of_forall fun u => sq_nonneg _)
      (Eventually.of_forall (Ioi_subset_Ioi (T ω).2))
  · have e : (fun u => shiftI T ℓ g ω u ^ 2) = fun _ => 0 := by funext u; simp [shiftI, h]
    rw [e, integral_zero]
    exact integral_nonneg fun u => sq_nonneg _

theorem avgB_shiftI (hg : IsIntegrand 𝓗 g K) (T : Ω → ℝ≥0) (ℓ : Ω → ℝ≥0∞) (n i : ℕ) (ω : Ω) :
    avgB n (shiftI T ℓ g ω) i = if (T ω : ℝ≥0∞) < ℓ ω then
      (prim g (T ω + gridT n i) ω - prim g (T ω + gridT n (i - 1)) ω) / mesh n else 0 := by
  by_cases h : (T ω : ℝ≥0∞) < ℓ ω
  · have e : shiftI T ℓ g ω = fun u => g ω ((T ω : ℝ) + u) := by funext u; simp [shiftI, h]
    have h0 : ∀ k, (0 : ℝ) ≤ (T ω : ℝ) + grid n k := fun k => add_nonneg (T ω).2 (grid_nonneg n k)
    rw [ite_eq_left h, e]
    unfold avgB prim
    rw [intervalIntegral.integral_comp_add_left (fun v => g ω v)]
    simp only [NNReal.coe_add, coe_gridT]
    congr 1
    rw [eq_sub_iff_add_eq, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_memLp (hg.memLp ω) le_rfl (h0 _))
      (intervalIntegrable_of_memLp (hg.memLp ω) (h0 _)
        (by linarith [grid_mono n (Nat.sub_le i 1)]))
  · have e : shiftI T ℓ g ω = fun _ => 0 := by funext u; simp [shiftI, h]
    rw [ite_eq_right h, e]; simp [avgB]

/-- **The integrand after a stopping time is admissible for the restarted filtration.** -/
theorem isIntegrand_shift (hg : IsIntegrand 𝓗 g K) {T : Ω → ℝ≥0} {ℓ : Ω → ℝ≥0∞}
    (hT : IsStoppingTime 𝓗 fun ω => (T ω : WithTop ℝ≥0)) (hℓ : IsStoppingTime 𝓗 ℓ) :
    IsIntegrand (restartFiltration 𝓗 T hT) (shiftI T ℓ g) K := by
  refine ⟨fun ω => memLp_shiftI (hg.memLp ω), fun ω =>
    (integral_shiftI_sq_le (hg.memLp ω)).trans (hg.bound ω), fun n i => ?_⟩
  have hG := isStronglyProgressive_prim hg
  have h1 := measurable_restart_eval hG hT (gridT n i)
  have h2 := (measurable_restart_eval hG hT (gridT n (i - 1))).mono
    ((restartFiltration 𝓗 T hT).mono (gridT_mono n (Nat.sub_le i 1))) le_rfl
  have hset : MeasurableSet[restartFiltration 𝓗 T hT (gridT n i)]
      {ω | (T ω : ℝ≥0∞) < ℓ ω} := by
    have h := hℓ.measurableSet_stopping_time_le hT
    have h' := measurableSpace_le_restartFiltration hT (gridT n i) _ h.compl
    convert h' using 1
    ext ω
    exact (not_le (a := ℓ ω) (b := (T ω : ℝ≥0∞))).symm
  have e : (fun ω => avgB n (shiftI T ℓ g ω) i) = fun ω => if (T ω : ℝ≥0∞) < ℓ ω then
      (prim g (T ω + gridT n i) ω - prim g (T ω + gridT n (i - 1)) ω) / mesh n else 0 :=
    funext fun ω => avgB_shiftI hg T ℓ n i ω
  rw [e]
  refine Measurable.stronglyMeasurable ?_
  exact Measurable.ite hset ((h1.sub h2).div_const _) measurable_const

/-! ### The error of the step functions -/

theorem memLp_stepF (m : ℕ) (f : ℝ → ℝ) : MemLp (stepF m f) 2 (volume.restrict (Ioi 0)) :=
  (memLp_two_iff_integrable_sq (measurable_stepF m f).aestronglyMeasurable).2
    (integrable_stepF_sq m f).integrableOn

/-- The error of the `m`-th step function. -/
def stepErr (m : ℕ) (g : Ω → ℝ → ℝ) (ω : Ω) (u : ℝ) : ℝ := stepF m (g ω) u - g ω u

theorem avgB_stepF (n m i : ℕ) (f : ℝ → ℝ) :
    avgB n (stepF m f) i = ∑ j ∈ Finset.range ((m + 1) ^ 2),
      avgB m f j * (volume.real (blk m j ∩ Ioc (grid n (i - 1)) (grid n i)) / mesh n) := by
  unfold avgB stepF
  rw [intervalIntegral.integral_of_le (grid_mono n (Nat.sub_le i 1)), integral_finsetSum,
    Finset.sum_div]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, measureReal_restrict_apply
      measurableSet_Ioc]
    unfold blk avgB
    ring
  · intro j _
    exact ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const
      (volume_blk_lt_top m j).ne)).integrableOn

theorem isIntegrand_stepErr (hg : IsIntegrand 𝓗 g K) (m : ℕ) :
    IsIntegrand 𝓗 (stepErr m g) (4 * K) := by
  refine ⟨fun ω => (memLp_stepF m (g ω)).sub (hg.memLp ω), fun ω =>
    setIntegral_sq_stepF_sub_self_le (hg.memLp ω) (hg.bound ω) m, fun n i => ?_⟩
  have e : (fun ω => avgB n (stepErr m g ω) i) = fun ω => (∑ j ∈ Finset.range ((m + 1) ^ 2),
      avgB m (g ω) j * (volume.real (blk m j ∩ Ioc (grid n (i - 1)) (grid n i)) / mesh n)) -
        avgB n (g ω) i := by
    funext ω
    rw [← avgB_stepF]
    have hle := grid_mono n (Nat.sub_le i 1)
    unfold avgB stepErr
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_of_memLp (memLp_stepF m _) (grid_nonneg n _) hle)
      (intervalIntegrable_of_memLp (hg.memLp ω) (grid_nonneg n _) hle), sub_div]
  rw [e]
  refine (Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_).sub (hg.adapted n i)
  by_cases h : gridT m j ≤ gridT n i
  · exact ((hg.adapted m j).mono (𝓗.mono h)).mul_const _
  · have hvol : blk m j ∩ Ioc (grid n (i - 1)) (grid n i) = ∅ := by
      ext u
      simp only [blk, mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      have : grid n i < grid m j := not_le.1 h
      linarith [h1.1]
    simp only [hvol, measureReal_empty, zero_div, mul_zero]
    exact stronglyMeasurable_const

end IGBlueprint.Lib.N21_1Shift
