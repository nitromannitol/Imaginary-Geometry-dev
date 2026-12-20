import IGBlueprint.Lib.N4_1AmbientMartingaleCut
import IGBlueprint.Lib.N2_2Act
import InteractingSLE.Spec.Ito.GenCvTimeChange

/-! The actual moving-average integral at a terminal stop projects
to its value at any earlier stopping time. The argument first samples
one finite adapted grid and then takes its L² limit. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Avg

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} [Approximable F P] {B : ℝ≥0 → Ω → ℝ}

/-- The deterministic grid process with stopped partial final cell. -/
def ambientGridProcess (B : ℝ≥0 → Ω → ℝ) (g : Ω → ℝ → ℝ) (n : ℕ) (r : ℝ≥0) (ω : Ω) :=
  ∑ i ∈ Finset.range ((n+1)^2),
    ambientMartCut B (coef g n i) (gridT n i) (gridT n (i+1)) r ω

theorem martingale_ambientGridProcess (hB : Martingale B F P) {g : Ω → ℝ → ℝ} {K : ℝ}
    (hg : IsIntegrand F g K) (n : ℕ) : Martingale (ambientGridProcess B g n) F P := by
  have hm (S : Finset ℕ) : Martingale (fun r ω => ∑ i ∈ S,
    ambientMartCut B (coef g n i) (gridT n i) (gridT n (i+1)) r ω) F P := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (show Martingale (fun _ _ => (0:ℝ)) F P from martingale_zero ℝ F P)
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (martingale_ambientMartCut hB (gridT_mono n (Nat.le_succ i)) (hg.adapted n i)
        (hg.abs_coef_le n i)).add ih
  exact hm _

theorem continuous_ambientGridProcess (hBc : ∀ ω, Continuous (B · ω))
    (g : Ω → ℝ → ℝ) (n : ℕ) (ω : Ω) : Continuous (ambientGridProcess B g n · ω) := by
  unfold ambientGridProcess ambientMartCut
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (((hBc ω).comp (continuous_id.min continuous_const)).sub ((hBc ω).comp (continuous_id.min continuous_const)))

/-- Stopping the grid process at the minimum of the terminal stop
and deterministic grid horizon exactly reads the blueprint block sum. -/
theorem ambientGridProcess_read (g : Ω → ℝ → ℝ) (n : ℕ) (τ : Ω → WithTop ℝ≥0) :
    stoppedValue (ambientGridProcess B g n)
      (fun ω => min (τ ω) (gridT n ((n+1)^2) : WithTop ℝ≥0)) =
      predSum (stoppedProcess B τ) g n := by
  funext ω
  unfold stoppedValue ambientGridProcess predSum elemSum ambientMartCut
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i+1 ≤ (n+1)^2 := Finset.mem_range.1 hi
  have he (j : ℕ) (hj : j ≤ (n+1)^2) :
      min ((min (τ ω) (gridT n ((n+1)^2) : WithTop ℝ≥0) : WithTop ℝ≥0).untopA) (gridT n j) =
      (min (gridT n j : WithTop ℝ≥0) (τ ω)).untopA := by
    let q : WithTop ℝ≥0 := min (τ ω : WithTop ℝ≥0) (gridT n ((n+1)^2) : WithTop ℝ≥0)
    have hq : q ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.1 hq
    symm at hr
    change min q.untopA (gridT n j) = _
    rw [hr]
    have hle : (gridT n j : WithTop ℝ≥0) ≤ gridT n ((n+1)^2) :=
      WithTop.coe_le_coe.2 (gridT_mono n hj)
    have hh : min (r : WithTop ℝ≥0) (gridT n j : WithTop ℝ≥0) = min (gridT n j : WithTop ℝ≥0) (τ ω) := by
      rw [← hr]
      unfold q
      rw [min_assoc,min_eq_right hle,min_comm]
    exact congrArg (fun x : WithTop ℝ≥0 => x.untopA) hh

  simp only [stoppedProcess]
  rw [he i (Nat.le_of_succ_le hi'),he (i+1) hi']

/-- Optional sampling for the exact finite grid of the blueprint. -/
theorem ambient_predSum_condExp (hB : Martingale B F P) (hBc : ∀ ω, Continuous (B · ω))
    {g : Ω → ℝ → ℝ} {K : ℝ} (hg : IsIntegrand F g K)
    {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (hle : ∀ ω, τ ω ≤ σ ω) (n : ℕ) :
    P[predSum (stoppedProcess B σ) g n | hτ.measurableSpace] =ᵐ[P]
      predSum (stoppedProcess B τ) g n := by
  let T := gridT n ((n+1)^2)
  have h := (martingale_ambientGridProcess hB hg n).stoppedValue_min_ae_eq_condExp'
    (fun ω => (continuous_ambientGridProcess hBc g n ω).isRightContinuous)
    (hσ.min (isStoppingTime_const F T)) hτ (n := T) (fun ω => min_le_right _ _)
  have he : (fun ω => min (min (σ ω : WithTop ℝ≥0) (T : WithTop ℝ≥0)) (τ ω)) =
      fun ω => min (τ ω : WithTop ℝ≥0) (T : WithTop ℝ≥0) := by
    funext ω
    rw [min_right_comm,min_eq_right (hle ω)]
  change stoppedValue (ambientGridProcess B g n) (fun ω => min (min (σ ω : WithTop ℝ≥0) (T:WithTop ℝ≥0)) (τ ω)) =ᵐ[P]
    P[stoppedValue (ambientGridProcess B g n) (fun ω => min (σ ω : WithTop ℝ≥0) (T:WithTop ℝ≥0)) | hτ.measurableSpace] at h
  rw [he] at h
  change stoppedValue (ambientGridProcess B g n) (fun ω => min (τ ω) (gridT n ((n+1)^2):WithTop ℝ≥0)) =ᵐ[P]
    P[stoppedValue (ambientGridProcess B g n) (fun ω => min (σ ω) (gridT n ((n+1)^2):WithTop ℝ≥0)) | hτ.measurableSpace] at h
  rw [ambientGridProcess_read (B := B) g n τ,ambientGridProcess_read (B := B) g n σ] at h
  exact h.symm

/-- The stopped conditional projection persists when the exact
moving-average grid converges in L². -/
theorem ambient_integral_condExp (hB : Martingale B F P) (hBc : ∀ ω, Continuous (B · ω))
    {g : Ω → ℝ → ℝ} {K : ℝ} (hg : IsIntegrand F g K)
    {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (hle : ∀ ω, τ ω ≤ σ ω) {I J : Ω → ℝ}
    (hI : MemLp I 2 P) (hJ : MemLp J 2 P)
    (hSτ : ∀ n, MemLp (predSum (stoppedProcess B τ) g n) 2 P)
    (hSσ : ∀ n, MemLp (predSum (stoppedProcess B σ) g n) 2 P)
    (hIL : Tendsto (fun n => eLpNorm (predSum (stoppedProcess B τ) g n-I) 2 P) atTop (𝓝 0))
    (hJL : Tendsto (fun n => eLpNorm (predSum (stoppedProcess B σ) g n-J) 2 P) atTop (𝓝 0)) :
    P[J | hτ.measurableSpace] =ᵐ[P] I := by
  have hL : Tendsto (fun n => eLpNorm (predSum (stoppedProcess B τ) g n-P[J | hτ.measurableSpace]) 2 P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJL (fun _ => bot_le) ?_
    intro n
    change eLpNorm (predSum (stoppedProcess B τ) g n-P[J | hτ.measurableSpace]) 2 P ≤ _
    rw [← eLpNorm_congr_ae ((ambient_predSum_condExp hB hBc hg hτ hσ hle n).sub (EventuallyEq.refl _ _))]
    rw [← eLpNorm_congr_ae (condExp_sub ((hSσ n).integrable one_le_two) (hJ.integrable one_le_two) hτ.measurableSpace)]
    exact eLpNorm_condExp_le_eLpNorm _ one_le_two
  exact (tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (hSτ n).aestronglyMeasurable)
      hI.aestronglyMeasurable hIL)
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (hSτ n).aestronglyMeasurable)
      (hJ.condExp one_le_two).aestronglyMeasurable hL)).symm

end IGBlueprint.Lib.N4_1
