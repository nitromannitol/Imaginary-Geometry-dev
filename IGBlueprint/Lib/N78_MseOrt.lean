import IGBlueprint.Lib.N78_MsePts

/-!
# Node 78.1, the Markov step: `OrthStep`

The values of a harmonic function `u` at the exits from `A ⊆ B` are orthogonal: with a cutoff `F` of `u`, the process `F (Z (t ∧ τ))`, `τ` the exit from
`B`, is a bounded martingale; optional sampling at the exit from `A`, tested with its own value there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open InteractingSLE (IsPlanarBrownian exitTime exitPoint exitTime_mono exitPoint_mem_closure mem_of_lt_exitTime isStoppingTime_exitTime planarGen
  exists_cutoff_harmonic exists_bounds_of_hasCompactSupport martingale_min_const untopA_eq_toNNReal)

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {W : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ}

/-- The Dynkin martingale. -/
def dyn (F : ℂ → ℝ) (Z : ℝ≥0 → Ω → ℂ) (t : ℝ≥0) (ω : Ω) : ℝ := F (Z t ω) - ∫ r in (0 : ℝ)..(t : ℝ), planarGen F (Z r.toNNReal ω)

theorem dyn_eq (hZ : IsPlanarBrownian 𝓕 Z W) {F : ℂ → ℝ} (hF : ContDiff ℝ 3 F) {B : Set ℂ} (hg : ∀ x ∈ closure B, planarGen F x = 0) {ω : Ω} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ exitTime B (Z · ω)) : dyn F Z t ω = F (Z t ω) := by
  have hgc := InteractingSLE.PlanarBM.continuous_planarGen hF
  have hii := (hgc.comp ((hZ.continuous ω).comp continuous_real_toNNReal)).intervalIntegrable (μ := volume) 0 (t : ℝ)
  have hz : ∀ r ∈ Ioo (0 : ℝ) (t : ℝ), planarGen F (Z r.toNNReal ω) = 0 := fun r hr =>
    hg _ (subset_closure (mem_of_lt_exitTime (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe hr.1.le).2 hr.2)) ht)))
  have h0 : ∫ r in (0 : ℝ)..(t : ℝ), planarGen F (Z r.toNNReal ω) = 0 := by
    apply le_antisymm
    · have := intervalIntegral.integral_mono_on_of_le_Ioo (NNReal.coe_nonneg _) hii (intervalIntegrable_const (c := (0 : ℝ))) (fun r hr => (hz r hr).le)
      simpa using this
    · have := intervalIntegral.integral_mono_on_of_le_Ioo (NNReal.coe_nonneg _) (intervalIntegrable_const (c := (0 : ℝ))) hii (fun r hr => (hz r hr).ge)
      simpa using this
  unfold dyn
  rw [h0, sub_zero]

/-- The identity up to a fixed time. -/
theorem orth_time (hZ : IsPlanarBrownian 𝓕 Z W) {F : ℂ → ℝ} (hF : ContDiff ℝ 3 F) (hFc : HasCompactSupport F) {A B : Set ℂ} (oA : IsOpen A) (oB : IsOpen B)
    (hAB : A ⊆ B) (hg : ∀ x ∈ closure B, planarGen F x = 0) (T : ℝ≥0) :
    ∫ ω, F (Z (min (exitTime A (Z · ω)) (T : ℝ≥0∞)).toNNReal ω) * F (Z (min (exitTime B (Z · ω)) (T : ℝ≥0∞)).toNNReal ω) ∂W =
      ∫ ω, F (Z (min (exitTime A (Z · ω)) (T : ℝ≥0∞)).toNNReal ω) * F (Z (min (exitTime A (Z · ω)) (T : ℝ≥0∞)).toNNReal ω) ∂W := by
  have hP := hZ.isProbabilityMeasure
  obtain ⟨C, K, hD, hb⟩ := exists_bounds_of_hasCompactSupport hF hFc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hD 0).1
  have hgc := InteractingSLE.PlanarBM.continuous_planarGen hF
  have hgb : ∀ y, |planarGen F y| ≤ C := fun y => (InteractingSLE.PlanarBM.abs_planarGen_le F y).trans (hD y).2.1
  have hF0 : Integrable (fun ω => F (Z 0 ω)) W := Integrable.of_bound (hF.continuous.measurable.comp (hZ.measurable' 0)).aestronglyMeasurable K
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  have hM : Martingale (dyn F Z) 𝓕 W := hZ.martingale_dynkin hF hD hF0
  have hMc : ∀ ω, Continuous fun t => dyn F Z t ω := fun ω => (hF.continuous.comp (hZ.continuous ω)).sub
    ((intervalIntegral.continuous_primitive (fun _ _ => (hgc.comp ((hZ.continuous ω).comp continuous_real_toNNReal)).intervalIntegrable _ _) 0).comp
      NNReal.continuous_coe)
  have hMb : ∀ t ≤ T, ∀ ω, |dyn F Z t ω| ≤ K + C * T := fun t ht ω => by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (C := C) (f := fun r => planarGen F (Z r.toNNReal ω))
      (fun r _ => by rw [Real.norm_eq_abs]; exact hgb _)
    rw [sub_zero, abs_of_nonneg t.coe_nonneg, Real.norm_eq_abs] at h1
    have h2 : C * t ≤ C * T := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hC0
    refine (abs_sub _ _).trans ?_
    linarith [hb (Z t ω)]
  have hN := martingale_min_const hM T
  have hNc : ∀ ω, Continuous fun t => dyn F Z (min t T) ω := fun ω => (hMc ω).comp (continuous_id.min continuous_const)
  have hNb : ∀ t ω, |dyn F Z (min t T) ω| ≤ K + C * T := fun t ω => hMb _ (min_le_right _ _) ω
  have hτ : IsStoppingTime 𝓕 fun ω => exitTime B (Z · ω) := isStoppingTime_exitTime hZ.measurable hZ.continuous oB
  have hσ₀ : IsStoppingTime 𝓕 fun ω => exitTime A (Z · ω) := isStoppingTime_exitTime hZ.measurable hZ.continuous oA
  have hσ : IsStoppingTime 𝓕 fun ω => min (exitTime A (Z · ω)) (T : ℝ≥0∞) := hσ₀.min_const T
  let a : Ω → ℝ≥0 := fun ω => (min (exitTime A (Z · ω)) (T : ℝ≥0∞)).toNNReal
  let b : Ω → ℝ≥0 := fun ω => (min (exitTime B (Z · ω)) (T : ℝ≥0∞)).toNNReal
  have nt : ∀ x : ℝ≥0∞, min x (T : ℝ≥0∞) ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  have ca : ∀ ω, ((a ω : ℝ≥0) : ℝ≥0∞) = min (exitTime A (Z · ω)) (T : ℝ≥0∞) := fun ω => ENNReal.coe_toNNReal (nt _)
  have cb : ∀ ω, ((b ω : ℝ≥0) : ℝ≥0∞) = min (exitTime B (Z · ω)) (T : ℝ≥0∞) := fun ω => ENNReal.coe_toNNReal (nt _)
  have hab : ∀ ω, a ω ≤ b ω := fun ω => ENNReal.coe_le_coe.1 (by rw [ca, cb]; exact min_le_min_right _ (exitTime_mono hAB))
  have hbT : ∀ ω, b ω ≤ T := fun ω => ENNReal.coe_le_coe.1 (by rw [cb]; exact min_le_right _ _)
  have hbs : IsStoppingTime 𝓕 fun ω => ((b ω : ℝ≥0) : WithTop ℝ≥0) := by
    have e : (fun ω => ((b ω : ℝ≥0) : WithTop ℝ≥0)) = fun ω => min (exitTime B (Z · ω)) (T : ℝ≥0∞) := funext cb
    rw [e]; exact hτ.min_const T
  let S : ℝ≥0 → Ω → ℝ := fun t ω => dyn F Z (min (min t (b ω)) T) ω
  have hS : Martingale S 𝓕 W := QuantumZipper.ItoLite.martingale_stopped_of_continuous hN hNc hNb hbs
  have hSc : ∀ ω, Continuous fun t => S t ω := fun ω => (hNc ω).comp (continuous_id.min continuous_const)
  have hSb : ∀ t ω, |S t ω| ≤ K + C * T := fun t ω => hNb _ ω
  have eS : ∀ t ω, t ≤ b ω → S t ω = F (Z t ω) := fun t ω h => by
    show dyn F Z (min (min t (b ω)) T) ω = _
    rw [min_eq_left h, min_eq_left (h.trans (hbT ω))]
    refine dyn_eq hZ hF hg ((ENNReal.coe_le_coe.2 h).trans ?_)
    rw [cb]; exact min_le_left _ _
  have e1 : ∀ ω, stoppedValue S (fun ω => min (exitTime A (Z · ω)) (T : ℝ≥0∞)) ω = F (Z (a ω) ω) := fun ω => by
    show S (WithTop.untopA (min (exitTime A (Z · ω)) (T : ℝ≥0∞))) ω = _
    have h : WithTop.untopA (min (exitTime A (Z · ω)) (T : ℝ≥0∞)) = a ω := untopA_eq_toNNReal (nt _)
    exact (congrArg (fun t => S t ω) h).trans (eS (a ω) ω (hab ω))
  have e2 : ∀ ω, S T ω = F (Z (b ω) ω) := fun ω => by
    have h : S T ω = S (b ω) ω := by
      show dyn F Z (min (min T (b ω)) T) ω = dyn F Z (min (min (b ω) (b ω)) T) ω
      rw [min_eq_right (hbT ω), min_self]
    rw [h, eS _ _ le_rfl]
  have hSprog : IsStronglyProgressive 𝓕 S := hS.stronglyAdapted.isStronglyProgressive_of_continuous hSc
  have key := QuantumZipper.ItoLite.integral_mul_stoppedValue_eq_of_le hS hSc hSb hσ (t := T) (fun ω => min_le_right _ _)
    (Y := stoppedValue S fun ω => min (exitTime A (Z · ω)) (T : ℝ≥0∞)) (measurable_stoppedValue hSprog hσ) (fun ω => hSb _ ω)
  simp only [e1, e2] at key
  exact key.symm

/-- **The values at the two exits are orthogonal.** -/
theorem orthStep : OrthStep := by
  intro Ω mΩ W 𝓕 Z hZ x hx A B V u oA oB _ hxA hAB hBb hBV hu
  have hP := hZ.isProbabilityMeasure
  obtain ⟨F, hF, hFc, hFu, hgen⟩ := exists_cutoff_harmonic hBb.isCompact_closure (u := u) fun z hz => hu z (hBV hz)
  obtain ⟨C, K, -, hb⟩ := exists_bounds_of_hasCompactSupport hF hFc
  have fA := hZ.ae_exitTime_lt_top hx oA (hBb.subset hAB)
  have fB := hZ.ae_exitTime_lt_top hx oB hBb
  have hm : ∀ (D : Set ℂ), IsOpen D → ∀ n : ℕ, Measurable fun ω => F (Z (min (exitTime D (Z · ω)) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal ω) := fun D hD n =>
    hF.continuous.measurable.comp (hZ.measurable_comp_time
      (((InteractingSLE.measurable_exitTime hZ.measurable' hZ.continuous hD).min measurable_const).ennreal_toNNReal))
  have hev : ∀ (D : Set ℂ) (ω : Ω), exitTime D (Z · ω) < ⊤ → ∀ᶠ n : ℕ in atTop,
      F (Z (min (exitTime D (Z · ω)) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal ω) = F (exitPoint D (Z · ω)) := fun D ω h => by
    obtain ⟨N, hN⟩ := exists_nat_ge (exitTime D (Z · ω)).toNNReal
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : exitTime D (Z · ω) ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal h.ne]
      exact ENNReal.coe_le_coe.2 (hN.trans (by exact_mod_cast hn))
    rw [min_eq_left hle]
    rfl
  have lim : ∀ (D D' : Set ℂ), IsOpen D → IsOpen D' → (∀ᵐ ω ∂W, exitTime D (Z · ω) < ⊤) → (∀ᵐ ω ∂W, exitTime D' (Z · ω) < ⊤) →
      Tendsto (fun n : ℕ => ∫ ω, F (Z (min (exitTime D (Z · ω)) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal ω) *
        F (Z (min (exitTime D' (Z · ω)) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal ω) ∂W) atTop
        (𝓝 (∫ ω, F (exitPoint D (Z · ω)) * F (exitPoint D' (Z · ω)) ∂W)) := by
    intro D D' o o' f f'
    refine tendsto_integral_of_dominated_convergence (fun _ => K * K) (fun n => ((hm D o n).mul (hm D' o' n)).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun ω => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact QuantumZipper.ItoLite.abs_mul_le_of_le (hb _) (hb _)
    · filter_upwards [f, f'] with ω h h'
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev D ω h, hev D' ω h'] with n a b
      rw [a, b]
  have h1 := tendsto_nhds_unique (lim A B oA oB fA fB) ((lim A A oA oA fA fA).congr fun n => (orth_time hZ hF hFc oA oB hAB hgen n).symm)
  have cl : ∀ (D : Set ℂ), IsOpen D → D ⊆ B → x ∈ D → ∀ ω, exitTime D (Z · ω) < ⊤ → F (exitPoint D (Z · ω)) = u (exitPoint D (Z · ω)) :=
    fun D o s hxD ω h => hFu _ (closure_mono s (exitPoint_mem_closure o (hZ.continuous ω) (by show Z 0 ω ∈ D; rw [hx]; exact hxD) h.ne))
  have i1 : ∫ ω, u (exitPoint A (Z · ω)) * u (exitPoint B (Z · ω)) ∂W = ∫ ω, F (exitPoint A (Z · ω)) * F (exitPoint B (Z · ω)) ∂W := by
    refine integral_congr_ae ?_
    filter_upwards [fA, fB] with ω a b
    rw [cl A oA hAB hxA ω a, cl B oB subset_rfl (hAB hxA) ω b]
  have i2 : ∫ ω, u (exitPoint A (Z · ω)) ^ 2 ∂W = ∫ ω, F (exitPoint A (Z · ω)) * F (exitPoint A (Z · ω)) ∂W := by
    refine integral_congr_ae ?_
    filter_upwards [fA] with ω a
    rw [cl A oA hAB hxA ω a, sq]
  rw [i1, i2, h1]

end IGBlueprint.Lib.N78_Mse
