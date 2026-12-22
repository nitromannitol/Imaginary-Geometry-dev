import IGBlueprint.Lib.ExtYuUnion

/-!
# The history of the driver as a countable observation
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.Sec7.PocketStopWallsFin

variable {Ω : Type}

/-- The path stopped at time `t`, at the points of a dense sequence. -/
def obs (D : Ω → ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) (n : ℕ) : ℝ := D ω (min (denseSeq ℝ≥0 n) t)

theorem obs_eq {D : Ω → ℝ≥0 → ℝ} (hc : ∀ ω, Continuous (D ω)) {t : ℝ≥0} {ω ω' : Ω} (h : obs D t ω = obs D t ω') :
    ∀ s ≤ t, D ω s = D ω' s := fun s hs => by
  have hcl : IsClosed {v : ℝ≥0 | D ω (min v t) = D ω' (min v t)} :=
    isClosed_eq ((hc ω).comp (continuous_id.min continuous_const)) ((hc ω').comp (continuous_id.min continuous_const))
  have h1 : closure (range (denseSeq ℝ≥0)) ⊆ {v : ℝ≥0 | D ω (min v t) = D ω' (min v t)} := by
    refine hcl.closure_subset_iff.2 ?_
    rintro _ ⟨n, rfl⟩; exact congrFun h n
  have h2 := h1 ((denseRange_denseSeq ℝ≥0) s)
  rwa [mem_ofPred_eq, min_eq_left hs] at h2

theorem obs_factor {D : Ω → ℝ≥0 → ℝ} (hc : ∀ ω, Continuous (D ω)) (s t : ℝ≥0) (hst : s ≤ t) :
    ∃ r : (ℕ → ℝ) → ℕ → ℝ, Measurable r ∧ obs D s = r ∘ obs D t := by
  have h1 : ∀ n : ℕ, ∃ k : ℕ → ℕ, Tendsto (fun m => denseSeq ℝ≥0 (k m)) atTop (𝓝 (min (denseSeq ℝ≥0 n) s)) := fun n => by
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_seq_limit.1 ((denseRange_denseSeq ℝ≥0) (min (denseSeq ℝ≥0 n) s))
    choose k hk using hx
    exact ⟨k, by simpa only [hk] using hx'⟩
  choose k hk using h1
  refine ⟨fun y n => limsup (fun m => y (k n m)) atTop, measurable_pi_iff.2 fun n =>
    Measurable.limsup fun m => measurable_pi_apply _, funext fun ω => funext fun n => ?_⟩
  have h2 : Tendsto (fun m => obs D t ω (k n m)) atTop (𝓝 (obs D s ω n)) := by
    have h3 := ((hc ω).comp (continuous_id.min (continuous_const (y := t)))).continuousAt.tendsto.comp (hk n)
    have h4 : min (min (denseSeq ℝ≥0 n) s) t = min (denseSeq ℝ≥0 n) s := min_eq_left ((min_le_right _ _).trans hst)
    simp only [Function.comp_def, id, h4] at h3
    exact h3
  exact h2.limsup_eq.symm

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
theorem measurable_obs {m : MeasurableSpace Ω} {D : Ω → ℝ≥0 → ℝ} {t : ℝ≥0}
    (h : ∀ s ≤ t, Measurable[m] fun ω => D ω s) : Measurable[m] (obs D t) :=
  @measurable_pi_iff _ _ _ m _ _ |>.2 fun _ => h _ (min_le_right _ _)

/-- The regularized driver is adapted to the driving filtration. -/
theorem measurable_regDrv_driving {nL nR : ℕ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hX : IsMeasurableKilledDriving W VL VR ζ)
    (hae : ∀ᵐ ω ∂P, regDrv W ζ ω = killedPath W ζ ω) (s : ℝ≥0) :
    Measurable[drivingFiltration P hX s] fun ω => regDrv W ζ ω s := by
  have hk : Measurable[drivingFiltration P hX s] fun ω => killedPath W ζ ω s := by
    refine Measurable.mono ?_ (Ito.le_usualAugmentation (killedDrivingFiltration hX) P s) le_rfl
    have hb : ∀ A : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)), MeasurableSet A → MeasurableSet[killedDrivingFiltration hX s]
        {ω | (s : ℝ≥0∞) < ζ ω ∧ (W s ω, fun i => VL i s ω, fun i => VR i s ω) ∈ A} := fun A hA => by
      exact MeasurableSpace.measurableSet_generateFrom ⟨s, le_rfl, A, hA, rfl⟩
    intro A hA
    have e : (fun ω => killedPath W ζ ω s) ⁻¹' A =
        {ω | (s : ℝ≥0∞) < ζ ω ∧ (W s ω, fun i => VL i s ω, fun i => VR i s ω) ∈ (Prod.fst ⁻¹' A : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)))} ∪
        ({ω | (s : ℝ≥0∞) < ζ ω ∧ (W s ω, fun i => VL i s ω, fun i => VR i s ω) ∈ (univ : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)))}ᶜ ∩
          {_ω | (0 : ℝ) ∈ A}) := by
      ext ω
      simp only [killedPath, mem_preimage, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_univ, and_true]
      by_cases hω : (s : ℝ≥0∞) < ζ ω
      · simp only [hω, ite_true, true_and, not_true_eq_false, false_and, or_false]
      · simp only [hω, ite_false, false_and, not_false_eq_true, true_and, false_or]
    rw [e]
    exact (hb _ (measurable_fst hA)).union ((hb _ MeasurableSet.univ).compl.inter (MeasurableSet.const _))
  have hN : MeasurableSet {ω | ¬ regDrv W ζ ω s = killedPath W ζ ω s} :=
    (measurableSet_eq_fun (measurable_regDrv_apply hX s) ((measurable_pi_apply s).comp (measurable_killedPath hX))).compl
  have h0 : P {ω | ¬ regDrv W ζ ω s = killedPath W ζ ω s} = 0 := hae.mono fun ω h => congrFun h s
  have hnull : ∀ B, MeasurableSet B → B ⊆ {ω | ¬ regDrv W ζ ω s = killedPath W ζ ω s} →
      MeasurableSet[drivingFiltration P hX s] B := fun B hB hsub =>
    Ito.measurableSet_usualAugmentation_of_null hB (measure_mono_null hsub h0) s
  intro A hA
  have e : (fun ω => regDrv W ζ ω s) ⁻¹' A =
      ((fun ω => killedPath W ζ ω s) ⁻¹' A \ {ω | ¬ regDrv W ζ ω s = killedPath W ζ ω s}) ∪
        ((fun ω => regDrv W ζ ω s) ⁻¹' A ∩ {ω | ¬ regDrv W ζ ω s = killedPath W ζ ω s}) := by
    ext ω
    by_cases h : regDrv W ζ ω s = killedPath W ζ ω s
    · simp only [mem_preimage, mem_union, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, h, not_true_eq_false,
        not_false_eq_true, and_true, and_false, or_false]
    · simp only [mem_preimage, mem_union, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, h, not_true_eq_false,
        not_false_eq_true, and_true, and_false, false_or]
  rw [e]
  exact ((hk hA).diff (hnull _ hN Subset.rfl)).union
    (hnull _ ((measurable_regDrv_apply hX s hA).inter hN) inter_subset_right)

end IGBlueprint.Lib.ExtYu
