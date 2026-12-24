import IGBlueprint.Lib.N78_1Join
import IGBlueprint.Lib.N78_1Sle
import IGBlueprint.Lib.N78_1Image
import IGBlueprint.Lib.N78_1Window
import InteractingSLE.Spec.Zhan.TransienceTrace
import InteractingSLE.Spec.Sec2.OneForceLaw
import InteractingSLE.Foundations.SLE.All

/-!
# Node 78.1, `thin_trace`: one window

`sle_in`: for `κ ≤ 4` the trace of a Brownian driver is in `H` at positive times. `window_thin`: on a window `[q, T]` on which all gaps of a run are bounded
below, the piece of the trace from a later time `q'` on is the conformal image of a compact piece of such a trace, so it is thin.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric InteractingSLE QuantumZipper
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Thn
open IGBlueprint IGBlueprint.Lib.N78_1Small

/-- The trace of a Brownian driver is simple, so it is in `H` at positive times. -/
theorem sle_in {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => Real.sqrt κ * B t ω) ⊤ (fun t : ℝ≥0 => sleTrace κ B ω t) ∧ (∀ t : ℝ≥0, 0 < t → sleTrace κ B ω t ∈ H) ∧
      Continuous (fun t : ℝ≥0 => B t ω) ∧ B 0 ω = 0 := by
  obtain ⟨B', hBm, hBc, hB0, hB', hae⟩ := RS.exists_good_version0 hB
  have hF := OneForce.isFilteredBrownianReal_natFilt hB' hBm
  have hE : IsIntegratedSLEEvolution κ (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ) P
      (Bessel.natFilt hBm) (fun t ω => Real.sqrt κ * B' t ω) (fun i => i.elim0) (fun i => i.elim0) B' (fun _ => ⊤) := by
    refine ⟨hF, ?_, fun i => i.elim0, fun i => i.elim0, ae_of_all _ fun ω => ?_⟩
    · intro t A hA
      have h0 : Measurable[Bessel.natFilt hBm t] fun ω => Real.sqrt κ * B' t ω := (Bessel.natFilt_adapted hBm t).const_mul _
      simp only [ENNReal.coe_lt_top, true_and]
      exact h0 hA
    · have hthr : ∀ w₀ : ℝ, ∀ v v' : Fin 0 → ℝ, ¬ ForceWord.ThresholdCondition (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ) w₀ v v' := by
        intro w₀ v v' h
        simp [ForceWord.ThresholdCondition] at h
        norm_num at h
      refine ⟨by simp [hB0], fun i => i.elim0, fun i => i.elim0, (continuous_const.mul (hBc ω)).continuousOn, fun i => i.elim0, fun i => i.elim0,
        fun t _ i => i.elim0, fun t _ i => i.elim0, fun t _ i => i.elim0, fun t _ i => i.elim0, fun t _ i => i.elim0, fun t _ i => i.elim0, fun t _ => by simp,
        fun t _ i => i.elim0, fun t _ i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun t _ => hthr _ _ _, fun h => by simp at h, fun T _ h => by simp at h⟩
  have h1 := Zhan.IsIntegratedSLEEvolution.ae_simple_trace hκ hκ4 (by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> exact i.elim0) (by
      constructor
      · rintro x - ⟨i, -⟩; exact i.elim0
      · rintro x - ⟨i, -⟩; exact i.elim0) hE
  filter_upwards [h1, ae_isGeneratingTrace_sleTrace hB hκ, hae] with ω h1 h2 h3
  obtain ⟨-, -, η, hη, -, hH, -⟩ := h1
  have h4 : (fun t => Real.sqrt κ * B' t ω) = fun t => Real.sqrt κ * B t ω := funext fun t => by rw [h3]
  rw [h4] at hη
  have h5 := h2.2.1 η hη
  refine ⟨h2.1, fun t ht => ?_, ?_, ?_⟩
  · have := hH t ht
    rwa [h5] at this
  · have : (fun t : ℝ≥0 => B t ω) = fun t => B' t ω := funext fun t => (h3 t).symm
    rw [this]; exact hBc ω
  · rw [← h3, hB0]

/-- **On a window with separated force points the trace is thin.** -/
theorem window_thin (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (e : Experiment) (X : e.space → Stage) (hR : Runs k w e.law X)
    (q q' : ℝ≥0) (hq : q < q') (m n : ℕ) :
    ∀ᵐ ω ∂e.law, ∀ T : ℝ≥0, T ≤ n → q' ≤ T → (T : ℝ≥0∞) < (X ω).life →
      (∀ u ∈ Icc q T, ∀ s : Side, ∀ i < (w.atSide s).length, 1 / ((m : ℝ) + 1) ≤ |(X ω).W u - (X ω).V s i u|) →
      ThinSet ((X ω).η '' Icc q' T) := by
  obtain ⟨Q, hQ, hac, β, hβ, hae⟩ := N78_1Window.window_bm k hk w e X hR q m n
  obtain ⟨-, ⟨F, B, -, hE⟩, hfg⟩ := hR
  filter_upwards [hae, hac.ae_le (sle_in hk hk4.le hβ), hac.ae_le (sle_small k hk (by linarith) Q β hβ), hfg, hE.2.2.2.2] with ω h1 h2 h3 h4 h5 T hTn hqT hTl hgap
  obtain ⟨hγ, hγH, hβc, hβ0⟩ := h2
  set γ : ℝ≥0 → ℂ := fun t => sleTrace k β ω t with hγdef
  have hqT' : q ≤ T := hq.le.trans hqT
  have hγc : Continuous γ := continuousOn_univ.1 (hγ.2.1.mono fun t _ => show (t : ℝ≥0∞) ≤ ⊤ from le_top)
  obtain ⟨f, hfd, hfi, hf⟩ := N78_1Join.loewner_join (X ω) h4.2 h4.1.1 h5.1 q T hqT' hTl (fun t => Real.sqrt k * β t ω)
    (continuous_const.mul hβc) (by simp [hβ0]) (h1 T hTn hqT' hTl hgap) γ hγ hγH
  have hL : IsCompact (γ '' Icc (q' - q) (T - q)) := isCompact_Icc.image hγc
  have hLH : γ '' Icc (q' - q) (T - q) ⊆ H := by
    rintro _ ⟨s, hs, rfl⟩
    exact hγH s ((tsub_pos_of_lt hq).trans_le hs.1)
  refine small_mono ?_ (thinSet_image f H QuantumZipper.isOpen_H hfd hfi _ hL hLH inter_subset_right (h3 _ hL hLH))
  rintro _ ⟨t, ht, rfl⟩
  have hqt : q ≤ t := hq.le.trans ht.1
  refine ⟨γ (t - q), ⟨mem_range_self _, _, ⟨tsub_le_tsub_right ht.1 q, tsub_le_tsub_right ht.2 q⟩, rfl⟩, ?_⟩
  rw [← hf (t - q) (tsub_pos_of_lt (hq.trans_le ht.1)) (tsub_le_tsub_right ht.2 q), add_tsub_cancel_of_le hqt]

end IGBlueprint.Lib.N78_Thn
