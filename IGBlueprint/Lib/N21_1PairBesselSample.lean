import IGBlueprint.Lib.N21_1PairRandom

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N21_1Pair

open RadTransfer QuantumZipper.RS QuantumZipper.StrongMarkov

/-- The canonical continuous Brownian sample retains its filtered law and is
independent of any measurable initial coordinate. -/
theorem independent_initial_brownian_sample {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {Z : Ω → ℝ} (hZm : Measurable[F 0] Z)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0) :
    ∃ H : Ω → CPath, Measurable H ∧ IsBrownianReal canonBM0 (P.map H) ∧
      (∀ ω t, canonBM0 t (H ω) = B t ω) ∧ IndepFun Z H P := by
  let H := toCPath B hBc
  have hBm (t : ℝ≥0) : Measurable (B t) := (hB.2.1 t).mono (F.le t) le_rfl
  have hZm' : Measurable Z := hZm.mono (F.le 0) le_rfl
  have hHm : Measurable H := measurable_toCPath hBm hBc
  have hH₀ : ∀ᵐ b ∂P.map H, b.1 0 = 0 :=
    (ae_map_iff hHm.aemeasurable (measurableSet_eq_fun (measurable_canonBM 0) measurable_const)).2 (ae_of_all _ hB₀)
  have hBH := isBrownianReal_canonBM hB.1.toIsPreBrownianReal hBm hBc
  have hBH₀ : IsBrownianReal canonBM0 (P.map H) := by
    refine ⟨hBH.toIsPreBrownianReal.congr fun u => ?_, ae_of_all _ continuous_canonBM0⟩
    filter_upwards [hH₀] with b hb
    simp [canonBM, canonBM0, hb]
  have heB (ω : Ω) (t : ℝ≥0) : canonBM0 t (H ω) = B t ω := by
    change B t ω - B 0 ω = B t ω
    rw [hB₀, sub_zero]
  have hI : IndepFun Z H P := by
    have hi := InteractingSLE.Sec2.Restart.indep_future hB 0
    have hObs : Measurable[observed (smPath B (fun _ => 0))] H := by
      apply @measurable_toCPath Ω (observed (smPath B (fun _ => 0))) B ?_ hBc
      intro t
      have hm : Measurable[observed (smPath B (fun _ => 0))] (smPath B (fun _ => 0)) :=
        Measurable.of_comap_le le_rfl
      have he : (fun ω => smPath B (fun _ => 0) ω t) = B t := by
        funext ω
        simp [smPath, smShift, hB₀]
      rw [← he]
      exact (measurable_pi_apply t).comp hm
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hi hZm.comap_le) hObs.comap_le
  exact ⟨H,hHm,hBH₀,heB,hI⟩

end IGBlueprint.Lib.N21_1Pair
