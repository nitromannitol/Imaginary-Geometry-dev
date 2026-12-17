import IGBlueprint.Lib.N24_5E

/-!
# Node 24.5, step 6 (measure theory): the pair law is shift invariant

IG.tex 10239-10241 ("Directed distance therefore tends to zero with invariant law by
disintegration"). For a field law `μ` invariant under `D`, a Markov kernel `κ` of the ray given
the field with the setwise shift `κ (D h) C = κ h (ρ⁻¹ C)` (`kernel_shift_set`), the law
`W = μ ⊗ (κ × κ)` of a field and two conditionally independent rays is invariant under
`Φ (h, x, y) = (D h, ρ x, ρ y)` (`pair_invariant`). A bounded measurable function of the triple
that tends to `0` a.s. along the iterates of `Φ` vanishes a.s. (`ae_zero_of_invariant`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_5

open IGBlueprint

section Pair

variable {Hf S : Type} [MeasurableSpace Hf] [MeasurableSpace S]

/-- The shift of a field and two rays. -/
def pairShift (D : Hf → Hf) (ρ : S → S) (w : Hf × (S × S)) : Hf × (S × S) :=
  (D w.1, (ρ w.2.1, ρ w.2.2))

theorem measurable_pairShift {D : Hf → Hf} {ρ : S → S} (hD : Measurable D) (hρ : Measurable ρ) :
    Measurable (pairShift D ρ) :=
  (hD.comp measurable_fst).prodMk ((hρ.comp (measurable_fst.comp measurable_snd)).prodMk
    (hρ.comp (measurable_snd.comp measurable_snd)))

/-- **The law of a field and two conditionally independent rays is shift invariant.** -/
theorem pair_invariant {μ : Measure Hf} [IsProbabilityMeasure μ] {κ : Kernel Hf S}
    [IsMarkovKernel κ] {D : Hf → Hf} {ρ : S → S} (hD : Measurable D) (hρ : Measurable ρ)
    (hμD : μ.map D = μ) (hshift : ∀ C : Set S, MeasurableSet C →
      ∀ᵐ h ∂μ, κ (D h) C = κ h (ρ ⁻¹' C)) :
    (μ ⊗ₘ (κ ×ₖ κ)).map (pairShift D ρ) = μ ⊗ₘ (κ ×ₖ κ) := by
  have hΦ := measurable_pairShift hD hρ
  have hgen : (inferInstance : MeasurableSpace (Hf × (S × S))) =
      generateFrom (image2 (· ×ˢ ·) {s : Set Hf | MeasurableSet s}
        (image2 (· ×ˢ ·) {s : Set S | MeasurableSet s} {t : Set S | MeasurableSet t})) := by
    rw [← generateFrom_prod_eq isCountablySpanning_measurableSet
      (isCountablySpanning_measurableSet.prod isCountablySpanning_measurableSet),
      generateFrom_measurableSet, generateFrom_prod]
  have hpi : IsPiSystem (image2 (· ×ˢ ·) {s : Set Hf | MeasurableSet s}
      (image2 (· ×ˢ ·) {s : Set S | MeasurableSet s} {t : Set S | MeasurableSet t})) :=
    isPiSystem_measurableSet.prod isPiSystem_prod
  refine ext_of_generate_finite _ hgen hpi ?_ ?_
  · rintro _ ⟨A, hA, _, ⟨B, hB, C, hC, rfl⟩, rfl⟩
    have hA' : MeasurableSet (A ×ˢ (B ×ˢ C)) := hA.prod (hB.prod hC)
    rw [Measure.map_apply hΦ hA']
    have e : pairShift D ρ ⁻¹' (A ×ˢ (B ×ˢ C)) = (D ⁻¹' A) ×ˢ ((ρ ⁻¹' B) ×ˢ (ρ ⁻¹' C)) := by
      ext w; simp [pairShift]
    rw [e, Measure.compProd_apply_prod (hD hA) ((hρ hB).prod (hρ hC)),
      Measure.compProd_apply_prod hA (hB.prod hC)]
    simp only [Kernel.prod_apply, Measure.prod_prod]
    have hm : Measurable fun h => κ h B * κ h C :=
      (κ.measurable_coe hB).mul (κ.measurable_coe hC)
    calc ∫⁻ h in D ⁻¹' A, κ h (ρ ⁻¹' B) * κ h (ρ ⁻¹' C) ∂μ
        = ∫⁻ h in D ⁻¹' A, κ (D h) B * κ (D h) C ∂μ := by
          refine setLIntegral_congr_fun_ae (hD hA) ?_
          filter_upwards [hshift B hB, hshift C hC] with h e1 e2 _
          rw [e1, e2]
      _ = ∫⁻ h in A, κ h B * κ h C ∂(μ.map D) := (setLIntegral_map hA hm hD).symm
      _ = ∫⁻ h in A, κ h B * κ h C ∂μ := by rw [hμD]
  · rw [Measure.map_apply hΦ MeasurableSet.univ, preimage_univ]

theorem pair_invariant_iter {μ : Measure Hf} [IsProbabilityMeasure μ] {κ : Kernel Hf S}
    [IsMarkovKernel κ] {D : Hf → Hf} {ρ : S → S} (hD : Measurable D) (hρ : Measurable ρ)
    (hμD : μ.map D = μ) (hshift : ∀ C : Set S, MeasurableSet C →
      ∀ᵐ h ∂μ, κ (D h) C = κ h (ρ ⁻¹' C)) (j : ℕ) :
    (μ ⊗ₘ (κ ×ₖ κ)).map (pairShift D ρ)^[j] = μ ⊗ₘ (κ ×ₖ κ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ, ← Measure.map_map ((measurable_pairShift hD hρ).iterate j)
      (measurable_pairShift hD hρ), pair_invariant hD hρ hμD hshift, ih]

end Pair

/-- **A bounded function decaying along an invariant shift vanishes.** -/
theorem ae_zero_of_invariant {Ω : Type} [MeasurableSpace Ω] {W : Measure Ω} [IsFiniteMeasure W]
    {Φ : Ω → Ω} (hΦ : Measurable Φ) (hW : ∀ j : ℕ, W.map Φ^[j] = W)
    {g : Ω → ℝ≥0∞} (hg : Measurable g) (hb : ∀ ω, g ω ≤ 1)
    (hlim : ∀ᵐ ω ∂W, Tendsto (fun j : ℕ => g (Φ^[j] ω)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂W, g ω = 0 := by
  have hint : ∀ j : ℕ, ∫⁻ ω, g ω ∂W = ∫⁻ ω, g (Φ^[j] ω) ∂W := fun j => by
    conv_lhs => rw [← hW j]
    exact lintegral_map hg (hΦ.iterate j)
  have hT : Tendsto (fun j : ℕ => ∫⁻ ω, g (Φ^[j] ω) ∂W) atTop (𝓝 (∫⁻ _ω, 0 ∂W)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun j => hg.comp (hΦ.iterate j)) (fun j => .of_forall fun ω => hb _)
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.one_ne_top (measure_ne_top _ _))
      hlim
  simp only [lintegral_zero] at hT
  have h0 : ∫⁻ ω, g ω ∂W = 0 := by
    have hc : Tendsto (fun _ : ℕ => ∫⁻ ω, g ω ∂W) atTop (𝓝 0) := by
      refine hT.congr fun j => ?_
      exact (hint j).symm
    exact tendsto_nhds_unique tendsto_const_nhds hc
  exact (lintegral_eq_zero_iff hg).1 h0

end IGBlueprint.Lib.N24_5
