import IGBlueprint.Laws
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Node 78.1, `cx_mass`: the weights `1 / mass` give back at most the law before the landing test

`mass_le`: a level `κ (K ω)` is read from the record `K`; at the level `k` the rest `b k` has, given the record `R k = (K, ·)`, the law `Λ k` on the event
`L k`. If `f` lives on "the rest is in the section of `S k`" and is at most the inverse mass of this section, then `∫ f ≤ ν univ`. Measure theory only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N78_Mxf
open IGBlueprint

variable {Ω 𝒦 𝒴 𝒵 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒦] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]

/-- The joint law from `Given`. -/
theorem joint_of_given {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure Ω} [IsFiniteMeasure ν] {F : Ω → X} {G : Ω → Y}
    {Λ : Kernel X Y} [IsMarkovKernel Λ] (h : Given ν F G Λ) : ν.map (fun ω => (F ω, G ω)) = ν.map F ⊗ₘ Λ := by
  obtain ⟨hF, hG, -, -, hid⟩ := h
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB), Measure.compProd_apply_prod hA hB,
    Measure.restrict_map_of_aemeasurable hF hA, lintegral_map' (Λ.measurable_coe hB).aemeasurable (hF.mono_measure Measure.restrict_le_self)]
  exact hid A B hA hB

theorem mass_le (ν : Measure Ω) [IsFiniteMeasure ν] (K : Ω → 𝒦) (hK : AEMeasurable K ν) (κ : 𝒦 → ℕ) (hκ : Measurable κ)
    (L : ℕ → Set Ω) (hL : ∀ k, NullMeasurableSet (L k) ν) (y : ℕ → Ω → 𝒴) (b : ℕ → Ω → 𝒵) (Λ : ℕ → Kernel (𝒦 × 𝒴) 𝒵)
    [∀ k, IsMarkovKernel (Λ k)] (hG : ∀ k, Given (ν.restrict (L k)) (fun ω => (K ω, y k ω)) (b k) (Λ k))
    (S : ℕ → Set ((𝒦 × 𝒴) × 𝒵)) (hS : ∀ k, MeasurableSet (S k)) (f : Ω → ℝ≥0∞)
    (hf : ∀ᵐ ω ∂ν, f ω = 0 ∨ (ω ∈ L (κ (K ω)) ∧ ((K ω, y (κ (K ω)) ω), b (κ (K ω)) ω) ∈ S (κ (K ω)) ∧
      f ω ≤ (Λ (κ (K ω)) (K ω, y (κ (K ω)) ω) (Prod.mk (K ω, y (κ (K ω)) ω) ⁻¹' S (κ (K ω))))⁻¹)) :
    ∫⁻ ω, f ω ∂ν ≤ ν univ := by
  classical
  set m : ℕ → 𝒦 × 𝒴 → ℝ≥0∞ := fun k r => Λ k r (Prod.mk r ⁻¹' S k) with hm
  have mm : ∀ k, Measurable (m k) := fun k => Kernel.measurable_kernel_prodMk_left (hS k)
  set G : ℕ → (𝒦 × 𝒴) × 𝒵 → ℝ≥0∞ := fun k => ({q | κ q.1.1 = k} ∩ S k).indicator fun q => (m k q.1)⁻¹ with hGd
  have mk : ∀ k, MeasurableSet {q : (𝒦 × 𝒴) × 𝒵 | κ q.1.1 = k} := fun k => (hκ.comp measurable_fst.fst) (measurableSet_singleton k)
  have mG : ∀ k, Measurable (G k) := fun k => (((mm k).comp measurable_fst).inv).indicator ((mk k).inter (hS k))
  set V : ℕ → Ω → (𝒦 × 𝒴) × 𝒵 := fun k ω => ((K ω, y k ω), b k ω) with hV
  have hVm : ∀ k, AEMeasurable (V k) (ν.restrict (L k)) := fun k => (hG k).1.prodMk (hG k).2.1
  have hle : ∀ᵐ ω ∂ν, f ω ≤ ∑' k, (L k).indicator (fun ω => G k (V k ω)) ω := by
    filter_upwards [hf] with ω h
    rcases h with h | ⟨h1, h2, h3⟩
    · rw [h]; exact zero_le
    · refine le_trans ?_ (ENNReal.le_tsum (κ (K ω)))
      rw [indicator_of_mem h1]
      show _ ≤ ({q : (𝒦 × 𝒴) × 𝒵 | κ q.1.1 = κ (K ω)} ∩ S (κ (K ω))).indicator (fun q => (m (κ (K ω)) q.1)⁻¹) (V (κ (K ω)) ω)
      rw [indicator_of_mem (show V (κ (K ω)) ω ∈ {q : (𝒦 × 𝒴) × 𝒵 | κ q.1.1 = κ (K ω)} ∩ S (κ (K ω)) from ⟨rfl, h2⟩)]
      exact h3
  have hone : ∀ k, ∫⁻ ω in L k, G k (V k ω) ∂ν ≤ ν ((κ ∘ K) ⁻¹' {k}) := by
    intro k
    have e : ∫⁻ ω in L k, G k (V k ω) ∂ν = ∫⁻ r, ∫⁻ z, G k (r, z) ∂Λ k r ∂((ν.restrict (L k)).map fun ω => (K ω, y k ω)) := by
      rw [← Measure.lintegral_compProd (mG k), ← joint_of_given (hG k)]
      exact (lintegral_map' (mG k).aemeasurable (hVm k)).symm
    have hin : ∀ r, ∫⁻ z, G k (r, z) ∂Λ k r ≤ {r : 𝒦 × 𝒴 | κ r.1 = k}.indicator 1 r := by
      intro r
      by_cases hr : κ r.1 = k
      · rw [indicator_of_mem (show r ∈ {r : 𝒦 × 𝒴 | κ r.1 = k} from hr)]
        have e1 : (fun z => G k (r, z)) = (Prod.mk r ⁻¹' S k).indicator fun _ => (m k r)⁻¹ := by
          funext z
          by_cases hz : (r, z) ∈ S k
          · rw [indicator_of_mem (show z ∈ Prod.mk r ⁻¹' S k from hz)]
            exact indicator_of_mem (show (r, z) ∈ {q : (𝒦 × 𝒴) × 𝒵 | κ q.1.1 = k} ∩ S k from ⟨hr, hz⟩) _
          · rw [indicator_of_notMem (show z ∉ Prod.mk r ⁻¹' S k from hz)]
            exact indicator_of_notMem (fun h => hz h.2) _
        rw [e1, lintegral_indicator_const (measurable_prodMk_left (hS k))]
        exact ENNReal.inv_mul_le_one _
      · rw [indicator_of_notMem (show r ∉ {r : 𝒦 × 𝒴 | κ r.1 = k} from hr)]
        have e1 : (fun z => G k (r, z)) = fun _ => 0 := funext fun z => indicator_of_notMem (fun h => hr h.1) _
        rw [e1, lintegral_zero]
    rw [e]
    refine (lintegral_mono hin).trans ?_
    have mr : MeasurableSet {r : 𝒦 × 𝒴 | κ r.1 = k} := (hκ.comp measurable_fst) (measurableSet_singleton k)
    rw [lintegral_indicator_one mr, Measure.map_apply_of_aemeasurable (hG k).1 mr]
    exact Measure.restrict_le_self _
  have hN : AEMeasurable (κ ∘ K) ν := hκ.comp_aemeasurable hK
  calc ∫⁻ ω, f ω ∂ν ≤ ∫⁻ ω, ∑' k, (L k).indicator (fun ω => G k (V k ω)) ω ∂ν := lintegral_mono_ae hle
    _ = ∑' k, ∫⁻ ω, (L k).indicator (fun ω => G k (V k ω)) ω ∂ν :=
        lintegral_tsum fun k => (aemeasurable_indicator_iff₀ (hL k)).2 ((mG k).comp_aemeasurable (hVm k))
    _ ≤ ∑' k, ν ((κ ∘ K) ⁻¹' {k}) := ENNReal.tsum_le_tsum fun k => (lintegral_indicator_le _ _).trans (hone k)
    _ = ∑' k, (ν.map (κ ∘ K)) {k} := tsum_congr fun k => (Measure.map_apply_of_aemeasurable hN (measurableSet_singleton k)).symm
    _ = (ν.map (κ ∘ K)) univ := by
        rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.univ]
        simp
    _ = ν univ := by rw [Measure.map_apply_of_aemeasurable hN MeasurableSet.univ, preimage_univ]

end IGBlueprint.Lib.N78_Mxf
