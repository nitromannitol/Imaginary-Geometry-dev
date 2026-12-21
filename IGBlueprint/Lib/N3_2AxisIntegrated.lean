import IGBlueprint.Lib.N3_2AxisComplete
import InteractingSLE.Spec.Sec7.LocalExtJWord

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE Sec2 Zhan.Retarget

/-- The direct finite-target axis evolution becomes an actual integrated
ordinary one-force evolution in the infinite-target capacity clock. -/
theorem actual_axis_retarget_integrated {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k ρ d : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d)
    {W B : ℝ≥0  →  Ω  →  ℝ} {VL : Fin 0  →  ℝ≥0  →  Ω  →  ℝ} {VR : Fin 2  →  ℝ≥0  →  Ω  →  ℝ} {ζ : Ω  →  ℝ≥0∞}
    (h : IsIntegratedSLEEvolution k (Fin.elim0 : Fin 0  →  ℝ) (![0,d] : Fin 2  →  ℝ)
      (Fin.elim0 : Fin 0  →  ℝ) (![ρ,k-6-ρ] : Fin 2  →  ℝ) P 𝓕 W VL VR B ζ) :
    ∃ (𝓘 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω  ×  Ω)))
      (β : ℝ≥0  →  Ω  ×  Ω  →  ℝ) (τ : Ω  →  ℝ≥0∞),
      (∀ᵐ ω ∂P,τ ω=⊤) ∧
      IsIntegratedSLEEvolution k (Fin.elim0 : Fin 0  →  ℝ) (fun _ : Fin 1=>0)
        (Fin.elim0 : Fin 0  →  ℝ) (fun _ : Fin 1=>ρ) (P.prod P) 𝓘
        (fun u p=>newW (j:=1) (m:=0) (![0,d] : Fin 2  →  ℝ) (W · p.1) (fun i t=>VR i t p.1) u)
        (fun i=>i.elim0)
        (fun i u p=>newVR (j:=1) (m:=0) (![0,d] : Fin 2  →  ℝ) (W · p.1) (fun j t=>VR j t p.1) i u)
        β (fun p=>τ p.1) := by
  obtain ⟨𝓘,β,τ,hβ,hτ,he⟩ := actual_axis_retarget hk hd h
  have htop := actual_axis_retarget_horizon_top hk hk4 hρ hd h
  have hτtop : ∀ᵐ ω ∂P,τ ω=⊤ := by
    filter_upwards [hτ,htop] with ω h₁ h₂
    exact h₁.trans h₂
  have hτtop' : ∀ᵐ p ∂P.prod P,τ p.1=⊤ := by
    exact ae_of_ae_map measurable_fst.aemeasurable (by simpa using hτtop)
  refine ⟨𝓘,β,τ,hτtop,he.brownian,he.adapted_W,he.adapted_VL,he.adapted_VR,?_⟩
  filter_upwards [he.ae_path,hτtop'] with p hp ht
  rw [ht] at hp ⊢
  exact LocalExt.isIntegratedSLEPath_top_of_isSLEPathUpTo hp

end IGBlueprint.Lib.N3_2
