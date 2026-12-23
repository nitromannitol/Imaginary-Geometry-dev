import IGBlueprint.Lib.N49_1FinTur
import IGBlueprint.Lib.N21_2FinRC

/-!
# Node 49.1: right continuity of the completed past of the branch

`known_right`: the text of `N21_2Fin.known_past_right` for each ordered word which is not killed and whose life is infinite.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N21_2Fin (bPast brownian_right innoPast innoPast_eq measurable_innoPast)

variable {q b : ℝ} {a : CircleWord}

/-- **An event known from the past at every later time is known from the past at `t`.** -/
theorem known_right (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed) (hl : ∀ᵐ r ∂radial q (b / Real.sqrt q) a, r.life = ⊤)
    {t : ℝ≥0} {A : Set Radial} (hA : ∀ s > t, Known (radial q (b / Real.sqrt q) a) (observed fun r : Radial => r.past s) A) :
    Known (radial q (b / Real.sqrt q) a) (observed fun r : Radial => r.past t) A := by
  obtain ⟨P, hP, F, X, hS, hXc, hmap⟩ := N21_1Pair.exists_radialCode_experiment (μ := b / Real.sqrt q) hq ha hk
  have hstr := N21_1Pair.radialStrong_all (μ := b / Real.sqrt q) hq a ⟨_, _, P⟩ F X N21_1Pair.codeNoise hS
  obtain ⟨-, hXm, hB, hAd, hs⟩ := hS
  obtain ⟨B', hBm, hBc, hB0, hB', hBe⟩ := QuantumZipper.RS.exists_good_version0 hB.1
  rw [← hmap] at hl
  have hl' := ae_of_ae_map hXm.aemeasurable hl
  have hto : ∀ s, ∀ A : Set Radial, Known (radial q (b / Real.sqrt q) a)
      (observed fun r : Radial => r.past s) A → Known P (observed (bPast B' s)) (X ⁻¹' A) := by
    rintro s A ⟨C, ⟨D, hD, rfl⟩, hAC⟩
    rw [← hmap] at hAC
    have hAC' := ae_of_ae_map hXm.aemeasurable hAC
    obtain ⟨-, f, hf, hfe⟩ := hstr s
    refine ⟨bPast B' s ⁻¹' (f ⁻¹' D), ⟨f ⁻¹' D, hf hD, rfl⟩, ?_⟩
    filter_upwards [hAC', hfe, hBe] with ω h1 h2 h3
    refine h1.trans ?_
    show (X ω).past s ∈ D ↔ f (fun u => B' (min s u) ω) ∈ D
    rw [← h2]
    simp only [h3]
  obtain ⟨C, ⟨D, hD, rfl⟩, hAC⟩ := brownian_right hB'.toIsPreBrownianReal hBm hBc t
    fun s hs => hto s A (hA s hs)
  obtain ⟨A₁, ⟨D₁, hD₁, rfl⟩, hA₁⟩ := hA (t + 1) (lt_add_of_pos_right t one_pos)
  have hm : ∀ s, Measurable fun r : Radial => r.past s := N20_1Z.measurable_past
  let A₂ : Set Radial := (fun r : Radial => r.past t) ⁻¹' (innoPast a q b t ⁻¹' D)
  have hA₂ : MeasurableSet A₂ := hm t (measurable_innoPast a q b t hD)
  refine ⟨A₂, ⟨_, measurable_innoPast a q b t hD, rfl⟩, ?_⟩
  have h12 : ∀ᵐ r ∂radial q (b / Real.sqrt q) a,
      r ∈ (fun r : Radial => r.past (t + 1)) ⁻¹' D₁ ↔ r ∈ A₂ := by
    have hA₁' := hA₁
    rw [← hmap] at hA₁' ⊢
    have hA₁'' := ae_of_ae_map hXm.aemeasurable hA₁'
    have hM : MeasurableSet {r : Radial | r ∈ (fun r : Radial => r.past (t + 1)) ⁻¹' D₁ ↔ r ∈ A₂} := by
      have e1 : {r : Radial | r ∈ (fun r : Radial => r.past (t + 1)) ⁻¹' D₁ ↔ r ∈ A₂} =
          (((fun r : Radial => r.past (t + 1)) ⁻¹' D₁) ∩ A₂) ∪ (((fun r : Radial => r.past (t + 1)) ⁻¹' D₁)ᶜ ∩ A₂ᶜ) := by
        ext r
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      rw [e1]
      exact ((hm _ hD₁).inter hA₂).union ((hm _ hD₁).compl.inter hA₂.compl)
    refine (ae_map_iff hXm.aemeasurable hM).2 ?_
    filter_upwards [hA₁'', hAC, hl', hs, hBe] with ω h1 h2 h3 h4 h5
    refine (h1.symm.trans h2).trans ?_
    show (fun s => B' (min t s) ω) ∈ D ↔ innoPast a q b t ((X ω).past t) ∈ D
    rw [innoPast_eq a (hXc ω)]
    have : ∀ s, (X ω).innovation a q b (min t s) = N21_1Pair.codeNoise (min t s) ω := fun s =>
      N21_1Pair.radial_innovation_eq hq h4 (by rw [h3]; exact le_top)
    simp only [this, h5]
  filter_upwards [hA₁, h12] with r h1 h2
  exact h1.trans h2

end IGBlueprint.Lib.N49_1Fin
