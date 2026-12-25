import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.S03F1E
import MoT.Anc11Slit

/-!
# Truth tests for the statements of Sections 10 and 11

Extreme parameters, default values, and hypotheses which could contradict each other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk11

open Anc

variable {γ w : ℝ}

/-- A smooth probability density with support above height four, as `SlitSample` asks. -/
theorem exists_high_test : ∃ σ : Test hWin, (∀ z, 0 ≤ σ z) ∧ ∫ z, σ z = 1 ∧ tsupport σ ⊆ {z : ℂ | 4 < z.im} := by
  let β : ContDiffBump (6 * Complex.I : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have key : tsupport (β.normed volume) ⊆ {z : ℂ | 4 < z.im} := by
    rw [β.tsupport_normed_eq]
    intro z hz
    have h1 : ‖z - 6 * Complex.I‖ ≤ 1 / 2 := by rw [← dist_eq_norm]; exact hz
    have h2 := (abs_le.1 ((Complex.abs_im_le_norm (z - 6 * Complex.I)).trans h1)).1
    simp at h2
    show 4 < z.im
    linarith
  exact ⟨⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, fun z hz => S03F1.mem_half.2 (by have := key hz; simp only [mem_ofPred_eq] at this; linarith)⟩,
    fun z => β.nonneg_normed z, β.integral_normed, key⟩

/-- **The hypotheses of 11.2 to 11.4 can be satisfied**: a sample exists as soon as the pinned Gaussian field exists (`SrfOpen`, 3.F1). -/
theorem exists_sample (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → HField} (hGm : Measurable G) (hG : S03F1.IsGauss hWin (S03F1.pinKer S03F1.kerH S03F1.semi) P' G) :
    ∃ (P : Measure (Stage × Ω')) (σ : Test hWin), IsProbabilityMeasure P ∧ SlitSample γ w P Prod.fst (fun p => G p.2) σ := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_high_test
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hs : IsProbabilityMeasure (stageLaw (γ ^ 2) (.adjacent (w - 2) 0)) :=
    Lib.StageLaw.isProbabilityMeasure_stageLaw hk
      (Lib.N7_1.legal_adj (show -2 < w - 2 by linarith) (show (-2 : ℝ) < 0 by norm_num)).1
  refine ⟨(stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).prod P', σ, inferInstance, ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩, ?_, ?_, h1, h2, h3⟩
  · have hm : AEMeasurable (fun p : Stage × Ω' => G p.2) ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).prod P') :=
      (hGm.comp measurable_snd).aemeasurable
    have e : ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).prod P').map (fun p : Stage × Ω' => G p.2) = P'.map G := by
      have : (fun p : Stage × Ω' => G p.2) = G ∘ Prod.snd := rfl
      rw [this, ← Measure.map_map hGm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    exact (S03F1.isGauss_iff_law hm).2 (e ▸ (S03F1.isGauss_iff_law hGm.aemeasurable).1 hG)
  · exact (indepFun_prod (X := id) (Y := G) measurable_id hGm)

end MoT.Sk11
