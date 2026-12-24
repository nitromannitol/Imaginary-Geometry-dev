import IGBlueprint.Lib.N78_MxrDet
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N21_2GivenCondDistrib

/-! # Node 78.1, `chamber_markov`: the Markov property of the field at a local set, read in one chamber

`char_at`: with the conditional law `κ` of the field given `Z`, the characters of `κ (Z ω)` are those of `GreenGiven`, for almost every `ω`, for all tests at once.
Neither the sample space nor the space of the data has to be standard. `IGBlueprint.E3.chamber_markov`: the text of the other group. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N27_1Fin LQGMetric

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {Q : Measure Ω} [IsFiniteMeasure Q] {U : Window}

/-- **The characters of the conditional law**, at almost every point for all tests. -/
theorem char_at [Nonempty (Fld U)] (hU : ZBAdmissible U) {Z : Ω → X} (hZ : Measurable Z) {h M : Ω → Fld U} (hh : AEMeasurable h Q) {A : Ω → Set ℂ}
    (hA : ∀ᵐ x ∂Q, IsOpen (A x) ∧ A x ⊆ points U) (hG : GreenGiven Q (MeasurableSpace.comap Z inferInstance) h M A) :
    ∀ᵐ x ∂Q, ∀ φ : Test U, ∫ T, cis (T φ) ∂condDistrib h Z Q (Z x) = charGaussian (M x φ) (greenCov (A x) φ φ) := by
  have hm : ∀ φ : Test U, Measurable fun T : Fld U => cis (T φ) := fun φ =>
    cis_cont.measurable.comp (measurable_distOn_apply φ)
  have h1 : ∀ᵐ x ∂Q, ∀ j : ℕ × ℕ, ∫ T, cis (T (distGen U j)) ∂condDistrib h Z Q (Z x) =
      charGaussian (M x (distGen U j)) (greenCov (A x) (distGen U j) (distGen U j)) := by
    rw [ae_all_iff]; intro j
    have hi : Integrable (fun x => cis (h x (distGen U j))) Q := Integrable.of_bound ((hm _).comp_aemeasurable hh).aestronglyMeasurable 1
      (ae_of_all _ fun x => (norm_cis_one _).le)
    filter_upwards [condExp_ae_eq_integral_condDistrib hZ hh (hm (distGen U j)).stronglyMeasurable hi, hG.2.2 (distGen U j)] with x h2 h3
    rw [← h2, h3]
  filter_upwards [h1, hA] with x h2 h3 φ
  obtain ⟨j, hj⟩ := exists_seq_test φ
  let W : Window := ⟨A x, h3.1⟩
  have hW : W ≤ U := h3.2
  have h5 := tendsto_cov (A := W) hU hW hj
  have h6 : Tendsto (fun i => M x (distGen U (j i))) atTop (𝓝 (M x φ)) := ((M x).continuous.tendsto φ).comp hj
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h7 := (hcc.tendsto _).comp (h6.prodMk_nhds h5)
  have h8 : Tendsto (fun i => ∫ T, cis (T (distGen U (j i))) ∂condDistrib h Z Q (Z x)) atTop (𝓝 (∫ T, cis (T φ) ∂condDistrib h Z Q (Z x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => (hm _).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun h => (norm_cis_one _).le) (ae_of_all _ fun T => ?_)
    exact (cis_cont.tendsto _).comp ((T.continuous.tendsto φ).comp hj)
  exact tendsto_nhds_unique h8 (h7.congr fun i => (h2 (j i)).symm)

end IGBlueprint.Lib.N78_Mxr

namespace IGBlueprint.E3
open IGBlueprint

attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-- **The Markov property of the field at a local set, read in one chamber.** -/
theorem chamber_markov {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (Q : Measure Ω) [IsFiniteMeasure Q]
    (q : ℝ) (hq : 0 < q) (Z : Ω → X) (hZ : Measurable Z) (h : Ω → HField) (hh : AEMeasurable h Q)
    (g : X → ℂ → ℝ) (A : X → Set ℂ)
    (hM : GreenGiven Q (MeasurableSpace.comap Z inferInstance) h (fun ω => regular hWin (g (Z ω)))
      (fun ω => A (Z ω)))
    (ψ : X → ℂ → ℂ) (α : X → ℂ → ℝ) (v : X → Word) (Γ : X × HField → HField) (hΓ : Measurable Γ)
    (hK : AEMeasurable (fun z => (v z).field q) (Q.map Z))
    (hc : ∀ᵐ ω ∂Q, ChamberChart q (A (Z ω)) (g (Z ω)) (ψ (Z ω)) (α (Z ω)) (v (Z ω)))
    (hΓe : ∀ᵐ z ∂Q.map Z, ∀ k : HField, Γ (z, k) = coordField hWin (ψ z) (α z) (chi q) k) :
    Given Q Z (fun ω => Γ (Z ω, h ω)) (fun z => (v z).field q) := by
  have hne : Nonempty HField := ⟨0⟩
  obtain ⟨g1, g2, -, -, g3⟩ := Lib.N79_1Fst.given_act (Lib.N21_2.given_condDistrib hZ.aemeasurable hh) hΓ
  refine ⟨g1, g2, hK, ae_of_all _ fun z => Lib.N7_1F.isProb_word q _, fun E B hE hB => (g3 E B hE hB).trans ?_⟩
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hc, ae_of_ae_map hZ.aemeasurable hΓe,
    Lib.N78_Mxr.char_at Lib.N7_1F.hWin_adm hZ hh (hc.mono fun ω hω => ⟨hω.1, hω.2.1⟩) hM] with ω h1 h2 h3
  show (condDistrib h Z Q (Z ω)).map (fun k => Γ (Z ω, k)) B = (v (Z ω)).field q B
  rw [← Lib.N78_Mxr.chamber_law h1 h3]
  exact congrArg (fun F => (condDistrib h Z Q (Z ω)).map F B) (funext h2)

end IGBlueprint.E3
