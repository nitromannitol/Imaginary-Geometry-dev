import IGBlueprint.Lib.N81_1FinRot
import IGBlueprint.Lib.N81_2FinRay
import IGBlueprint.Lib.N74_0FinMar

/-!
# Node 81.1: `CanonicalFirstEnd`

Taken over from `81.1/CanonicalFirstEnd.lean` of the other group, text and names unchanged; what is in `N81_2FinRay` and `N81_1FinRot` is left out.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Piece

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N75_0Fin IGBlueprint.Lib.CurveBorel

attribute [-instance] curveTopology

theorem trace_end {q ρ : ℝ} (μ : ℝ) (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ) : ∀ᵐ A ∂wpTrace q ρ μ,
    A ∈ EndSet (2*q*μ/(ρ+2)) := by
  have := (N38_6Fin.wp_law' μ hq.1 hρ).1
  set Q := wpLaw q ρ μ with hQ
  set Nice : PlaneRay → Prop := fun e => (e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ Continuous e.X) ∧
    N24_5.pathM e ∈ EndSet (2*q*μ/(ρ+2)) with hNice
  have hae : ∀ᵐ e ∂Q, Nice e := by
    filter_upwards [N38_6Fin.wp_reg μ hq.1 hρ, (N38_6Fin.wp_law' μ hq.1 hρ).2.1, ray_end μ hq.1 hρ] with e h1 h2 h3
    refine ⟨⟨h1.1, h1.2.1, h2.2.1⟩, ?_⟩
    rwa [← N24_5.path_eq_pathM (N24_5.mem_regSet h1.1 h1.2.1)]
  set N := toMeasurable Q {e | ¬ Nice e} with hNd
  have hN : Q N = 0 := by rw [measure_toMeasurable]; exact hae
  have hsub : ∀ e ∉ N, Nice e := fun e he => not_not.1 fun hh => he (subset_toMeasurable _ _ hh)
  set A := N23_1Fin.decodeRay ⁻¹' Nᶜ with hAd
  have hA : MeasurableSet A := N23_1Fin.measurable_decodeRay (measurableSet_toMeasurable _ _).compl
  have hf : Measurable (N24_5.pathM ∘ N23_1Fin.decodeRay) := N24_5.measurable_pathM.comp N23_1Fin.measurable_decodeRay
  set S := (N24_5.pathM ∘ N23_1Fin.decodeRay) '' A with hSd
  have hSG : S ⊆ EndSet (2*q*μ/(ρ+2)) := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hsub _ hc).2
  have hS : AnalyticSet S := hA.analyticSet_image hf
  have hQm : wpTrace q ρ μ = Q.map N24_5.pathM := N73_1Fin.wpTrace_eq hq hρ
  rw [hQm]
  have hnull : NullMeasurableSet S (Q.map N24_5.pathM) :=
    InteractingSLE.analyticSet_nullMeasurableSet hS _
  have h0 : (Q.map N24_5.pathM) Sᶜ = 0 := by
    rw [Measure.map_apply₀ N24_5.measurable_pathM.aemeasurable hnull.compl]
    refine measure_mono_null (fun e he => ?_) hN
    by_contra hh
    obtain ⟨⟨hg, htr, hX⟩, -⟩ := hsub e hh
    have h3 : N23_1Fin.decodeRay (N23_1Fin.encodeRay e) = e :=
      N23_1Fin.decode_encode ⟨N24_5.continuous_U_of_generated hg, N24_5.continuous_η_of_generated hg, hX⟩
    refine he ⟨N23_1Fin.encodeRay e, ?_, ?_⟩
    · rw [hAd, mem_preimage, h3]; exact hh
    · simp only [Function.comp_apply, h3]
  refine (ae_iff.2 h0).mono fun x hx => hSG hx

end IGBlueprint.Piece

namespace IGBlueprint.Root811

attribute [-instance] curveTopology

theorem canonicalFirstEnd_of_marg (h : ∀ p : PairParameters, p.good → ∀ β : ℝ,
    (canonicalPair p β).map Prod.fst = wpTrace p.q p.ρ (-β / Real.sqrt p.q)) : CanonicalFirstEnd := by
  intro p hp β
  have hq : 0 < p.q ∧ p.q < 4 := hp.1
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq.1
  have hlam : lam p.q = π/Real.sqrt p.q := rfl
  have hρ2 : p.ρ+2 = p.r*Real.sqrt p.q/π := by
    unfold PairParameters.ρ PairParameters.left PairParameters.right
    rw [hlam]
    field_simp
    ring
  have hρ : -2 < p.ρ := by
    have h1 : 0 < p.r*Real.sqrt p.q/π := div_pos (mul_pos hr hsq) Real.pi_pos
    linarith
  have hA := IGBlueprint.Piece.trace_end (-β/Real.sqrt p.q) hq hρ
  rw [← h p hp β] at hA
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hA] with x ⟨θ, hθ, ht⟩
  refine ⟨θ, hθ, ?_⟩
  have e : -(AnnularCut.γ p)*(2*p.q*(-β/Real.sqrt p.q)/(p.ρ+2)) = β := by
    have h1 : Real.sqrt p.q*Real.sqrt p.q = p.q := Real.mul_self_sqrt hq.1.le
    have hs : Real.sqrt p.q ≠ 0 := hsq.ne'
    have hpi : (π:ℝ) ≠ 0 := Real.pi_ne_zero
    have hr' : p.r ≠ 0 := hr.ne'
    unfold AnnularCut.γ fullTurn
    rw [hρ2]
    field_simp
    linear_combination (-β)*h1
  have h2 := ht.const_mul (-(AnnularCut.γ p))
  rw [e] at h2
  exact h2.congr fun r => (mul_div_assoc _ _ _).symm

theorem canonicalFirstEnd : CanonicalFirstEnd :=
  canonicalFirstEnd_of_marg fun p hp β => (IGBlueprint.Lib.N74_0Fin.marginalStep p hp β).1

end IGBlueprint.Root811
