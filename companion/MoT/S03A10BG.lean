import MoT.S03A10BD

/-!
# 3.A10b: the rule on one window (text Lemma 3.3, `05-field.tex` 471-480)

Countably many tests separate the fields on `V` (`exists_sep`), so evaluation on them is a Borel injection into sequences, and its inverse is
Borel (Lusin and Souslin). Each value is read from the area by `test_read`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A10B

open MoT.Anc MoT.Sk03 MoT.S03S2 IGBlueprint.Lib.N2_3

theorem plane_coe {V : Window} (φ : Test V) : (asTest ⊤ φ : ℂ → ℝ) = φ := funext (S03F1.asTest_apply le_top φ)

theorem back_test {V : Window} (φ : Test V) : asTest V (asTest ⊤ φ) = φ := by
  ext z
  rw [asTest_val _ (by rw [plane_coe]; exact φ.tsupport_subset), plane_coe]

theorem rule_aux {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (V : Window) : ∃ Rec : Measure ℂ → Fld V, Measurable Rec ∧
    ∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ (Γ : Type) (_ : MeasurableSpace Γ) (ν : Measure Γ) (_ : SFinite ν)
      (ψ : Γ → ℂ → ℂ), (∀ g, Conf (ψ g) V U) → (∀ z ∈ points V, Measurable fun g => ψ g z) →
        ∀ᵐ h ∂μ, ∀ᵐ g ∂ν, Rec (qArea γ (chg γ V (ψ g) h)) = chg γ V (ψ g) h := by
  obtain ⟨e, he⟩ := exists_sep V
  choose L hL hread using fun i => test_read hγ (asTest ⊤ (e i))
  let E : Fld V → ℕ × ℕ → ℝ := fun f i => f (e i)
  have hE : Measurable E := measurable_pi_iff.2 fun i => meas_app (e i)
  have hEi : Function.Injective E := fun f g h => he f g fun i => congrFun h i
  have hemb : MeasurableEmbedding E := hE.measurableEmbedding hEi
  obtain ⟨R, hR, hRE⟩ := hemb.exists_measurable_extend (g := id) measurable_id fun _ => ⟨0⟩
  refine ⟨fun m => R fun i => L i m, hR.comp (measurable_pi_iff.2 fun i => hL i), fun U μ hμ Γ _ ν _ ψ hc hψ => ?_⟩
  have h1 := ae_all_iff.2 fun i => hread i U μ hμ Γ _ ν inferInstance ψ (fun _ => V) hc (fun p δ => MeasurableSet.const _) fun z => by
    by_cases hz : z ∈ points V
    · simpa only [indicator_of_mem hz] using hψ z hz
    · simpa only [indicator_of_notMem hz] using measurable_const
  filter_upwards [h1] with h hh
  filter_upwards [ae_all_iff.2 hh] with g hg
  have h2 : (fun i => L i (qArea γ (chg γ V (ψ g) h))) = E (chg γ V (ψ g) h) := funext fun i => by
    have := hg i (by rw [plane_coe]; exact (e i).tsupport_subset)
    rwa [back_test] at this
  rw [h2]
  exact congrFun hRE _

end MoT.S03A10B
