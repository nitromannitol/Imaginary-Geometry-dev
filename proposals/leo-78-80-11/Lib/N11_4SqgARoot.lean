import IGBlueprint.Lib.N11_4SqgA

/-! # Node 11.4, the middle of a walk: `SetStepA` from the parts of `N11_4SqgA` -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open Strand (Based)

/-- **`SetStepA` from the seven parts.** -/
theorem setStepA_of {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (h1 : HullStepA) (h2 : KeyStepA) (h3 : SiteStepA) (h4 : HeldStepA)
    (h5 : OrderStep₀) (h6 : OrderStepBox) (h7 : OrderStepFree) : SetStepA Adm i k p := by
  refine Eventually.of_forall fun L A _ J₀ J₁ b₀ b₁ s N₀ B₀ => ?_
  obtain ⟨N, C, hh, hs⟩ := h1 J₀ i s b₀.ok b₀.at_ b₀.mid b₀.edge
  refine ⟨N, C, fam₁ J₀ i s, fun _ => famY J₀ i s, 6 * L, 1000 * L, hs, fun Cp D D₀ D₁ => ?_⟩
  intro Φ ok
  have S : Sound Φ := ⟨ok, b₀, b₁⟩
  obtain ⟨m1, m2⟩ := h2 Φ S
  refine ⟨arc₁ Φ, arc₂ Φ, m1, fun z hz j hj ha => ?_, fun z z' hz hz' he j hj ha ha' => m2 N₀ B₀ z z' hz hz' he j hj ha ha',
    fun z hz hm hb => h4 Φ N₀ B₀ z N C S hh hz hm hb⟩
  obtain ⟨x1, x2, x3⟩ := h3 Φ N₀ B₀ z j N C S hh hz hj ha
  refine ⟨x1, x2, x3 ?_⟩
  by_cases h0 : j = 0
  · subst h0
    exact h5 Φ N₀ B₀ z N C S hh hz (ha rfl)
  · have h1 : j = 1 := by omega
    subst h1
    by_cases hb : Boxed Φ.i Φ.a Φ.u
    · exact h6 Φ N₀ B₀ z N C S hh hz hb
    · exact h7 Φ N₀ B₀ z N C S hh hz hb

end IGBlueprint.Lib.N11_4Sqg
