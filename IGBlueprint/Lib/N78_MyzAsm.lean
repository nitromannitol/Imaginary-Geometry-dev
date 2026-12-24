import IGBlueprint.Lib.N78_MyzTxt
import IGBlueprint.Lib.N78_MyzSam
import IGBlueprint.Lib.N78_Mxf

/-!
# Node 78.1, `cx_mass`, `WordStepT`: the assembly

`word_of`: the word of the terminal chamber is the word of the harmonic part, from `VanishStep` and the parts of `N78_MyzTxt`, for any condition `K` on the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myz
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

theorem OnCham.mono {K : Cond} {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {G G' : Set (DirectedPair × (Ray × Ray))} (hG : G' ⊆ G)
    {x : DirectedPair} {Cn : HField → Curve} {S : Stop} {R : HField → AnnularCut × Curve → Chamber → Word → SphereMap → Prop}
    (h : OnCham K p u δ e D j G x Cn S R) : OnCham K p u δ e D j G' x Cn S R :=
  Eventually.mono h fun _ h1 hK x' γ hW => h1 hK x' γ (witness_mono hG hW)

section Pair
attribute [local irreducible] edgeOf Curve.through Curve.firstTime Lift Fwd Bwd
variable {K : Cond} {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {x : DirectedPair}

theorem word_pair {G₁ G₂ G₃ G₄ G₅ : Set (DirectedPair × (Ray × Ray))} (hp : p.good) (hs : SameLens e j (pr x j)) (hGr : GrowStep)
    (a₁ : HeadWordClaim K p u δ e D j G₁ x) (a₂ : EdgeWordClaim K p u δ e D j G₂ x) (a₃ : EdgeMeanClaim K p u δ e D j G₃ x)
    (a₄ : OpensClaim K p u δ e D j G₄ x) (a₅ : EdgeClaimC K p u δ e D j G₅ x) : WordClaimC K p u δ e D j (G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅)))) x := by
  intro Cn hCn S hS g hg
  have b₁ := (a₁ Cn hCn S hS g hg).mono (G' := G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅)))) fun _ h => h.1
  have b₂ := (a₂ Cn hCn S hS).mono (G' := G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅)))) fun _ h => h.2.1
  have b₃ := (a₃ Cn hCn S hS g hg).mono (G' := G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅)))) fun _ h => h.2.2.1
  have b₄ := (a₄ Cn hCn S hS).mono (G' := G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅)))) fun _ h => h.2.2.2.1
  have b₅ := a₅ Cn hCn
  have b₆ := hGr p hp j (e.side j) (zM e j x) (zH e j x) (N78_Mxf.point_mem hs.1) (N78_Mxf.point_mem hs.2.1) Cn hCn S hS g hg
  have b₇ := hg.1.1
  filter_upwards [b₁, b₂, b₃, b₄, b₅, b₆, b₇] with h c₁ c₂ c₃ c₄ c₅ c₆ c₇
  intro hK x' γ hW w E r ha hT D₀ hD₀ hE v hv F hF
  obtain ⟨f₁, f₂⟩ := c₅ hK x' γ (witness_mono (fun _ h => h.2.2.2.2) hW)
  refine ⟨c₄ hK x' γ hW f₁ f₂ ha hT D₀ hD₀ hE v hv F hF, ?_⟩
  obtain ⟨a, hla, E₀, d₁⟩ := c₁ hK x' γ hW f₁ f₂ ha hT D₀ hD₀ hE v hv F hF
  obtain ⟨E₂, d₂⟩ := c₂ hK x' γ hW f₁ f₂ ha hT D₀ hD₀ hE v hv F hF
  obtain ⟨E₁, d₃⟩ := c₃ hK x' γ hW f₁ f₂ ha hT D₀ hD₀ hE v hv F hF a hla (E₀ ∪ E₂)
    (fun t h0 ht hne => d₁ t h0 (fun h => ht (Finset.mem_union_left _ h)) hne) fun t h0 ht he => ⟨_, d₂ t h0 (fun h => ht (Finset.mem_union_right _ h)) he⟩
  obtain ⟨z₀, hz₀, hExt⟩ := hF.ext
  refine ⟨a, hla, same_mean (E := insert 0 (E₀ ∪ (E₁ ∪ E₂))) hExt hla c₇ (fun s => (c₆ F ⟨z₀, hz₀, hExt⟩ s).1) (fun s => (c₆ F ⟨z₀, hz₀, hExt⟩ s).2) fun t ht => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ht
  obtain ⟨h0, h1, h2, h3⟩ := ht
  by_cases he : D₀.chart (realPt t) ∈ (wOf e δ u D j x' γ).1.oneEdge
  · exact d₃ t h0 h2 he _ (d₂ t h0 h3 he)
  · exact (d₁ t h0 h1 he).1

end Pair

/-- **The assembly.** -/
theorem word_of {K : Cond} (hV : N78_Mxw.VanishStep) (hH : HeadWordStep K) (hW : EdgeWordStep K) (hM : EdgeMeanStep K) (hO : OpensStep K)
    (hE : ForPairs (EdgeClaimC K)) (hG : GrowStep) : ForPairs (WordClaimC K) := by
  intro p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₁, c₁, o₁⟩ := hH hV p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₂, c₂, o₂⟩ := hW p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₃, c₃, o₃⟩ := hM p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₄, c₄, o₄⟩ := hO p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₅, c₅, o₅⟩ := hE p P hp hP u hu δ hm hf ht e D j
  refine ⟨G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅))), conull_inter c₁ (conull_inter c₂ (conull_inter c₃ (conull_inter c₄ c₅))), ?_⟩
  filter_upwards [o₁, o₂, o₃, o₄, o₅] with x a₁ a₂ a₃ a₄ a₅ hs
  exact word_pair hp hs hG (a₁ hs) (a₂ hs) (a₃ hs) (a₄ hs) (a₅ hs)

end IGBlueprint.Lib.N78_Myz
