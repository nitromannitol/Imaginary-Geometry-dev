import MoT.S03A4G

/-!
# A4. Change of chart for area and length, for all conformal maps at once (text §3.3, Lemma 3.1, `05-field.tex` 207-210, 352-365)

The text: "One Borel choice made from the distribution on the open domain commutes almost surely with all conformal changes of chart,
locally in the interior, and locally on edges related by analytic boundary diffeomorphisms."

There is no probability in them: ONE good field `h`
(`Sk03.AreaGood`, `Sk03.EdgeGood`; almost every field of the class is good, `Sk03.A2a_of`, `Sk03.A2b_of`) and EVERY chart.
`area_local`, `edge_local`: area and length are local, two fields which are equal on an open set have equal area there and equal length on
its edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A4

open MoT.Anc MoT.Sk03
open MoT.S03A2 hiding AreaGood

/-- **3.A4 for the area.** One good field `h` on `U`, every conformal `ψ : V → U`: the field `h ∘ ψ + Q log |ψ'|` is good, and its area
is the image of the area of `h` under `ψ⁻¹`. -/
theorem area_chart {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U V : Window} {h : Fld U} (H : AreaGood γ h) {ψ : ℂ → ℂ} (hψ : Conf ψ V U) :
    AreaGood γ (chg γ V ψ h) ∧
      ∀ B ⊆ points V, MeasurableSet B → qArea γ (chg γ V ψ h) B = qArea γ h (ψ '' B) := by
  obtain ⟨h1, h2, h3⟩ := area_main hγ H.lim ((area_bd γ h).2 H.bands) H.test hψ
  exact ⟨⟨h1, (area_bd γ _).1 h2, locTest_chg γ hψ H.test⟩, h3⟩

/-- **3.A4 for the length**, for every chart which carries the flat edge `I` into the flat edge `J`, with boundary values `g`. -/
theorem edge_chart {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U V : Window} {I J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : EdgeGood γ J h)
    {ψ : ℂ → ℂ} {g : ℝ → ℝ} (hψ : EdgeChart ψ V U I J g) :
    ContinuousOn g I ∧ InjOn g I ∧ EdgeGood γ I (chg γ V ψ h) ∧
      ∀ B ⊆ I, MeasurableSet B → edgeLen γ I (chg γ V ψ h) B = edgeLen γ J h (g '' B) := by
  obtain ⟨h1, h2, h3⟩ := edge_main hγ hJ H.lim ((edge_bd γ h J).2 H.bands) H.test hψ
  exact ⟨edge_cont hJ hψ, edge_inj hJ hψ, ⟨h1, (edge_bd γ _ I).1 h2, edgeTest_chg γ hJ hψ H.test⟩, h3⟩

/-- The area of the restriction to a smaller open set is the restriction of the area. Only the existence of the limit is used. -/
theorem area_restrict {γ : ℝ} {U W : Window} (hW : W ≤ U) {h : Fld U}
    (H : QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)) :
    QuantumZipper.IsVagueLimitOn (points W) (areaSeq γ (restrictField W h)) (qArea γ (restrictField W h)) ∧
      qArea γ (restrictField W h) = (qArea γ h).restrict (points W) := by
  have h1 : Vg (points W) (areaSeq γ (restrictField W h)) ((qArea γ h).restrict (points W)) :=
    (Vg.restrict H W.isOpen hW).congr (Rep.window hW (areaS_fits γ W) hW (area_rep γ h) (area_rep γ _))
  exact ⟨qArea_eq h1, qArea_unique h1⟩

/-- **The area is local**: two fields, perhaps on different domains, which are equal on the open set `W` have the same area on `W`. -/
theorem area_local {γ : ℝ} {U₁ U₂ W : Window} (hW₁ : W ≤ U₁) (hW₂ : W ≤ U₂) {h₁ : Fld U₁} {h₂ : Fld U₂}
    (H₁ : QuantumZipper.IsVagueLimitOn (points U₁) (areaSeq γ h₁) (qArea γ h₁))
    (H₂ : QuantumZipper.IsVagueLimitOn (points U₂) (areaSeq γ h₂) (qArea γ h₂)) (he : restrictField W h₁ = restrictField W h₂) :
    (qArea γ h₁).restrict (points W) = (qArea γ h₂).restrict (points W) := by
  rw [← (area_restrict hW₁ H₁).2, ← (area_restrict hW₂ H₂).2, he]

/-- The length of the restriction to a smaller open set `W` with the flat edge `I ⊆ J` is the restriction of the length. -/
theorem edge_restrict {γ : ℝ} {U W : Window} {I J : Set ℝ} (hW : W ≤ U) (hI : FlatEdge W I) (hIJ : I ⊆ J) {h : Fld U}
    (H : QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h)) :
    QuantumZipper.IsVagueLimitOnR I (edgeSeq γ (restrictField W h)) (edgeLen γ I (restrictField W h)) ∧
      edgeLen γ I (restrictField W h) = (edgeLen γ J h).restrict I := by
  have h1 : Vg I (edgeSeq γ (restrictField W h)) ((edgeLen γ J h).restrict I) :=
    (Vg.restrict H hI.1 hIJ).congr (Rep.window hW (edgeS_fits γ hI) hIJ (edge_rep γ h J) (edge_rep γ _ I))
  exact ⟨edgeLen_spec h1, (edgeLen_spec h1).unique hI.1 h1⟩

/-- **The length is local**: two fields which are equal on the open set `W` have the same length on each flat edge `I` of `W` which is
part of both edges. -/
theorem edge_local {γ : ℝ} {U₁ U₂ W : Window} {I J₁ J₂ : Set ℝ} (hW₁ : W ≤ U₁) (hW₂ : W ≤ U₂) (hI : FlatEdge W I) (hI₁ : I ⊆ J₁)
    (hI₂ : I ⊆ J₂) {h₁ : Fld U₁} {h₂ : Fld U₂} (H₁ : QuantumZipper.IsVagueLimitOnR J₁ (edgeSeq γ h₁) (edgeLen γ J₁ h₁))
    (H₂ : QuantumZipper.IsVagueLimitOnR J₂ (edgeSeq γ h₂) (edgeLen γ J₂ h₂)) (he : restrictField W h₁ = restrictField W h₂) :
    (edgeLen γ J₁ h₁).restrict I = (edgeLen γ J₂ h₂).restrict I := by
  rw [← (edge_restrict hW₁ hI hI₁ H₁).2, ← (edge_restrict hW₂ hI hI₂ H₂).2, he]

end MoT.S03A4
