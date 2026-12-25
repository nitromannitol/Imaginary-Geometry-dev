import MoT.Sk03JoinA
import MoT.S08LA
import MoT.S03A5

/-!
# The rules of Lemma 3.1 (first two clauses of `Anc.anc_3_1`) from finished theorems

`area_rule`, `edge_rule`: for every law of the class, almost every field has the rule of the area, resp. of the length, for all continuous additions
and all charts at once. Open below them: only `S03A1B.fields_area`, `fields_edge`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.GEN

open MoT.Anc MoT.Sk03

variable {γ : ℝ}

/-- The rule of the area for one good field. -/
theorem areaRule_of (hγ : γ ∈ Ioo 0 2) {U : Window} {h : Fld U} (H : AreaGood γ h)
    (hs : diffuseSupport (points U) (qArea γ h)) : AreaRule γ U h := by
  intro u hu V ψ hψ
  obtain ⟨H1, h1⟩ := S03A2M.area_add hγ H hu
  obtain ⟨H2, h2⟩ := S03A4.area_chart hγ H1 hψ
  have key : ∀ B ⊆ points V, MeasurableSet B → qArea γ (chg γ V ψ (h + regular U u)) B =
      ∫⁻ z in ψ '' B, ENNReal.ofReal (Real.exp (γ * u z)) ∂qArea γ h := fun B hB hBm => by
    rw [h2 B hB hBm, h1, withDensity_apply _ (conf_borel hψ hB hBm)]
  refine ⟨H2.lim, ⟨fun x => ?_, fun B hB ho hne => ?_⟩, key⟩
  · by_cases hx : x ∈ points V
    · rw [key {x} (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]
      exact setLIntegral_measure_zero _ _ (hs.1 _)
    · exact measure_mono_null (singleton_subset_iff.2 hx) H2.lim.1
  · rw [key B hB ho.measurableSet]
    have hsub : ψ '' B ⊆ points U := (image_mono hB).trans (mapsTo_iff_image_subset.1 hψ.maps)
    exact lint_pos U.isOpen.measurableSet hsub (hs.2 _ hsub (conf_open hψ hB ho) (hne.image ψ)) hu γ

/-- One good field and an addition which is continuous up to the edge. -/
theorem edge_add (_ : γ ∈ Ioo 0 2) {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : EdgeGood γ J h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J)) :
    EdgeGood γ J (h + regular U u) ∧
      edgeLen γ J (h + regular U u) = (edgeLen γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
  have W := S03A2.edge_event hJ (γ := γ) (h := h) ⟨H.lim, H.bands⟩
  exact ⟨⟨(W.add u hu).lim, (W.add u hu).bands, S03A2M.class_test.2.2.2 U J h u hJ hu H.test⟩, W.weyl u hu⟩

/-- The rule of the length for one good field. -/
theorem edgeRule_of (hγ : γ ∈ Ioo 0 2) {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : EdgeGood γ J h)
    (hs : diffuseSupport J (edgeLen γ J h)) : EdgeRule γ U J h := by
  intro u hu V ψ I g hψ
  obtain ⟨H1, h1⟩ := edge_add hγ hJ H hu
  obtain ⟨hc, hi, H2, h2⟩ := S03A4.edge_chart hγ hJ H1 hψ
  have hgJ : MapsTo g I J := fun x hx => (hψ.2.2 x hx).1
  have key : ∀ B ⊆ I, MeasurableSet B → edgeLen γ I (chg γ V ψ (h + regular U u)) B =
      ∫⁻ x in g '' B, ENNReal.ofReal (Real.exp (γ / 2 * u x)) ∂edgeLen γ J h := fun B hB hBm => by
    rw [h2 B hB hBm, h1, withDensity_apply _ (hBm.image_of_continuousOn_injOn (hc.mono hB) (hi.mono hB))]
  refine ⟨H2.lim, ⟨fun x => ?_, fun B hB ho hne => ?_⟩, key⟩
  · by_cases hx : x ∈ I
    · rw [key {x} (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]
      exact setLIntegral_measure_zero _ _ (hs.1 _)
    · exact measure_mono_null (singleton_subset_iff.2 hx) H2.lim.1
  · rw [key B hB ho.measurableSet]
    have hsub : g '' B ⊆ J := (image_mono hB).trans (mapsTo_iff_image_subset.1 hgJ)
    obtain ⟨A, hA, hAo, hAn⟩ := image_open_line ho hne (hc.mono hB) (hi.mono hB)
    have hu' : ContinuousOn (fun x : ℝ => u x) J :=
      hu.comp Complex.continuous_ofReal.continuousOn fun x hx => Or.inr ⟨x, hx, rfl⟩
    exact lint_pos hJ.1.measurableSet hsub ((hs.2 A (hA.trans hsub) hAo hAn).trans_le (measure_mono hA)) hu' (γ / 2)

/-- **Lemma 3.1, rule of the area**, for the class. -/
theorem area_rule (hγ : γ ∈ Ioo 0 2) {U : Window} {μ : Measure (Fld U)} (hμ : LocGFF U μ) : ∀ᵐ h ∂μ, AreaRule γ U h := by
  filter_upwards [S08L.good_area hγ hμ, (S03A5.diffuse_support hγ).1 U μ hμ] with h H hs using areaRule_of hγ H hs

/-- **Lemma 3.1, rule of the length**, for the class. -/
theorem edge_rule (hγ : γ ∈ Ioo 0 2) {U : Window} {J : Set ℝ} {μ : Measure (Fld U)} (hJ : FlatEdge U J) (hμ : LocGFFEdge U J μ) :
    ∀ᵐ h ∂μ, EdgeRule γ U J h := by
  filter_upwards [S08L.good_edge hγ hJ hμ, (S03A5.diffuse_support hγ).2 U J μ hJ hμ] with h H hs using edgeRule_of hγ hJ H hs

end MoT.GEN
