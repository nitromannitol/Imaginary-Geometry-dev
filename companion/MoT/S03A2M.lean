import MoT.S03A2MA
import MoT.S03A2MB

/-!
# 3.A2m, 3.A2c, 3.A2t: the choice is Borel, the Weyl rule for the area, the uniform test estimate for the class (text §3.3, Lemma 3.1)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A2M

open MoT.Anc MoT.Sk03

/-- **3.A2m, the choice is Borel** (05-field 207-208 "one Borel choice made from the distribution"): area and length are Borel
functions of the field, and the events that they are limits are Borel. -/
theorem choice_borel (γ : ℝ) :
    (∀ U : Window, Measurable (qArea γ : Fld U → Measure ℂ) ∧
      MeasurableSet {h : Fld U | QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)}) ∧
    ∀ (U : Window) (J : Set ℝ), FlatEdge U J → Measurable (edgeLen γ J : Fld U → Measure ℝ) ∧
      MeasurableSet {h : Fld U | QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h)} :=
  ⟨fun U => area_borel γ U, fun _ _ hJ => edge_borel γ hJ⟩

/-- **3.A2t, the uniform test estimate for the class** (05-field 336-350): almost every field of the class has it near each point, in the
interior and at a flat edge, and it is unchanged by continuous additions. -/
theorem class_test :
    (∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ᵐ h ∂μ, LocTest h) ∧
    (∀ (U : Window) (J : Set ℝ) (μ : Measure (Fld U)), FlatEdge U J → LocGFFEdge U J μ → ∀ᵐ h ∂μ, EdgeTest J h) ∧
    (∀ (U : Window) (h : Fld U) (u : ℂ → ℝ), ContinuousOn u (points U) → LocTest h → LocTest (h + regular U u)) ∧
    ∀ (U : Window) (J : Set ℝ) (h : Fld U) (u : ℂ → ℝ), FlatEdge U J → ContinuousOn u (points U ∪ onLine J) → EdgeTest J h →
      EdgeTest J (h + regular U u) :=
  ⟨fun _ _ hμ => locTest_ae hμ, fun _ _ _ _ hμ => edgeTest_ae hμ, fun _ _ _ hu H => locTest_add hu H,
    fun _ _ _ _ hJ hu H => edgeTest_add hJ hu H⟩

/-- **3.A2c, the Weyl rule for the area** (05-field 332-334 "these assertions are unchanged by continuous additions"), without probability:
for one good field and every continuous `u`. -/
theorem area_add {γ : ℝ} (_ : γ ∈ Ioo 0 2) {U : Window} {h : Fld U} (H : AreaGood γ h) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U)) :
    AreaGood γ (h + regular U u) ∧
      qArea γ (h + regular U u) = (qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z)) := by
  have hF := S03A2.areaS_fits γ U
  have h1 : S03A2.Vg (points U) (areaSeq γ (h + regular U u))
      ((qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z))) :=
    S03A2.Rep.weyl hF (S03A2.area_u hu) (S03A2.area_rep γ h) (S03A2.area_rep γ _) H.lim
  have he := S03A2.qArea_unique h1
  exact ⟨⟨by rw [he]; exact h1, (S03A2.area_bd γ _).1 (((S03A2.area_bd γ h).2 H.bands).add hF (S03A2.area_u hu)),
    locTest_add hu H.test⟩, he⟩

end MoT.S03A2M
