import Mathlib

/-! # Node 11.1: functions of a record -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N11_1FinFac

variable {Ω T Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace T]
  [StandardBorelSpace T] [MeasurableSpace Z] [StandardBorelSpace Z]

theorem exists_sep {P : Measure Ω} {e : Ω → T} (he : Measurable e) {m : Ω → ℝ} (hm : Measurable m)
    {A : Set Ω} (hA : MeasurableSet A)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, e x = e y → m x = m y) (q : ℝ) :
    ∃ S : Set T, MeasurableSet S ∧ ∀ x ∈ A, e x ∈ S ↔ m x < q := by
  letI := upgradeStandardBorel T
  have h1 : AnalyticSet (e '' (A ∩ m ⁻¹' Iio q)) :=
    (hA.inter (hm measurableSet_Iio)).analyticSet_image he
  have h2 : AnalyticSet (e '' (A ∩ m ⁻¹' Ici q)) :=
    (hA.inter (hm measurableSet_Ici)).analyticSet_image he
  have hd : Disjoint (e '' (A ∩ m ⁻¹' Iio q)) (e '' (A ∩ m ⁻¹' Ici q)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hx, hxq⟩, rfl⟩ ⟨y, ⟨hy, hyq⟩, hxy⟩
    have := hinj y hy x hx hxy
    have h3 : m x < q := hxq
    have h4 : q ≤ m y := hyq
    linarith
  obtain ⟨S, h3, h4, h5⟩ := h1.measurablySeparable h2 hd
  refine ⟨S, h5, fun x hx => ⟨fun h => ?_, fun h => h3 ⟨x, ⟨hx, h⟩, rfl⟩⟩⟩
  by_contra hn
  exact Set.disjoint_left.1 h4 ⟨x, ⟨hx, not_lt.1 hn⟩, rfl⟩ h

open scoped Classical in
theorem factor_real {P : Measure Ω} {e : Ω → T} (he : Measurable e) {m : Ω → ℝ} (hm : Measurable m)
    {A : Set Ω} (hA : ∀ᵐ x ∂P, x ∈ A) (hinj : ∀ x ∈ A, ∀ y ∈ A, e x = e y → m x = m y) :
    ∃ g : T → ℝ, Measurable g ∧ ∀ᵐ x ∂P, m x = g (e x) := by
  obtain ⟨B, hBA, hB, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 hA)
  have hinj' : ∀ x ∈ Bᶜ, ∀ y ∈ Bᶜ, e x = e y → m x = m y := fun x hx y hy =>
    hinj x (by by_contra h; exact hx (hBA h)) y (by by_contra h; exact hy (hBA h))
  choose S hS hSm using fun q : ℚ => exists_sep (P := P) he hm hB.compl hinj' (q : ℝ)
  -- a two-sided bounded version through `arctan` is avoided by a graph argument
  set g₀ : T → EReal := fun t => ⨅ q : ℚ, if t ∈ S q then ((q : ℝ) : EReal) else ⊤ with hg₀
  have hgm : Measurable g₀ := by
    refine Measurable.iInf fun q => Measurable.ite (hS q) measurable_const measurable_const
  refine ⟨fun t => (g₀ t).toReal, hgm.ereal_toReal, ?_⟩
  have : ∀ᵐ x ∂P, x ∈ Bᶜ := by rw [ae_iff]; simpa using hB0
  filter_upwards [this] with x hx
  have key : g₀ (e x) = (m x : EReal) := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt fun c hc => ?_
      obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
      obtain ⟨q, h3, h4⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 h1)
      refine lt_of_le_of_lt (iInf_le _ q) ?_
      rw [ite_eq_left ((hSm q x hx).2 h3)]
      exact lt_trans (EReal.coe_lt_coe_iff.2 h4) h2
    · refine le_iInf fun q => ?_
      split_ifs with h
      · exact EReal.coe_le_coe_iff.2 ((hSm q x hx).1 h).le
      · exact le_top
  show m x = (g₀ (e x)).toReal
  rw [key, EReal.toReal_coe]

/-- **A measurable quantity which is determined by a record is a Borel function of it.** -/
theorem factor [Nonempty Z] {P : Measure Ω} {e : Ω → T} (he : Measurable e) {m : Ω → Z}
    (hm : Measurable m) {A : Set Ω} (hA : ∀ᵐ x ∂P, x ∈ A)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, e x = e y → m x = m y) :
    ∃ g : T → Z, Measurable g ∧ ∀ᵐ x ∂P, m x = g (e x) := by
  have hι := measurableEmbedding_embeddingReal Z
  obtain ⟨g, hg, h⟩ := factor_real (P := P) he (hι.measurable.comp hm) hA
    fun x hx y hy hxy => congrArg (embeddingReal Z) (hinj x hx y hy hxy)
  refine ⟨fun t => hι.invFun (g t), hι.measurable_invFun.comp hg, ?_⟩
  filter_upwards [h] with x hx
  rw [← hx]
  exact (hι.leftInverse_invFun (m x)).symm

end IGBlueprint.Lib.N11_1FinFac
