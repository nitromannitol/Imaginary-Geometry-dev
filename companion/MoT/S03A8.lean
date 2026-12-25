import MoT.S03A8B

/-!
# 3.A8.

The text: "If a section has positive mass, atomlessness gives two disjoint rational disks in the open domain in which it has positive mass.
Split off the independent zero-boundary fields there. The projection of either of their measures onto the section parameter has at most
countably many atoms and no fixed atom by the mean formula. Thus these two countable sets are disjoint almost surely."

The two disks are taken in the whole plane, for the free field; the zero boundary field of a disk is a window of it up to a harmonic
function, and a law of the class follows cell by cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A8

open MoT.Anc

/-- **Sections of any kind**: the level sets of a continuous function `s` all of whose level sets have Lebesgue measure zero. One event
for all levels. -/
theorem sections_level {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {s : ℂ → ℝ} (hs : Continuous s) (h0 : ∀ c, volume (s ⁻¹' {c}) = 0) (U : Window)
    (μ : Measure (Fld U)) (hμ : LocGFF U μ) : ∀ᵐ h ∂μ, ∀ c : ℝ, qArea γ h (s ⁻¹' {c}) = 0 :=
  (null_class hγ hs h0 hμ).mono fun _ H => H.2

/-- **3.A8.** Almost surely all vertical lines have area zero, and all circles about a given point, for every law of the class. -/
theorem sections_null : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (U : Window) (μ : Measure (Fld U)) (hμ : LocGFF U μ),
    (∀ᵐ h ∂μ, ∀ c : ℝ, qArea γ h {z | z.re = c} = 0) ∧
    ∀ z₀ : ℂ, ∀ᵐ h ∂μ, ∀ r : ℝ, qArea γ h (Metric.sphere z₀ r) = 0 := by
  intro γ hγ U μ hμ
  refine ⟨sections_level hγ Complex.continuous_re vol_line U μ hμ, fun z₀ => ?_⟩
  exact sections_level hγ (s := fun z => dist z z₀) (by fun_prop) (fun c => Measure.addHaar_sphere volume z₀ c) U μ hμ

/-- The row of the table also names the horizontal lines. -/
theorem horizontal_null {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (U : Window) (μ : Measure (Fld U)) (hμ : LocGFF U μ) :
    ∀ᵐ h ∂μ, ∀ c : ℝ, qArea γ h {z | z.im = c} = 0 := by
  refine sections_level hγ Complex.continuous_im (fun c => ?_) U μ hμ
  have h : Complex.im ⁻¹' {c} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {c}) := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

end MoT.S03A8
