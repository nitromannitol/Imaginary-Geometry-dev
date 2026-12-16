import IGBlueprint.Lib.MathlibAll

/-!
# Node 1.1, step 4: functionals that depend only on the prefix are Borel functions of it

"Conditioning down from the stopped curve to the driving pair" (IG.tex 268-275) uses that the
s-clock at a cut is observed from the cut alone. Here is the measure-theoretic form: let `g` be a
measurable map from a standard Borel space `X` and `f` a measurable `[0, ∞]`-valued function that
depends only on `g` on a measurable set `E`. Then `f = h ∘ g` on `E` for a measurable `h`
(`exists_measurable_factor`).

Proof: for each rational `q` the images `g(E ∩ {f < q})` and `g(E ∩ {f ≥ q})` are disjoint
analytic sets (`MeasurableSet.analyticSet_image`), so the Lusin separation theorem
(`AnalyticSet.measurablySeparable`) gives a Borel set `B q` containing the first and missing the
second. Then `h y = inf {q | y ∈ B q}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N1_1

/-- **Factorization through a Borel image.** -/
theorem exists_measurable_factor {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y]
    {g : X → Y} (hg : Measurable g) {f : X → ℝ≥0∞} (hf : Measurable f) {E : Set X}
    (hE : MeasurableSet E) (hfac : ∀ x ∈ E, ∀ x' ∈ E, g x = g x' → f x = f x') :
    ∃ h : Y → ℝ≥0∞, Measurable h ∧ ∀ x ∈ E, f x = h (g x) := by
  have hsep : ∀ q : ℚ, ∃ B : Set Y,
      g '' (E ∩ {x | f x < ENNReal.ofReal q}) ⊆ B ∧
      Disjoint (g '' (E ∩ {x | ENNReal.ofReal q ≤ f x})) B ∧ MeasurableSet B := fun q => by
    refine AnalyticSet.measurablySeparable
      ((hE.inter (measurableSet_lt hf measurable_const)).analyticSet_image hg)
      ((hE.inter (measurableSet_le measurable_const hf)).analyticSet_image hg) ?_
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hxE, hx⟩, rfl⟩ ⟨x', ⟨hx'E, hx'⟩, hgx⟩
    have := hfac x hxE x' hx'E hgx.symm
    simp only [mem_setOf_eq] at hx hx'
    rw [this] at hx
    exact absurd hx (not_lt.2 hx')
  choose B hSB hTB hBm using hsep
  classical
  refine ⟨fun y => ⨅ q : ℚ, if y ∈ B q then ENNReal.ofReal q else ⊤,
    Measurable.iInf fun q => Measurable.ite (hBm q) measurable_const measurable_const,
    fun x hx => le_antisymm ?_ ?_⟩
  · refine le_iInf fun q => ?_
    split_ifs with hq
    · by_contra hlt
      exact Set.disjoint_left.1 (hTB q) ⟨x, ⟨hx, (not_le.1 hlt).le⟩, rfl⟩ hq
    · exact le_top
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hb
    refine (iInf_le _ q).trans ?_
    rw [if_pos (hSB q ⟨x, ⟨hx, hq1⟩, rfl⟩)]
    exact hq2.le

end IGBlueprint.Lib.N1_1
