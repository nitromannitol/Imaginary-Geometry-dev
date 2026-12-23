import IGBlueprint.Lib.N79_1Dkr10

/-! Taken over from the other group (`80.1/RefS4.lean`, commit 2e96c945), texts and names unchanged: the one theorem which was not in the tree. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines
open IGBlueprint IGBlueprint.AnnularCut

theorem ref_line_runs (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), RefLine I x r (G r) ∧ RefRuns I x r (G r) := by
  obtain ⟨G, hG, h⟩ := ref_curve_runs p I hp hI hs ht x hx
  refine ⟨G, hG, ?_⟩
  filter_upwards [ref_glue p I hp hI hs ht, h] with r hg hc
  obtain ⟨h1, h2, h3, h4, h5, h6, hj, hR⟩ := hc
  obtain ⟨τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe, hrun⟩ := hR
  exact ⟨⟨h1, h2, h3, h4, h5, h6, ⟨gluedRay I r, rfl, hg.1, hg.2, hj⟩,
    τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe⟩, τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe, hrun⟩

end IGBlueprint.QLines
