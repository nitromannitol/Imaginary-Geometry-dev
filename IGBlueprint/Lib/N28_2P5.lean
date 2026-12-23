import IGBlueprint.Lib.N28_2P5Base
import IGBlueprint.Lib.N28_2P5Face

/-!
# Node 28.2: the landing of a passage at a contact with its last loop

`exists_landing`: near a contact of a passage with its last loop there is a landing whose normalized chart, with a
nest of one countable family, covers the passage from the landing to beyond the contact, and the cell is bounded
only by the two arcs at the contact. The case `s = t`, in which the passage closes the loop at the contact, is
`Past.site_base`; the case of a later contact is `Past.site_ret`; the chart is `Site.land`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (Lead regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC)

namespace IGBlueprint.Lib.N28_2P5

/-- **The landing at a contact with the last loop.** -/
theorem exists_landing : ∃ 𝒩 : Set Nest, 𝒩.Countable ∧ (∀ N ∈ 𝒩, N.valid) ∧
    ∀ (a : Passage) (u t S s y : ℝ), IsPath a → PastLoop a u t S → s ∈ Ico t S → y ∈ Ico u t → a.pos s = a.pos y →
      (s = t → y = u ∧ ∃ q ∈ Ioo u t, ∀ v ∈ Ioo q t, a.pos v ∉ a.earlier q) →
      ∀ B ∈ 𝓝 (a.pos s), ∀ δ > 0, y + δ < s - δ → Icc (y - δ) (y + δ) ⊆ a.I →
        ∃ D ∈ regions, D ⊆ B ∧ Bornology.IsBounded D ∧ ∃ N ∈ 𝒩, ∃ (i : ℚ × ℚ) (e : Side) (τ η : ℝ) (χ : ℂ → ℂ),
          t ≤ τ ∧ s - δ < τ ∧ τ ≤ s ∧ (t < τ → ∃ r ∈ Ico t τ, ∀ v ∈ Ioo r τ, a.pos v ∉ a.pos '' Icc u t) ∧
          0 < η ∧ Returns a τ ∧ Lands D (a.earlier τ) (ratC i) N e a.pos τ χ ∧
          cellOf D (a.earlier τ) (ratC i) = cellOf D (arms a y s δ τ) (ratC i) ∧
          (∀ x ∈ N.outer.flat, χ x ∈ arms a y s δ τ) ∧
          (∀ v ∈ Icc τ (s + η), v ∈ a.I ∧
            ∃ w ∈ closure (points N.inner.inside), w ∉ value '' N.inner.edge.trace ∧ a.pos v = χ w) := by
  refine ⟨Kn, Kn_countable, Kn_valid, fun a u t S s y hI hL hs hy hsy hbase B hB δ hδ hyδ hyI => ?_⟩
  have h := past_of hI hL
  have key : ∃ D Γ E j τ η c, Site a u t s y δ D Γ E j τ η c ∧ D ⊆ B := by
    rcases hs.1.eq_or_lt with h1 | h1
    · obtain ⟨h2, q, hq, hq1⟩ := hbase h1.symm
      subst h1 h2
      exact h.site_base hq hq1 hB hδ hyδ hyI
    · exact h.site_ret ⟨h1, hs.2⟩ (Ico_subset_Icc_self hy) hsy hB hδ hyδ hyI
  obtain ⟨D, Γ, E, j, τ, η, c, hS, hDB⟩ := key
  exact ⟨D, hS.reg, hDB, hS.corner.Dbdd, hS.land⟩

end IGBlueprint.Lib.N28_2P5
