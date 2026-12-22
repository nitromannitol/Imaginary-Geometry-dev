import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N27_4Hull
import IGBlueprint.Lib.N1_1Curve

/-! A map into the complement of a hull leaves every compact set at the boundary (Node 27.4, card 118). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem escape_hull {K : Set ℂ} (hc : IsCompact K)
    {f g : ℂ → ℂ} (hf : MapsTo f H (H \ fillH K))
    (hg : ContinuousOn g (H \ fillH K)) (hm : MapsTo g (H \ fillH K) H)
    (hi : LeftInvOn g f H) (x : ℝ) {L : Set ℂ}
    (hs : L ⊆ H \ K) (hl : IsCompact L) :
    ∀ᶠ z in 𝓝[H] (x : ℂ), f z ∉ L := by
  have hKc : closure K = K := hc.isClosed.closure_eq
  have hUo : IsOpen (H \ closure K) := N1_1.isOpen_H.sdiff isClosed_closure
  let V : Set ℂ := {q | q ∈ H \ closure K ∧
    Bornology.IsBounded (connectedComponentIn (H \ closure K) q)}
  have hV : IsOpen V := by
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    refine Filter.mem_of_superset
      ((hUo.connectedComponentIn (x := q)).mem_nhds (mem_connectedComponentIn hq.1)) fun r hr => ?_
    refine ⟨connectedComponentIn_subset _ _ hr, ?_⟩
    rw [← connectedComponentIn_eq hr]
    exact hq.2
  have hVf : V ⊆ fillH K := fun q hq => ⟨hq.1.1, Or.inr hq.2⟩
  have hL : L \ V ⊆ H \ fillH K := fun q hq => by
    obtain ⟨h1, h2⟩ := hs hq.1
    refine ⟨h1, ?_⟩
    rintro ⟨-, h3 | h3⟩
    · rw [hKc] at h3
      exact h2 h3
    · refine hq.2 ⟨⟨h1, ?_⟩, h3⟩
      rw [hKc]
      exact h2
  have hcp : IsCompact (g '' (L \ V)) := (hl.diff hV).image_of_continuousOn (hg.mono hL)
  have hx : (x : ℂ) ∉ g '' (L \ V) := by
    rintro ⟨q, hq, h⟩
    have h1 : 0 < (g q).im := hm (hL hq)
    rw [h, Complex.ofReal_im] at h1
    exact lt_irrefl _ h1
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (hcp.isClosed.isOpen_compl.mem_nhds hx)] with z hz h1 h2
  exact h1 ⟨f z, ⟨h2, fun h3 => (hf hz).2 (hVf h3)⟩, hi hz⟩

end IGBlueprint.Lib.N27_4
