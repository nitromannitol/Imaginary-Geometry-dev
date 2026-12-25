import IGBlueprint.Lib.PrintedP2dDefs
import IGBlueprint.Lib.N80_1GreenUnique

/-!
Theorem 1.6 in a proper domain: on a component of the complement of the stopped line which is cut
off inside the domain, the conditional mean is the mean in the plane.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Bornology

namespace IGBlueprint.PrintedIV.Domain

theorem theorem_1_6_cut_off_mean (p : Seed) (e : PlaneRay) (s : ℝ) {D : Window} (M : Fld D)
    (hK : IsClosed (e.trace s)) (hb : e.hasBanks p s) (hM : CurveValues e p s M) :
    ∃ g : ℂ → ℝ, Harmonic (points D \ e.trace s) g ∧ Represents M (points D \ e.trace s) g ∧
      (∀ w ∈ e.trace s,
        Tendsto (fun y => g y - e.mean p s y) (𝓝[points D \ e.trace s] w) (𝓝 0)) ∧
      ∀ w ∉ e.trace s, IsBounded (connectedComponentIn (e.trace s)ᶜ w) →
        connectedComponentIn (e.trace s)ᶜ w ⊆ points D →
        EqOn g (e.mean p s) (connectedComponentIn (e.trace s)ᶜ w) := by
  obtain ⟨g, hg, hrep, hlim⟩ := hM
  refine ⟨g, hg, hrep, hlim, fun w _ hbd hsub => ?_⟩
  set V := connectedComponentIn (e.trace s)ᶜ w with hV
  have hVo : IsOpen V := hK.isOpen_compl.connectedComponentIn
  have hVK : V ⊆ (e.trace s)ᶜ := connectedComponentIn_subset _ _
  have hVA : V ⊆ points D \ e.trace s := fun y hy => ⟨hsub hy, hVK hy⟩
  have hd : InnerProductSpace.HarmonicOnNhd (g - e.mean p s) V :=
    (hg.mono hVA).sub (hb.1.mono hVK)
  have h0 : ∀ x ∈ frontier V, Tendsto (g - e.mean p s) (𝓝[V] x) (𝓝 0) := by
    intro x hx
    have hxK : x ∈ e.trace s := by
      by_contra hx'
      have hCo : IsOpen (connectedComponentIn (e.trace s)ᶜ x) :=
        hK.isOpen_compl.connectedComponentIn
      obtain ⟨z, hzC, hzV⟩ : (connectedComponentIn (e.trace s)ᶜ x ∩ V).Nonempty :=
        mem_closure_iff.1 (frontier_subset_closure hx) _ hCo (mem_connectedComponentIn hx')
      have hCV : connectedComponentIn (e.trace s)ᶜ x = V :=
        (connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hzV).symm
      have hxV : x ∈ V := hCV ▸ mem_connectedComponentIn hx'
      rw [hVo.frontier_eq] at hx
      exact hx.2 hxV
    exact (hlim x hxK).mono_left (nhdsWithin_mono _ hVA)
  intro y hy
  exact sub_eq_zero.1 (IGBlueprint.Lib.N80GreenUnique.eq_zero_of_boundary hVo
    isPreconnected_connectedComponentIn hbd hd h0 y hy)

end IGBlueprint.PrintedIV.Domain
