import IGBlueprint.Lib.N27_1Assembly
import IGBlueprint.Lib.N27_1Fresh

/-! Node 27.1 (board draft, igc-c2): **(e2) under the wall law.**

Almost surely the stopped rays of the maximal (wall) family are consistent along the exhauster,
so end times are monotone and one-step agreement holds (`mono_step_of_consistent`). Then
freshness at `s` follows from the stage conditions on the stopped rays
(`Fresh.fresh_of_eta_stages`): injectivity of `(γ i).η` on `[s, endTime i]`, and avoidance of
the front trace on `(s, endTime i]`. This is the (e2) companion of `ae_lands_of_decoded` (e3). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- **(e2) under the wall law**, from the decoded stage conditions. -/
theorem ae_fresh_of_decoded (h22 : H22) {k : ℝ} (hk : flowing k) (m : ℝ) :
    ∀ᵐ y ∂maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m), ∀ s : ℝ,
      Ray.live (around hWin Complex.I) y.1 s →
      (∀ i, InjOn (y.1 i).η (Icc s (Ray.endTime (around hWin Complex.I) y.1 i))) →
      (∀ i, ∀ t ∈ Ioc s (Ray.endTime (around hWin Complex.I) y.1 i),
        (y.1 i).η t + Complex.I ∉ (Ray.front hWin Complex.I y.1 s).finiteTrace) →
      Ray.fresh hWin Complex.I y.1 s := by
  have hp := flow_good' hk
  have hU := properData_aroundI m
  have hex := exhausts_exhauster h22 hp hU
  obtain ⟨-, hcons, -⟩ := maximal_spec h22 hp hU
  filter_upwards [hcons] with y hc s hs hinj hav
  obtain ⟨hmono, hstep⟩ := mono_step_of_consistent hex hc
  exact Fresh.fresh_of_eta_stages hmono hstep hs hinj hav

end IGBlueprint.Lib.N27_1
