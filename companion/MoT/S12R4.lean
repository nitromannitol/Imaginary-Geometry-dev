import IGBlueprint.Lib.N76_7Fin
import MoT.S12R4D
import MoT.S08CA

/-!
# Piece 12-R4: the trace of whole-plane `SLE_k(ρ)` has area zero and is locally removable

Text: Lemma `l:remove` (12.1), the whole-plane family, `paper/parts/16-inverse.tex`.

The proof. Each point of the trace other than `0` is first visited at a time with positive gap to the force (8c, part D). On a short
window about this time the driver of the ray is absolutely continuous with respect to `√k B` (part C), and for this driver the evolution
is an ordinary chord in a half-plane chart (part B), which 12-R2 covers by arcs with summable shadows. The arcs are moved to the plane by
the chart at the beginning of the window. Then 12-R1 and the category argument (part A). Later returns of the ray to an arc play no part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

namespace MoT.S12R4

/-- Almost surely the ray is good and covered. -/
theorem ae_covered {k : ℝ} (hk : flowing k) {ρ : ℝ} (hρ : -2 < ρ) :
    ∀ᵐ e ∂wpLaw k ρ 0, N37_4Fin.Ln e ∧ Continuous e.X ∧ Covered (range e.η) := by
  have hp : (⟨k, ρ, 0⟩ : Seed).good := ⟨hk.1, hρ⟩
  have h1 := S08C.ae_ln hp hk.2
  have h2 := N24_5.planeLaw_rayLaw hp
  rw [show (⟨k, ρ, 0⟩ : Seed).rayLaw = wpLaw k ρ 0 by simp [Seed.rayLaw, Seed.μ]] at h1 h2
  have h2' : PlaneLaw k ρ 0 (wpLaw k ρ 0) := by simpa [Seed.μ] using h2
  filter_upwards [h1, h2'.2.1, ae_windows hk hρ h2'] with e h3 h4 h5
  exact ⟨h3, h4.2.1, covered_ray h3 h4.2.1 h5⟩

/-- **12-R4** (text 12.1 for whole-plane curves). Let `0 < k < 4` and `ρ > -2`. Almost surely the trace of whole-plane `SLE_k(ρ)` from
`0` to `∞` has area zero, and it is locally removable in the plane without the mark `0`: on every open patch `U ⊆ ℂ ∖ {0}`, a map which
is continuous on `U`, and holomorphic and injective on `U` off the trace, is holomorphic and injective on `U`. -/
theorem ray_removable {k : ℝ} (hk : flowing k) {ρ : ℝ} (hρ : -2 < ρ) :
    ∀ᵐ c ∂wpTrace k ρ 0, volume c.finiteTrace = 0 ∧ Anc.LocRem {0}ᶜ c.finiteTrace := by
  have hp : (⟨k, ρ, 0⟩ : Seed).good := ⟨hk.1, hρ⟩
  have h2 : PlaneLaw k ρ 0 (wpLaw k ρ 0) := by
    have := N24_5.planeLaw_rayLaw hp
    simpa [Seed.rayLaw, Seed.μ] using this
  have := h2.1
  have h := N76_7Fin.ae_path (S := {e : PlaneRay | Covered (e.path.finiteTrace \ {0})}) (P := wpLaw k ρ 0) (by
    filter_upwards [ae_covered hk hρ] with e he
    exact ⟨he.2.2.mono (finiteTrace_subset he.1), ⟨he.1.fine.gen, tendsto_ray he.1⟩, he.2.1⟩)
  unfold wpTrace
  filter_upwards [h] with c ⟨e, he, hec⟩
  rw [← hec]
  exact Covered.conclusion (Lib.ChartChoice.isClosed_finiteTrace _) he

end MoT.S12R4
