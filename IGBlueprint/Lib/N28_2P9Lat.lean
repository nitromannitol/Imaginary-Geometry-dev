import IGBlueprint.Lib.N28_2P9Def
import IGBlueprint.Lib.N28_2P7

/-!
# Node 28.2, piece P9: no contact from the side `e` for a gap at most `-πχ`

`ae_late`: the second line of a reference gate does not arrive from the side of its root at a first contact with the first
line, if the gap of the heights on this side is at most `-πχ`. The outcomes of a first contact (`N28_2P7.ref_of_first`,
from `N27_3K6.lateGap` and its mirror image) all have a larger gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P9

/-- LAW part 1: no contact from the side `e` for a gap below `-πχ`. -/
theorem ae_late {k : ℝ} (hk : flowing k) {α β : ℝ} {e : Side}
    (hg : e.sign * (gateOf k 0 e.sign α β).height k ≤ -(π * chi k)) :
    ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law, ∀ t τ : ℝ,
      ¬ Contact ((gateOf k 0 e.sign α β).first k h) ((gateOf k 0 e.sign α β).second k h) e t τ := by
  have hsg : (0 : ℝ) ≠ e.sign := by cases e <;> norm_num [Side.sign]
  have hv : (gateOf k 0 e.sign α β).valid k := gateOf_valid hsg
  have he : 0 < e.sign * ((gateOf k 0 e.sign α β).y - (gateOf k 0 e.sign α β).x) := by
    show 0 < e.sign * (e.sign - 0)
    rw [sub_zero]; exact mul_self_pos.2 hsg.symm
  filter_upwards [N27_3K5.ae_refFacts hk (N27_3K6.lateGap hk) hv] with h hR t τ hC
  obtain ⟨Γ, Δ, ζ, ξ, ρ, ρ', ra, rb, -⟩ := id hR
  obtain ⟨S, hS, hmiss⟩ := hC.new
  obtain ⟨f, hf, hfs⟩ := hC.side
  have hstr := N28_2P7.arrive_strict (ra.localArc hC.ht) (localArc_continuousAt (rb.localArc hC.hτ)) hC.ht.1
    hC.hτ.1 hS.1 hC.meet hmiss hf hfs
  obtain ⟨τ₁, hτ₁⟩ := exists_between hC.hτ.2
  have hlow := (N28_2P7.ref_of_first hR he hC.ht hC.hτ hC.meet hC.up hS hmiss hf hstr hτ₁).low
  linarith

end IGBlueprint.Lib.N28_2P9
