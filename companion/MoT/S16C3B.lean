import MoT.Sk16C1
import MoT.S16C3BD
import MoT.S16C3BF

/-!
# Pieces 16.C3b and 16.C3c: the clock on each shore, and continuous changes of the field

Text: `paper/parts/22-zip.tex`, 390 to 415 (16.C3b); `24-ray.tex`, use in 18.1 (16.C3c).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C3B

/-- **16.C3b, the clock.** On each shore the cumulative length is a homeomorphism of the open time line onto `(0,∞)`; it reads the position on
the bank, in particular the pinches of a bead sit at the length of the beads before it. -/
theorem clock {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, ∀ d, IsSlitCut γ q d → Sk16.SlitLengths γ d := by
  have h1 := ae_wedge_rep hγ hW (ae_clockChain hγ hW)
  rw [← (Sk16.n16_C1 hγ hW).2] at h1
  filter_upwards [ae_shore hγ hW, (S08S1.slit_pieces hγ hW).1, ae_of_ae_map (Sk16.n16_C1 hγ hW).1 h1] with q hS hq hx d hd
  obtain ⟨r, ⟨H, hr⟩, hx⟩ := hx
  exact slitLengths (hS d hd).2 (H.congr hr (sameBeads (hx.trans (hq.2 d hd))))

/-- **16.C3c, continuous changes of the field**, on one event for all `u`: the shore lengths of the cone field plus `u` are the old ones
multiplied by `e^{γu/2}` at the visit. -/
theorem weyl {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, ∀ u : ℂ → ℝ, ContinuousOn u {0}ᶜ → LocallyIntegrable u volume →
      (∃ d', IsSlitCut γ (q.1 + regular ⊤ u, q.2) d') ∧
      ∀ d d', IsSlitCut γ q d → IsSlitCut γ (q.1 + regular ⊤ u, q.2) d' → ∀ s,
        shoreLen γ d' s = (shoreLen γ d s).withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * u (value ((q.2 0).run t)))) := by
  have h1 := ae_wedge_rep hγ hW (ae_good (W := W) hγ)
  rw [← (Sk16.n16_C1 hγ hW).2] at h1
  filter_upwards [ae_shore hγ hW, (S08S1.slit_pieces hγ hW).1, ae_of_ae_map (Sk16.n16_C1 hγ hW).1 h1] with q hS hq hx u hu hli
  refine ⟨S13C0.exists_list S13C0.isOpen_planeRegion (S13C0.labelled_single _), fun d d' hd hd' s => ?_⟩
  obtain ⟨r, hr, hx⟩ := hx
  exact shore_weyl hγ hd (hS d hd).1 (fun _ hm => (sameBeads (hx.trans (hq.2 d hd))).good hγ hr hm) hu hli hd' s

end MoT.S16C3B
