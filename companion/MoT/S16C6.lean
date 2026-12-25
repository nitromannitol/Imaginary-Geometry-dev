import MoT.S16C6C
import MoT.S16C6D
import MoT.S16C3A

/-!
# 16.C6: the cut chain determines the cone with its directed curve

Text: `paper/parts/22-zip.tex`, 863 to 878.
* `determines` (16.C6a): on an event of probability one, two samples with the same ordered chain are the same sphere with curve.
* `borel` (16.C6b): then the decorated cone is a Borel function of the chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C6

/-- **16.C6a, the cut determines the decorated cone** . -/
theorem determines {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∃ E : Set (Dec ⊤ 1), (∀ᵐ q ∂coneSlit γ W, q ∈ E) ∧
      ∀ q ∈ E, ∀ q' ∈ E, coneCut γ q = coneCut γ q' → DSphere.mk γ q = DSphere.mk γ q' := by
  refine ⟨{q | ∃ d, Nice γ q d ∧ coneCut γ q = plainBeads γ d.out ∧ LocRem {0}ᶜ (q.2 0).finiteTrace ∧
    S15O1.IsThin ⊤ (q.2 0).finiteTrace ∧ NegSobolev (1 / 8) q.1}, ?_, ?_⟩
  · filter_upwards [S16C4.incidences hγ hW, MoT.S16C3A.shores hγ hW, MoT.S16C3B.clock hγ hW, ae_scales hγ hW, ae_field hγ hW, ae_trace hγ hW]
      with q h1 h2 h3 h4 h5 h6
    obtain ⟨d, hd⟩ := S13C0.exists_list (γ := γ) (A := slitWalls) S13C0.isOpen_planeRegion (S13C0.labelled_single q)
    have hc := (S13C0.coneCut_chain (γ := γ) q (h1 d hd).once).2 d hd
    exact ⟨d, ⟨hd, h1 d hd, h3 d hd, (h2 d hd).1, h4 d hc⟩, hc, h6.1, h6.2, h5⟩
  · rintro q ⟨d, h, hc, hr, -, hN⟩ q' ⟨d', h', hc', -, hS, hN'⟩ hqq
    exact same_sphere h h' hr hS (fun b hb => (Sk16.s15_O3 hγ hW).2 _ b hb hN) hN' (hc.symm.trans (hqq.trans hc'))

end MoT.S16C6
