import IGBlueprint.Lib.N27_1HalfData

/-! Node 27.1, card 244: the window left of the ray. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open Q025
open TipCut

theorem BankWindow {b : PlaneRay} {s : ℝ} (hk : IsCompact (frontAt b s))
    (hh : frontAt b s ⊆ IGBlueprint.H) :
    IsCompact (b.trace s) ∧ b.trace s ⊆ points (around hWin Complex.I) ∧
      points (bankWindow b s) = points (around hWin Complex.I) \ b.trace s ∧
      points (bankWindow b s) = {z : ℂ | z + Complex.I ∈ IGBlueprint.H \ frontAt b s} := by
  have he : b.trace s = (fun z => z - Complex.I) '' frontAt b s := by
    unfold frontAt
    rw [image_image]
    simp only [add_sub_cancel_right, image_id']
  have hc : IsCompact (b.trace s) := he ▸ hk.image (continuous_id.sub continuous_const)
  have hsub : b.trace s ⊆ points (around hWin Complex.I) := by
    intro z hz
    have h : 0 < (z + Complex.I).im := hh (mem_image_of_mem _ hz)
    rw [Complex.add_im, Complex.I_im] at h
    exact mem_aroundI.2 (by linarith)
  have hopen : IsOpen (points (around hWin Complex.I) \ b.trace s) :=
    (around hWin Complex.I).2.sdiff hc.isClosed
  have h1 : points (bankWindow b s) = points (around hWin Complex.I) \ b.trace s :=
    hopen.interior_eq
  refine ⟨hc, hsub, h1, ?_⟩
  rw [h1]
  ext z
  have e1 : z ∈ points (around hWin Complex.I) ↔ z + Complex.I ∈ IGBlueprint.H := by
    rw [mem_aroundI]
    show -1 < z.im ↔ 0 < (z + Complex.I).im
    rw [Complex.add_im, Complex.I_im]
    constructor <;> intro h <;> linarith
  have e2 : z ∈ b.trace s ↔ z + Complex.I ∈ frontAt b s :=
    ((add_left_injective Complex.I).mem_set_image).symm
  show z ∈ points (around hWin Complex.I) ∧ z ∉ b.trace s ↔
    z + Complex.I ∈ IGBlueprint.H ∧ z + Complex.I ∉ frontAt b s
  rw [e1, e2]

end IGBlueprint.Lib.N27_1
