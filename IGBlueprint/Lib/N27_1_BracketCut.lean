import IGBlueprint.Lib.N27_1_OldAccess

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025

namespace Items

variable {U : Window} {b : PlaneRay} {T s d q : ℝ}

/-- 7.07: the two images of the old circle lie on opposite sides of the new cut. -/
theorem bracketCut (h : ExitReg U b T) (hc : CleanSlit b T s d q) :
    ∃ l r : ℝ, 0 < l ∧ l < b.cut q ∧ b.cut q < r ∧ r < fullTurn ∧
      ‖(b.inward d).inv (q-d).toNNReal (cis (l-b.U q))‖ = 1 ∧
      ‖(b.inward d).inv (q-d).toNNReal (cis (r-b.U q))‖ = 1 := by
  obtain ⟨hds, hsq, hqT, -, -, -, -, hXd, -⟩ := id hc
  have hdq : d < q := hds.trans hsq
  have hcut : b.cut d ∈ Ioo 0 fullTurn := by
    unfold PlaneRay.cut
    exact ⟨by linarith [hXd.2], by linarith [hXd.1]⟩
  have hx1 : b.cut d / 2 ∈ Ioo 0 fullTurn :=
    ⟨by linarith [hcut.1], by linarith [hcut.1, hcut.2]⟩
  have hx2 : (b.cut d + fullTurn) / 2 ∈ Ioo 0 fullTurn :=
    ⟨by linarith [hcut.1, hcut.2], by linarith [hcut.2]⟩
  obtain ⟨y1, h1, e1⟩ := oldAccess h hc hx1
  obtain ⟨y2, h2, e2⟩ := oldAccess h hc hx2
  have hco := h.1.2
  have hl := (hco d q hdq hqT.le _ _ h1).1 (by linarith [hcut.1])
  have hr := (hco d q hdq hqT.le _ _ h2).2 (by linarith [hcut.2])
  have hrange : ∀ x y, b.oldPoint d q x y → y ∈ Ioo 0 fullTurn := by
    rintro x y ⟨g, -, hgq, hg⟩
    exact hgq ▸ (hg q (right_mem_Icc.2 hdq.le)).1
  refine ⟨y1, y2, (hrange _ _ h1).1, hl, hr, (hrange _ _ h2).2, ?_, ?_⟩
  · rw [e1]; exact norm_cis _
  · rw [e2]; exact norm_cis _

end Items

end IGBlueprint.Lib.N27_1.Q025
