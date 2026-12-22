import IGBlueprint.Lib.N4_1BVGeneral
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N4_1CorrH

/-! # The zero-mean law of a pulled corridor window (node 27.3) -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

theorem zero_window {C : Corridor} {V : Window} (hf : C.fits V) :
    (gffLaw V (fun _ => 0)).map (pullAdd C.obs C.f (fun _ => 0)) ≪
      (gffLaw hWin (fun _ => 0)).map (restrictField C.obs) := by
  have hfit := hf
  obtain ⟨hG, -, hOH, hObreg, hObc, hclO, hObO, -, -, -, hfd, hfi, hfmaps, hlift, hcont⟩ := hfit
  have hcon : ∀ x : ℝ, (x : ℂ) ∈ closure (points C.obs) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points C.outer := fun x hx => by
    obtain ⟨r, hr, hsub, -⟩ := hcont x hx
    exact ⟨r, hr, hsub⟩
  have h1 := N4_1.equivalent_pull (m := fun _ => 0) (σ := 0) hG.2 continuousOn_const hOH hObO hObc
    hclO hObreg.2.nonempty hcon hfd hfi hfmaps (fun z hz => (hlift.2 z hz).1) hlift.1
    (N4_1BVGeneral.corridor_BV C V hf hfd hfi)
  have h2 := N4_1.equivalent_restrict_half (O := C.outer) (Ob := C.obs) (M := fun _ => 0)
    locallyIntegrableOn_zero hOH hObO hObc hclO hObreg.2.nonempty hcon
  have e1 : coordField (U := V) C.obs C.f C.a 0 = pullAdd C.obs C.f (fun _ => 0) := by
    funext h
    unfold coordField
    congr 1
    funext z
    simp
  have e2 : (fun z : ℂ => (0:ℝ) - 0 * C.a z) = fun _ => 0 := by
    funext z
    simp
  rw [e1, e2] at h1
  exact h1.1.trans h2.2

end IGBlueprint.Lib.N27_3
