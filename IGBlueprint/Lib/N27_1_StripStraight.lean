import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1_ReceiverStrip

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def recenter (f : Flattening) (z : ℂ) : Flattening :=
  ⟨f.F.trans (Homeomorph.subRight (f.F z)), f.L⟩

theorem StripStraight {a : Passage} {T l r : ℝ} {f : Flattening} (h : arcStrip a f T l r)
    (hf : PairLift univ f.F f.L) {u : ℝ} (hu : u ∈ Ioo l r) :
    (recenter f (a.pos u)).straight a u ∧
    ∀ z, ((recenter f (a.pos u)).F z).im = (f.F z).im := by
  obtain ⟨-, -, -, -, hmono, him⟩ := h
  have hF : ∀ z, (recenter f (a.pos u)).F z = f.F z - f.F (a.pos u) := fun z => rfl
  have hu' := Ioo_subset_Icc_self hu
  have hIm : ∀ z, ((recenter f (a.pos u)).F z).im = (f.F z).im := fun z => by
    rw [hF, Complex.sub_im, him u hu', sub_zero]
  refine ⟨⟨⟨hf.1, fun z hz w hw hne => ?_⟩, by rw [hF, sub_self], Icc l r,
    Icc_mem_nhds hu.1 hu.2, ?_, fun t ht => by rw [hIm]; exact him t ht⟩, hIm⟩
  · have := hf.2 z hz w hw hne
    rw [hF, hF, sub_sub_sub_cancel_right]
    exact this
  · intro x hx y hy hxy
    have h1 : (f.F (a.pos x)).re < (f.F (a.pos y)).re := hmono hx hy hxy
    show ((recenter f (a.pos u)).F (a.pos x)).re < ((recenter f (a.pos u)).F (a.pos y)).re
    rw [hF, hF, Complex.sub_re, Complex.sub_re]
    linarith

end IGBlueprint.Lib.N27_1
