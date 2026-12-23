import IGBlueprint.Lib.N11_1FinRail
import IGBlueprint.Lib.N11_1WidLoc

/-! # Node 11.1 for wider gates: maps of a rectangle with real rails -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open scoped ComplexConjugate

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

/-- The rectangle with its bottom rail. -/
def lowBox : Set ℂ := {z | z.re ∈ J ∧ z.im ∈ Ico 0 Hh}

theorem ball_sub {z : ℂ} (hz : z ∈ box J (-Hh) Hh) : ∃ δ > 0, ball z δ ⊆ box J (-Hh) Hh :=
  Metric.isOpen_iff.1 (isOpen_box isOpen_J _ _) z hz

theorem rf_diff {f : ℂ → ℂ} (hc : ContinuousOn f lowBox) (hd : DifferentiableOn ℂ f (box J 0 Hh))
    (hr : Real0 f) : DifferentiableOn ℂ (rf f) (box J (-Hh) Hh) := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 : conj z ∈ box J 0 Hh := ⟨by rw [Complex.conj_re]; exact hz.1, by
      rw [Complex.conj_im]; exact ⟨by linarith, by linarith [hz.2.1]⟩⟩
    have h2 := (hd.differentiableAt ((isOpen_box isOpen_J 0 Hh).mem_nhds h1)).conj_conj
    rw [Complex.conj_conj] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
    rw [rf_down hw]
    rfl
  · -- a point of the rail
    obtain ⟨δ, hδ, hB⟩ := ball_sub hz
    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h)
    rw [hzr] at hB
    obtain ⟨g, hg, h1, h2⟩ := N4_1.reflection_conj f z.re δ hδ
      (hc.mono fun w hw => ⟨(hB hw.1).1, hw.2, (hB hw.1).2.2⟩)
      (hd.mono fun w hw => ⟨(hB hw.1).1, hw.2, (hB hw.1).2.2⟩)
      fun w hw hw0 => hr w (hB hw).1 hw0
    have hzb : z ∈ ball (z.re : ℂ) δ := by
      rw [← hzr]
      exact mem_ball_self hδ
    refine (hg.differentiableAt (isOpen_ball.mem_nhds hzb)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
    rcases le_or_gt 0 w.im with h0 | h0
    · rw [rf_up h0, h1 w hw h0]
    · rw [rf_down h0, h2 w hw h0]
  · have h1 : z ∈ box J 0 Hh := ⟨hz.1, h, hz.2.2⟩
    refine (hd.differentiableAt ((isOpen_box isOpen_J 0 Hh).mem_nhds h1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with w hw
    exact rf_up (le_of_lt hw)

end IGBlueprint.Lib.Wid.N11_1FinRail
