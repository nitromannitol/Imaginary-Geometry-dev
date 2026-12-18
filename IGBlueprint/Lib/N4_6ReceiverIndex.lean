import IGBlueprint.Lib.N4_6RationalWindow
import IGBlueprint.Lib.N4_6FlaredChoice
import Mathlib.Analysis.Convex.Contractible

/-! A fixed countable family of physical windows, interior probes, pole
rotations, receiving nests and argument turns supplies every geometric
choice used in the receiving comparison. -/

set_option autoImplicit false
noncomputable section

open Set Metric Topology Complex

namespace IGBlueprint.Lib.N4_6ReceiverIndex

open IGBlueprint IGBlueprint.Lib.N4_6RationalWindow
open IGBlueprint.Lib.N4_6FlaredNest IGBlueprint.Lib.N4_6FlaredChoice
open IGBlueprint.Lib.N4_1
open SupercriticalConformalCovariance

abbrev WindowIndex (C : Cap) :=
  {j : ℚ × ℚ // 0 < j.2 ∧ rationalWindow j ⊆ points C.inside}

theorem window_open {C : Cap} (j : WindowIndex C) : IsOpen (rationalWindow j.1) :=
  isOpen_ball.inter QuantumZipper.isOpen_H

theorem window_proper {C : Cap} (j : WindowIndex C) : rationalWindow j.1 ≠ univ := by
  intro he
  have h := (show (0 : ℂ) ∈ rationalWindow j.1 by rw [he]; trivial).2
  change 0 < (0 : ℂ).im at h
  simp at h

theorem window_simplyConnected {C : Cap} (j : WindowIndex C) : IsSimplyConnected (rationalWindow j.1) := by
  have hr : 0 < (j.1.2 : ℝ) := by exact_mod_cast j.2.1
  have hc : Convex ℝ (rationalWindow j.1) :=
    (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hn : (rationalWindow j.1).Nonempty := by
    let d : ℝ := (j.1.2 : ℝ)/2
    have hd : 0 < d := half_pos hr
    refine ⟨((j.1.1 : ℝ) : ℂ) + (d : ℂ) * I, ?_, ?_⟩
    · change dist (((j.1.1 : ℝ) : ℂ) + (d : ℂ) * I) ((j.1.1 : ℝ) : ℂ) < (j.1.2 : ℝ)
      rw [Complex.dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hd]
      dsimp [d]
      linarith
    · change 0 < (((j.1.1 : ℝ) : ℂ) + (d : ℂ) * I).im
      simpa using hd
  letI := hc.contractibleSpace hn
  change SimplyConnectedSpace (rationalWindow j.1)
  infer_instance

abbrev FlaredIndex :=
  {j : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ //
    0 ≤ (j.2.1 : ℝ) ∧ 0 < (j.2.2.1 : ℝ) ∧
    (j.1 : ℝ)-(j.2.2.2.1 : ℝ) < 0 ∧ 0 < (j.1 : ℝ)+(j.2.2.2.1 : ℝ) ∧
    (j.2.2.2.1 : ℝ) < (j.2.2.2.2.1 : ℝ) ∧ (j.2.2.2.2.1 : ℝ) < (j.2.2.2.2.2 : ℝ)}

def nest (j : FlaredIndex) : Nest :=
  flaredNest (j.1.1 : ℝ) (j.1.2.1 : ℝ) (j.1.2.2.1 : ℝ)
    (j.1.2.2.2.1 : ℝ) (j.1.2.2.2.2.1 : ℝ) (j.1.2.2.2.2.2 : ℝ) j.2.1 j.2.2.1

theorem nest_valid (j : FlaredIndex) : (nest j).valid :=
  flaredNest_valid j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1 j.2.2.2.2.2.1 j.2.2.2.2.2.2

abbrev DiskIndex (C : Cap) := WindowIndex C × (ℚ × ℚ)

abbrev ChartIndex (C : Cap) := DiskIndex C × ℚ

abbrev ReceiverIndex (C : Cap) := ChartIndex C × (FlaredIndex × ℤ)

end IGBlueprint.Lib.N4_6ReceiverIndex
