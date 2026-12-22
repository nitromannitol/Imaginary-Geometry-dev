import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N22_1AdmissibleBall

/-! Node 27.1 (board draft, igc-c2), step A1 data: the window in `WallTrial` is
`around hWin I = {w | 0 < (w + I).im}`, with a constant mean. It has proper data
(admissible because it misses the ball of radius 1 about -3i), so `maximal_spec` applies
to the law of every `WallTrial`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem hWin_ne_top : hWin ≠ ⊤ := by
  intro h
  have h0 : (0 : ℂ) ∈ points hWin := by rw [h]; trivial
  have : (0 : ℝ) < (0 : ℂ).im := h0
  simp at this

theorem points_aroundI : points (around hWin Complex.I) = (· + Complex.I) ⁻¹' points hWin := by
  have ho : IsOpen ((· + Complex.I) ⁻¹' points hWin) :=
    hWin.2.preimage (continuous_id.add continuous_const)
  simp only [around, hWin_ne_top, ↓reduceIte, points, win]
  exact ho.interior_eq

theorem mem_aroundI {w : ℂ} : w ∈ points (around hWin Complex.I) ↔ -1 < w.im := by
  rw [points_aroundI, mem_preimage]
  show 0 < (w + Complex.I).im ↔ _
  simp only [Complex.add_im, Complex.I_im]
  constructor <;> intro h <;> linarith

theorem properData_aroundI (m : ℝ) : properData (around hWin Complex.I) (fun _ => m) := by
  have h0 : (0 : ℂ) ∈ points (around hWin Complex.I) := mem_aroundI.2 (by norm_num)
  have hdisj : Disjoint (points (around hWin Complex.I)) (ball (-(3 : ℂ) * Complex.I) 1) := by
    refine Set.disjoint_left.2 fun w hw hb => ?_
    have h1 := mem_aroundI.1 hw
    rw [mem_ball, Complex.dist_eq] at hb
    have h2 := (Complex.abs_im_le_norm _).trans_lt hb
    have h3 : (w - -(3 : ℂ) * Complex.I).im = w.im + 3 := by simp
    rw [h3] at h2
    have h4 := (abs_lt.1 h2).2
    linarith
  have hH : IsConnected QuantumZipper.H :=
    (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp [QuantumZipper.H]⟩
  refine ⟨⟨⟨0, h0⟩, N22_1.zbAdmissible_of_disjoint_ball one_pos hdisj⟩, ?_, h0, ?_, ?_⟩
  · rw [points_aroundI]
    exact (Homeomorph.addRight Complex.I).isConnected_preimage.2 hH
  · intro htop
    have : (-(2 : ℂ) * Complex.I) ∈ points (around hWin Complex.I) := by rw [htop]; trivial
    have h := mem_aroundI.1 this
    norm_num at h
  · intro x _
    exact InnerProductSpace.harmonicAt_const m

/-- The law of `WallTrial k e J` is the maximal law of 22.1. -/
theorem wallLaw_spec (h22 : H22) {k : ℝ} (hk : flowing k) (m : ℝ) :
    Maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m)
      (exhauster (around hWin Complex.I)) (maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m)) :=
  maximal_spec h22 (flow_good' hk) (properData_aroundI m)

end IGBlueprint.Lib.N27_1
