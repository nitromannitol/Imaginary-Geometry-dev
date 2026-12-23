import IGBlueprint.Lib.N72_2FinFoS
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Node 72.2, FollowStep: the wide opening of a polygonal window

`exists_cut`: a smooth, odd, compactly supported function equal to the profile of the pole on the neighbourhood of the window.
`wp a z l M c`: the opening. `geo_wp`: it satisfies `Geo`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open InteractingSLE.Restart.FlowStopIdentCMI (CMCut)
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

/-- The profile of the pole for the branch off the polygon, on both half-planes. -/
def prH (α b : ℝ) (z : ℂ) (l : List ℂ) (w : ℂ) : ℂ :=
  (α : ℂ) * (brL z l w + conj (brL z l (conj w))) + Complex.I * b * (brL z l w - conj (brL z l (conj w)))

section Cut

variable {z : ℂ} {l : List ℂ} {M c : ℝ}

theorem prH_conj (α b : ℝ) (w : ℂ) : (prH α b z l (conj w)).im = -(prH α b z l w).im := by
  unfold prH
  simp
  ring

theorem prH_eq (h : Pw z l M c) (α b : ℝ) {w : ℂ} (hw : 0 ≤ w.im) : (prH α b z l w).im = brFun α b (brL z l) z w := by
  unfold prH brFun
  rw [conj_brL h.z_pos h.l_pos hw]

theorem analyticAt_prH (h : Pw z l M c) (α b : ℝ) {w : ℂ} (hw : 0 < gd z l w) : AnalyticAt ℂ (prH α b z l) w := by
  have h1 : ∀ v, 0 < gd z l v → AnalyticAt ℂ (brL z l) v := fun v hv => analyticAt_brL h.z_pos h.l_pos (notMem_of_gd hv)
  have hO : IsOpen {v | 0 < gd z l v} := isOpen_lt continuous_const (continuous_gd z l)
  have h2 : AnalyticAt ℂ (fun v => conj (brL z l (conj v))) w := by
    have : DifferentiableOn ℂ (fun v => conj (brL z l (conj v))) {v | 0 < gd z l v} := fun v hv => by
      have h3 := (h1 (conj v) (by rw [gd_conj]; exact hv)).differentiableAt.conj_conj
      rw [Complex.conj_conj] at h3
      exact h3.differentiableWithinAt
    exact this.analyticAt (hO.mem_nhds hw)
  exact (analyticAt_const.mul ((h1 w hw).add h2)).add (analyticAt_const.mul ((h1 w hw).sub h2))

theorem exists_bump (z : ℂ) (l : List ℂ) {M c : ℝ} (hM : 0 < M) (hc : 0 < c) : ∃ χ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
    (∀ w, χ (conj w) = χ w) ∧ (∀ w, 3 * M ≤ ‖w‖ ∨ gd z l w ≤ c / 2 → χ w = 0) ∧ ∀ w ∈ Np z l M c, χ w = 1 := by
  obtain ⟨f, hf, -, h0, h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤) (s := {w : ℂ | 3 * M ≤ ‖w‖} ∪ {w | gd z l w ≤ c / 2})
    (t := {w : ℂ | ‖w‖ ≤ 2 * M} ∩ {w | c ≤ gd z l w})
    ((isClosed_le continuous_const continuous_norm).union (isClosed_le (continuous_gd z l) continuous_const))
    ((isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const (continuous_gd z l)))
    (disjoint_left.2 fun w hw hw' => by
      rcases hw with h | h
      · have h2 : ‖w‖ ≤ 2 * M := hw'.1
        have h3 : 3 * M ≤ ‖w‖ := h
        linarith
      · have h2 : c ≤ gd z l w := hw'.2
        have h3 : gd z l w ≤ c / 2 := h
        linarith)
  refine ⟨fun w => (f w + f (conj w)) / 2, ?_, fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · exact (hf.add (hf.comp Complex.conjCLE.contDiff)).div_const _
  · simp only [Complex.conj_conj]; ring
  · have e1 : f w = 0 := (h0 w).1 hw
    have e2 : f (conj w) = 0 := (h0 _).1 (by
      show 3 * M ≤ ‖conj w‖ ∨ gd z l (conj w) ≤ c / 2
      rwa [Complex.norm_conj, gd_conj])
    simp [e1, e2]
  · have e1 : f w = 1 := (h1 w).1 ⟨hw.1.le, hw.2.le⟩
    have e2 : f (conj w) = 1 := (h1 _).1 (by
      show ‖conj w‖ ≤ 2 * M ∧ c ≤ gd z l (conj w)
      rw [Complex.norm_conj, gd_conj]; exact ⟨hw.1.le, hw.2.le⟩)
    simp [e1, e2]

theorem exists_cut (h : Pw z l M c) (α b : ℝ) : ∃ F : CMCut, (∀ w ∈ Np z l M c, w ∈ QuantumZipper.H → F.f w = brFun α b (brL z l) z w) ∧
    ∀ w ∈ Np z l M c, QuantumZipper.K3.greenDensity F.f w = 0 := by
  obtain ⟨χ, hχ, hχc, hχ0, hχ1⟩ := exists_bump z l h.M_pos h.c_pos
  have hc2 : 0 < c / 2 := by linarith [h.c_pos]
  refine ⟨⟨fun w => χ w * (prH α b z l w).im, ?_, ?_, fun w => ?_⟩, fun w hw hwH => ?_, fun w hw => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : 0 < gd z l w
    · have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (prH α b z l) w := ((analyticAt_prH h α b hw).contDiffAt).restrict_scalars ℝ
      exact hχ.contDiffAt.mul (Complex.imCLM.contDiff.contDiffAt.comp w h1)
    · have h0 : (fun w => χ w * (prH α b z l w).im) =ᶠ[𝓝 w] fun _ => 0 := by
        have hopen : IsOpen {v : ℂ | gd z l v < c / 2} := isOpen_lt (continuous_gd z l) continuous_const
        filter_upwards [hopen.mem_nhds (show gd z l w < c / 2 by linarith [not_lt.1 hw])] with v hv
        rw [hχ0 v (Or.inr (le_of_lt hv)), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (3 * M)) fun w hw => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hw
    rw [hχ0 w (Or.inl hw.le), zero_mul]
  · rw [hχc, prH_conj]; ring
  · show χ w * (prH α b z l w).im = _
    rw [hχ1 w hw, one_mul, prH_eq h α b (le_of_lt (show 0 < w.im from hwH))]
  · have h0 : (fun w => χ w * (prH α b z l w).im) =ᶠ[𝓝 w] fun w => (prH α b z l w).im := by
      filter_upwards [(isOpen_Np z l M c).mem_nhds hw] with v hv
      rw [hχ1 v hv, one_mul]
    have h1 := ((analyticAt_prH h α b (h.c_pos.trans hw.2)).harmonicAt_im).2.self_of_nhds
    unfold QuantumZipper.K3.greenDensity
    rw [Filter.EventuallyEq.eq_of_nhds (InnerProductSpace.laplacian_congr_nhds h0)]
    exact mul_eq_zero_of_right _ h1

/-- The zero cutoff. -/
def zeroCut : CMCut := ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, fun _ => by simp⟩

open Classical in
/-- **The opening of a polygonal window.** -/
def wp (a : CircleWord) (z : ℂ) (l : List ℂ) (M c : ℝ) : Wop where
  a := a
  z := z
  R := M + ‖z‖ + 1
  x := 0
  V := Vp z l M c
  K := Kp z l M c
  N := Np z l M c
  ℓ := brL z l
  cut α b := if h : Pw z l M c then (exists_cut h α b).choose else zeroCut

/-- **It is a wide opening.** -/
theorem geo_wp {a : CircleWord} (h : Pw z l M c) (ha : a.ordered) (hm : ∀ i, cis (a.v i) ≠ (wp a z l M c).poleImage) :
    Geo (wp a z l M c) := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have hM := h.M_pos
  have hc := h.c_pos
  have hzN : gd z l z ≤ 0 := (min_le_left _ _).trans (by rw [infDist_zero_of_mem (mem_chain z l)])
  have hcut : ∀ α b, (wp a z l M c).cut α b = (exists_cut h α b).choose := fun α b => by simp only [wp, h, dite_true]
  have hfill : fillH (Kp z l M c) ⊆ Bp z l M c := fill_Bp h
  constructor
  · exact ha
  · exact hm
  · exact h.z_pos
  · show 0 < M + ‖z‖ + 1; linarith
  · show ‖z‖ < 4 * (M + ‖z‖ + 1); linarith
  · intro w hw
    have := (hfill hw).1
    rw [mem_closedBall, dist_zero_right]; show _ ≤ M + ‖z‖ + 1; linarith
  · intro w hw
    have := hw.1
    rw [mem_closedBall, dist_zero_right]; show _ ≤ M + ‖z‖ + 1; linarith
  · exact isOpen_Vp z l M c
  · exact ⟨by simpa using hM, h.zero⟩
  · exact ⟨z, fun hw => by have := hw.2; linarith⟩
  · exact isCompact_Kp z l M c
  · exact hull_Kp z l M c
  · intro hw
    have : 2 * c ≤ gd z l z := (hfill hw).2
    linarith
  · exact tip_Kp h
  · exact (closure_minimal hfill (isClosed_Bp z l M c)).trans fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · exact isOpen_Np z l M c
  · exact ⟨by simpa using hM, by linarith [h.zero]⟩
  · intro α b w hw hwH
    rw [hcut]; exact (exists_cut h α b).choose_spec.1 w hw hwH
  · intro α b w hw
    rw [hcut]; exact (exists_cut h α b).choose_spec.2 w hw
  · exact fun w hw => (analyticAt_brL h.z_pos h.l_pos (notMem_of_gd (hc.trans hw.2))).continuousAt.continuousWithinAt
  · exact fun w hw => exp_brL h.z_pos h.l_pos (notMem_of_gd (hc.trans hw.2))
  · exact fun x _ => brL_real h.z_pos h.l_pos x

end Cut

end IGBlueprint.Lib.N72_2Fin.Fo
