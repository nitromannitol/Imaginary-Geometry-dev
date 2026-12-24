import IGBlueprint.Lib.N11_1RepConvHid
import IGBlueprint.Lib.N4_1GapReal
import InteractingSLE.Spec.Sec5.Prop59NodeTreeFlow

/-! # Node 11.4, `FlowStep`: a surviving point of the line keeps its place relative to the image of the path -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal
open QuantumZipper (fwdHull fwdMap IsForwardSol)
open QuantumZipper.RS (shiftDrive continuous_shiftDrive shiftDrive_zero)
open InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N11_4Rnf

open IGBlueprint IGBlueprint.Lib.N11_1Rep

/-- The point `q` of the line survives for the time `t`. -/
def Liv (V : ℝ → ℝ) (t q : ℝ) : Prop := ∃ u, IsForwardSol V (q : ℂ) t u

variable {W V : ℝ → ℝ} {s t q : ℝ}

theorem bm_eq (W : ℝ → ℝ) (r : ℝ) : bm W r = -bp (fun s => -W s) r := by
  unfold bm bp; ring

theorem shift_neg (W : ℝ → ℝ) (s : ℝ) : shiftDrive (fun r => -W r) s = fun r => -shiftDrive W s r := by
  funext r; simp only [shiftDrive]; ring

theorem liv_neg : Liv V t q ↔ Liv (fun s => -V s) t (-q) := by
  unfold Liv
  exact InteractingSLE.Certify2426.exists_isForwardSol_neg_iff

theorem flow_neg (hV : Continuous V) (h0 : V 0 = 0) (ht : 0 ≤ t) (h : Liv V t q) :
    (fwdMap (fun s => -V s) t ((-q : ℝ) : ℂ)).re = -(fwdMap V t (q : ℂ)).re := by
  have key : ∀ {V : ℝ → ℝ} {q : ℝ}, Continuous V → V 0 = 0 → q < 0 → Liv V t q →
      (fwdMap (fun s => -V s) t ((-q : ℝ) : ℂ)).re = -(fwdMap V t (q : ℂ)).re := fun {V q} hV h0 hq h => by
    have h1 := (N4_1Gap.left_flow hV h0 ht hq h).2
    have h2 := (N4_1Gap.right_flow (W := fun s => -V s) hV.neg (by simp [h0]) ht (neg_pos.2 hq) (liv_neg.1 h)).2
    linarith
  rcases (N4_1Gap.ne_zero_of_alive h0 ht h).lt_or_gt with h1 | h1
  · exact key hV h0 h1 h
  · have h2 := key (V := fun s => -V s) hV.neg (by simp [h0]) (neg_neg_of_pos h1) (liv_neg.1 h)
    simp only [neg_neg] at h2
    linarith

theorem bp_shift (hW : Continuous W) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    bp W (s + t) = rightImg (shiftDrive W s) (bp W s) t - shiftDrive W s t := by
  have h1 : rightImg (shiftDrive W s) (bp W s) t = rightImg W 0 (s + t) - W s :=
    InteractingSLE.Sec5.Prop59NodeTree.rightImg_shiftDrv hW hs ht 0
  rw [h1]
  simp only [bp, shiftDrive]; ring

/-- All points near `q` survive. -/
def Near (V : ℝ → ℝ) (t q : ℝ) : Prop := ∃ δ > 0, ∀ q', |q' - q| < δ → Liv V t q'

theorem Near.self (h : Near V t q) : Liv V t q := by
  obtain ⟨δ, hδ, h⟩ := h
  exact h q (by simpa using hδ)

theorem Near.neg (h : Near V t q) : Near (fun s => -V s) t (-q) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun q' hq' => ?_⟩
  have h1 := liv_neg.1 (h (-q') (by rw [← abs_neg]; convert hq' using 2; ring))
  rwa [neg_neg] at h1

section

variable (hW : Continuous W) (hs : 0 ≤ s) (ht : 0 ≤ t)
include hW hs ht

theorem hi_lt (hq : Near (shiftDrive W s) t q) (h : bp W s < q) : bp W (s + t) < (fwdMap (shiftDrive W s) t q).re := by
  have hV := continuous_shiftDrive hW s
  have hV0 := shiftDrive_zero W s
  have hself := hq.self
  obtain ⟨δ, hδ, hq⟩ := hq
  obtain ⟨p, hp1, hp2⟩ := exists_between (max_lt h (show q - δ < q by linarith))
  have hp := hq p (by rw [abs_lt]; constructor <;> linarith [le_max_right (bp W s) (q - δ)])
  have hp0 : 0 < p := (bp_nonneg hW hs).trans_lt ((le_max_left _ _).trans_lt hp1)
  obtain ⟨h1, h2⟩ := N4_1Gap.right_flow hV hV0 ht hp0 hp
  have h3 := rightImg_le_gImg hV ht ((le_max_left _ _).trans_lt hp1) h1
  have h4 := N4_1Gap.flow_mono hV hV0 ht hp2 hp hself
  rw [bp_shift hW hs ht]
  linarith

theorem lt_hi (hq : Near (shiftDrive W s) t q) (h : q < bp W s) : (fwdMap (shiftDrive W s) t q).re < bp W (s + t) := by
  have hV := continuous_shiftDrive hW s
  have hV0 := shiftDrive_zero W s
  have hself := hq.self
  rcases (N4_1Gap.ne_zero_of_alive hV0 ht hself).lt_or_gt with h1 | h1
  · exact ((N4_1Gap.real_flow hV hV0 hself ⟨ht, le_rfl⟩).2.2 h1).trans_le (bp_nonneg hW (add_nonneg hs ht))
  obtain ⟨δ, hδ, hq⟩ := hq
  obtain ⟨p, hp1, hp2⟩ := exists_between (lt_min h (show q < q + δ by linarith))
  have hp := hq p (by rw [abs_lt]; constructor <;> linarith [min_le_right (bp W s) (q + δ)])
  obtain ⟨h2, h3⟩ := N4_1Gap.right_flow hV hV0 ht (h1.trans hp1) hp
  have h4 := rightImg_mono_index hV ht (hp2.trans_le (min_le_left _ _)).le
  rw [rightImg_eq_gImg hV ht h2] at h4
  have h5 := N4_1Gap.flow_mono hV hV0 ht hp1 hself hp
  rw [bp_shift hW hs ht]
  linarith

theorem hi_eq (hq : Liv (shiftDrive W s) t (bp W s)) : (fwdMap (shiftDrive W s) t (bp W s : ℝ)).re = bp W (s + t) := by
  have hV := continuous_shiftDrive hW s
  have hV0 := shiftDrive_zero W s
  have h1 := lt_of_le_of_ne (bp_nonneg hW hs) (N4_1Gap.ne_zero_of_alive hV0 ht hq).symm
  obtain ⟨h2, h3⟩ := N4_1Gap.right_flow hV hV0 ht h1 hq
  rw [bp_shift hW hs ht, rightImg_eq_gImg hV ht h2]
  linarith

theorem lt_lo (hq : Near (shiftDrive W s) t q) (h : q < bm W s) : (fwdMap (shiftDrive W s) t q).re < bm W (s + t) := by
  have h1 := hi_lt (W := fun r => -W r) (q := -q) hW.neg hs ht (by rw [shift_neg]; exact hq.neg) (by rw [bm_eq] at h; linarith)
  rw [shift_neg, flow_neg (continuous_shiftDrive hW s) (shiftDrive_zero W s) ht hq.self] at h1
  rw [bm_eq]; linarith

theorem lo_lt (hq : Near (shiftDrive W s) t q) (h : bm W s < q) : bm W (s + t) < (fwdMap (shiftDrive W s) t q).re := by
  have h1 := lt_hi (W := fun r => -W r) (q := -q) hW.neg hs ht (by rw [shift_neg]; exact hq.neg) (by rw [bm_eq] at h; linarith)
  rw [shift_neg, flow_neg (continuous_shiftDrive hW s) (shiftDrive_zero W s) ht hq.self] at h1
  rw [bm_eq]; linarith

theorem lo_eq (hq : Liv (shiftDrive W s) t (bm W s)) : (fwdMap (shiftDrive W s) t (bm W s : ℝ)).re = bm W (s + t) := by
  have e : bp (fun r => -W r) s = -bm W s := by rw [bm_eq]; ring
  have h1 := hi_eq (W := fun r => -W r) hW.neg hs ht (by rw [shift_neg, e]; exact liv_neg.1 hq)
  rw [shift_neg, e, flow_neg (continuous_shiftDrive hW s) (shiftDrive_zero W s) ht hq] at h1
  rw [bm_eq W (s + t)]; linarith

end

/-- The tip is not surrounded by free points. -/
theorem zero_near (hV : Continuous V) (h0 : V 0 = 0) (ht : 0 < t) {q r : ℝ}
    (hd : Disjoint (ball (q : ℂ) r) (fwdHull V t)) : (0 : ℂ) ∉ ball (q : ℂ) r := fun h => by
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (InteractingSLE.ConformalImageFull.zero_mem_closure_fwdHull hV h0 ht) _ isOpen_ball h
  exact Set.disjoint_left.1 hd hz1 hz2

end IGBlueprint.Lib.N11_4Rnf
