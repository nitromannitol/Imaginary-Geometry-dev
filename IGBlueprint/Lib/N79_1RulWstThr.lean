import IGBlueprint.Lib.N79_1RulWstTra
import InteractingSLE.Spec.Supplement.SB2WfNoThr

/-!
# Step 1b of 79.1, `StopRun`: part C, the threshold

`thrStep`: at a capacity at which the driving function is at its threshold, the tip is a point of the real line at which the sum of the weights is at
most `-2`. The path does not visit such points before the stop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulWst

open IGBlueprint
open IGBlueprint.Lib.N29_4Fin (Kf cap_cont cap_mono cap_zero)
open IGBlueprint.Lib.N29_8Fin (cap_strict)
open InteractingSLE InteractingSLE.Theorem14.SB

theorem cum_right (w : Word) (h : ∀ j, 0 ≤ w.xR j) (r : ℝ) : w.cum .right r = Vq.wR w.xR w.ρR r := by
  unfold Vq.wR Word.cum
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by
    have h1 : |(w.right.get j).1| = w.xR j := abs_of_nonneg (h j)
    show ite (|(w.right.get j).1| ≤ r) _ _ = _
    rw [h1]; rfl

theorem cum_left (w : Word) (h : ∀ j, w.xL j ≤ 0) (r : ℝ) : w.cum .left r = Vq.wL w.xL w.ρL (-r) := by
  unfold Vq.wL Word.cum
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by
    have h1 : |(w.left.get j).1| = -w.xL j := abs_of_nonpos (h j)
    show ite (|(w.left.get j).1| ≤ r) _ _ = _
    rw [h1]
    by_cases h2 : -w.xL j ≤ r
    · rw [ite_eq_left h2, ite_eq_left (by linarith)]; rfl
    · rw [ite_eq_right h2, ite_eq_right (by linarith)]

/-- **Part C.** -/
theorem thrStep : ThrStep := by
  intro X w c Q ha hi hw hQ0 hQ hK hs
  obtain ⟨β, hβ, he⟩ := trace_of_hull ha hi hK
  unfold Restart.FCDet.thr
  by_contra hlt
  rw [not_le] at hlt
  unfold MartChar.thresholdTime at hlt
  split_ifs at hlt with hne
  · obtain ⟨u, hu, hu1⟩ := exists_lt_of_csInf_lt hne (by exact_mod_cast hlt)
    have hu2 : (u : ℝ≥0∞) ≤ X.cap c := by exact_mod_cast hu1.le
    obtain ⟨t, ht, rfl⟩ : u ∈ X.cap '' Icc 0 c := by
      have := intermediate_value_Icc (zero_le (a := c)) (cap_cont ha).continuousOn
      rw [cap_zero ha] at this
      exact this ⟨zero_le, hu1.le⟩
    have hx := hw.1
    rcases hu with h1 | h1
    · obtain ⟨b1, b2, b3⟩ := Wf.tip_bad_left_of_threshold (W := fun u (_ : Unit) => Q u) (ω := ()) (xL := fun _ => w.xL) hQ hQ0 hβ
        (fun i => hx.2.1 i) (ρL := w.ρL) hu2 h1
      rw [he t ht.2] at b1 b2 b3
      have h2 := hs .left (-(X.η t).re) (by linarith) ⟨t, ht.2, Complex.ext (by simp [Side.sign]) (by simp [b1])⟩
      rw [cum_left w (fun i => hx.2.1 i), neg_neg] at h2
      linarith
    · obtain ⟨b1, b2, b3⟩ := Wf.tip_bad_right_of_threshold (W := fun u (_ : Unit) => Q u) (ω := ()) (xR := fun _ => w.xR) hQ hQ0 hβ
        (fun i => hx.2.2.2 i) (ρR := w.ρR) hu2 h1
      rw [he t ht.2] at b1 b2 b3
      have h2 := hs .right (X.η t).re b2 ⟨t, ht.2, Complex.ext (by simp [Side.sign]) (by simp [b1])⟩
      rw [cum_right w (fun i => hx.2.2.2 i)] at h2
      linarith
  · exact absurd hlt (not_lt.2 le_top)

end IGBlueprint.Lib.N79_1RulWst
