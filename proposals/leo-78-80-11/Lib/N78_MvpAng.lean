import IGBlueprint.Lib.N11_1RepConvMk
import InteractingSLE.Spec.Sec5.StagedS6Word
import InteractingSLE.Spec.Sec5.MarkovFlow

/-!
# Node 78.1, `PathSidesStep`: the angles near a hidden point, uniformly in the later times

At the time `T` the real points between the images of `0-` and `0+` belong to the two sides of the path. Near such a point `y` the later maps see the tip
and the marks of both sides under angles close to `0` or `π`, uniformly in the time as long as a fixed ball round `y` is not swallowed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper (fwdHull fwdMap IsForwardSol logDerivFwd)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint.Lib.N11_1Rep

/-- The images of `0+` and of `0-`, seen from the tip. -/
def bR (W : ℝ → ℝ) (t : ℝ) : ℝ := rightImg W 0 t - W t
def bL (W : ℝ → ℝ) (t : ℝ) : ℝ := -rightImg (fun s => -W s) 0 t - W t

/-- The angles of a point `f` on the side `s` (`s = 0` right, `s = π` left) of the tip. -/
structure Seen (s ε : ℝ) (f : ℂ) (l : ℂ) (a b : ℝ) : Prop where
  tip : |f.arg - s| ≤ ε
  left : ∀ p : ℝ, p ≤ a → |(f - p).arg| ≤ ε
  right : ∀ p : ℝ, b ≤ p → |(f - p).arg - Real.pi| ≤ ε
  lift : |l.im| ≤ ε

variable {W : ℝ → ℝ} {T y ρ ε : ℝ}

theorem lim_arg_pos {x : ℝ} (hx : 0 < x) : Tendsto (fun z : ℂ => z.arg) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
  have h := (Complex.continuousAt_arg (x := (x : ℂ)) (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hx)))).tendsto
  rw [Complex.arg_ofReal_of_nonneg hx.le] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem lim_arg_neg {x : ℝ} (hx : x < 0) : Tendsto (fun z : ℂ => z.arg) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 Real.pi) :=
  (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (x : ℂ)) (by simpa using hx) (by simp)).mono_left
    (nhdsWithin_mono _ fun z hz => show 0 ≤ z.im from le_of_lt hz)

theorem shift_nhds (m : ℝ) : Tendsto (fun z : ℂ => z - m) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝[QuantumZipper.H] ((y - m : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => ?_⟩
  · rw [Complex.ofReal_sub]
    exact ((continuous_id.sub continuous_const).tendsto (y : ℂ)).mono_left nhdsWithin_le_nhds
  · show 0 < (z - m).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz

theorem free_of (hW : Continuous W) {r : ℝ} (hr : 0 ≤ r) (hd : Disjoint (ball (y : ℂ) ρ) (fwdHull (shiftDrive W T) r)) : Free₀ (shiftDrive W T) r y ρ :=
  ⟨QuantumZipper.RS.continuous_shiftDrive hW T, QuantumZipper.RS.shiftDrive_zero W T, hr, hd⟩

/-- **The right side.** -/
theorem hid_right (hW : Continuous W) (hT : 0 ≤ T) (hy : 0 < y) (hyb : y < bR W T) (hρ : 0 < ρ) (h00 : (0 : ℂ) ∉ ball (y : ℂ) ρ) (hε : 0 < ε) :
    ∀ᶠ v in 𝓝[QuantumZipper.H] (y : ℂ), ∀ r, 0 ≤ r → Disjoint (ball (y : ℂ) ρ) (fwdHull (shiftDrive W T) r) →
      Seen 0 ε (fwdMap (shiftDrive W T) r v) (logDerivFwd (shiftDrive W T) r v) 0 (bR W (T + r)) := by
  obtain ⟨m, hm1, hm2⟩ := exists_between hyb
  have hε2 := half_pos hε
  set θ := min (1 / 2) (ε / 2)
  have hθ : 0 < θ := lt_min (by norm_num) hε2
  filter_upwards [near_tip hρ h00 hε2, near_right hρ h00 (hy.trans hm1).le hε2, (lim_arg_pos hy).eventually (gt_mem_nhds hε2),
    ((lim_arg_neg (sub_neg.2 hm1)).comp (shift_nhds m)).eventually (lt_mem_nhds (sub_lt_self _ hε2)), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (y : ℂ) (rad_pos (half_pos hρ) hθ))] with v h1 h2 h3 h4 h5 h6 r hr hd
  have F := free_of hW hr hd
  have hvb : v ∈ ball (y : ℂ) ρ := ball_subset_ball (rad_lt hρ).le h6
  have hf := (F.im_pos hvb h5).2
  have a1 := abs_le.1 (h1 _ r F)
  have a2 := abs_le.1 (h2 _ r F)
  have a3 := arg_mem_Icc hf 0
  rw [Complex.ofReal_zero, sub_zero] at a3
  refine ⟨?_, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · rw [sub_zero, abs_of_nonneg a3.1]; linarith
  · have a4 := arg_mem_Icc hf p
    have a5 := arg_sub_mono hf hp
    rw [Complex.ofReal_zero, sub_zero] at a5
    rw [abs_of_nonneg a4.1]; linarith
  · have a4 := arg_mem_Icc hf p
    have b1 := rightImg_mono_index F.cont hr hm2.le
    have b2 := InteractingSLE.Sec5.Prop59NodeTree.rightImg_shiftDrv hW hT hr 0
    rw [InteractingSLE.Sec5.CrossCond.StagedS6.shiftDrv_eq_shiftDrive] at b2
    have b3 : shiftDrive W T r = W (T + r) - W T := rfl
    have a5 := arg_sub_mono hf (show rightImg (shiftDrive W T) m r - shiftDrive W T r ≤ p by
      unfold bR at b1 hp; rw [b2] at b1; rw [b3]; linarith)
    simp only [Function.comp_apply] at h4
    rw [abs_le]; constructor <;> linarith
  · refine (near_log hρ h00 hθ (min_le_left _ _) F h6 h5).trans ?_
    have : θ ≤ ε / 2 := min_le_right _ _
    linarith

/-- **The left side.** -/
theorem hid_left (hW : Continuous W) (hT : 0 ≤ T) (hy : y < 0) (hyb : bL W T < y) (hρ : 0 < ρ) (h00 : (0 : ℂ) ∉ ball (y : ℂ) ρ) (hε : 0 < ε) :
    ∀ᶠ v in 𝓝[QuantumZipper.H] (y : ℂ), ∀ r, 0 ≤ r → Disjoint (ball (y : ℂ) ρ) (fwdHull (shiftDrive W T) r) →
      Seen Real.pi ε (fwdMap (shiftDrive W T) r v) (logDerivFwd (shiftDrive W T) r v) (bL W (T + r)) 0 := by
  obtain ⟨m, hm1, hm2⟩ := exists_between hyb
  have hε2 := half_pos hε
  set θ := min (1 / 2) (ε / 2)
  have hθ : 0 < θ := lt_min (by norm_num) hε2
  filter_upwards [near_tip hρ h00 hε2, near_left hρ h00 (hm2.trans hy).le hε2, (lim_arg_neg hy).eventually (lt_mem_nhds (sub_lt_self _ hε2)),
    ((lim_arg_pos (sub_pos.2 hm2)).comp (shift_nhds m)).eventually (gt_mem_nhds hε2), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (y : ℂ) (rad_pos (half_pos hρ) hθ))] with v h1 h2 h3 h4 h5 h6 r hr hd
  have F := free_of hW hr hd
  have hvb : v ∈ ball (y : ℂ) ρ := ball_subset_ball (rad_lt hρ).le h6
  have hf := (F.im_pos hvb h5).2
  have a1 := abs_le.1 (h1 _ r F)
  have a2 := abs_le.1 (h2 _ r F)
  have a3 := arg_mem_Icc hf 0
  rw [Complex.ofReal_zero, sub_zero] at a3
  refine ⟨?_, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · have a4 := arg_mem_Icc hf p
    have b1 := rightImg_mono_index F.cont.neg hr (show -m ≤ rightImg (fun s => -W s) 0 T - -W T by unfold bL at hm1; linarith)
    have b2 := InteractingSLE.Sec5.Prop59NodeTree.rightImg_shiftDrv (w := fun s => -W s) hW.neg hT hr 0
    rw [InteractingSLE.Sec5.CrossCond.StagedS6.shiftDrv_neg_eq] at b2
    change rightImg (fun s => -shiftDrive W T s) (-m) r ≤ rightImg (fun s => -shiftDrive W T s) (rightImg (fun s => -W s) 0 T - -W T) r at b1
    have b3 : shiftDrive W T r = W (T + r) - W T := rfl
    have a5 := arg_sub_mono hf (show p ≤ -rightImg (fun s => -shiftDrive W T s) (-m) r - shiftDrive W T r by
      unfold bL at hp; rw [b2] at b1; rw [b3]; linarith)
    simp only [Function.comp_apply] at h4
    rw [abs_of_nonneg a4.1]; linarith
  · have a4 := arg_mem_Icc hf p
    have a5 := arg_sub_mono hf hp
    rw [Complex.ofReal_zero, sub_zero] at a5
    rw [abs_le]; constructor <;> linarith
  · refine (near_log hρ h00 hθ (min_le_left _ _) F h6 h5).trans ?_
    have : θ ≤ ε / 2 := min_le_right _ _
    linarith

end IGBlueprint.Lib.N78_Mvp
