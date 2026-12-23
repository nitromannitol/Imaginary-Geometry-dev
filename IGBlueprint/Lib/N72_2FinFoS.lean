import IGBlueprint.Lib.N72_2FinFoR
import InteractingSLE.Spec.Restart.ChartMeasHull
import InteractingSLE.Foundations.Topology.JaniszewskiHalfPlane
import InteractingSLE.Foundations.Complex.Kernel

/-!
# Node 72.2, FollowStep: polygonal windows

The window `Vp z l M c` is the part of the ball of radius `M` at distance more than `2c` from the polygon and its reflection. `Kp` is the part of
the closed window which is joined to the lower half-plane; its filling stays in the closed window, since each other point is joined to infinity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

/-- The distance to the polygon and its reflection. -/
def gd (z : ℂ) (l : List ℂ) (w : ℂ) : ℝ := min (infDist w (chain z l)) (infDist (conj w) (chain z l))

/-- The window, its closure, and the neighbourhood. -/
def Vp (z : ℂ) (l : List ℂ) (M c : ℝ) : Set ℂ := {w | ‖w‖ < M ∧ 2 * c < gd z l w}
def Bp (z : ℂ) (l : List ℂ) (M c : ℝ) : Set ℂ := {w | ‖w‖ ≤ M ∧ 2 * c ≤ gd z l w}
def Np (z : ℂ) (l : List ℂ) (M c : ℝ) : Set ℂ := {w | ‖w‖ < 2 * M ∧ c < gd z l w}

def lowr : Set ℂ := InteractingSLE.Restart.lowerHalf

/-- The part of the closed window which is joined to the lower half-plane. -/
def Kp (z : ℂ) (l : List ℂ) (M c : ℝ) : Set ℂ := connectedComponentIn (Bp z l M c ∪ lowr) 0 ∩ Bp z l M c

theorem continuous_gd (z : ℂ) (l : List ℂ) : Continuous (gd z l) :=
  (continuous_infDist_pt _).min ((continuous_infDist_pt _).comp Complex.continuous_conj)

theorem gd_conj (z : ℂ) (l : List ℂ) (w : ℂ) : gd z l (conj w) = gd z l w := by
  unfold gd; rw [Complex.conj_conj, min_comm]

theorem gd_nonneg (z : ℂ) (l : List ℂ) (w : ℂ) : 0 ≤ gd z l w := le_min infDist_nonneg infDist_nonneg

theorem notMem_of_gd {z : ℂ} {l : List ℂ} {w : ℂ} (h : 0 < gd z l w) : w ∉ chain z l := fun hw => by
  have := (lt_min_iff.1 h).1
  rw [infDist_zero_of_mem hw] at this
  exact lt_irrefl _ this

theorem isClosed_Bp (z : ℂ) (l : List ℂ) (M c : ℝ) : IsClosed (Bp z l M c) :=
  (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const (continuous_gd z l))

theorem isOpen_Np (z : ℂ) (l : List ℂ) (M c : ℝ) : IsOpen (Np z l M c) :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const (continuous_gd z l))

theorem isOpen_Vp (z : ℂ) (l : List ℂ) (M c : ℝ) : IsOpen (Vp z l M c) :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const (continuous_gd z l))

/-- What is asked of a polygonal window. -/
structure Pw (z : ℂ) (l : List ℂ) (M c : ℝ) : Prop where
  z_pos : 0 < z.im
  l_pos : ∀ q ∈ l, 0 < q.im
  M_pos : 0 < M
  c_pos : 0 < c
  zero : 2 * c < gd z l 0

section Win

variable {z : ℂ} {l : List ℂ} {M c : ℝ}

theorem gd_up (h : Pw z l M c) {w : ℂ} (hw : 0 < w.im) : gd z l w = infDist w (chain z l) := by
  refine min_eq_left ((le_infDist ⟨z, mem_chain z l⟩).2 fun y hy => (infDist_le_dist_of_mem hy).trans ?_)
  have hy0 := chain_H h.z_pos h.l_pos y hy
  rw [Complex.dist_eq, Complex.dist_eq, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  apply Real.sqrt_le_sqrt
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  nlinarith

/-- The neighbourhood of the polygon in the half-plane. -/
def Sp (z : ℂ) (l : List ℂ) (c : ℝ) : Set ℂ := {w | 0 < w.im ∧ infDist w (chain z l) < c}

theorem chain_Sp (h : Pw z l M c) {d : ℝ} (hd : 0 < d) : chain z l ⊆ Sp z l d := fun w hw =>
  ⟨chain_H h.z_pos h.l_pos w hw, by rw [infDist_zero_of_mem hw]; exact hd⟩

theorem isPreconnected_Sp (h : Pw z l M c) {d : ℝ} (hd : 0 < d) : IsPreconnected (Sp z l d) := by
  refine isPreconnected_of_forall z fun w hw => ?_
  obtain ⟨y, hy, hy'⟩ := (infDist_lt_iff ⟨z, mem_chain z l⟩).1 hw.2
  have hy0 := chain_H h.z_pos h.l_pos y hy
  have hcv : Convex ℝ (ball y d ∩ {v : ℂ | 0 < v.im}) := (convex_ball y d).inter (convex_halfSpace_im_gt 0)
  refine ⟨(ball y d ∩ {v : ℂ | 0 < v.im}) ∪ chain z l, ?_, Or.inr (mem_chain z l), Or.inl ⟨by simpa [dist_comm] using hy', hw.1⟩,
    IsPreconnected.union y ⟨mem_ball_self hd, hy0⟩ hy hcv.isPreconnected (isPreconnected_chain z l)⟩
  refine union_subset (fun v hv => ⟨hv.2, ?_⟩) (chain_Sp h hd)
  exact lt_of_le_of_lt (infDist_le_dist_of_mem hy) hv.1

theorem Sp_unbdd (h : Pw z l M c) {d : ℝ} (hd : 0 < d) : ¬Bornology.IsBounded (Sp z l d) := fun hb => by
  obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le).1 hb
  obtain ⟨w, hw, hw'⟩ := chain_far z l R
  exact absurd (hR w (chain_Sp h hd hw)) (not_le.2 hw')

/-- The vertical ray. -/
def ray (w : ℂ) : Set ℂ := (fun s : ℝ => w + s * Complex.I) '' Ici 0

theorem ray_norm {w v : ℂ} (hw : 0 < w.im) (hv : v ∈ ray w) : 0 < v.im ∧ ‖w‖ ≤ ‖v‖ := by
  obtain ⟨s, hs, rfl⟩ := hv
  have hs' : (0 : ℝ) ≤ s := hs
  refine ⟨by simp; linarith, ?_⟩
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  apply Real.sqrt_le_sqrt
  simp
  nlinarith

theorem ray_unbdd (w : ℂ) : ¬Bornology.IsBounded (ray w) := fun hb => by
  obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le).1 hb
  obtain ⟨v, hv, hv'⟩ := chain_far w [] R
  rw [chain_nil_eq] at hv
  exact absurd (hR v hv) (not_le.2 hv')

theorem isPreconnected_ray (w : ℂ) : IsPreconnected (ray w) := isPreconnected_Ici.image _ (by fun_prop)

theorem mem_ray (w : ℂ) : w ∈ ray w := ⟨0, by simp, by simp⟩

/-- **A point off the closed window is joined to infinity off it.** -/
theorem escape (h : Pw z l M c) {d : ℝ} (hd : 0 < d) {w : ℂ} (hw : 0 < w.im) (hn : M < ‖w‖ ∨ gd z l w < d) :
    ∃ X : Set ℂ, w ∈ X ∧ IsPreconnected X ∧ ¬Bornology.IsBounded X ∧ ∀ v ∈ X, 0 < v.im ∧ (M < ‖v‖ ∨ gd z l v < d) := by
  rcases hn with hn | hn
  · exact ⟨ray w, mem_ray w, isPreconnected_ray w, ray_unbdd w, fun v hv =>
      ⟨(ray_norm hw hv).1, Or.inl (hn.trans_le (ray_norm hw hv).2)⟩⟩
  · exact ⟨Sp z l d, ⟨hw, by rwa [gd_up h hw] at hn⟩, isPreconnected_Sp h hd, Sp_unbdd h hd, fun v hv =>
      ⟨hv.1, Or.inr (by rw [gd_up h hv.1]; exact hv.2)⟩⟩

theorem isClosed_lowr : IsClosed lowr := isClosed_le Complex.continuous_im continuous_const

theorem isClosed_Kp (z : ℂ) (l : List ℂ) (M c : ℝ) : IsClosed (Kp z l M c) :=
  (isClosed_connectedComponentIn_of_isClosed ((isClosed_Bp z l M c).union isClosed_lowr) 0).inter (isClosed_Bp z l M c)

theorem isCompact_Kp (z : ℂ) (l : List ℂ) (M c : ℝ) : IsCompact (Kp z l M c) :=
  (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset (isClosed_Kp z l M c) fun w hw => by
    simpa using hw.2.1

theorem zero_lowr : (0 : ℂ) ∈ lowr := InteractingSLE.Restart.zero_mem_lowerHalf

theorem conn_Kp (z : ℂ) (l : List ℂ) (M c : ℝ) : IsPreconnected (Kp z l M c ∪ lowr) := by
  have hlow : lowr ⊆ connectedComponentIn (Bp z l M c ∪ lowr) 0 :=
    IsPreconnected.subset_connectedComponentIn (convex_halfSpace_im_le 0).isPreconnected zero_lowr subset_union_right
  have : Kp z l M c ∪ lowr = connectedComponentIn (Bp z l M c ∪ lowr) 0 := by
    ext w; constructor
    · rintro (hw | hw)
      · exact hw.1
      · exact hlow hw
    · intro hw
      rcases connectedComponentIn_subset _ _ hw with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr h
  rw [this]
  exact isPreconnected_connectedComponentIn

theorem hull_Kp (z : ℂ) (l : List ℂ) (M c : ℝ) : IsHPHull (fillH (Kp z l M c)) :=
  InteractingSLE.Restart.isHPHull_fillH_of_compact (isCompact_Kp z l M c) (conn_Kp z l M c)

/-- **The filling stays in the closed window.** -/
theorem fill_Bp (h : Pw z l M c) : fillH (Kp z l M c) ⊆ Bp z l M c := by
  intro w hw
  have hw0 : 0 < w.im := hw.1
  by_contra hB
  have hn : M < ‖w‖ ∨ gd z l w < 2 * c := by
    by_contra hc
    push Not at hc
    exact hB hc
  have h2c : 0 < 2 * c := by linarith [h.c_pos]
  obtain ⟨X, hwX, hX, hXu, hXH⟩ := escape h h2c hw0 hn
  refine (InteractingSLE.HalfPlaneSep.subset_H_diff_fillH_of_not_isBounded (isClosed_Kp z l M c) hX hXu (fun v hv => ⟨(hXH v hv).1, fun hK => ?_⟩) hwX).2 hw
  rcases (hXH v hv).2 with h1 | h1
  · exact absurd hK.2.1 (not_le.2 h1)
  · exact absurd hK.2.2 (not_le.2 h1)

theorem tip_Kp (h : Pw z l M c) (p : ℝ≥0 → ℂ) (T : ℝ≥0) (hp : ContinuousOn p (Icc 0 T)) (h0 : p 0 = 0)
    (hV : ∀ s < T, p s ∈ Vp z l M c) : ∀ s ≤ T, p s ∈ Kp z l M c := by
  have hB : ∀ s ≤ T, p s ∈ Bp z l M c := by
    intro s hs
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT | hT
    · have : s = 0 := le_antisymm (hs.trans hT.symm.le) zero_le
      rw [this, h0]
      exact ⟨by simpa using h.M_pos.le, h.zero.le⟩
    · have h1 : MapsTo p (closure (Ico 0 T)) (closure (Vp z l M c)) :=
        MapsTo.closure_of_continuousOn (fun s hs => hV s hs.2) (by rw [closure_Ico hT.ne]; exact hp)
      rw [closure_Ico hT.ne] at h1
      exact closure_minimal (t := Bp z l M c) (fun w hw => ⟨hw.1.le, hw.2.le⟩) (isClosed_Bp z l M c) (h1 (show s ∈ Icc 0 T from ⟨zero_le, hs⟩))
  intro s hs
  refine ⟨?_, hB s hs⟩
  refine IsPreconnected.subset_connectedComponentIn (isPreconnected_Icc.image p hp) ⟨0, ⟨le_rfl, zero_le⟩, h0⟩ ?_ ⟨s, ⟨zero_le, hs⟩, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact Or.inl (hB r hr.2)

end Win

end IGBlueprint.Lib.N72_2Fin.Fo
