import IGBlueprint.Lib.N6_1Geo
import InteractingSLE.Spec.Supplement.GB8EnergyKoebe

/-!
# Node 6.1: a ball on the right before the trace enters it

Let `a` be a generated stage, `t` before its lifetime, and `[c − r, c + r]` (`0 < r < c`) a real
segment whose closed disc the trace has not met by time `t`.

* `dead_of_not_alive`: if the center is swallowed at `t`, every point of `(0, c + r]` is (the
  swallowing visit lies beyond the disc), so all points of the segment have the same right image
  (`rightImg_eq_of_dead`).
* `alive_disc`: if the center is alive at `t`, every point of the disc of radius `r / 2` is alive at
  `t` (its upper half lies in the unbounded component of the complement of the trace,
  `GB8.alive_of_ball`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE MartChar MartChar.RealFlow

/-! ### Images across swallowed points -/

theorem imgSet_eq_of_dead {w : ℝ → ℝ} {x x' t : ℝ} (hxx : x ≤ x')
    (hd : ∀ y, x < y → y ≤ x' → ¬ Alive w y t) : imgSet w x t = imgSet w x' t := by
  ext g
  constructor
  · rintro ⟨y, hxy, hy, rfl⟩
    refine ⟨y, ?_, hy, rfl⟩
    by_contra hle
    exact hd y hxy (not_lt.1 hle) hy
  · rintro ⟨y, hxy, hy, rfl⟩
    exact ⟨y, hxx.trans_lt hxy, hy, rfl⟩

theorem rightImg_eq_of_dead {w : ℝ → ℝ} {x x' t : ℝ} (hxx : x ≤ x')
    (hd : ∀ y, x < y → y ≤ x' → ¬ Alive w y t) : rightImg w x t = rightImg w x' t := by
  rw [rightImg, rightImg, imgSet_eq_of_dead hxx hd]

/-- All points of an interval of swallowed points have the same right image. -/
theorem rightImg_eq_of_dead_on {w : ℝ → ℝ} {α β t : ℝ}
    (hd : ∀ y, α < y → y ≤ β → ¬ Alive w y t) {x x' : ℝ} (hx : x ∈ Icc α β) (hx' : x' ∈ Icc α β) :
    rightImg w x t = rightImg w x' t := by
  rcases le_total x x' with h | h
  · exact rightImg_eq_of_dead h fun y hy hy' => hd y (hx.1.trans_lt hy) (hy'.trans hx'.2)
  · exact (rightImg_eq_of_dead h fun y hy hy' => hd y (hx'.1.trans_lt hy) (hy'.trans hx.2)).symm

/-! ### A swallowed center -/

/-- **A swallowed center.** If the trace has not visited the segment `[c − r, c + r]` by time `t`
and the center is swallowed at `t`, then every point of `(0, c + r]` is swallowed at `t`. -/
theorem dead_of_not_alive {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {c r : ℝ} (hr : 0 < r) (hrc : r < c)
    (havoid : ∀ s ≤ t, ∀ y ∈ Icc (c - r) (c + r), a.η s ≠ y)
    (hc : ¬ Alive a.realDriver c t) : ∀ y, 0 < y → y ≤ c + r → ¬ Alive a.realDriver y t := by
  have hc0 : 0 < c := hr.trans hrc
  have hcW : a.W 0 < c := by rw [hW0]; exact hc0
  have hne : ¬ a.toDrive.exposed c t := fun h => hc ((N2_6.exposed_iff_alive a.toDrive hW hcW t).1 h)
  obtain ⟨s, hst, b, hcb, hsb⟩ := exists_visit_of_not_exposed hg hW hW0 ht hc0 hne
  have hb : c + r < b := by
    by_contra hle
    exact havoid s hst b ⟨by linarith, not_lt.1 hle⟩ hsb
  intro y hy hyc hya
  have hyW : a.W 0 < y := by rw [hW0]; exact hy
  have hs : (s : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hst).trans_lt ht
  have hns := N6_1C.not_exposed_of_eta hg hW hW0 hs hy (by linarith) hsb
  exact hns (N2_6.exposed_mono a.toDrive ((N2_6.exposed_iff_alive a.toDrive hW hyW t).2 hya) hst)

/-! ### An alive center -/

/-- **An alive center.** If the trace has not met the closed disc of radius `r` around `c` by
time `t` and `c` is alive at `t`, then every point of the disc of radius `r / 2` is alive at `t`. -/
theorem alive_disc {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {c r : ℝ} (hr : 0 < r) (hrc : r < c)
    (havoid : ∀ s ≤ t, a.η s ∉ closedBall (c : ℂ) r) (hc : Alive a.realDriver c t) :
    ∀ z ∈ ball (c : ℂ) (r / 2), ∃ u, QuantumZipper.IsForwardSol a.realDriver z t u := by
  have hwc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  have hw0 : a.realDriver 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact hW0
  refine Supp8.GB8.alive_of_ball hwc hw0 t.2 hr (by rw [abs_of_pos (hr.trans hrc)]; exact hrc) ?_
  -- the upper half disc lies in the unbounded component
  obtain ⟨⟨z₀, hz₀, hcomp⟩, -⟩ := hg.1.2.2 t ht
  set A : Set ℂ := a.η '' Icc 0 t with hA
  set K := QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) t with hK
  set D : Set ℂ := ball (c : ℂ) r ∩ QuantumZipper.H with hD
  have hDA : D ⊆ QuantumZipper.H \ A := by
    rintro z ⟨hzb, hzH⟩
    refine ⟨hzH, ?_⟩
    rintro ⟨s, hs, rfl⟩
    exact havoid s hs.2 (ball_subset_closedBall hzb)
  have hDc : IsPreconnected D := by
    refine (Convex.inter (convex_ball _ _) ?_).isPreconnected
    exact convex_halfSpace_im_gt 0
  -- a point of `D` off the hull, above the alive center
  obtain ⟨δ, hδ, hδa⟩ := N2_6.alive_extend hwc t.2 hc
  obtain ⟨u, hu⟩ := N2_6.isForwardSol_of_alive hδa
  obtain ⟨δ', hδ', hlow, -⟩ := ZhanGT4.exists_aliveDisc_self hu
    (add_nonneg t.2 hδ.le)
  set ρ := ZhanGT4.aliveRad ((t : ℝ) + δ) δ' with hρ
  have hρ0 : 0 < ρ := ZhanGT4.aliveRad_pos hδ'
  set ε := min (ρ / 2) (r / 2) with hε
  have hε0 : 0 < ε := lt_min (half_pos hρ0) (half_pos hr)
  set z₁ : ℂ := (c : ℂ) + ε * Complex.I with hz₁
  have hz₁c : dist z₁ (c : ℂ) = ε := by
    rw [hz₁, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
  have hz₁H : 0 < z₁.im := by simp [hz₁, hε0]
  have hεr : ε < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  have hερ : ε < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ0)
  have hz₁b : z₁ ∈ ball (c : ℂ) r := by rw [mem_ball, hz₁c]; exact hεr
  have hz₁D : z₁ ∈ D := ⟨hz₁b, hz₁H⟩
  have hz₁K : z₁ ∈ QuantumZipper.H \ K := by
    obtain ⟨v, hv, -⟩ := ZhanGT4.exists_sol_aliveDisc hwc hu hδ' hlow
      (show z₁ ∈ ball (c : ℂ) ρ by rw [mem_ball, hz₁c]; exact hερ)
    exact (QuantumZipper.FwdHolo.mem_compl_fwdHull_iff t.2).2
      ⟨hz₁H, (t : ℝ) + δ, lt_add_of_pos_right _ hδ, v, hv⟩
  have hsub : D ⊆ QuantumZipper.H \ K := by
    rw [← hcomp]
    have h1 := hDc.subset_connectedComponentIn hz₁D hDA
    rw [← hcomp] at hz₁K
    rwa [← connectedComponentIn_eq hz₁K] at h1
  intro z hz hzH hzK
  exact (hsub ⟨hz, hzH⟩).2 hzK

end IGBlueprint.Lib.N6_1
