import IGBlueprint.Lib.N72_7FinAbkEqn

/-!
# Node 72.7, `AbkBnk`: the chart near the root is one to one

`Rg`: a radius `ρ` so small that the chart `em` is near `α` and takes the real points of `(0, ρ)` into the free arc. `Pl`: the places near the root which are not on the line left of it.
There the chart is one to one (`Rg.exp_eq`), and the path meets the image of a place only at the times of its lift (`Rg.hit`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_3Fin.Lap (em_cont em_nonneg em_bij em_off em_int)
open IGBlueprint.Lib.N23_1 (radialCoverInv_spec deck_eq_of_cover_exp_eq)

local notation "E" => N72_3Fin.Lap.em

/-- A small radius. -/
structure Rg (W : Angle) (τ : ℝ≥0) (α g ε ρ : ℝ) : Prop where
  pos : 0 < ρ
  lt : ρ < 1 / 4
  real : ∀ x : ℝ, 0 < x → x < ρ → ∃ ξ ∈ Ioc α g, E W τ x = ξ
  near : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < ρ → ‖E W τ z - α‖ < min ε 1

/-- The places near the root which are not left of it on the line. -/
def Pl (ρ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ < ρ ∧ (z.im = 0 → 0 ≤ z.re)}

variable {W : Angle} {τ : ℝ≥0} {α g ε ρ : ℝ}

theorem rg_of (h : Fr W τ α g) (hε : 0 < ε) : ∃ ρ, Rg W τ α g ε ρ := by
  obtain ⟨δ, hδ, -, h1⟩ := h.real
  have h2 : ContinuousWithinAt (E W τ) {z | 0 ≤ z.im} 0 := em_cont h.gen 0 (by simp)
  obtain ⟨δ', hδ', h3⟩ := Metric.continuousWithinAt_iff.1 h2 (min ε 1) (lt_min hε one_pos)
  have k0 : 0 < min (min δ δ') (1 / 8) := lt_min (lt_min hδ hδ') (by norm_num)
  refine ⟨_, k0, (min_le_right _ _).trans_lt (by norm_num), fun x hx hx' => h1 x ⟨hx, (hx'.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le⟩, fun z hz hn => ?_⟩
  have := h3 (x := z) hz (by rw [dist_zero_right]; exact hn.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  rwa [h.zero, dist_eq_norm] at this

theorem re_place {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h)

theorem norm_exp_I (w : ℂ) : ‖Complex.exp (Complex.I * w)‖ = Real.exp (-w.im) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

theorem em_up (hA : N23_1Fin.AllGen W) {z : ℂ} (hz : 0 < z.im) : 0 < (E W τ z).im :=
  (radialCoverInv_spec hA.cont (hA.gen0 τ)).2.2.2.1 (N72_3Fin.Lap.em_pos.2 hz)

theorem em_im (hA : N23_1Fin.AllGen W) {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (E W τ z).im :=
  (radialCoverInv_spec hA.cont (hA.gen0 τ)).2.2.1 (em_nonneg hz)

namespace Rg

variable (R : Rg W τ α g ε ρ) (h : Fr W τ α g)
include R h

theorem em_inj {z w : ℂ} (hz : z ∈ Pl ρ) (hw : 0 ≤ w.im) (e : E W τ z = E W τ w) : z = w := by
  rcases hz.1.eq_or_lt with h0 | h0
  · have e1 := re_place h0.symm
    have hx : 0 ≤ z.re := hz.2.2 h0.symm
    rcases hx.eq_or_lt with h1 | h1
    · have e2 : z = 0 := by rw [e1, ← h1]; simp
      rw [e2] at e ⊢
      exact (h.uniq0 hw (e.symm.trans h.zero)).symm
    · have h2 : z.re < ρ := by
        have := hz.2.1
        rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1] at this; exact this
      obtain ⟨ξ, hξ, e2⟩ := R.real z.re h1 h2
      rw [← e1] at e2
      exact h.uniq hξ hz.1 hw e2 (e.symm.trans e2)
  · rcases hw.eq_or_lt with h1 | h1
    · rw [re_place h1.symm] at e
      exact absurd e (em_off h.gen h0 _)
    · exact (em_bij h.gen).injOn h0 h1 e

/-- **The chart to the disc is one to one near the root.** -/
theorem exp_eq {z w : ℂ} (hz : z ∈ Pl ρ) (hw : 0 ≤ w.im) (hwn : ‖w‖ < ρ) (e : Complex.exp (Complex.I * E W τ z) = Complex.exp (Complex.I * E W τ w)) : z = w := by
  obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq e
  have h1 := (R.near z hz.1 hz.2.1).trans_le (min_le_right _ _)
  have h2 := (R.near w hw hwn).trans_le (min_le_right _ _)
  have h3 : ‖(2 * π * n : ℂ)‖ < 2 := by
    rw [show (2 * π * n : ℂ) = (E W τ z - α) - (E W τ w - α) by rw [hn]; ring]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  rw [show (2 * π * n : ℂ) = ((2 * π * n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h3
  have h4 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_gt_three, abs_nonneg (n : ℝ)]
  have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  rw [h5] at hn
  exact R.em_inj h hz hw (by simpa using hn)

/-- The path meets the image of a place before or at the time `τ` only at the root. -/
theorem old {z : ℂ} (hz : z ∈ Pl ρ) {w : ℝ≥0} (hw : w ≤ τ) (e : radialTip W w = Complex.exp (Complex.I * E W τ z)) : w = τ ∧ z = 0 := by
  rcases hz.1.eq_or_lt with h0 | h0
  · have e1 := re_place h0.symm
    rcases (hz.2.2 h0.symm).eq_or_lt with h1 | h1
    · have e2 : z = 0 := by rw [e1, ← h1]; simp
      refine ⟨hw.antisymm (not_lt.1 fun h2 => h.first w h2 ?_), e2⟩
      rw [e, e2, h.zero, mul_comm]; rfl
    · have h2 : z.re < ρ := by
        have := hz.2.1
        rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1] at this; exact this
      obtain ⟨ξ, hξ, e2⟩ := R.real z.re h1 h2
      rw [← e1] at e2
      exact absurd (by rw [e, e2, mul_comm]; rfl) (h.clear ξ hξ w hw)
  · have h1 : Complex.exp (Complex.I * E W τ z) ∈ radialDomain W τ := (em_bij h.gen).mapsTo h0
    rw [(h.gen.gen0 τ).2.2.2.2.2] at h1
    exact absurd ⟨w, ⟨zero_le, hw⟩, e⟩ (connectedComponentIn_subset _ _ h1).2

/-- **The path meets the image of a place at the times of its lift.** -/
theorem hit {r : Radial} (hr : r.W = W) {z : ℂ} (hz : z ∈ Pl ρ) {σ : ℝ≥0} (hn : ∀ u ≤ σ, ‖cv (r.rest τ) u‖ < ρ) {w : ℝ≥0} (hw : w ≤ τ + σ)
    (e : r.tip w = Complex.exp (Complex.I * E W τ z)) : ∃ s ≤ σ, w = τ + s ∧ cv (r.rest τ) s = z := by
  subst hr
  have key : ∀ s ≤ σ, w = τ + s → cv (r.rest τ) s = z := fun s hs e1 => by
    rw [e1, tip_em h.gen] at e
    exact (R.exp_eq h hz (Fnr.cv_im (r := r.rest τ) (N28_1Fin.allGen_shift h.gen τ) s) (hn s hs) e.symm).symm
  rcases le_total w τ with h1 | h1
  · obtain ⟨h2, -⟩ := R.old h hz h1 e
    exact ⟨0, zero_le, by rw [add_zero, h2], key 0 zero_le (by rw [add_zero, h2])⟩
  · have h2 : w = τ + (w - τ) := (add_tsub_cancel_of_le h1).symm
    have h3 : w - τ ≤ σ := tsub_le_iff_left.2 hw
    exact ⟨_, h3, h2, key _ h3 h2⟩

end Rg

/-- Two points with the same image differ by a turn. -/
theorem exp_shift {z w : ℂ} (e : Complex.exp (Complex.I * E W τ z) = Complex.exp (Complex.I * E W τ w)) (hA : N23_1Fin.AllGen W) : ∃ n : ℤ, E W τ z = E W τ (w + n) := by
  obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq e
  exact ⟨n, by rw [em_int hA, hn]⟩

theorem small_int {n : ℤ} {z w : ℂ} (e : z = w + n) (hz : ‖z‖ < 1 / 4) (hw : ‖w‖ ≤ 1 / 4) : n = 0 := by
  have h1 : ‖(n : ℂ)‖ < 1 := by
    rw [show (n : ℂ) = z - w by rw [e]; ring]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  rw [Complex.norm_intCast] at h1
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)

end IGBlueprint.Lib.N72_7Fin.Abk
