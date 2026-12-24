import IGBlueprint.Lib.N79_1FedRchPts
import IGBlueprint.Lib.N27_6FinWsd
import IGBlueprint.Lib.N43_3FinGapA

/-!
# `FieldStep` of node 79.1: the chart of the corner

A sector of 27.6 in the collar `colr` of a rational point next to the landing point is, after a translation, a chart `Corn` of the corner.
`wall_arg`: the argument of a sector vanishes at the wall. `corn_of_sector`, `arc_of_sector`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedFil

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_6Fin
open IGBlueprint.Lib.N79_1FedRch (Corn)
open IGBlueprint.Lib.N43_3Fin (colr)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

/-- **The argument of a sector vanishes at the wall.** From the proof of `N27_6Fin.wallSide`. -/
theorem wall_arg {W : WallCollar} {U : Window} {p : Seed} {γ : Ray} {j : ℤ} {x : ℝ} {e : Side} {S : Sector} {α : ℂ → ℝ}
    (hS : W.sector U p γ j x e S α) {y : ℝ} (hy : y ∈ e.opp.ray) (hyr : |y| < S.r) : Tendsto α (𝓝[H] (y : ℂ)) (𝓝 0) := by
  obtain ⟨hr, hα, hT, hSi, hSc, hS0, hSd, hSm, -, hw, -⟩ := hS
  have hy0 : 0 < |y| := abs_pos.2 fun h => by rw [h] at hy; simp [Side.ray] at hy
  set ε := min (|y| / 2) (S.r - |y|) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hray : ∀ t : ℝ, |t - y| < ε → t ∈ e.opp.ray ∧ |t| < S.r := fun t ht => by
    have h1 := ht.trans_le (min_le_left _ _)
    have h2 := ht.trans_le (min_le_right _ _)
    constructor
    · have h3 : 0 < e.opp.sign * y := hy
      show 0 < e.opp.sign * t
      cases e <;> simp only [Side.opp, Side.sign, one_mul, neg_mul, neg_pos] at h3 ⊢
      · rw [abs_of_pos h3] at h1; linarith [(abs_lt.1 h1).1]
      · rw [abs_of_neg h3] at h1; linarith [(abs_lt.1 h1).2]
    · have := abs_sub_abs_le_abs_sub t y; linarith
  have hin : ∀ t : ℝ, |t - y| < ε → |t| < S.r ∧ (S.f t).im = 0 := fun t ht =>
    ⟨(hray t ht).2, (hw t (hray t ht).1 (hray t ht).2).1⟩
  -- the turning vanishes along the wall
  have hseg : ∀ s t : ℝ, s ∈ e.opp.ray → t ∈ e.opp.ray → |s| < |t| → |t| < S.r → S.turn s t = 0 := by
    intro s t hs ht hst htr
    refine real_turn hT hSc (t := s) (t₂ := t) (fun u hu => real_mem ?_) (real_mem htr) (fun u hu h => ?_) (fun u hu => ?_)
      (hw t ht htr).1 (hw t ht htr).2.2
    · rw [abs_mul, abs_of_nonneg hu.1]; nlinarith [abs_nonneg s, hu.2]
    · have : |u * s| = |t| := by rw [h]
      rw [abs_mul, abs_of_nonneg hu.1] at this; nlinarith [abs_nonneg s, hu.2]
    · rcases hu.1.eq_or_lt with h | h
      · rw [← h, zero_mul, Complex.ofReal_zero, hS0]; exact Complex.ofReal_im x
      · refine (hw (u * s) ?_ ?_).1
        · have h3 : 0 < e.opp.sign * s := hs
          show 0 < e.opp.sign * (u * s)
          have := mul_pos h h3; linarith
        · rw [abs_mul, abs_of_nonneg hu.1]; nlinarith [abs_nonneg s, hu.2]
  have hL0 : ∀ s t : ℝ, |s - y| < ε → |t - y| < ε → s ≠ t → S.turn s t = 0 := by
    intro s t hs ht hst
    obtain ⟨a1, a2⟩ := hray s hs
    obtain ⟨b1, b2⟩ := hray t ht
    have hne : |s| ≠ |t| := fun h => by
      rcases abs_eq_abs.1 h with h | h
      · exact hst h
      · have h1 : 0 < e.opp.sign * s := a1
        have h2 : 0 < e.opp.sign * t := b1
        rw [h] at h1; linarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact hseg s t a1 b1 h b2
    · rw [(hT.2 s (real_mem a2) t (real_mem b2) fun h => hst (Complex.ofReal_injective h)).2]
      exact hseg t s b1 a1 h a2
  exact (chart_flat hSd (hSi.mono subset_closure) hSc hSm hT hα.2 hε0 hin hL0).2

variable {b : Steps} {z : ℂ} {c x : ℝ} {q r : ℝ} {γ : Ray} {k : ℝ} {j : ℤ} {e : Side} {S : Sector} {α : ℂ → ℝ}

/-- **The chart of the corner.** -/
theorem corn_of_sector (hS : (colr b z c q r).sector (around hWin z) (.flow k 0 0) γ j x e.opp S α) :
    Corn (fun ζ => S.f ζ + q) α S.r (x + q) e := by
  have hwa := fun y (hy : y ∈ e.ray) (h : |y| < S.r) => wall_arg hS (y := y) (by cases e <;> exact hy) h
  obtain ⟨hr, hα, hT, hSi, hSc, hS0, hSd, hSm, -, hw, s, hs, -, h5, h6⟩ := hS
  have hee : e.opp.opp = e := by cases e <;> rfl
  rw [hee] at hw
  refine ⟨hr, hSc.add continuousOn_const, fun a ha b hb h => hSi ha hb (add_right_cancel h), hSd.add_const _, fun ζ hζ => ?_, ?_, ?_, fun y hy h => ?_,
    hwa, fun y hy h => ?_⟩
  · have h1 : 0 < (S.f ζ).im := (hSm hζ).1
    show 0 < (S.f ζ + (q : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1
  · show S.f 0 + (q : ℂ) = _
    rw [hS0]; push_cast; ring
  · refine ⟨hα.1.1, fun ζ hζ => ?_⟩
    rw [deriv_add_const]; exact hα.1.2 ζ hζ
  · show (S.f y + (q : ℂ)).im = 0
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact (hw y hy h).1
  · have h1 : S.f y ∈ S.f '' (Complex.ofReal '' {y ∈ e.opp.ray | |y| < S.r}) := ⟨y, ⟨y, ⟨hy, h⟩, rfl⟩, rfl⟩
    rw [h5] at h1
    obtain ⟨t, ⟨ht, hst⟩, h2⟩ := h1
    have h3 : 0 < (S.f y).im := by rw [← h2]; exact (h6 t ht hst).1.1
    show 0 < (S.f y + (q : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h3

/-- **The side of the arc.** If the collar does not contain the point of the time `a`, then the side of the arc is in the part of the ray after `a`. -/
theorem arc_of_sector (hS : (colr b z c q r).sector (around hWin z) (.flow k 0 0) γ j x e S α) {a : ℝ}
    (ha : a ∈ Alive (around hWin z) γ) (hoff : r ≤ ‖posAt (around hWin z) γ a + z - q‖) :
    ∀ y ∈ e.ray, |y| < S.r → ∃ t ∈ Alive (around hWin z) γ, a < t ∧ S.f y + q = posAt (around hWin z) γ t + z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, s, hs, -, h5, h6⟩ := hS
  rw [arm_I] at hs h5 h6
  have key : ∀ t ∈ Alive (around hWin z) γ, s < t → ((colr b z c q r).arm (around hWin z) (.flow k 0 0) γ j).pos t ∈ halfDisk r ∧
      ((colr b z c q r).arm (around hWin z) (.flow k 0 0) γ j).pos t + q - z = posAt (around hWin z) γ t := fun t ht hst => by
    obtain ⟨h1, h2⟩ := h6 t ht hst
    refine ⟨h1, h2.trans ?_⟩
    show (Ray.atClock (around (around hWin z) 0) γ t).η t + 0 = _
    rw [N25_6Fin.around_zero, add_zero]; rfl
  have hsa : a ≤ s := by
    by_contra h
    obtain ⟨h1, h2⟩ := key a ha (not_le.1 h)
    have h3 := mem_ball_zero_iff.1 h1.2
    rw [← h2, sub_add_cancel, add_sub_cancel_right] at hoff
    exact absurd h3 (not_lt.2 hoff)
  intro y hy h
  have h1 : S.f y ∈ S.f '' (Complex.ofReal '' {y ∈ e.ray | |y| < S.r}) := ⟨y, ⟨y, ⟨hy, h⟩, rfl⟩, rfl⟩
  rw [h5] at h1
  obtain ⟨t, ⟨ht, hst⟩, h2⟩ := h1
  refine ⟨t, ht, hsa.trans_lt hst, ?_⟩
  rw [← h2, ← (key t ht hst).2]; ring

end IGBlueprint.Lib.N79_1FedFil
