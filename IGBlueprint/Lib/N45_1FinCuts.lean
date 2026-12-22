import IGBlueprint.Lib.N45_1FinMark

/-! # Node 45.1: the tested cuts move little

`index`: along an interval which stays on the boundary the turn between two cuts is kept. `cuts_close`: two tested cuts at close times
are close. `cut_unique`: a time has at most one tested cut. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open InwardLift RadSew

variable {d : InwardLift} {w : ℝ → ℝ}

/-- The turn `j` after the cut `v`. -/
def turnIcc (v : ℝ) (j : ℤ) : Set ℝ := Icc (v + fullTurn * j) (v + fullTurn * (j + 1))

theorem ft : fullTurn = 2 * π := rfl

theorem test_copy {s v x : ℝ} (h : d.test s (w s) v) {j : ℤ} (hx : x ∈ turnIcc v j) : d.impression s x ∈ d.prefixCopy s j :=
  (h.2 j).1 hx

theorem exists_turn (v y : ℝ) : ∃ k : ℤ, y ∈ turnIcc v k := by
  have hp : (0 : ℝ) < fullTurn := by rw [ft]; positivity
  refine ⟨⌊(y - v) / fullTurn⌋, ?_, ?_⟩
  · have := Int.floor_le ((y - v) / fullTurn)
    rw [le_div_iff₀ hp] at this; linarith
  · have := (Int.lt_floor_add_one ((y - v) / fullTurn)).le
    rw [div_le_iff₀ hp] at this; linarith

/-- A time has at most one tested cut. -/
theorem cut_unique {s x y : ℝ} (hx : d.test s (w s) x) (hy : d.test s (w s) y) : x = y := by
  have key : ∀ {x y : ℝ}, d.test s (w s) x → d.test s (w s) y → ¬ x < y := by
    intro x y hx hy hxy
    have h1 : ((x + y) / 2 : ℝ) ∈ Icc (x + fullTurn * ((0 : ℤ) : ℝ)) (x + fullTurn * (((0 : ℤ) : ℝ) + 1)) := by
      push_cast; constructor <;> linarith [hx.1.2, hy.1.1]
    obtain ⟨p, hp, hp1, hp2⟩ := mem_closure_iff.1 ((hx.2 0).2 h1) (Ioo x y) isOpen_Ioo ⟨by linarith, by linarith⟩
    refine hp2 (-1) (by norm_num) (test_copy (w := w) hy ?_)
    constructor <;> push_cast <;> linarith [hp.1, hp.2, hx.1.2, hy.1.1]
  exact le_antisymm (not_lt.1 (key hy hx)) (not_lt.1 (key hx hy))

variable (hd : d.valid) (hc : d.clock) (hb : ∀ s, Bornology.IsBounded (d.regionAt s)) (hw : d.drives w)
include hd hc hb hw

/-- **The turn is kept along the boundary flow.** -/
theorem index {s t vs vt : ℝ} (h : s ≤ t) (hs : d.test s (w s) vs) (ht : d.test t (w t) vt) (j : ℤ) {α β : ℝ}
    (hO : Ioo α β ⊆ turnIcc vt j) (him : ∀ x ∈ Ioo α β, (st w s t (x : ℝ)).im = 0) :
    ∀ x ∈ Ioo α β, (st w s t (x : ℝ)).re ∈ turnIcc vs j := by
  have hp := drives_pre hw
  have h1 : ∀ x ∈ Ioo α β ∩ {x ∈ turnIcc vt j | ∀ i : ℤ, i ≠ j → d.impression t x ∉ d.prefixCopy t i},
      (st w s t (x : ℝ)).re ∈ turnIcc vs j := by
    rintro x ⟨hx, -, hx2⟩
    obtain ⟨k, hk⟩ := exists_turn vs (st w s t (x : ℝ)).re
    have h2 := test_copy (w := w) hs hk
    rw [← impression_st hp hd hc hb h (him x hx)] at h2
    have h3 : d.impression t x ∈ d.prefixCopy t k := by
      rw [prefixCopy_eq hc] at h2 ⊢
      exact image_mono (image_mono (Iic_subset_Iic.2 h)) h2
    by_cases hkj : k = j
    · rwa [hkj] at hk
    · exact absurd h3 (hx2 k hkj)
  intro x hx
  have h2 : x ∈ closure (Ioo α β ∩ {x ∈ turnIcc vt j | ∀ i : ℤ, i ≠ j → d.impression t x ∉ d.prefixCopy t i}) :=
    isOpen_Ioo.inter_closure ⟨hx, (ht.2 j).2 (hO hx)⟩
  have h3 := map_mem_closure (Complex.continuous_re.comp (st_cont hp s t)) h2 h1
  rwa [show closure (turnIcc vs j) = turnIcc vs j from isClosed_Icc.closure_eq] at h3

/-- **Tested cuts at close times are close.** -/
theorem cuts_close (a : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) : ∃ δ > 0, ∀ s t vs vt, s ≤ t → |s - a| < δ → |t - a| < δ →
    d.test s (w s) vs → d.test t (w t) vt → |vt - vs| ≤ 10 * ε := by
  obtain ⟨δ, hδ, h1⟩ := real_near hd hc hb hw a hε
  refine ⟨δ, hδ, fun s t vs vt hst hsa hta hs ht => ?_⟩
  obtain ⟨⟨h2, -⟩, h3⟩ := h1 s t hst hsa hta
  have hpi := Real.pi_gt_three
  obtain ⟨g1, g2⟩ := ht.1
  rw [ft] at g2
  have hre : ∀ x : ℝ, |(st w s t (x : ℝ)).re - x| ≤ ε := fun x => by
    have := (Complex.abs_re_le_norm _).trans (h2 (x : ℂ) (by simp))
    simpa using this
  -- the cut at the earlier time is not far above
  have hup : vs ≤ vt + 10 * ε := by
    obtain ⟨α, β, hαβ, hα, hβ, hfar⟩ : ∃ α β, α < β ∧ vt ≤ α ∧ β ≤ vt + 9 * ε ∧ ∀ x ∈ Ioo α β, 3 * ε < |x - (w t + 2 * π * ((0 : ℤ) : ℝ))| := by
      rcases lt_or_ge (vt + 3 * ε) (w t) with h4 | h4
      · refine ⟨vt, min (w t - 3 * ε) (vt + 9 * ε), lt_min (by linarith) (by linarith), le_rfl, min_le_right _ _, fun x hx => ?_⟩
        have := hx.2.trans_le (min_le_left _ _)
        rw [abs_of_neg] <;> push_cast <;> linarith
      · refine ⟨w t + 3 * ε, vt + 9 * ε, by linarith, by linarith, le_rfl, fun x hx => ?_⟩
        rw [abs_of_pos] <;> push_cast <;> linarith [hx.1]
    have hO : Ioo α β ⊆ turnIcc vt 0 := fun x hx => by
      constructor <;> rw [ft] <;> push_cast <;> linarith [hx.1, hx.2]
    have hm : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
    have h5 := index hd hc hb hw hst hs ht 0 hO (fun x hx => h3 x 0 (test_copy (w := w) ht (hO hx)) (hfar x hx)) _ hm
    have h6 := h5.1
    have h7 := (abs_le.1 (hre ((α + β) / 2))).2
    simp only [Int.cast_zero] at h6
    linarith
  have hlo : vt - 10 * ε ≤ vs := by
    obtain ⟨α, β, hαβ, hα, hβ, hfar⟩ : ∃ α β, α < β ∧ vt - 9 * ε ≤ α ∧ β ≤ vt ∧ ∀ x ∈ Ioo α β, 3 * ε < |x - (w t + 2 * π * ((-1 : ℤ) : ℝ))| := by
      rcases lt_or_ge (w t - 2 * π) (vt - 3 * ε) with h4 | h4
      · refine ⟨max (w t - 2 * π + 3 * ε) (vt - 9 * ε), vt, max_lt (by linarith) (by linarith), le_max_right _ _, le_rfl, fun x hx => ?_⟩
        have := (le_max_left _ _).trans_lt hx.1
        rw [abs_of_pos] <;> push_cast <;> linarith
      · refine ⟨vt - 9 * ε, w t - 2 * π - 3 * ε, by linarith, le_rfl, by linarith, fun x hx => ?_⟩
        rw [abs_of_neg] <;> push_cast <;> linarith [hx.2]
    have hO : Ioo α β ⊆ turnIcc vt (-1) := fun x hx => by
      constructor <;> rw [ft] <;> push_cast <;> linarith [hx.1, hx.2]
    have hm : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
    have h5 := index hd hc hb hw hst hs ht (-1) hO (fun x hx => h3 x (-1) (test_copy (w := w) ht (hO hx)) (hfar x hx)) _ hm
    have h6 := h5.2
    have h7 := (abs_le.1 (hre ((α + β) / 2))).1
    simp only [Int.cast_neg, Int.cast_one] at h6
    linarith
  rw [abs_le]; constructor <;> linarith

/-- Off the driver the cut follows the boundary flow. -/
theorem cut_flow (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ s t vs vt, s ≤ t → |s - a| < δ → |t - a| < δ →
    d.test s (w s) vs → d.test t (w t) vt → 4 * ε < w t - vt → w t - vt < 2 * π - 4 * ε → st w s t vt = (vs : ℂ) := by
  have hp := drives_pre hw
  obtain ⟨δ, hδ, h1⟩ := real_near hd hc hb hw a hε
  refine ⟨δ, hδ, fun s t vs vt hst hsa hta hs ht g1 g2 => ?_⟩
  obtain ⟨-, h3⟩ := h1 s t hst hsa hta
  have hO1 : Ioo vt (vt + ε) ⊆ turnIcc vt 0 := fun x hx => by
    constructor <;> rw [ft] <;> push_cast <;> linarith [hx.1, hx.2]
  have hO2 : Ioo (vt - ε) vt ⊆ turnIcc vt (-1) := fun x hx => by
    constructor <;> rw [ft] <;> push_cast <;> linarith [hx.1, hx.2]
  have h4 : ∀ x ∈ Ioo vt (vt + ε), (st w s t (x : ℝ)).im = 0 := fun x hx => h3 x 0 (test_copy (w := w) ht (hO1 hx)) (by
    rw [abs_of_neg] <;> push_cast <;> linarith [hx.2])
  have h5 : ∀ x ∈ Ioo (vt - ε) vt, (st w s t (x : ℝ)).im = 0 := fun x hx => h3 x (-1) (test_copy (w := w) ht (hO2 hx)) (by
    rw [abs_of_pos] <;> push_cast <;> linarith [hx.1])
  have h6 := index hd hc hb hw hst hs ht 0 hO1 h4
  have h7 := index hd hc hb hw hst hs ht (-1) hO2 h5
  have hcont := st_cont hp s t
  have m1 : vt ∈ closure (Ioo vt (vt + ε)) := by rw [closure_Ioo (by linarith)]; exact ⟨le_rfl, by linarith⟩
  have m2 : vt ∈ closure (Ioo (vt - ε) vt) := by rw [closure_Ioo (by linarith)]; exact ⟨by linarith, le_rfl⟩
  have i1 := map_mem_closure (Complex.continuous_im.comp hcont) m1 (t := {0}) h4
  have i2 := map_mem_closure (Complex.continuous_re.comp hcont) m1 h6
  have i3 := map_mem_closure (Complex.continuous_re.comp hcont) m2 h7
  rw [closure_singleton] at i1
  rw [show closure (turnIcc vs 0) = turnIcc vs 0 from isClosed_Icc.closure_eq] at i2
  rw [show closure (turnIcc vs (-1)) = turnIcc vs (-1) from isClosed_Icc.closure_eq] at i3
  have i4 := i2.1
  have i5 := i3.2
  push_cast at i4 i5
  simp only [Function.comp] at i4 i5
  refine Complex.ext ?_ (by simpa using i1)
  rw [Complex.ofReal_re]
  linarith

end IGBlueprint.Lib.N45_1Fin
