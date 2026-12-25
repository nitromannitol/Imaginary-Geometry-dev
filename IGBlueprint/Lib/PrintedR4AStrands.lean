import IGBlueprint.Lib.PrintedR4ABranches
import IGBlueprint.Lib.PrintedR4ACross
import IGBlueprint.Lib.PrintedR4ARingLines
import IGBlueprint.Lib.PrintedR4ASegm
import IGBlueprint.Lib.N43_1FinCut
import IGBlueprint.Lib.PrintedR4AStrandCount
import IGBlueprint.Lib.RingStrandsDef

/-!
# Crossings of a ring by the continued line

Away from the singular point the continued line of one branch is made of pieces of lines of one angle of an
ordinary field. So the number of its crossings of a ring which pairwise share no directed arc is bounded.
Two statements about ordinary fields are premises: the bound (`IGBlueprint.Lib.RingStrands.CrossRing`), and
that lines of dyadic points merge into a line near each of its points (`IGBlueprint.Lib.RingStrands.LocalJoin`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib.N28_2Fin (Co)

namespace IGBlueprint.PrintedIV.R4A

/-- Two branches of the logarithm on discs off `0`, one inside the other, differ by a constant. -/
lemma logBranch_diff {c o : ℂ} {r ρ : ℝ} (hr : 0 < r) (hrc : r < ‖c‖) (hρ : ρ < ‖o‖)
    (hsub : closedBall c r ⊆ closedBall o ρ) :
    ∃ m : ℤ, ∀ x ∈ closedBall c r, logBranch c x = logBranch o x + (m : ℂ) * (2 * π * Complex.I) := by
  set f : ℂ → ℂ := fun x => logBranch c x - logBranch o x with hf
  have hcont : ContinuousOn f (closedBall c r) := by
    intro x hx
    have h1 := branch_slit hrc (mem_closedBall_iff_norm.1 hx)
    have h2 := branch_slit hρ (mem_closedBall_iff_norm.1 (hsub hx))
    exact ((continuousAt_const.add ((continuousAt_id.div_const c).clog h1)).sub
      (continuousAt_const.add ((continuousAt_id.div_const o).clog h2))).continuousWithinAt
  have hint : ∀ x ∈ closedBall c r, ∃ n : ℤ, f x = (n : ℂ) * (2 * π * Complex.I) := by
    intro x hx
    have h1 := exp_logBranch hrc (mem_closedBall_iff_norm.1 hx)
    have h2 := exp_logBranch hρ (mem_closedBall_iff_norm.1 (hsub hx))
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h1.trans h2.symm)
    exact ⟨n, by rw [hf]; simp only; rw [hn]; ring⟩
  set g : ℂ → ℝ := fun x => (f x).im / (2 * π) with hg
  have hgn : ∀ (x : ℂ) (n : ℤ), f x = (n : ℂ) * (2 * π * Complex.I) → g x = n := by
    intro x n hn
    have : (f x).im = n * (2 * π) := by rw [hn]; simp
    rw [hg]; simp only; rw [this]; field_simp
  have hgc : ContinuousOn g (closedBall c r) := (Complex.continuous_im.comp_continuousOn hcont).div_const _
  have hle : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, g x ≤ g y := by
    intro x hx y hy
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := hint x hx
    obtain ⟨n', hn'⟩ := hint y hy
    rw [hgn x n hn, hgn y n' hn'] at hlt
    have hnn : (n' : ℝ) + 1 ≤ n := by exact_mod_cast Int.cast_lt.1 hlt
    have hmem : (n' : ℝ) + 1 / 2 ∈ Icc (g y) (g x) := by
      rw [hgn x n hn, hgn y n' hn']; constructor <;> linarith
    obtain ⟨w, hw, hwg⟩ := (convex_closedBall c r).isPreconnected.intermediate_value hy hx hgc hmem
    obtain ⟨k, hk⟩ := hint w hw
    rw [hgn w k hk] at hwg
    have : (2 * k : ℤ) = 2 * n' + 1 := by
      have : (2 * k : ℝ) = 2 * n' + 1 := by linarith
      exact_mod_cast this
    omega
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  obtain ⟨m, hm⟩ := hint c hc
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hint x hx
  have : g x = g c := le_antisymm (hle x hx c hc) (hle c hc x hx)
  rw [hgn x n hn, hgn c m hm] at this
  have hnm : n = m := by exact_mod_cast this
  rw [hnm, hf] at hn
  simp only at hn
  rw [← hn]; ring

/-- Every closed disc of an open set which does not contain `0` lies in a rational disc with the same properties. -/
lemma rat_disc {V : Set ℂ} (hV : IsOpen V) {c : ℂ} {r : ℝ} (hr : 0 < r) (hrc : r < ‖c‖)
    (hb : closedBall c r ⊆ V) :
    ∃ x y q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ∧
      closedBall ((x : ℂ) + (y : ℂ) * Complex.I) q ⊆ V ∧
      closedBall c r ⊆ ball ((x : ℂ) + (y : ℂ) * Complex.I) q := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open hV hb
  rw [cthickening_closedBall hδ.le hr.le] at hsub
  set ε := min δ (‖c‖ - r) with hε
  have hε0 : 0 < ε := lt_min hδ (sub_pos.2 hrc)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεc : ε ≤ ‖c‖ - r := min_le_right _ _
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show c.re - ε / 8 < c.re + ε / 8 by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show c.im - ε / 8 < c.im + ε / 8 by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r + ε / 4 < r + ε / 2 by linarith)
  set o : ℂ := (x : ℂ) + (y : ℂ) * Complex.I with ho
  have hoc : dist o c ≤ ε / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : (o - c).re = x - c.re := by simp [ho]
    have h2 : (o - c).im = y - c.im := by simp [ho]
    have h3 : |(x : ℝ) - c.re| ≤ ε / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 : |(y : ℝ) - c.im| ≤ ε / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [h1, h2]; linarith
  refine ⟨x, y, q, by linarith, ?_, ?_, ?_⟩
  · have h1 : ‖c‖ - ‖o‖ ≤ dist o c := by
      rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
    change (q : ℝ) < ‖o‖
    linarith
  · refine (closedBall_subset_closedBall' ?_).trans hsub
    linarith
  · refine closedBall_subset_ball' ?_
    rw [dist_comm]; linarith

/-- **One disc.** For one rational disc off the singular point and every branch there are lines of the disc with
a bounded number of crossings which the line follows near each time at which it is in the disc with that branch. -/
theorem germ_disc (hT : IGBlueprint.Lib.RingStrands.CrossRing) (hJ : IGBlueprint.Lib.RingStrands.LocalJoin)
    (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z))
    (o : ℂ) (ρ : ℝ) (ho : ratPoint o) (hq : ∃ q : ℚ, ρ = q) (h0 : 0 < ρ) (hρ : ρ < ‖o‖)
    (hU : closedBall o ρ ⊆ points (around hWin z)) :
    let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
    ∀ᵐ g ∂moved.law,
      let a := offGraph moved (.flow k α β) u (θ * chi k) g
      ∀ j : ℤ, ∃ (w : ℕ → ℂ) (X : ℕ → ℝ → ℂ),
        (∀ (c : ℂ) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ → closedBall c r₂ ⊆ ball o ρ →
          IGBlueprint.Lib.RingStrands.RingBound (ballWin o ρ) w X c r₁ r₂) ∧
        ∀ q : ℝ, 0 < q → a.pos q ∈ ball o ρ → a.u q = logBranch o (a.pos q) + (j : ℂ) * (2 * π * Complex.I) →
          IGBlueprint.Lib.RingStrands.Segm (ballWin o ρ) w X a.pos q := by
  intro moved
  have hopen : IsOpen (points (around hWin z)) := (around hWin z).isOpen
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall o ρ).exists_cthickening_subset_open hopen hU
  rw [cthickening_closedBall hδ.le h0.le] at hsub
  set ε := min δ (‖o‖ - ρ) / 2 with hε
  have hε0 : 0 < ε := by have := lt_min hδ (sub_pos.2 hρ); positivity
  have hεδ : ε ≤ δ := by have := min_le_left δ (‖o‖ - ρ); linarith
  have hεo : ρ + ε < ‖o‖ := by have := min_le_right δ (‖o‖ - ρ); linarith
  have hU' : closedBall o (ρ + ε) ⊆ points (around hWin z) :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  obtain ⟨w, G, hw, hw', hC, hG, hR⟩ := ring_lines hT k α β θ z hk hα hz b hb o ρ (ρ + ε / 2) (ρ + ε)
    h0 (by linarith) (by linarith) hεo hU'
  have hsheet : ∀ j : ℤ, (branchSheet o j).«over» (ballWin o (ρ + ε / 2)) := by
    intro j
    have e : points (ballWin o (ρ + ε / 2)) = ball o (ρ + ε / 2) := isOpen_ball.interior_eq
    have hr : ρ + ε / 2 < ‖o‖ := by linarith
    refine ⟨?_, ?_⟩ <;> rw [e]
    · intro x hx
      have h1 := branch_slit hr (mem_closedBall_iff_norm.1 (ball_subset_closedBall hx))
      exact (((differentiableAt_const _).add ((differentiableAt_id.div_const o).clog h1)).add
        (differentiableAt_const _)).differentiableWithinAt
    · intro x hx
      change Complex.exp (logBranch o x + (j : ℂ) * (2 * π * Complex.I)) = x - 0
      rw [Complex.exp_add, exp_logBranch hr (mem_closedBall_iff_norm.1 (ball_subset_closedBall hx)),
        Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_zero]
  have hRall : ∀ᵐ g ∂moved.law, ∀ j : ℤ, ∀ (c : ℂ) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ →
      closedBall c r₂ ⊆ points (ballWin o ρ) → IGBlueprint.Lib.RingStrands.RingBound (ballWin o ρ) w
        (fun i => G i ((branchSheet o j).field (ballWin o (ρ + ε / 2)) (Seed.flow k α β) g)) c r₁ r₂ :=
    ae_all_iff.2 fun j => hR (branchSheet o j) rfl (hsheet j)
  have hS := segm_half hJ k α β θ z u hk hα hz b hb hu o ρ (ρ + ε / 2) (ρ + ε) ho hq h0
    (by linarith) (by linarith) hεo hU' w G hw hw' hC hG
  filter_upwards [hRall, hS] with g h1 h2
  intro a j
  refine ⟨w, _, fun c r₁ r₂ h0 h12 hc => h1 j c r₁ r₂ h0 h12 ?_, h2 j⟩
  rwa [show points (ballWin o ρ) = ball o ρ from isOpen_ball.interior_eq]

/-- **The localisation.** For every disc off the singular point and every branch there are lines with a bounded number
of crossings which the line follows near each time at which it is in the disc with that branch. -/
theorem germ_lines (hT : IGBlueprint.Lib.RingStrands.CrossRing) (hJ : IGBlueprint.Lib.RingStrands.LocalJoin)
    (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z)) :
    let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
    ∀ᵐ g ∂moved.law,
      let a := offGraph moved (.flow k α β) u (θ * chi k) g
      ∀ (c : ℂ) (r : ℝ), 0 < r → r < ‖c‖ → closedBall c r ⊆ points moved.U →
        ∀ j : ℤ, ∃ (U : Window) (w : ℕ → ℂ) (X : ℕ → ℝ → ℂ),
          (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ r → IGBlueprint.Lib.RingStrands.RingBound U w X c r₁ r₂) ∧
          ∀ q : ℝ, 0 < q → ‖a.pos q - c‖ < r → a.u q = logBranch c (a.pos q) + (j : ℂ) * (2 * π * Complex.I) →
            IGBlueprint.Lib.RingStrands.Segm U w X a.pos q := by
  intro moved
  have hall : ∀ᵐ g ∂moved.law, ∀ x y q : ℚ, 0 < (q : ℝ) → (q : ℝ) < ‖(x : ℂ) + (y : ℂ) * Complex.I‖ →
      closedBall ((x : ℂ) + (y : ℂ) * Complex.I) q ⊆ points (around hWin z) →
      ∀ j : ℤ, ∃ (w : ℕ → ℂ) (X : ℕ → ℝ → ℂ),
        (∀ (c : ℂ) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ → closedBall c r₂ ⊆ ball ((x : ℂ) + (y : ℂ) * Complex.I) q →
          IGBlueprint.Lib.RingStrands.RingBound (ballWin ((x : ℂ) + (y : ℂ) * Complex.I) q) w X c r₁ r₂) ∧
        ∀ s : ℝ, 0 < s →
          (offGraph moved (.flow k α β) u (θ * chi k) g).pos s ∈ ball ((x : ℂ) + (y : ℂ) * Complex.I) q →
          (offGraph moved (.flow k α β) u (θ * chi k) g).u s =
            logBranch ((x : ℂ) + (y : ℂ) * Complex.I)
              ((offGraph moved (.flow k α β) u (θ * chi k) g).pos s) + (j : ℂ) * (2 * π * Complex.I) →
          IGBlueprint.Lib.RingStrands.Segm (ballWin ((x : ℂ) + (y : ℂ) * Complex.I) q) w X
            (offGraph moved (.flow k α β) u (θ * chi k) g).pos s := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 fun q => ?_
    by_cases h : 0 < (q : ℝ) ∧ (q : ℝ) < ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ∧
        closedBall ((x : ℂ) + (y : ℂ) * Complex.I) q ⊆ points (around hWin z)
    · filter_upwards [germ_disc hT hJ k α β θ z u hk hα hz b hb hu _ (q : ℝ) ⟨x, y, rfl⟩ ⟨q, rfl⟩
        h.1 h.2.1 h.2.2] with g hg
      exact fun _ _ _ => hg
    · exact ae_of_all _ fun g h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  filter_upwards [hall] with g hg
  intro a c r hr hrc hball j
  have hopen : IsOpen (points (around hWin z)) := (around hWin z).isOpen
  obtain ⟨x, y, q, hq0, hqo, hqU, hsub⟩ := rat_disc hopen hr hrc hball
  obtain ⟨m, hm⟩ := logBranch_diff hr hrc hqo (hsub.trans ball_subset_closedBall)
  obtain ⟨w, X, hbound, hseg⟩ := hg x y q hq0 hqo hqU (m + j)
  refine ⟨_, w, X, fun r₁ r₂ h0 h12 h2r => hbound c r₁ r₂ h0 h12
    ((closedBall_subset_closedBall h2r).trans hsub), fun s hs hsr hbr => ?_⟩
  have hmem : a.pos s ∈ closedBall c r := mem_closedBall_iff_norm.2 hsr.le
  refine hseg s hs (hsub hmem) ?_
  change a.u s = logBranch _ (a.pos s) + _
  rw [hbr, hm _ hmem]; push_cast; ring

/-- **The crossings of one branch are bounded in number.** Almost surely, for every closed disc in the domain
which does not contain the singular point, every branch `j` and every ring inside the disc, there is a bound on
the number of time intervals on which the line crosses the ring outwards with the branch `j` and which pairwise
share no directed arc. -/
theorem strands_are_disc_lines (hT : IGBlueprint.Lib.RingStrands.CrossRing) (hJ : IGBlueprint.Lib.RingStrands.LocalJoin)
    (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z)) :
    let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
    ∀ᵐ g ∂moved.law,
      let a := offGraph moved (.flow k α β) u (θ * chi k) g
      ∀ (c : ℂ) (r : ℝ), 0 < r → r < ‖c‖ → closedBall c r ⊆ points moved.U →
        ∀ (j : ℤ) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ r →
          ∃ N : ℕ, ∀ (n : ℕ) (s t : Fin n → ℝ),
            (∀ i, 0 ≤ s i ∧ s i < t i ∧ ‖a.pos (s i) - c‖ = r₁ ∧ ‖a.pos (t i) - c‖ = r₂ ∧
              (∀ q ∈ Ioo (s i) (t i), r₁ < ‖a.pos q - c‖ ∧ ‖a.pos q - c‖ < r₂) ∧
              ∀ q ∈ Icc (s i) (t i),
                a.u q = logBranch c (a.pos q) + (j : ℂ) * (2 * π * Complex.I)) →
            (∀ i i', i ≠ i' → ∀ p ∈ Ioo (s i) (t i), ∀ q ∈ Ioo (s i') (t i'),
              ¬ Co a.pos a.pos p q) →
            n ≤ N := by
  intro moved
  have h1 := germ_lines hT hJ k α β θ z u hk hα hz b hb hu
  have h2 := (offGraph_moved k α β θ z u hk hα hz b hb hu).2
  filter_upwards [h1, h2] with g hg hline
  intro a c r hr hrc hball j r₁ r₂ h0 h12 h2r
  have hcont : Continuous a.pos := Complex.continuous_exp.comp hline.1.1.1
  obtain ⟨U, w, X, hbound, hseg⟩ := hg c r hr hrc hball j
  obtain ⟨N, hN⟩ := crossings_of_segments (hbound r₁ r₂ h0 h12 h2r) hcont.continuousOn
  refine ⟨N, fun n s t h hns => hN n s t (fun i => ?_) hns⟩
  obtain ⟨hs, hst, h₁, h₂, hmid, hbr⟩ := h i
  refine ⟨hs, hst, h₁, h₂, hmid, fun q hq => ?_⟩
  exact hseg q (lt_of_le_of_lt hs hq.1) (lt_of_lt_of_le (hmid q hq).2 h2r) (hbr q (Ioo_subset_Icc_self hq))

end IGBlueprint.PrintedIV.R4A
