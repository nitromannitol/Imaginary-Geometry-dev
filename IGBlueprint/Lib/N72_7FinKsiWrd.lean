import IGBlueprint.Lib.N72_7FinFkrDefs
import IGBlueprint.Lib.N72_7FinFsiFac

/-!
# Node 72.7, `SideP`: the readings of the word `Wc`

The word has one mark of the critical weight at `0` on the right. In the outward coordinate this is the left line. `val_left`, `val_right`: the data on the two lines.
`wc_big`: the left walk from a tip has a reading at least `avoid k` right of the root and right of the start. `wc_two`: on the rest of the line its reading is `-2`.
`wc_low`: there every smaller angle has a reading above `-2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ksi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (dual_flowing consts outer_value)
open IGBlueprint.Lib.N72_5Fin (bs)
open IGBlueprint.Lib.N72_7Fin.Fkr (Wc)
open IGBlueprint.Lib.N72_7Fin.Fot (far theta_chi)

variable {K : ℝ} {d : Candidate}

theorem crit_gt (hK : 4 < K) : -2 < crit K := by unfold crit; linarith

theorem wc_legal (hK : 4 < K) : (Wc K).legal := ExtMillerWu.legal_right (crit_gt hK)

theorem wc_cum (s : Side) {r : ℝ} (hr : 0 ≤ r) : (Wc K).cum s r = s.select 0 (crit K) := N72_3Fin.Roo.cum_one _ _ hr

theorem wc_changes {t : ℝ} : t ∈ ((Wc K).outerSteps K).changes ↔ t = 0 := by
  constructor
  · intro h
    simp only [Word.outerSteps, Steps.exchangeBanks, Word.wallData, Word.breaks, Wc, Word.one, Side.select, Finset.mem_image, Finset.mem_insert] at h
    have h0 : t = 0 ∨ 0 = t := by simpa using h
    exact h0.elim id Eq.symm
  · rintro rfl
    exact Finset.mem_insert_self _ _

theorem prof_wc (he : d.e = pole) : d.profile K (Wc K) = (Wc K).outerSteps K := by
  unfold Candidate.profile; rw [ite_eq_left he]

theorem bs_changes (he : d.e = pole) {y : ℝ} : y ∈ (bs d K (Wc K)).changes ↔ y + d.x = 0 := by
  show y ∈ ((d.profile K (Wc K)).changes.image fun t => t - d.x) ↔ _
  rw [prof_wc he, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [wc_changes.1 ha]; ring
  · exact fun h => ⟨0, wc_changes.2 rfl, by linarith⟩

theorem val_left (hK : 4 < K) {t : ℝ} (ht : t < 0) : ((Wc K).outerSteps K).value t = dual K / 4 * lam (dual K) := by
  obtain ⟨c1, c2, -⟩ := consts hK
  have hr : t ∈ Side.left.ray := show 0 < (-1 : ℝ) * t by linarith
  have h1 := outer_value (K := K) (wc_legal hK).1 hr fun h => ht.ne (wc_changes.1 h)
  have h2 : Side.left.opp.select (0 : ℝ) (crit K) = K / 2 - 4 := by simp [Side.opp, Side.select, crit]
  rw [wc_cum _ (inv_nonneg.2 (abs_nonneg t)), c1, c2, h2] at h1
  have e : dual K * K = 16 := by unfold dual; field_simp
  simp only [Side.sign] at h1
  linear_combination -h1 - lam (dual K) / 8 * e

theorem val_right (hK : 4 < K) {t : ℝ} (ht : 0 < t) : ((Wc K).outerSteps K).value t = (3 * dual K / 4 - 2) * lam (dual K) := by
  obtain ⟨c1, c2, -⟩ := consts hK
  have hr : t ∈ Side.right.ray := show 0 < (1 : ℝ) * t by linarith
  have h1 := outer_value (K := K) (wc_legal hK).1 hr fun h => ht.ne' (wc_changes.1 h)
  have h2 : Side.right.opp.select (0 : ℝ) (crit K) = 0 := by simp [Side.opp, Side.select]
  rw [wc_cum _ (inv_nonneg.2 (abs_nonneg t)), c1, c2, h2] at h1
  simp only [Side.sign] at h1
  linear_combination h1

theorem read_eq (he : d.e = pole) (θ : ℝ) (s : Side) (y : ℝ) : (bs d K (Wc K)).reading (dual K) θ s y =
    -1 + s.sign * (((Wc K).outerSteps K).value (y + d.x) + θ * chi (dual K)) / lam (dual K) := by
  show -1 + s.sign * ((d.profile K (Wc K)).value (y + d.x) + _) / _ = _
  rw [prof_wc he]

/-- **On the line of its side beyond the root and the start the left walk has the reading `-2`.** -/
theorem wc_two (hK : 4 < K) (he : d.e = pole) {y : ℝ} (hy : y + d.x < 0) : (bs d K (Wc K)).reading (dual K) Side.left.θ .left y = -2 := by
  obtain ⟨-, -, c3⟩ := consts hK
  rw [read_eq he, val_left hK hy, theta_chi hK]
  simp only [Side.sign]
  field_simp; ring

/-- **A smaller angle has a larger reading there.** -/
theorem wc_low (hK : 4 < K) (he : d.e = pole) {θ : ℝ} (hθ : θ < π / 2) {y : ℝ} (hy : y + d.x < 0) : -2 < (bs d K (Wc K)).reading (dual K) θ .left y := by
  obtain ⟨-, c2, c3⟩ := consts hK
  have hk := dual_flowing hK
  have hχ : 0 < chi (dual K) := by
    have h1 : 0 < π * chi (dual K) := by rw [c2]; exact mul_pos (by linarith [hk.2]) c3
    exact pos_of_mul_pos_right h1 Real.pi_pos.le
  have h2 : θ * chi (dual K) < (1 - dual K / 4) * lam (dual K) := by
    have h3 := mul_lt_mul_of_pos_right hθ hχ
    linear_combination h3 + (1 / 2) * c2
  rw [read_eq he, val_left hK hy]
  simp only [Side.sign]
  have h4 : (dual K / 4 * lam (dual K) + θ * chi (dual K)) / lam (dual K) < 1 := by
    rw [div_lt_one c3]; linarith
  have h5 : (-1 : ℝ) * (dual K / 4 * lam (dual K) + θ * chi (dual K)) / lam (dual K) = -((dual K / 4 * lam (dual K) + θ * chi (dual K)) / lam (dual K)) := by ring
  rw [h5]; linarith

/-- The right walk misses the line between the start and the root. -/
theorem wc_rgt (hK : 4 < K) (he : d.e = pole) {y : ℝ} (hy : y + d.x < 0) : (bs d K (Wc K)).reading (dual K) Side.right.θ .right y = avoid (dual K) := by
  obtain ⟨-, -, c3⟩ := consts hK
  rw [read_eq he, val_left hK hy, theta_chi hK]
  unfold avoid
  simp only [Side.sign]
  field_simp; ring

/-- **Right of the root or right of the start the left walk has a large reading.** -/
theorem wc_big (hK : 4 < K) (he : d.e = pole) (hd : d.valid K (Wc K)) : Fot.Mis.Big (dual K) (bs d K (Wc K)) Side.left.θ (far d .left) := by
  intro s' y hy hyJ hyc
  obtain ⟨-, -, c3⟩ := consts hK
  have hk := dual_flowing hK
  have hx0 : y + d.x ≠ 0 := fun h => hyc ((bs_changes he).2 h)
  have hyJ' : 0 < y + d.x ∨ 0 < y := by
    have h : (-1 : ℝ) * (y + d.x) < 0 ∨ (-1 : ℝ) * y < 0 := hyJ
    exact h.imp (fun h => by linarith) fun h => by linarith
  rw [read_eq he, theta_chi hK]
  unfold avoid
  have key : ∀ v r : ℝ, s'.sign * (v + -Side.left.sign * ((1 - dual K / 4) * lam (dual K))) = r * lam (dual K) → dual K / 2 - 2 ≤ -1 + r →
      dual K / 2 - 2 ≤ -1 + s'.sign * (v + -Side.left.sign * ((1 - dual K / 4) * lam (dual K))) / lam (dual K) := fun v r h1 h2 => by
    rw [h1, mul_div_assoc, div_self c3.ne', mul_one]; exact h2
  cases s' with
  | right =>
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [val_left hK h]
      exact key _ 1 (by simp only [Side.sign]; ring) (by linarith [hk.2])
    · rw [val_right hK h]
      exact key _ (dual K / 2 - 1) (by simp only [Side.sign]; ring) (by linarith)
  | left =>
    have hy0 : y < 0 := by have : 0 < (-1 : ℝ) * y := hy; linarith
    have h : 0 < y + d.x := hyJ'.resolve_right (by linarith)
    rw [val_right hK h]
    refine key _ (1 - dual K / 2) (by simp only [Side.sign]; ring) ?_
    have hc := hd.2.2.2
    rw [prof_wc he] at hc
    rcases hc with h0 | ⟨s₃, h3, h4⟩
    · linarith
    have h3' : 0 < s₃.sign * d.x := h3
    cases s₃ with
    | left => simp only [Side.sign] at h3'; linarith
    | right =>
      have h5 := h4 (y + d.x) ⟨h, by rw [abs_of_pos (by linarith)]; linarith⟩ (fun h6 => by
        rw [wc_changes] at h6; simp only [Side.sign] at h6; linarith)
      have e4 : Side.right.sign * (y + d.x) = y + d.x := by simp [Side.sign]
      have e5 : -Side.right.sign * π / 2 = Side.right.θ := rfl
      unfold Steps.reading at h5
      rw [e4, e5, theta_chi hK, val_right hK h] at h5
      have e6 : Side.right.sign * ((3 * dual K / 4 - 2) * lam (dual K) + -Side.right.sign * ((1 - dual K / 4) * lam (dual K))) = (dual K - 3) * lam (dual K) := by
        simp only [Side.sign]; ring
      rw [e6, mul_div_assoc, div_self c3.ne', mul_one] at h5
      linarith

end IGBlueprint.Lib.N72_7Fin.Ksi
