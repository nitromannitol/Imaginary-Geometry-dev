import IGBlueprint.Lib.N63_1FinDat
import IGBlueprint.Lib.N33_1FinBd
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N19_1CorArc

/-!
# Node 63.1: the boundary data of the two arcs

`b = outS K (wd K e)` is the data of the outward field. Before the switch of the side `s` its value is `-s.sign λ`, beyond the switch it is
`-s.sign λ (crit K + 1)` (`val_old`, `val_new`). The walk of the side `s` cannot start at `0`, and it can start at the switch.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid outS_pos outS_neg heights_left heights_right)
open IGBlueprint.Lib.N17_1Fin (lam_pos chi_crit crit_gt crit_lt dual_pos')
open InteractingSLE (sleLambda)

variable {K : ℝ} {e : Side → ℝ}

theorem wd_ordered (he : Dep e) : (wd K e).ordered := by
  have h1 := he.left
  have h2 := he.right
  have hs : Subsingleton (Fin [(e .left, crit K)].length) := inferInstanceAs (Subsingleton (Fin 1))
  have hs' : Subsingleton (Fin [(e .right, crit K)].length) := inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · exact (congrArg (wd K e).xL (hs.elim i j)).ge
  · rw [hs.elim i ⟨0, by simp⟩]; exact h1
  · exact (congrArg (wd K e).xR (hs'.elim i j)).le
  · rw [hs'.elim i ⟨0, by simp⟩]; exact h2

theorem cum_one {x ρ r : ℝ} : (∑ i : Fin [(x, ρ)].length, if |([(x, ρ)].get i).1| ≤ r then ([(x, ρ)].get i).2 else 0) =
    if |x| ≤ r then ρ else 0 := by simp

theorem cum_left {r : ℝ} (he : Dep e) : (wd K e).cum .left r = if -e .left ≤ r then crit K else 0 := by
  have h : (wd K e).cum .left r = if |e .left| ≤ r then crit K else 0 := cum_one
  rw [h, abs_of_nonpos he.left]

theorem cum_right {r : ℝ} (he : Dep e) : (wd K e).cum .right r = if e .right ≤ r then crit K else 0 := by
  have h : (wd K e).cum .right r = if |e .right| ≤ r then crit K else 0 := cum_one
  rw [h, abs_of_nonneg he.right]

theorem pos_eq (s : Side) : pos e s = -(e s.opp)⁻¹ := by
  unfold pos ft
  by_cases h : e s.opp = 0
  · rw [h, inv_zero, neg_zero, show realPt 0 = pt 0 from N7_3Fin.realPt_zero, N7_1C.exchange_zero]; rfl
  · rw [N9_4Fin.exch_real h]; rfl

theorem ft_pole (s : Side) : ft e s = pole ↔ e s.opp = 0 := by
  unfold ft
  by_cases h : e s.opp = 0
  · rw [h, show realPt 0 = pt 0 from N7_3Fin.realPt_zero, N7_1C.exchange_zero]; simp
  · rw [N9_4Fin.exch_real h]
    exact ⟨fun h1 => absurd h1 (OnePoint.coe_ne_infty _), fun h1 => absurd h1 h⟩

theorem ft_eq {s : Side} (h : ft e s ≠ pole) : ft e s = realPt (pos e s) := by
  have h1 : e s.opp ≠ 0 := fun h1 => h ((ft_pole s).2 h1)
  rw [pos_eq]; exact N9_4Fin.exch_real h1

/-- The switch is on its side. -/
theorem pos_ray (he : Dep e) {s : Side} (h : ft e s ≠ pole) : 0 < s.sign * pos e s := by
  have h1 : e s.opp ≠ 0 := fun h1 => h ((ft_pole s).2 h1)
  rw [pos_eq]
  cases s
  · have : 0 < e .right := lt_of_le_of_ne he.right (Ne.symm h1)
    show 0 < (-1 : ℝ) * -(e .right)⁻¹
    have := inv_pos.2 this; linarith
  · have : e .left < 0 := lt_of_le_of_ne he.left h1
    show 0 < (1 : ℝ) * -(e .left)⁻¹
    have := inv_lt_zero.2 this; linarith

/-- One of the two switches exists. -/
theorem some_active (he : Dep e) : ∃ s, ft e s ≠ pole := by
  by_contra h
  push Not at h
  have h1 := (ft_pole (e := e) .left).1 (h .left)
  have h2 := (ft_pole (e := e) .right).1 (h .right)
  have h3 := he.lt
  have h1' : e .right = 0 := h1
  have h2' : e .left = 0 := h2
  rw [h1', h2'] at h3; exact lt_irrefl _ h3

theorem marks_wd {x : ℝ} : x ∈ (wd K e).marks ↔ x = 0 ∨ x = e .left ∨ x = e .right := by
  rw [N7_1H.mem_marks]
  simp [wd, eq_comm]

/-- **The data before the switch.** -/
theorem val_old (hK : narrow K) (he : Dep e) {s : Side} {y : ℝ} (hy : 0 < s.sign * y)
    (h : ft e s ≠ pole → s.sign * y < s.sign * pos e s) : (outS K (wd K e)).value y = -(s.sign * sleLambda K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hχ := chi_crit hK0
  have hA := fun h1 : e s.opp ≠ 0 => h fun h2 => h1 ((ft_pole s).1 h2)
  simp only [pos_eq] at hA
  cases s
  · have hy' : y < 0 := by have : 0 < (-1 : ℝ) * y := hy; linarith
    have h0 : 0 < -y⁻¹ := by have := inv_lt_zero.2 hy'; linarith
    have h1 : e .right ≤ -y⁻¹ := by
      rcases he.right.eq_or_lt with h2 | h2
      · rw [← h2]; exact h0.le
      · have h3 : (-1 : ℝ) * y < (-1 : ℝ) * -(e .right)⁻¹ := hA h2.ne'
        have h4 : -y ≤ (e .right)⁻¹ := by linarith
        have h5 := inv_anti₀ (by linarith : 0 < -y) h4
        rw [inv_inv, inv_neg] at h5; exact h5
    rw [outS_neg hy', heights_right (wd_ordered he) h0.le, cum_right he, ite_eq_left h1, hχ]
    show _ = -((-1 : ℝ) * _); ring
  · have hy' : 0 < y := by have : 0 < (1 : ℝ) * y := hy; linarith
    have h0 : 0 < y⁻¹ := inv_pos.2 hy'
    have h1 : -e .left ≤ y⁻¹ ∧ -y⁻¹ ≠ e .left := by
      rcases he.left.eq_or_lt with h2 | h2
      · rw [h2]; exact ⟨by linarith, by linarith⟩
      · have h3 : (1 : ℝ) * y < (1 : ℝ) * -(e .left)⁻¹ := hA h2.ne
        have h4 : y < (-e .left)⁻¹ := by rw [inv_neg]; linarith
        have h5 := inv_strictAnti₀ hy' h4
        rw [inv_inv] at h5
        exact ⟨h5.le, by linarith⟩
    have hm : -y⁻¹ ∉ (wd K e).marks := by
      rw [marks_wd]; rintro (h2 | h2 | h2)
      · linarith
      · exact h1.2 h2
      · have := he.right; linarith
    rw [outS_pos hy', heights_left (wd_ordered he) (by linarith) hm, cum_left he, ite_eq_left (by linarith [h1.1]), hχ]
    show _ = -((1 : ℝ) * _); ring

/-- **The data beyond the switch.** -/
theorem val_new (hK : narrow K) (he : Dep e) {s : Side} {y : ℝ} (hs : ft e s ≠ pole) (h : s.sign * pos e s < s.sign * y) :
    (outS K (wd K e)).value y = -(s.sign * (sleLambda K * (crit K + 1))) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hχ := chi_crit hK0
  have h0 := pos_ray he hs
  rw [pos_eq] at h h0
  cases s
  · have h3 : (-1 : ℝ) * -(e .right)⁻¹ < (-1 : ℝ) * y := h
    have h2 : 0 < (-1 : ℝ) * -(e .right)⁻¹ := h0
    have hy' : y < 0 := by linarith
    have h1 : -y⁻¹ < e .right := by
      have h5 := inv_strictAnti₀ (by linarith : 0 < (e .right)⁻¹) (by linarith : (e .right)⁻¹ < -y)
      rwa [inv_inv, inv_neg] at h5
    rw [outS_neg hy', heights_right (wd_ordered he) (by have := inv_lt_zero.2 hy'; linarith), cum_right he,
      ite_eq_right (not_le.2 h1), hχ]
    show _ = -((-1 : ℝ) * _); ring
  · have h3 : (1 : ℝ) * -(e .left)⁻¹ < (1 : ℝ) * y := h
    have h2 : 0 < (1 : ℝ) * -(e .left)⁻¹ := h0
    have hy' : 0 < y := by linarith
    have hl : e .left < 0 := inv_lt_zero.1 (by linarith)
    have h1 : y⁻¹ < -e .left := by
      have h5 := inv_strictAnti₀ (by linarith : 0 < -(e .left)⁻¹) (by linarith : -(e .left)⁻¹ < y)
      rwa [← inv_neg, inv_inv] at h5
    have h0' := inv_pos.2 hy'
    have hm : -y⁻¹ ∉ (wd K e).marks := by
      rw [marks_wd]; rintro (h2 | h2 | h2)
      · linarith
      · linarith
      · have := he.right; linarith
    rw [outS_pos hy', heights_left (wd_ordered he) (by linarith) hm, cum_left he, ite_eq_right (by linarith), hχ]
    show _ = -((1 : ℝ) * _); ring

end IGBlueprint.Lib.N63_1Fin
