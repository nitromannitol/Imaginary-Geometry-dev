import IGBlueprint.Lib.GapEst
import IGBlueprint.Lib.N21_3

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

/-! # Node 21.3: a strongly decreasing regularization of the passive drift

The passive separator equation `X = x + w + ∫ cot(X/2)` (IG.tex 9300-9311) is solved for an
arbitrary continuous driver `w` after replacing `cot(·/2)` by `sDrift ε L`: equal to `cot(·/2)` on
`[ε, 2π-ε]`, continued with slope `-1/2` up to `[-L, 2π+L]` and constant beyond. It is bounded,
Lipschitz and antitone, and `y ↦ sDrift ε L y + y/2` is antitone on `[-L, 2π+L]`. Two solutions with
the same driver therefore contract at rate `1/2` while they stay in that box. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint.Lib.GapPath

/-- Clamp to `[-L, 2π + L]`. -/
def clampL (L y : ℝ) : ℝ := max (-L) (min y (2 * π + L))

/-- The dead zone `y - clampE ε y`. -/
def dz (ε y : ℝ) : ℝ := y - clampE ε y

/-- The regularized passive drift. -/
def sDrift (ε L y : ℝ) : ℝ := Real.cot (clampE ε y / 2) - dz ε (clampL L y) / 2

variable {ε L : ℝ}

theorem clampL_of_mem {y : ℝ} (hy : y ∈ Icc (-L) (2 * π + L)) : clampL L y = y := by
  unfold clampL; rw [min_eq_left hy.2, max_eq_right hy.1]

theorem monotone_clampL (L : ℝ) : Monotone (clampL L) := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

theorem lipschitzWith_clampL (L : ℝ) : LipschitzWith 1 (clampL L) :=
  LipschitzWith.const_max (LipschitzWith.min_const LipschitzWith.id _) _

theorem monotone_dz (ε : ℝ) : Monotone (dz ε) := by
  intro y z h
  have h1 := (lipschitzWith_clampE ε).dist_le_mul z y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
  have h2 := monotone_clampE ε h
  unfold dz
  have : clampE ε z - clampE ε y ≤ z - y := by
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1; exact h1
  linarith

theorem abs_dz_sub_le (ε y z : ℝ) : |dz ε y - dz ε z| ≤ 2 * |y - z| := by
  have h1 := (lipschitzWith_clampE ε).dist_le_mul y z
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
  unfold dz
  calc |y - clampE ε y - (z - clampE ε z)| = |(y - z) - (clampE ε y - clampE ε z)| := by ring_nf
    _ ≤ |y - z| + |clampE ε y - clampE ε z| := abs_sub _ _
    _ ≤ 2 * |y - z| := by linarith

theorem dz_of_mem {y : ℝ} (hy : y ∈ Icc ε (2 * π - ε)) : dz ε y = 0 := by
  unfold dz; rw [clampE_of_mem hy]; ring

theorem sDrift_of_mem (hL : 0 ≤ L) (hε : 0 < ε) {y : ℝ} (hy : y ∈ Icc ε (2 * π - ε)) :
    sDrift ε L y = Real.cot (y / 2) := by
  have hb : y ∈ Icc (-L) (2 * π + L) := ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  unfold sDrift; rw [clampL_of_mem hb, dz_of_mem hy, clampE_of_mem hy]; ring

theorem antitone_sDrift (hε : 0 < ε) (hεπ : ε ≤ π) : Antitone (sDrift ε L) := by
  have h1 : Antitone (gDrift 1 0 ε) := antitone_gDrift zero_le_one hε hεπ
  have h2 : Monotone fun y => dz ε (clampL L y) := (monotone_dz ε).comp (monotone_clampL L)
  intro y z h
  have a1 := h1 h
  have a2 := h2 h
  simp only [gDrift, one_mul, sub_zero] at a1
  unfold sDrift
  linarith

theorem lipschitzWith_sDrift (hε : 0 < ε) (hεπ : ε < π) :
    ∃ K, LipschitzWith K (sDrift ε L) := by
  obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K (gDrift 1 0 ε) :=
    ⟨_, lipschitzWith_gDrift (a := 1) (m := 0) zero_le_one hε hεπ⟩
  refine ⟨K + 1, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  have h1 := hK.dist_le_mul y z
  have h2 := (lipschitzWith_clampL L).dist_le_mul y z
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, gDrift, sub_zero] at h1 h2
  have h3 := abs_dz_sub_le ε (clampL L y) (clampL L z)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_add, NNReal.coe_one]
  unfold sDrift
  calc |Real.cot (clampE ε y / 2) - dz ε (clampL L y) / 2 -
        (Real.cot (clampE ε z / 2) - dz ε (clampL L z) / 2)|
      = |(Real.cot (clampE ε y / 2) - Real.cot (clampE ε z / 2)) -
          (dz ε (clampL L y) - dz ε (clampL L z)) / 2| := by ring_nf
    _ ≤ |Real.cot (clampE ε y / 2) - Real.cot (clampE ε z / 2)| +
          |(dz ε (clampL L y) - dz ε (clampL L z)) / 2| := abs_sub _ _
    _ ≤ (K + 1) * |y - z| := by
        rw [abs_div, abs_two]
        have : |dz ε (clampL L y) - dz ε (clampL L z)| / 2 ≤ |y - z| := by linarith
        nlinarith

theorem abs_sDrift_le (hL : 0 ≤ L) (hε : 0 < ε) (hεπ : ε < π) (y : ℝ) :
    |sDrift ε L y| ≤ Real.cot (ε / 2) + (L + π) := by
  have h1 := abs_cot_half_le_of_mem hε hεπ (clampE_mem hεπ.le y)
  have hq := (le_max_left (-L) (min y (2 * π + L)))
  have hq2 : clampL L y ≤ 2 * π + L := max_le (by linarith [Real.pi_pos]) (min_le_right _ _)
  have hc := clampE_mem hεπ.le (clampL L y)
  have hd : |dz ε (clampL L y)| ≤ 2 * (L + π) := by
    unfold dz; rw [abs_le]; constructor
    · have : -L ≤ clampL L y := hq
      linarith [hc.2]
    · linarith [hc.1]
  unfold sDrift
  calc |Real.cot (clampE ε y / 2) - dz ε (clampL L y) / 2|
      ≤ |Real.cot (clampE ε y / 2)| + |dz ε (clampL L y) / 2| := abs_sub _ _
    _ ≤ Real.cot (ε / 2) + (L + π) := by
      rw [abs_div, abs_two]; linarith

theorem admissible_sDrift (hL : 0 ≤ L) (hε : 0 < ε) (hεπ : ε < π) : Admissible (sDrift ε L) :=
  ⟨lipschitzWith_sDrift hε hεπ, ⟨_, abs_sDrift_le hL hε hεπ⟩⟩

theorem continuous_sDrift (hε : 0 < ε) (hεπ : ε < π) : Continuous (sDrift ε L) := by
  obtain ⟨K, hK⟩ := lipschitzWith_sDrift (L := L) hε hεπ
  exact hK.continuous

/-- `cot(x/2) + x/2` is antitone on `(0, 2π)`. -/
theorem cot_half_add_le {x y : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (hy : y ∈ Ioo 0 (2 * π)) (h : x ≤ y) :
    Real.cot (y / 2) + y / 2 ≤ Real.cot (x / 2) + x / 2 := by
  exact GapContraction.antitoneOn_cot_half hx hy h

/-- Strong monotonicity in the box `[-L, 2π+L]`. -/
theorem sDrift_strong (hε : 0 < ε) (hεπ : ε < π) {y z : ℝ} (hy : y ∈ Icc (-L) (2 * π + L))
    (hz : z ∈ Icc (-L) (2 * π + L)) :
    (sDrift ε L y - sDrift ε L z) * (y - z) ≤ -(1 / 2) * (y - z) ^ 2 := by
  have key : ∀ a b : ℝ, a ∈ Icc (-L) (2 * π + L) → b ∈ Icc (-L) (2 * π + L) → a ≤ b →
      sDrift ε L b + b / 2 ≤ sDrift ε L a + a / 2 := by
    intro a b ha hb hab
    have hm : ∀ c, clampE ε c ∈ Ioo (0 : ℝ) (2 * π) := fun c =>
      ⟨hε.trans_le (clampE_mem hεπ.le c).1, by linarith [(clampE_mem hεπ.le c).2]⟩
    have := cot_half_add_le (hm a) (hm b) (monotone_clampE ε hab)
    unfold sDrift dz
    rw [clampL_of_mem ha, clampL_of_mem hb]
    linarith
  rcases le_total y z with h | h
  · have := key y z hy hz h
    nlinarith
  · have := key z y hz hy h
    nlinarith

/-- Domination by the cotangent. -/
theorem abs_sDrift_sub_le (hL : 0 ≤ L) (hε : 0 < ε) (hεπ : ε < π) {x : ℝ}
    (hx : x ∈ Ioo 0 (2 * π)) :
    |sDrift ε L x - Real.cot (x / 2)| ≤ 2 * |Real.cot (x / 2)| + 2 * π := by
  have hb : x ∈ Icc (-L) (2 * π + L) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc : |Real.cot (clampE ε x / 2)| ≤ |Real.cot (x / 2)| := by
    by_cases hm : x ∈ Icc ε (2 * π - ε)
    · rw [clampE_of_mem hm]
    · have h1 := abs_cot_half_le_of_mem hε hεπ (clampE_mem hεπ.le x)
      refine h1.trans ?_
      have hεm : ε ∈ Ioo (0 : ℝ) (2 * π) := ⟨hε, by linarith⟩
      have hεm' : 2 * π - ε ∈ Ioo (0 : ℝ) (2 * π) := ⟨by linarith, by linarith⟩
      rcases not_and_or.1 hm with h | h
      · push_neg at h
        have := antitoneOn_cot_half' hx hεm h.le
        simp only at this
        have hpos : 0 < Real.cot (ε / 2) := by
          rw [Real.cot_eq_cos_div_sin]
          exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
            (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
        rw [abs_of_pos (hpos.trans_le this)]; exact this
      · push_neg at h
        have := antitoneOn_cot_half' hεm' hx h.le
        simp only at this
        rw [cot_half_two_pi_sub] at this
        rw [abs_le] at *
        exact le_abs.2 (Or.inr (by linarith))
  have hd : |dz ε (clampL L x)| ≤ 2 * π := by
    rw [clampL_of_mem hb]
    have := clampE_mem hεπ.le x
    unfold dz; rw [abs_le]; constructor <;> linarith [hx.1, hx.2, this.1, this.2]
  unfold sDrift
  calc |Real.cot (clampE ε x / 2) - dz ε (clampL L x) / 2 - Real.cot (x / 2)|
      ≤ |Real.cot (clampE ε x / 2)| + |dz ε (clampL L x) / 2| + |Real.cot (x / 2)| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ 2 * |Real.cot (x / 2)| + 2 * π := by
        rw [abs_div, abs_two]; linarith [Real.pi_pos]

end IGBlueprint.Lib.N21_3
