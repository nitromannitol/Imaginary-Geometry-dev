import IGBlueprint.Lib.N35_2FinCls
import IGBlueprint.Lib.N35_2FinIto
import IGBlueprint.Lib.N35_2FinDecay

/-!
# Node 35.2: a small last gap rarely grows before it vanishes

For a word of the class with total weight below the collision threshold, the last gap started at
`s` reaches the level `y₀` before it vanishes with probability at most
`(Y₀^β + C D₀^β)/(δ y₀)^β`, where `Y₀` and `D₀` are at most a constant times `s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The projected gap `Y`. -/
def Yg (a : CircleWord) (m : a.Idx) (r : Radial) (t : ℝ≥0) : ℝ :=
  r.gap a m t + ∑ j, a.ρ j / 2 * (r.gap a m t - r.gap a j t)

/-- Half the sum of the absolute weights. -/
def Rw (a : CircleWord) : ℝ := (∑ j, |a.ρ j|) / 2

theorem Rw_nonneg (a : CircleWord) : 0 ≤ Rw a :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_two

section Path

variable {a : CircleWord} {ε q μ : ℝ} {r : Radial}

/-- The projected gap is at least a multiple of the last gap. -/
theorem Yg_ge {t : ℝ≥0} (h : Cls a ε (r.atCut a t)) {m : a.Idx} (hm : ∀ i, i ≤ m) :
    ε / 2 * r.gap a m t ≤ Yg a m r t := by
  have hg : ∀ j, (r.atCut a t).gap (N21_1Pair.cutLabel r a t j) = r.gap a j t := fun j => by simp
  have h0 : ∀ j, 0 ≤ r.gap a j t := fun j => by rw [← hg]; exact (h.ord.2 _).1
  have hm' : ∀ j, r.gap a j t ≤ r.gap a m t := fun j => by
    rw [← hg, ← hg]; exact h.ord.1 (show N21_1Pair.cutLabel r a t j ≤ _ from hm j)
  have := layer (θ := -2 + ε) (ρ := a.ρ) (Δ := fun j => r.gap a m t - r.gap a j t) (h0 m)
    (fun j => ⟨by linarith [hm' j], by linarith [h0 j]⟩) fun u => by
      have := h.low (r.gap a m t - u)
      rw [← Equiv.sum_comp (N21_1Pair.cutLabel r a t)] at this
      simp only [N21_1Pair.cutLabel_gap, N21_1Pair.cutLabel_ρ] at this
      refine this.trans_eq (Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl)
      exact ⟨fun h => by linarith, fun h => by linarith⟩
  have e : ∑ j, a.ρ j / 2 * (r.gap a m t - r.gap a j t) =
      (∑ j, a.ρ j * (r.gap a m t - r.gap a j t)) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  unfold Yg
  rw [e]
  linarith

variable {B : Angle}

/-- The projected gap differs from the last gap by at most a multiple of the largest distance. -/
theorem abs_Yg_sub_le (h : Run a q μ r B) {m i₀ : a.Idx} (hm : ∀ i, i ≤ m) (hi : ∀ i, i₀ ≤ i)
    (t : ℝ≥0) : |Yg a m r t - r.gap a m t| ≤ Rw a * (r.gap a m t - r.gap a i₀ t) := by
  unfold Yg Rw
  rw [add_sub_cancel_left, Finset.sum_div, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 := h.mono i₀ j t (hi j)
  have h2 := h.mono j m t (hm j)
  rw [abs_mul, abs_div, abs_two, abs_of_nonneg (show 0 ≤ r.gap a m t - r.gap a j t by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The equation of the projected gap.** -/
theorem Yg_eq (h : Run a q μ r B) (m : a.Idx) (t : ℝ≥0) : Yg a m r t =
    Yg a m r 0 - Real.sqrt q * B t - q * μ * t + (a.total + 2) / 2 * cotInt (r.gap a m) t := by
  have h1 := h.top_eq m t
  have h2 : Run.err a r m t = ∑ j, a.ρ j / 2 * (r.gap a m 0 - r.gap a j 0) -
      ∑ j, a.ρ j / 2 * (r.gap a m t - r.gap a j t) := by
    unfold Run.err
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold Yg
  linarith

/-- The drift, with the gap cut to `[η, y₀]`. -/
def fd (q μ a₀ η y₀ x : ℝ) : ℝ := -(q * μ) + a₀ * Real.cot (max η (min x y₀) / 2)

theorem fd_eq {a₀ η y₀ x : ℝ} (hx : x ∈ Icc η y₀) :
    fd q μ a₀ η y₀ x = -(q * μ) + a₀ * Real.cot (x / 2) := by
  unfold fd; rw [min_eq_left hx.2, max_eq_right hx.1]

theorem clip_mem {η y₀ : ℝ} (h : η ≤ y₀) (x : ℝ) : max η (min x y₀) ∈ Icc η y₀ :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem continuous_fd {a₀ η y₀ : ℝ} (hη : 0 < η) (h : η ≤ y₀) (hy₀ : y₀ ≤ π) :
    Continuous (fd q μ a₀ η y₀) := by
  have : (fun x => Real.cot (max η (min x y₀) / 2)) = fun x =>
      Real.cos (max η (min x y₀) / 2) / Real.sin (max η (min x y₀) / 2) :=
    funext fun x => Real.cot_eq_cos_div_sin _
  unfold fd
  refine continuous_const.add (continuous_const.mul ?_)
  rw [this]
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have := clip_mem h x
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [this.1])
    (by linarith [this.2, Real.pi_pos])).ne'

theorem abs_fd_le {a₀ η y₀ : ℝ} (ha₀ : 0 ≤ a₀) (hη : 0 < η) (h : η ≤ y₀) (hy₀ : y₀ ≤ π) (x : ℝ) :
    |fd q μ a₀ η y₀ x| ≤ |q * μ| + a₀ * (2 / η) := by
  have hx := clip_mem h x
  have hx0 := hη.trans_le hx.1
  unfold fd
  refine (abs_add_le _ _).trans (add_le_add (abs_neg _).le ?_)
  rw [abs_of_nonneg (mul_nonneg ha₀ (cot_nonneg hx0 (hx.2.trans hy₀)))]
  refine mul_le_mul_of_nonneg_left ((cot_le_inv hx0 (hx.2.trans hy₀)).trans ?_) ha₀
  exact div_le_div_of_nonneg_left (by norm_num) hη hx.1

/-- While the last gap stays in `[η, y₀]`, the Ito process is the projected gap. -/
theorem Yp_eq_Yg {Ω : Type*} {S N : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : Run a q μ r (N · ω)) {m : a.Idx}
    (hS : ∀ t, S t ω = r.gap a m t) {η y₀ : ℝ} {t : ℝ≥0} (ht : ∀ u ≤ t, S u ω ∈ Icc η y₀) :
    Yp (fd q μ ((a.total + 2) / 2) η y₀) S N (Yg a m r 0) (-Real.sqrt q) t ω = Yg a m r t := by
  rw [Yg_eq h m t]
  unfold Yp dr
  have e : ∫ u in (0 : ℝ)..t, fd q μ ((a.total + 2) / 2) η y₀ (S u.toNNReal ω) =
      ∫ u in (0 : ℝ)..t, (-(q * μ) + (a.total + 2) / 2 * Real.cot (r.gap a m u.toNNReal / 2)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    show fd _ _ _ _ _ _ = _
    rw [fd_eq (ht _ (Real.toNNReal_le_iff_le_coe.2 hu.2)), hS]
  rw [e, intervalIntegral.integral_add intervalIntegrable_const
    ((GapContraction.intervalIntegrable_cot (h.cont m) (h.nc m t)).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  unfold cotInt
  ring

end Path

end IGBlueprint.Lib.N35_2Fin
