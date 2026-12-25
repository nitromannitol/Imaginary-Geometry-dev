import MoT.S06O3A
import MoT.S06O2H

/-!
# O3, part B: the good fields of the numbered statement; translations keep them; size of the coefficients
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S06O3

open Anc6
open S06O2 (bandSup)

theorem modeSize_eq (H : Fld quantumStrip) (j : ℤ) : modeSize H j =
    bandSup (mode 0 H) j + ∑' n : ℕ, bandSup (mode (n + 1) H) j / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 := rfl

/-- The coefficients grow at most like `n²`, with a constant polynomial in the position. -/
def Coef (H : Fld quantumStrip) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ) (u : ℝ), |mode (n + 1) H u| ≤ C * (2 + |u|) ^ 3 * ((n : ℝ) + 1) ^ 2

theorem coef_of_growth {H : Fld quantumStrip}
    (h : ∃ C₀ : ℝ, ∀ j : ℤ, modeSize H j ≤ ENNReal.ofReal (C₀ * (1 + |(j : ℝ)|) ^ 3)) : ∃ C, Coef H C := by
  obtain ⟨C₀, h⟩ := h
  refine ⟨max C₀ 0, le_max_right _ _, fun n u => ?_⟩
  set j := ⌊u⌋
  have hu : u ∈ Icc (j : ℝ) (j + 1) := ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩
  set D : ℝ≥0∞ := ENNReal.ofReal (max C₀ 0 * (1 + |(j : ℝ)|) ^ 3)
  have h0 : modeSize H j ≤ D := (h j).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  rw [modeSize_eq] at h0
  have h1 : bandSup (mode (n + 1) H) j / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 ≤ D :=
    ((ENNReal.le_tsum (f := fun n : ℕ => bandSup (mode (n + 1) H) j / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2) n).trans
      le_add_self).trans h0
  have hne : ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 ≠ 0 := by positivity
  have hnt : ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have h2 : ‖mode (n + 1) H u‖ₑ ≤ D * ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 :=
    (le_iSup₂ (f := fun x (_ : x ∈ Icc (j : ℝ) (j + 1)) => ‖mode (n + 1) H x‖ₑ) u hu).trans
      ((ENNReal.div_le_iff hne hnt).1 h1)
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnt) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, toReal_enorm, Real.norm_eq_abs,
    ENNReal.toReal_ofReal (by positivity)] at h4
  have h7 : |(j : ℝ)| ≤ 1 + |u| := by
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2, neg_abs_le u, le_abs_self u]
  calc _ ≤ _ := h4
    _ ≤ max C₀ 0 * (2 + |u|) ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 2 := by gcongr ?_ * ?_ ^ 3 * _; linarith
    _ = _ := by push_cast; ring

theorem decay_eq_re {H : Fld quantumStrip} {C : ℝ} (hC : Coef H C) (u : ℝ) :
    EqOn (decay H u) (fun z => (S06O2.holExt (fun n => mode n H u) u z).re) {z | u < z.re} := fun z hz =>
  (S06O2.holExt_re (a := fun n => mode n H u) (B := C * (2 + |u|) ^ 3)
    (mul_nonneg hC.1 (by positivity)) (fun n => hC.2 n u) hz).symm

/-- Existence of the coefficients and the growth bound imply the other two clauses of `GoodModes`. -/
theorem goodModes_of {H : Fld quantumStrip} (h1 : ∀ n, ∃ a, IsMode n H a)
    (h2 : ∃ C₀ : ℝ, ∀ j : ℤ, modeSize H j ≤ ENNReal.ofReal (C₀ * (1 + |(j : ℝ)|) ^ 3)) : GoodModes H := by
  obtain ⟨C, hC⟩ := coef_of_growth h2
  have hB : ∀ u : ℝ, 0 ≤ C * (2 + |u|) ^ 3 := fun u => mul_nonneg hC.1 (by positivity)
  have hU : ∀ u : ℝ, IsOpen {w : ℂ | u < w.re} := fun u => isOpen_lt continuous_const Complex.continuous_re
  refine ⟨fun n => ?_, h2, fun u z hz => ?_, fun N b₁ b₂ => ?_⟩
  · obtain ⟨a, ha⟩ := h1 n; rwa [isMode_mode ha]
  · have hd := S06O2.holExt_diff (a := fun n => mode n H u) (u := u) (hB u) (fun n => hC.2 n u)
    exact (InnerProductSpace.harmonicAt_congr_nhds
      ((decay_eq_re hC u).eventuallyEq_of_mem ((hU u).mem_nhds hz))).2
      (hd.analyticAt ((hU u).mem_nhds hz)).harmonicAt_re
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(S06O2.tendsto_bound C b₁ N).eventually_lt_const hε, eventually_le_atBot (b₁ - 2)] with u hu hu2 z hz
    have hz1 : b₁ ≤ z.re := hz.1
    have hzu : u < z.re := by linarith
    have he := ((decay_eq_re hC u).eventuallyEq_of_mem ((hU u).mem_nhds hzu)).iteratedFDeriv ℝ N
    rw [Pi.zero_apply, dist_zero_left, he.eq_of_nhds]
    refine lt_of_le_of_lt ((S06O2.deriv_ext_le (a := fun n => mode n H u) (hB u) (fun n => hC.2 n u)
      (s := b₁ - 1 - u) (by linarith) (by linarith) N).trans ?_) hu
    have := S06O2.msum_anti (s := b₁ - 1 - u) (by linarith)
    have := hB u
    gcongr

theorem goodModes_of_modeGood' {H : Fld quantumStrip} (hH : S06O2.ModeGood H) : GoodModes H := by
  refine goodModes_of (fun n => ⟨_, isMode_of_good hH n⟩) ?_
  obtain ⟨C, hC⟩ := hH.size
  refine ⟨C, fun j => ?_⟩
  have e : modeSize H j = S06O2.bandSize H j := by
    rw [modeSize_eq, S06O2.bandSize]
    simp only [mode_eq' hH]
    congr 1
    refine tsum_congr fun n => ?_
    rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]
    congr 3
    rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
  rw [e]
  refine (hC j).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg C), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
  congr 3
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ENNReal.ofReal_natCast]

theorem goodModes_slide {H : Fld quantumStrip} (hH : GoodModes H) (x₀ : ℝ) : GoodModes (slide x₀ H) := by
  refine goodModes_of (fun n => ⟨_, isMode_slide (hH.exist n) x₀⟩) ?_
  obtain ⟨C₀, h⟩ := hH.growth
  set i := ⌊x₀⌋
  have h1 : ∀ n j, bandSup (mode n (slide x₀ H)) j ≤ bandSup (mode n H) (j + i) + bandSup (mode n H) (j + i + 1) :=
    fun n j => iSup₂_le fun x hx => by
      rw [mode_slide']
      rcases S06O2.shift_band x₀ j hx with h1 | h1
      · exact (le_iSup₂ (f := fun x (_ : x ∈ Icc ((j + i : ℤ) : ℝ) ((j + i : ℤ) + 1)) => ‖mode n H x‖ₑ) _ h1).trans
          le_self_add
      · exact (le_iSup₂ (f := fun x (_ : x ∈ Icc ((j + i + 1 : ℤ) : ℝ) ((j + i + 1 : ℤ) + 1)) => ‖mode n H x‖ₑ) _ h1).trans
          le_add_self
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have h2 : ∀ j j' : ℤ, |(j' : ℝ)| ≤ |(j : ℝ)| + (|(i : ℝ)| + 1) →
      modeSize H j' ≤ ENNReal.ofReal (C * (2 + |(i : ℝ)|) ^ 3 * (1 + |(j : ℝ)|) ^ 3) := fun j j' hj' => by
    refine (h j').trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : 1 + |(j' : ℝ)| ≤ (2 + |(i : ℝ)|) * (1 + |(j : ℝ)|) := by
      nlinarith [mul_nonneg (abs_nonneg (i : ℝ)) (abs_nonneg (j : ℝ)), abs_nonneg (j : ℝ)]
    calc C₀ * (1 + |(j' : ℝ)|) ^ 3 ≤ C * ((2 + |(i : ℝ)|) * (1 + |(j : ℝ)|)) ^ 3 := by
          gcongr; exact le_max_left _ _
      _ = _ := by ring
  refine ⟨2 * (C * (2 + |(i : ℝ)|) ^ 3), fun j => ?_⟩
  calc modeSize (slide x₀ H) j ≤ modeSize H (j + i) + modeSize H (j + i + 1) := by
        simp only [modeSize_eq]
        rw [add_add_add_comm, ← ENNReal.tsum_add]
        refine add_le_add (h1 0 j) (ENNReal.tsum_le_tsum fun n => ?_)
        rw [← ENNReal.add_div]; exact ENNReal.div_le_div_right (h1 (n + 1) j) _
    _ ≤ _ := add_le_add (h2 j _ (by push_cast; linarith [abs_add_le (j : ℝ) i]))
        (h2 j _ (by push_cast; linarith [abs_add_le (j + i : ℝ) 1, abs_add_le (j : ℝ) i, abs_one (α := ℝ)]))
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end MoT.S06O3
