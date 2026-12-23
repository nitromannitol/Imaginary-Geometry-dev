import Mathlib.MeasureTheory.Function.Floor
import IGBlueprint.Lib.N79_2StripPoisson
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.MeanValue

/-! The harmonic function of an annular cut: existence and uniqueness.

On the strip `0 < re < m`, periodic by `2πi`, there is exactly one bounded harmonic
function with the two given step data, read along horizontal segments. The left data
jump at `driver + 2πℤ` and `force + 2πℤ`, the right data at the places of a set `S`
repeated with period `2π`; both drop by `r` per turn and are tilted by `r y / 2π`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real ContDiff

namespace IGBlueprint.Lib.N79_2

/-- The data of the left edge. -/
def leftData (r driver force a b₁ b₂ y : ℝ) : ℝ :=
  a + (if y - 2 * π * (⌊(y - driver) / (2 * π)⌋ : ℤ) < force then b₁ else b₂)
    - (⌊(y - driver) / (2 * π)⌋ : ℤ) * r

/-- The data of the right edge, from the data `b` of one turn. -/
def rightData (r : ℝ) (b : ℝ → ℝ) (y : ℝ) : ℝ :=
  b (y - 2 * π * (⌊y / (2 * π)⌋ : ℤ)) - (⌊y / (2 * π)⌋ : ℤ) * r

theorem floor_add_turn (y d : ℝ) :
    ⌊(y + 2 * π - d) / (2 * π)⌋ = ⌊(y - d) / (2 * π)⌋ + 1 := by
  rw [show (y + 2 * π - d) / (2 * π) = (y - d) / (2 * π) + 1 by
    field_simp; ring, Int.floor_add_one]

theorem leftData_periodic (r driver force a b₁ b₂ : ℝ) :
    Function.Periodic (fun y => leftData r driver force a b₁ b₂ y + r / (2 * π) * y) (2 * π) := by
  intro y
  have h : y + 2 * π - 2 * π * ((⌊(y - driver) / (2 * π)⌋ + 1 : ℤ) : ℝ) =
      y - 2 * π * (⌊(y - driver) / (2 * π)⌋ : ℤ) := by push_cast; ring
  have h2 : r / (2 * π) * (2 * π) = r := div_mul_cancel₀ _ (by positivity)
  simp only [leftData, floor_add_turn, h]
  rw [mul_add, h2]; push_cast; ring

theorem rightData_periodic (r : ℝ) (b : ℝ → ℝ) :
    Function.Periodic (fun y => rightData r b y + r / (2 * π) * y) (2 * π) := by
  intro y
  have hf : ⌊(y + 2 * π) / (2 * π)⌋ = ⌊y / (2 * π)⌋ + 1 := by
    simpa using floor_add_turn y 0
  have h : y + 2 * π - 2 * π * ((⌊y / (2 * π)⌋ + 1 : ℤ) : ℝ) =
      y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) := by push_cast; ring
  have h2 : r / (2 * π) * (2 * π) = r := div_mul_cancel₀ _ (by positivity)
  simp only [rightData, hf, h]
  rw [mul_add, h2]; push_cast; ring

/-- A periodic function bounded on one period is bounded. -/
theorem bounded_of_periodic {g : ℝ → ℝ} {T C : ℝ} (hT : 0 < T) (hp : Function.Periodic g T)
    (h : ∀ y ∈ Ico (0 : ℝ) T, |g y| ≤ C) : ∀ y, |g y| ≤ C := fun y => by
  obtain ⟨z, hz, he⟩ := hp.exists_mem_Ico₀ hT y
  rw [he]; exact h z hz

theorem measurable_leftData (r driver force a b₁ b₂ : ℝ) :
    Measurable (leftData r driver force a b₁ b₂) := by
  have hn : Measurable fun y : ℝ => ((⌊(y - driver) / (2 * π)⌋ : ℤ) : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      ((measurable_id.sub_const _).div_const _).floor
  refine ((measurable_const.add (Measurable.ite ?_ measurable_const measurable_const)).sub
    (hn.mul_const _))
  exact measurableSet_lt (measurable_id.sub (hn.const_mul _)) measurable_const

theorem measurable_rightData (r : ℝ) {b : ℝ → ℝ} (hb : Measurable b) :
    Measurable (rightData r b) := by
  have hn : Measurable fun y : ℝ => ((⌊y / (2 * π)⌋ : ℤ) : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (measurable_id.div_const _).floor
  exact (hb.comp (measurable_id.sub (hn.const_mul _))).sub (hn.mul_const _)

theorem eventually_floor {y d : ℝ} (h : ∀ j : ℤ, y ≠ d + 2 * π * j) :
    ∀ᶠ z in 𝓝 y, ⌊(z - d) / (2 * π)⌋ = ⌊(y - d) / (2 * π)⌋ := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  set n := ⌊(y - d) / (2 * π)⌋ with hn
  have h1 : (n : ℝ) < (y - d) / (2 * π) := by
    refine (Int.floor_le _).lt_of_ne fun he => h n ?_
    rw [← hn] at he
    rw [eq_div_iff h2.ne'] at he
    linarith
  have h3 : (y - d) / (2 * π) < n + 1 := Int.lt_floor_add_one _
  have hc : ContinuousAt (fun z : ℝ => (z - d) / (2 * π)) y :=
    ((continuous_id.sub continuous_const).div_const _).continuousAt
  filter_upwards [hc.eventually (Ioo_mem_nhds h1 h3)] with z hz
  exact Int.floor_eq_iff.2 ⟨hz.1.le, hz.2⟩

theorem continuousAt_leftData {r driver force a b₁ b₂ y : ℝ}
    (h : ∀ j : ℤ, y ≠ driver + 2 * π * j ∧ y ≠ force + 2 * π * j) :
    ContinuousAt (fun y => leftData r driver force a b₁ b₂ y + r / (2 * π) * y) y := by
  set n := ⌊(y - driver) / (2 * π)⌋ with hn
  have hev := eventually_floor fun j => (h j).1
  have hne : y - 2 * π * (n : ℝ) ≠ force := fun he => (h n).2 (by linarith)
  have hsub : Tendsto (fun z : ℝ => z - 2 * π * (n : ℝ)) (𝓝 y) (𝓝 (y - 2 * π * n)) :=
    (continuous_id.sub continuous_const).tendsto y
  have hif : ∀ᶠ z in 𝓝 y, (z - 2 * π * (n : ℝ) < force ↔ y - 2 * π * (n : ℝ) < force) := by
    rcases hne.lt_or_gt with hl | hl
    · filter_upwards [hsub.eventually_lt_const hl] with z hz using iff_of_true hz hl
    · filter_upwards [hsub.eventually_const_lt hl] with z hz using iff_of_false hz.not_gt hl.not_gt
  have hlin : ContinuousAt (fun z : ℝ => a + (if y - 2 * π * (n : ℝ) < force then b₁ else b₂)
      - (n : ℝ) * r + r / (2 * π) * z) y := by fun_prop
  refine hlin.congr ?_
  filter_upwards [hev, hif] with z hz hz'
  simp only [leftData, hz, ← hn]
  simp only [hz']

theorem continuousAt_rightData {r : ℝ} {b : ℝ → ℝ} {S : Set ℝ} (h0 : (0 : ℝ) ∈ S)
    (hbc : ∀ u ∈ Ioo (0 : ℝ) (2 * π), u ∉ S → ContinuousAt b u) {y : ℝ}
    (hy : y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ S) :
    ContinuousAt (fun y => rightData r b y + r / (2 * π) * y) y := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  set n := ⌊y / (2 * π)⌋ with hn
  have hj : ∀ j : ℤ, y ≠ 0 + 2 * π * j := by
    intro j he
    apply hy
    have : n = j := by
      rw [hn, he, zero_add, mul_div_cancel_left₀ _ h2.ne', Int.floor_intCast]
    rw [he, this, zero_add, sub_self]
    exact h0
  have hev : ∀ᶠ z in 𝓝 y, ⌊z / (2 * π)⌋ = n := by
    have := eventually_floor hj
    simpa only [sub_zero, ← hn] using this
  have hmem : y - 2 * π * (n : ℝ) ∈ Ioo (0 : ℝ) (2 * π) := by
    have h1 := (le_div_iff₀ h2).1 (Int.floor_le (y / (2 * π)))
    have h3 := (div_lt_iff₀ h2).1 (Int.lt_floor_add_one (y / (2 * π)))
    rw [← hn] at h1 h3
    have h4 : y - 2 * π * (n : ℝ) ≠ 0 := fun he => hj n (by linarith)
    exact ⟨lt_of_le_of_ne (by linarith) h4.symm, by linarith⟩
  have hb : ContinuousAt (fun z => b (z - 2 * π * (n : ℝ))) y :=
    ContinuousAt.comp (g := b) (hbc _ hmem hy) (continuousAt_id.sub continuousAt_const)
  have hlin : ContinuousAt (fun z => b (z - 2 * π * (n : ℝ)) - (n : ℝ) * r + r / (2 * π) * z) y :=
    (hb.sub continuousAt_const).add (continuousAt_const.mul continuousAt_id)
  refine hlin.congr ?_
  filter_upwards [hev] with z hz
  simp only [rightData, hz]

/-- **Existence.** -/
theorem exists_cylinder {m : ℝ} (hm : 0 < m) (r driver force a b₁ b₂ : ℝ) {b : ℝ → ℝ}
    {S : Set ℝ} (h0 : (0 : ℝ) ∈ S) (hbm : Measurable b) {C : ℝ} (hbb : ∀ u, |b u| ≤ C)
    (hbc : ∀ u ∈ Ioo (0 : ℝ) (2 * π), u ∉ S → ContinuousAt b u) :
    ∃ u : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd u {z : ℂ | z.re ∈ Ioo 0 m} ∧
      (∀ z, u (z + (2 * π : ℝ) * I) = u z) ∧
      (∃ C, ∀ z : ℂ, z.re ∈ Ioo 0 m → |u z| ≤ C) ∧
      (∀ y : ℝ, (∀ j : ℤ, y ≠ driver + 2 * π * j ∧ y ≠ force + 2 * π * j) →
        Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[>] 0)
          (𝓝 (leftData r driver force a b₁ b₂ y + r / (2 * π) * y))) ∧
      (∀ y : ℝ, y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ S →
        Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[<] m) (𝓝 (rightData r b y + r / (2 * π) * y))) := by
  set gL := fun y => leftData r driver force a b₁ b₂ y + r / (2 * π) * y with hgL
  set gR := fun y => rightData r b y + r / (2 * π) * y with hgR
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have hbdL : ∀ y ∈ Ico (0 : ℝ) (2 * π), |gL y| ≤
      |a| + (|b₁| + |b₂|) + (|(⌊(-driver) / (2 * π)⌋ : ℝ)| + 2) * |r| + |r| := fun y hy => by
    have hn : |((⌊(y - driver) / (2 * π)⌋ : ℤ) : ℝ)| ≤
        |(⌊(-driver) / (2 * π)⌋ : ℝ)| + 2 := by
      have h1 : ⌊(-driver) / (2 * π)⌋ ≤ ⌊(y - driver) / (2 * π)⌋ :=
        Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hy.1]) h2.le)
      have h3 : ⌊(y - driver) / (2 * π)⌋ ≤ ⌊(-driver) / (2 * π)⌋ + 1 := by
        have h4 : (y - driver) / (2 * π) ≤ (-driver) / (2 * π) + 1 := by
          rw [div_add_one h2.ne']
          exact div_le_div_of_nonneg_right (by linarith [hy.2]) h2.le
        have := Int.floor_le_floor h4
        rwa [Int.floor_add_one] at this
      have h1' : ((⌊(-driver) / (2 * π)⌋ : ℤ) : ℝ) ≤ (⌊(y - driver) / (2 * π)⌋ : ℤ) := by
        exact_mod_cast h1
      have h3' : ((⌊(y - driver) / (2 * π)⌋ : ℤ) : ℝ) ≤
          (⌊(-driver) / (2 * π)⌋ : ℤ) + 1 := by exact_mod_cast h3
      have h5 := le_abs_self ((⌊(-driver) / (2 * π)⌋ : ℤ) : ℝ)
      have h6 := neg_abs_le ((⌊(-driver) / (2 * π)⌋ : ℤ) : ℝ)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hif : |if y - 2 * π * (⌊(y - driver) / (2 * π)⌋ : ℤ) < force then b₁ else b₂| ≤
        |b₁| + |b₂| := by
      split_ifs
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    have hl : |r / (2 * π) * y| ≤ |r| := by
      rw [div_mul_eq_mul_div, abs_div, abs_mul, abs_of_nonneg hy.1, abs_of_pos h2,
        div_le_iff₀ h2]
      exact mul_le_mul_of_nonneg_left hy.2.le (abs_nonneg _)
    have hnr : |((⌊(y - driver) / (2 * π)⌋ : ℤ) : ℝ) * r| ≤
        (|(⌊(-driver) / (2 * π)⌋ : ℝ)| + 2) * |r| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)
    simp only [hgL, leftData]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add le_rfl hif)) hnr)) hl)
  have hbdR : ∀ y ∈ Ico (0 : ℝ) (2 * π), |gR y| ≤ C + |r| := fun y hy => by
    have hf : ⌊y / (2 * π)⌋ = 0 :=
      Int.floor_eq_zero_iff.2 ⟨div_nonneg hy.1 h2.le, (div_lt_one h2).2 hy.2⟩
    have hl : |r / (2 * π) * y| ≤ |r| := by
      rw [div_mul_eq_mul_div, abs_div, abs_mul, abs_of_nonneg hy.1, abs_of_pos h2,
        div_le_iff₀ h2]
      exact mul_le_mul_of_nonneg_left hy.2.le (abs_nonneg _)
    simp only [hgR, rightData, hf, Int.cast_zero, mul_zero, zero_mul, sub_zero]
    exact (abs_add_le _ _).trans (add_le_add (hbb _) hl)
  have hpL : Function.Periodic gL (2 * π) := leftData_periodic r driver force a b₁ b₂
  have hpR : Function.Periodic gR (2 * π) := rightData_periodic r b
  have hmL : Measurable gL :=
    (measurable_leftData r driver force a b₁ b₂).add (measurable_id.const_mul _)
  have hmR : Measurable gR := (measurable_rightData r hbm).add (measurable_id.const_mul _)
  set CL := |a| + (|b₁| + |b₂|) + (|(⌊(-driver) / (2 * π)⌋ : ℝ)| + 2) * |r| + |r|
  obtain ⟨u, hu, hper, hub, hL, hR⟩ := exists_strip_harmonic hm hmL hmR
    (C := max CL (C + |r|))
    (fun y => (bounded_of_periodic h2 hpL hbdL y).trans (le_max_left _ _))
    (fun y => (bounded_of_periodic h2 hpR hbdR y).trans (le_max_right _ _)) hpL hpR
  exact ⟨u, hu, hper, ⟨_, hub⟩, fun y hy => hL y (continuousAt_leftData hy),
    fun y hy => hR y (continuousAt_rightData h0 hbc hy)⟩

#print axioms exists_cylinder

end IGBlueprint.Lib.N79_2
