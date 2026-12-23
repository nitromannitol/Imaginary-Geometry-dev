import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Node 80.3: paths read on a dense set of times, and an increasing change of time

`dens f` reads a family `f ω t` at fractions near `t`; it is jointly measurable, and equals `f ω t` along continuous paths. `level_len`:
a Lipschitz clock `g` which covers `(0,1)` pulls back a set of times to a set of levels of comparable length.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N80_3Fin

/-- A fraction below `t` with the denominator `n + 1`. -/
def frac (n : ℕ) (t : ℝ) : ℚ := (⌊((n : ℝ) + 1) * t⌋ : ℚ) / ((n : ℚ) + 1)

theorem measurable_frac (n : ℕ) : Measurable (frac n) :=
  (measurable_from_top (f := fun k : ℤ => (k : ℚ) / ((n : ℚ) + 1))).comp (Int.measurable_floor.comp (measurable_id.const_mul _))

theorem tendsto_frac (t : ℝ) : Tendsto (fun n => ((frac n t : ℚ) : ℝ)) atTop (𝓝 t) := by
  have h0 : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n => ?_) fun n => ?_
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := Int.lt_floor_add_one (((n : ℝ) + 1) * t)
    show t - 1 / ((n : ℝ) + 1) ≤ ((frac n t : ℚ) : ℝ)
    unfold frac
    push_cast
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
    linarith
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := Int.floor_le (((n : ℝ) + 1) * t)
    show ((frac n t : ℚ) : ℝ) ≤ t
    unfold frac
    push_cast
    rw [div_le_iff₀ hn]
    linarith

variable {Ω : Type} [MeasurableSpace Ω]

def dens (f : Ω → ℚ → ℝ) (ω : Ω) (t : ℝ) : ℝ := limsup (fun n : ℕ => f ω (frac n t)) atTop

theorem measurable_dens {f : Ω → ℚ → ℝ} (hf : ∀ q, Measurable fun ω => f ω q) : Measurable fun z : Ω × ℝ => dens f z.1 z.2 := by
  refine Measurable.limsup fun n => ?_
  have h1 : Measurable fun z : Ω × ℚ => f z.1 z.2 := measurable_from_prod_countable_left hf
  exact h1.comp (measurable_fst.prodMk ((measurable_frac n).comp measurable_snd))

omit [MeasurableSpace Ω] in
/-- Along a continuous function which agrees with `f ω` near `t` the reading is the value. -/
theorem dens_eq {f : Ω → ℚ → ℝ} {ω : Ω} {g : ℝ → ℝ} {t : ℝ} (hg : ContinuousAt g t) {S : Set ℝ} (hS : S ∈ 𝓝 t)
    (h : ∀ q : ℚ, (q : ℝ) ∈ S → f ω q = g q) : dens f ω t = g t := by
  have h1 := hg.tendsto.comp (tendsto_frac t)
  refine Tendsto.limsup_eq (h1.congr' ?_)
  filter_upwards [(tendsto_frac t).eventually hS] with n hn
  exact (h _ hn).symm

/-- A Lipschitz function on the rational points of an interval has a Lipschitz extension with the same one-sided bounds. -/
theorem extend_rat {s c : ℝ} (hc : 0 < c) {T : ℚ → ℝ} (h1 : ∀ u v : ℚ, (u : ℝ) ∈ Ioo (s - 2) s → (v : ℝ) ∈ Ioo (s - 2) s → u < v → |T u - T v| ≤ c⁻¹ * (v - u))
    : ∃ g : ℝ → ℝ, LipschitzWith (c⁻¹).toNNReal g ∧ ∀ q : ℚ, (q : ℝ) ∈ Ioo (s - 2) s → T q = g q := by
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  let S : Set ℚ := {q | (q : ℝ) ∈ Ioo (s - 2) s}
  have hL : LipschitzOnWith (c⁻¹).toNNReal T S := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    rw [Real.coe_toNNReal _ hc'.le, Real.dist_eq, Rat.dist_eq]
    rcases lt_trichotomy u v with h | h | h
    · rw [abs_sub_comm (u : ℝ), abs_of_pos (sub_pos.2 (Rat.cast_lt.2 h))]
      exact h1 u v hu hv h
    · subst h; simp
    · rw [abs_of_pos (sub_pos.2 (Rat.cast_lt.2 h)), abs_sub_comm]
      exact h1 v u hv hu h
  let f : ℝ → ℝ := fun x => if h : ∃ q : ℚ, (q : ℝ) = x then T h.choose else 0
  have hf : ∀ q : ℚ, f q = T q := fun q => by
    have h : ∃ q' : ℚ, (q' : ℝ) = q := ⟨q, rfl⟩
    show (if h : ∃ q' : ℚ, (q' : ℝ) = q then T h.choose else 0) = _
    rw [dite_eq_left h, Rat.cast_injective h.choose_spec]
  have hf' : LipschitzOnWith (c⁻¹).toNNReal f ((fun q : ℚ => (q : ℝ)) '' S) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have h2 := hL.dist_le_mul u hu v hv
    show dist (f u) (f v) ≤ _
    rw [hf u, hf v]; exact h2
  obtain ⟨g, hg, he⟩ := hf'.extend_real
  exact ⟨g, hg, fun q hq => by rw [← hf q]; exact he ⟨q, hq, rfl⟩⟩

/-- Bounds on the rational points of the interval hold everywhere. -/
theorem bound_all {s : ℝ} {g a : ℝ → ℝ} (hg : Continuous g) (ha : Continuous a) (h : ∀ q : ℚ, (q : ℝ) ∈ Ioo (s - 2) s → g q ≤ a q) :
    ∀ u ∈ Ioo (s - 2) s, g u ≤ a u := fun u hu => by
  refine le_of_tendsto_of_tendsto (hg.continuousAt.tendsto.comp (tendsto_frac u)) (ha.continuousAt.tendsto.comp (tendsto_frac u)) ?_
  filter_upwards [(tendsto_frac u).eventually (isOpen_Ioo.mem_nhds hu)] with n hn
  exact h _ hn

/-- **Change of time**: the levels at which the clock is in `S` have at least the length `c * |S|`. -/
theorem level_len {s c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hg : LipschitzWith (c⁻¹).toNNReal g) (h1 : ∀ u ∈ Ioo (s - 2) s, g u ≤ c⁻¹ * (s - u))
    (h2 : ∀ u ∈ Ioo (s - 2) s, s - u - 1 ≤ g u) {S : Set ℝ} (hS : S ⊆ Ioo 0 1) :
    ENNReal.ofReal c * volume S ≤ volume {u | u ∈ Ioo (s - 2) s ∧ g u ∈ S} := by
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  have hsub : S ⊆ g '' {u | u ∈ Ioo (s - 2) s ∧ g u ∈ S} := fun t ht => by
    obtain ⟨t0, t1⟩ := hS ht
    set u₁ := s - 2 + (1 - t) / 2
    set u₂ := s - min (c * t / 2) (1 / 2)
    have m1 : u₁ ∈ Ioo (s - 2) s := ⟨by show s - 2 < s - 2 + (1 - t) / 2; linarith, by show s - 2 + (1 - t) / 2 < s; linarith⟩
    have hm : 0 < min (c * t / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
    have hm' : min (c * t / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have m2 : u₂ ∈ Ioo (s - 2) s := ⟨by show s - 2 < s - min (c * t / 2) (1 / 2); linarith, by show s - min (c * t / 2) (1 / 2) < s; linarith⟩
    have b1 : t ≤ g u₁ := by
      have := h2 u₁ m1
      have e : s - u₁ - 1 = 1 - (1 - t) / 2 := by show s - (s - 2 + (1 - t) / 2) - 1 = _; ring
      linarith
    have b2 : g u₂ ≤ t := by
      have h3 := h1 u₂ m2
      have e : s - u₂ = min (c * t / 2) (1 / 2) := by show s - (s - _) = _; ring
      rw [e] at h3
      have h4 := mul_le_mul_of_nonneg_left (min_le_left (c * t / 2) (1 / 2)) hc'.le
      have e2 : c⁻¹ * (c * t / 2) = t / 2 := by field_simp
      linarith
    have h5 : t ∈ g '' uIcc u₂ u₁ := intermediate_value_uIcc hg.continuous.continuousOn (mem_uIcc.2 (Or.inl ⟨b2, b1⟩))
    obtain ⟨u, hu, rfl⟩ := h5
    exact ⟨u, ⟨(ordConnected_Ioo.uIcc_subset m2 m1) hu, ht⟩, rfl⟩
  have h3 : volume S ≤ ENNReal.ofReal c⁻¹ * volume {u | u ∈ Ioo (s - 2) s ∧ g u ∈ S} := by
    refine (measure_mono hsub).trans ?_
    have h4 := hg.hausdorffMeasure_image_le (d := 1) zero_le_one {u | u ∈ Ioo (s - 2) s ∧ g u ∈ S}
    rwa [hausdorffMeasure_real, ENNReal.rpow_one] at h4
  calc ENNReal.ofReal c * volume S ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * volume {u | u ∈ Ioo (s - 2) s ∧ g u ∈ S}) := by gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

end IGBlueprint.Lib.N80_3Fin
