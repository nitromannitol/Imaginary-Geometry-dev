import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Node 78.1, sub-part E0: sums over the shells

* `ae_growth`: nonnegative functions with means at most `A (n + 1)` are almost surely at most `S (n + 1)³`.
* `shells`: a function whose square has integral at most `S (m + 1)³` off the `m`-th neighbourhood, where the
  neighbourhoods have areas at most `D q^m q^m`, is integrable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmi

theorem amgm (x : ℝ≥0∞) {w : ℝ≥0∞} (h0 : w ≠ 0) (ht : w ≠ ⊤) : x ≤ w + w⁻¹ * x ^ 2 := by
  rcases le_total x w with h | h
  · exact h.trans le_self_add
  · refine le_trans ?_ le_add_self
    calc x = w⁻¹ * w * x := by rw [ENNReal.inv_mul_cancel h0 ht, one_mul]
      _ ≤ w⁻¹ * x * x := by gcongr
      _ = _ := by rw [sq, mul_assoc]

theorem summable_cube (a : ℕ) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : Summable fun m : ℕ => ((m : ℝ) + a) ^ 3 * q ^ m := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 3 (r := q) (by rwa [Real.norm_of_nonneg h0.le])
  have h2 := ((summable_nat_add_iff a).2 h).mul_right (q ^ a)⁻¹
  refine h2.congr fun m => ?_
  have : q ^ a ≠ 0 := (pow_pos h0 a).ne'
  push_cast
  rw [pow_add]
  field_simp

theorem ae_growth {X : Type*} [MeasurableSpace X] {ν : Measure X} {F : ℕ → X → ℝ≥0∞} (hF : ∀ n, Measurable (F n))
    {A : ℝ} (hb : ∀ n : ℕ, ∫⁻ c, F n c ∂ν ≤ ENNReal.ofReal (A * (n + 1))) :
    ∀ᵐ c ∂ν, ∃ S : ℝ, 0 ≤ S ∧ ∀ n : ℕ, F n c ≤ ENNReal.ofReal (S * (n + 1) ^ 3) := by
  have hp : ∀ n : ℕ, (0 : ℝ) < (n + 1 : ℝ) ^ 3 := fun n => by positivity
  have h1 : ∫⁻ c, ∑' n : ℕ, ENNReal.ofReal (((n + 1 : ℝ) ^ 3)⁻¹) * F n c ∂ν ≠ ⊤ := by
    rw [lintegral_tsum fun n => ((hF n).const_mul _).aemeasurable]
    have hs : Summable fun n : ℕ => |A| * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    rw [lintegral_const_mul _ (hF n)]
    refine (mul_le_mul_right (hb n) _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_pos.2 (hp n)).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : |A| * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) = ((n + 1 : ℝ) ^ 3)⁻¹ * (|A| * (n + 1)) := by
      push_cast; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)) (inv_pos.2 (hp n)).le
  filter_upwards [ae_lt_top (Measurable.tsum fun n => (hF n).const_mul _) h1] with c hc
  refine ⟨(∑' n : ℕ, ENNReal.ofReal (((n + 1 : ℝ) ^ 3)⁻¹) * F n c).toReal, ENNReal.toReal_nonneg, fun n => ?_⟩
  have h2 := ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal (((n + 1 : ℝ) ^ 3)⁻¹) * F n c) n
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc.ne]
  calc F n c = (ENNReal.ofReal (((n + 1 : ℝ) ^ 3)⁻¹) * F n c) * ENNReal.ofReal ((n + 1 : ℝ) ^ 3) := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul (inv_pos.2 (hp n)).le, inv_mul_cancel₀ (hp n).ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_left h2 _

/-- On a set of area at most `D q^m q^m`, with square integral at most `Z`. -/
theorem shell_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ≥0∞} (hf : Measurable f) {D q Z : ℝ}
    (hq : 0 < q) (hZ : 0 ≤ Z) (m : ℕ) (h1 : ν univ ≤ ENNReal.ofReal (D * (q ^ m * q ^ m)))
    (h2 : ∫⁻ x, f x ^ 2 ∂ν ≤ ENNReal.ofReal Z) : ∫⁻ x, f x ∂ν ≤ ENNReal.ofReal ((|D| + Z) * q ^ m) := by
  have hqm : 0 < q ^ m := pow_pos hq m
  have hw0 : ENNReal.ofReal (q ^ m)⁻¹ ≠ 0 := by simpa using hqm
  calc ∫⁻ x, f x ∂ν ≤ ∫⁻ x, (ENNReal.ofReal (q ^ m)⁻¹ + (ENNReal.ofReal (q ^ m)⁻¹)⁻¹ * f x ^ 2) ∂ν :=
        lintegral_mono fun x => amgm _ hw0 ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (q ^ m)⁻¹ * ν univ + ENNReal.ofReal (q ^ m) * ∫⁻ x, f x ^ 2 ∂ν := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ (hf.pow_const 2),
          ← ENNReal.ofReal_inv_of_pos (inv_pos.2 hqm), inv_inv]
    _ ≤ ENNReal.ofReal (q ^ m)⁻¹ * ENNReal.ofReal (|D| * (q ^ m * q ^ m)) + ENNReal.ofReal (q ^ m) * ENNReal.ofReal Z := by
        gcongr
        exact h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)))
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hqm.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp

theorem shells {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ≥0∞} (hf : Measurable f) {K : Set X}
    (hKf : ν K ≠ ⊤) {E : ℕ → Set X} {D q S : ℝ} (hq : 0 < q)
    (hq1 : q < 1) (hS : 0 ≤ S) (hN : ∀ m, ν (K \ E m) ≤ ENNReal.ofReal (D * (q ^ m * q ^ m)))
    (hV : ∀ m : ℕ, ∫⁻ x in K ∩ E m, f x ^ 2 ∂ν ≤ ENNReal.ofReal (S * (m + 1) ^ 3)) : ∫⁻ x in K, f x ∂ν ≠ ⊤ := by
  have hnull : ν (K \ ⋃ m, E m) = 0 := by
    have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (D * (q ^ m * q ^ m))) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
      have h2 := ENNReal.tendsto_ofReal ((h.mul h).const_mul D)
      simpa using h2
    refine le_antisymm (ge_of_tendsto' hlim fun m => ?_) bot_le
    exact (measure_mono (sdiff_subset_sdiff_right (subset_iUnion E m))).trans (hN m)
  have hcov : K ⊆ (K ∩ E 0 ∪ ⋃ m, (K ∩ E (m + 1)) \ E m) ∪ (K \ ⋃ m, E m) := by
    intro x hx
    by_cases h : ∃ m, x ∈ E m
    · left
      classical
      rcases hm : Nat.find h with _ | m
      · left; exact ⟨hx, hm ▸ Nat.find_spec h⟩
      · right
        exact mem_iUnion.2 ⟨m, ⟨hx, hm ▸ Nat.find_spec h⟩, Nat.find_min h (by omega)⟩
    · right; exact ⟨hx, by simpa using h⟩
  have h0 : ∫⁻ x in K ∩ E 0, f x ∂ν ≠ ⊤ := by
    have h1 : ∫⁻ x in K ∩ E 0, f x ∂ν ≤ ∫⁻ x in K ∩ E 0, (1 + 1⁻¹ * f x ^ 2) ∂ν :=
      lintegral_mono fun x => amgm _ one_ne_zero ENNReal.one_ne_top
    refine ne_top_of_le_ne_top ?_ h1
    rw [lintegral_add_left measurable_const, inv_one, setLIntegral_const]
    simp only [one_mul]
    exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hKf (measure_mono inter_subset_left),
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV 0)⟩
  have hm : ∀ m : ℕ, ∫⁻ x in (K ∩ E (m + 1)) \ E m, f x ∂ν ≤ ENNReal.ofReal ((|D| + S * (m + 2) ^ 3) * q ^ m) := fun m => by
    refine shell_le hf hq (by positivity) m ?_ ?_
    · rw [Measure.restrict_apply_univ]
      exact (measure_mono (sdiff_subset_sdiff_left inter_subset_left)).trans (hN m)
    · refine (lintegral_mono_set sdiff_subset).trans ((hV (m + 1)).trans (le_of_eq ?_))
      push_cast
      ring_nf
  have hsum : Summable fun m : ℕ => (|D| + S * (m + 2) ^ 3) * q ^ m := by
    refine (((summable_geometric_of_lt_one hq.le hq1).mul_left |D|).add ((summable_cube 2 hq hq1).mul_left S)).congr fun m => ?_
    push_cast
    ring
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_set hcov)
  refine ne_top_of_le_ne_top ?_ (lintegral_union_le _ _ _)
  rw [setLIntegral_measure_zero _ _ hnull, add_zero]
  refine ne_top_of_le_ne_top ?_ (lintegral_union_le _ _ _)
  refine ENNReal.add_ne_top.2 ⟨h0, ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top ?_⟩
  exact (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum hm)

end IGBlueprint.Lib.N78_Kmi
