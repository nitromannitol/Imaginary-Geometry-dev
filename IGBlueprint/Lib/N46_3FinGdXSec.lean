import IGBlueprint.Lib.N46_3FinGdXScl
import IGBlueprint.Lib.N46_2FinLocG
import IGBlueprint.Lib.N29_2CanonicalDrift

/-!
# Node 46.3, `GoodStep`: the section does not change at a small scale

`ae_scale`: for almost every field there is a scale at which the test function `ψ` is so small that the stored section of the field stays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_2Fin

variable {p : Seed}

/-- The number which fixes the section. -/
def ht {r : ℝ} (y : WPField r) : ℝ := y.rep (unitTest ⊤)

theorem ht_meas {r : ℝ} (hr : 0 < r) : Measurable (ht (r := r)) := (N25_2.measurable_eval (unitTest ⊤)).comp (N21_2.measurable_rep hr)

theorem ht_mem {r : ℝ} (hr : 0 < r) (y : WPField r) : ht y ∈ Ico 0 r := by
  have h1 : reduceField r y.rep = y := (N25_2Pin.rep_spec top_ne hr y).1
  have h2 := N21_2.canon_mem hr y.rep
  rwa [← N21_2.rep_reduce hr, h1] at h2

theorem canon_same {r : ℝ} (hr : 0 < r) {g : PlaneField} (h : g (unitTest ⊤) ∈ Ico 0 r) : (reduceField r g).rep = g := by
  rw [N21_2.rep_reduce hr]
  unfold N21_2.canon
  have : ⌊g (unitTest ⊤) / r⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨div_nonneg h.1 hr.le, (div_lt_one hr).2 h.2⟩
  rw [this]; simp only [neg_zero, Int.cast_zero, zero_mul]; exact N25_2Pin.shift_zero g

theorem ht_raise {r : ℝ} (hr : 0 < r) {y : WPField r} {d : ℝ} (hd : d ∈ Ico 0 r) (h : ht y = 0) : ht (y.raise d) = d := by
  have h1 : (shift y.rep d) (unitTest ⊤) = d := by
    rw [N21_2.shift_apply, N21_2.mass_unitTest, mul_one]; show ht y + d = d; rw [h, zero_add]
  show (reduceField r (shift y.rep d)).rep (unitTest ⊤) = d
  rw [canon_same hr (by rw [h1]; exact hd), h1]

theorem isProb_wp (hp : p.good) : IsProbabilityMeasure (wpField p.r) :=
  (Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists : IsWPField (wpField p.r)).1

theorem ht_ne (hp : p.good) : ∀ᵐ y ∂wpField p.r, ht y ≠ 0 := by
  have hr := N21_2.seed_r_pos hp
  have := isProb_wp hp
  rw [ae_iff]; simp only [not_not]
  by_contra h0
  let d : ℕ → ℝ := fun n => p.r / (n + 2)
  have hd : ∀ n, d n ∈ Ico 0 p.r := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨by positivity, div_lt_self hr (by linarith)⟩
  have hi : Function.Injective d := fun m n h => by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (m : ℝ) + 2 = n + 2 := by
      have h' : p.r / (m + 2) = p.r / (n + 2) := h
      rw [div_eq_div_iff (by positivity) (by positivity)] at h'
      exact (mul_left_cancel₀ hr.ne' h').symm
    exact_mod_cast add_right_cancel h1
  have h1 : ∀ n, wpField p.r {y | ht y = 0} ≤ wpField p.r {y | ht y = d n} := fun n => by
    have hms : MeasurableSet {y : WPField p.r | ht y = d n} := ht_meas hr (measurableSet_singleton _)
    conv_rhs => rw [← N29_1.wpField_map_raise hp (d n), Measure.map_apply (N29_1.measurable_modField_raise hr _) hms]
    exact measure_mono fun y hy => ht_raise hr (hd n) hy
  have h2 := Measure.finite_const_le_meas_of_disjoint_iUnion (wpField p.r) (As := fun n => {y : WPField p.r | ht y = d n}) (pos_iff_ne_zero.2 h0)
    (fun n => ht_meas hr (measurableSet_singleton _))
    (fun m n hmn => Set.disjoint_left.2 fun y (hy : ht y = d m) (hy' : ht y = d n) => hmn (hi (hy.symm.trans hy'))) (measure_ne_top _ _)
  exact Set.infinite_univ (h2.subset fun n _ => h1 n)

/-- The test function at scale `n` seen by the number of the section. -/
theorem eps_tendsto (ψ : PlaneTest) : Tendsto (fun n => regular ⊤ (sc n ψ) (unitTest ⊤)) atTop (𝓝 0) := by
  have h1 : ∀ n, regular ⊤ (sc n ψ) (unitTest ⊤) = ∫ z, ψ (2 ^ n * z) * unitTest ⊤ z := fun n => by
    rw [reg_apply]; simp only [sc_apply]
  simp only [h1]
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have h2 := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ)) (F := fun n z => ψ (2 ^ n * z) * unitTest ⊤ z) (f := fun _ => 0)
    (fun z => C * ‖unitTest (⊤ : Window) z‖)
    (fun n => ((ψ.continuous.comp (continuous_const.mul continuous_id)).mul (unitTest ⊤).continuous).aestronglyMeasurable)
    (((unitTest ⊤).continuous.integrable_of_hasCompactSupport (unitTest ⊤).hasCompactSupport).norm.const_mul C)
    (fun n => ae_of_all _ fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)) ?_
  · simpa using h2
  · have h3 : ∀ᵐ z : ℂ, z ≠ 0 := by
      rw [ae_iff]; simp only [not_not, ofPred_eq_eq_singleton]; exact measure_singleton _
    filter_upwards [h3] with z hz
    obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : ℂ)
    have h4 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * ‖z‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (norm_pos_iff.2 hz)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h4.eventually_gt_atTop R] with n hn
    have h5 : (2 : ℂ) ^ n * z ∉ tsupport ψ := fun h => by
      have := hR h
      rw [mem_closedBall_zero_iff, norm_mul, norm_pow, Complex.norm_ofNat] at this
      linarith
    rw [image_eq_zero_of_notMem_tsupport h5, zero_mul]

/-- **No change of the section at some scale.** -/
theorem ae_scale (hp : p.good) (ψ : PlaneTest) : ∀ᵐ y ∂wpField p.r, ∃ n : ℕ,
    ((dyadicField p)^[n] (add ψ y)).rep = ((dyadicField p)^[n] y).rep + regular ⊤ (sc n ψ) := by
  have hr := N21_2.seed_r_pos hp
  have := isProb_wp hp
  let ε : ℕ → ℝ := fun n => regular ⊤ (sc n ψ) (unitTest ⊤)
  let Bd : ℕ → Set (WPField p.r) := fun n => {y | ht y + ε n ∉ Ico 0 p.r}
  have hB : ∀ n, MeasurableSet (Bd n) := fun n => ((ht_meas hr).add_const _) measurableSet_Ico.compl
  have h1 : Tendsto (fun n => wpField p.r (Bd n)) atTop (𝓝 (wpField p.r ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hB ?_
    filter_upwards [ht_ne hp] with y hy
    have h2 : Tendsto (fun n => ht y + ε n) atTop (𝓝 (ht y)) := by simpa using (eps_tendsto ψ).const_add (ht y)
    have h3 := ht_mem hr y
    filter_upwards [h2.eventually (Ioo_mem_nhds (lt_of_le_of_ne h3.1 hy.symm) h3.2)] with n hn
    exact ⟨fun h => h ⟨hn.1.le, hn.2⟩, fun h => h.elim⟩
  rw [measure_empty] at h1
  have key : ∀ y, (∀ n : ℕ, ((dyadicField p)^[n] (add ψ y)).rep ≠ ((dyadicField p)^[n] y).rep + regular ⊤ (sc n ψ)) →
      ∀ n, (dyadicField p)^[n] y ∈ Bd n := fun y hy n hn => hy n (by
    rw [dyn_add hp]
    exact canon_same hr hn)
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' h1 fun n => ?_) zero_le
  have hmp := (dy_mp hp).iterate n
  rw [← hmp.measure_preimage (hB n).nullMeasurableSet]
  refine measure_mono fun y hy => ?_
  simp only [mem_ofPred_eq, not_exists] at hy
  exact key y hy n

end IGBlueprint.Lib.N46_3Fin
