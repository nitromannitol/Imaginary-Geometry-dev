import IGBlueprint.Lib.N32_2FinDefs

/-!
# Node 32.2, step 7, part 1: a scale invariant event has probability one

`area_top`: let `T` preserve a probability measure and let `P u` be events for the points `u` of a countable dense set `D`,
closed under doubling and halving, such that `P u` at `T h` is `P (2u)` at `h`. If almost surely `P` holds at all points of `D`
in some ball, then almost surely the closure of the points with `P` has infinite area. Reason: the events "`P` holds at the
points of `D` in some ball of radius `2^n`" have one probability for all `n`, decrease in `n`, and their union has probability one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N32_2Fin

variable {Ω : Type*} {D : Set ℂ} {P : ℂ → Ω → Prop}

/-- `P` holds at the points of `D` in some ball of radius `2^n`. -/
def Big (D : Set ℂ) (P : ℂ → Ω → Prop) (n : ℤ) : Set Ω := {h | ∃ c ∈ D, ∀ u ∈ D, dist u c < (2 : ℝ) ^ n → P u h}

theorem big_anti {m n : ℤ} (h : m ≤ n) : Big D P n ⊆ Big D P m := fun _ ⟨c, hc, hP⟩ =>
  ⟨c, hc, fun u hu hd => hP u hu (hd.trans_le (zpow_le_zpow_right₀ one_le_two h))⟩

theorem vol_big (hD : Dense D) {h : Ω} (n : ℤ) (hh : h ∈ Big D P n) :
    ENNReal.ofReal ((2 : ℝ) ^ n) ^ 2 * NNReal.pi ≤ volume (closure {u ∈ D | P u h}) := by
  obtain ⟨c, -, hP⟩ := hh
  rw [← Complex.volume_ball c]
  refine measure_mono ((hD.open_subset_closure_inter Metric.isOpen_ball).trans (closure_mono ?_))
  exact fun u hu => ⟨hu.2, hP u hu.2 hu.1⟩

theorem area_top [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hDc : D.Countable) (hD : Dense D)
    (h2 : ∀ u ∈ D, 2 * u ∈ D) (h2' : ∀ u ∈ D, u / 2 ∈ D) {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (hm : ∀ u ∈ D, NullMeasurableSet {h | P u h} μ) (hs : ∀ᵐ h ∂μ, ∀ u ∈ D, P u (T h) ↔ P (2 * u) h)
    (hb : ∀ᵐ h ∂μ, ∃ c ∈ D, ∃ ε > 0, ∀ u ∈ D, dist u c < ε → P u h) :
    ∀ᵐ h ∂μ, volume (closure {u ∈ D | P u h}) = ⊤ := by
  have mb : ∀ n, NullMeasurableSet (Big D P n) μ := fun n => by
    have e : Big D P n = ⋃ c ∈ D, ⋂ u ∈ D, {h | dist u c < (2 : ℝ) ^ n → P u h} := by
      ext h; simp [Big]
    rw [e]
    refine .biUnion hDc fun c _ => .biInter hDc fun u hu => ?_
    by_cases hd : dist u c < (2 : ℝ) ^ n
    · simpa only [hd, true_imp_iff] using hm u hu
    · simp [hd]
  have step : ∀ n, μ (Big D P (n + 1)) = μ (Big D P n) := fun n => by
    rw [← hT.measure_preimage (mb n)]
    refine measure_congr ?_
    filter_upwards [hs] with h hh
    refine propext ⟨fun ⟨c, hc, hP⟩ => ⟨c / 2, h2' c hc, fun u hu hd => (hh u hu).2 (hP _ (h2 u hu) ?_)⟩,
      fun ⟨c, hc, hP⟩ => ⟨2 * c, h2 c hc, fun u hu hd => ?_⟩⟩
    · have e : 2 * u - c = 2 * (u - c / 2) := by ring
      rw [dist_eq_norm, e, norm_mul, Complex.norm_ofNat, ← dist_eq_norm, zpow_add_one₀ two_ne_zero]
      linarith
    · have e : 2 * (u / 2) = u := by ring
      have e' : u - 2 * c = 2 * (u / 2 - c) := by ring
      rw [← e]
      refine (hh _ (h2' u hu)).1 (hP _ (h2' u hu) ?_)
      rw [dist_eq_norm, e', norm_mul, Complex.norm_ofNat, ← dist_eq_norm, zpow_add_one₀ two_ne_zero] at hd
      linarith
  have same : ∀ n, μ (Big D P n) = μ (Big D P 0) := fun n => by
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [step, ih]
    | pred i ih => rw [← ih, ← step (-(i : ℤ) - 1), sub_add_cancel]
  have one : μ (Big D P 0) = 1 := by
    have h1 : μ (⋃ i : ℕ, Big D P (-(i : ℤ))) = 1 := by
      refine le_antisymm prob_le_one ?_
      rw [← measure_univ (μ := μ)]
      refine measure_mono_ae ?_
      filter_upwards [hb] with h ⟨c, hc, ε, hε, hP⟩ _
      obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine mem_iUnion.2 ⟨i, c, hc, fun u hu hd => hP u hu (hd.trans ?_)⟩
      rw [zpow_neg, zpow_natCast]
      rwa [one_div, inv_pow] at hi
    rw [Monotone.measure_iUnion fun i j hij => big_anti (by omega)] at h1
    simpa only [same, ciSup_const] using h1
  have all : ∀ᵐ h ∂μ, ∀ n : ℕ, h ∈ Big D P n := ae_all_iff.2 fun n =>
    (prob_compl_eq_zero_iff₀ (mb n)).2 ((same n).trans one)
  filter_upwards [all] with h hh
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r : ℝ) one_lt_two
  refine le_trans ?_ (vol_big hD n (hh n))
  have h3 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have h4 : (r : ENNReal) ≤ ENNReal.ofReal ((2 : ℝ) ^ (n : ℤ)) := by
    rw [zpow_natCast, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hn.le
  have h5 : (1 : ENNReal) ≤ ENNReal.ofReal ((2 : ℝ) ^ (n : ℤ)) := by
    rw [zpow_natCast]; exact ENNReal.one_le_ofReal.2 h3
  have h6 : (1 : ENNReal) ≤ NNReal.pi := by
    have : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    exact_mod_cast this
  calc (r : ENNReal) = r * 1 * 1 := by simp
    _ ≤ _ := by rw [sq]; gcongr

end IGBlueprint.Lib.N32_2Fin
