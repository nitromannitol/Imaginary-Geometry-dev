import IGBlueprint.Lib.P6cDefs
import IGBlueprint.Lib.N39_1
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N26_1FinRecover

/-!
# Crossing continua have divergent capacity

A connected compact set inside a window which contains a fixed point and reaches far meets every
circle in between. The ring bound then compares the capacities of the dyadic parts of the
complement with the capacity of the continuum; the dyadic annuli of one class modulo three are
disjoint, and the sum of the capacities of the dyadic parts diverges, so the capacities of the
continua tend to infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Crossing

open IGBlueprint

/-- An open annulus about the origin is its own window. -/
theorem pts (p q : ℝ) :
    points (win {z : ℂ | ‖z - 0‖ ∈ Ioo p q}) = {z : ℂ | ‖z - 0‖ ∈ Ioo p q} :=
  (isOpen_Ioo.preimage (continuous_norm.comp (continuous_id.sub continuous_const))).interior_eq

/-- Capacities are nonnegative. -/
theorem cap_nonneg (W : Window) (A : Set ℂ) : 0 ≤ capacity W A :=
  Real.sInf_nonneg (by rintro _ ⟨g, -, rfl⟩; exact IGBlueprint.Lib.N39_1.energy_nonneg _ _)

/-- A preconnected set through two points meets every circle about the origin whose radius lies
between their norms. -/
theorem cross {K : Set ℂ} (hK : IsPreconnected K) {z v : ℂ} (hz : z ∈ K) (hv : v ∈ K) {s : ℝ}
    (h1 : ‖z‖ ≤ s) (h2 : s ≤ ‖v‖) : ∃ w ∈ K, ‖w - 0‖ = s := by
  obtain ⟨w, hw, hws⟩ := hK.intermediate_value hz hv continuous_norm.continuousOn ⟨h1, h2⟩
  exact ⟨w, hw, by rw [sub_zero]; exact hws⟩

/-- Annuli of the same class modulo three are disjoint. -/
theorem disj (i j0 : ℕ) {k l : ℕ} (h : k < l) :
    Disjoint (points (win {z : ℂ | ‖z - 0‖ ∈
        Ioo ((2 : ℝ) ^ (3 * k + i + j0) * (1 / 2)) (2 ^ (3 * k + i + j0) * 4)}))
      (points (win {z : ℂ | ‖z - 0‖ ∈
        Ioo ((2 : ℝ) ^ (3 * l + i + j0) * (1 / 2)) (2 ^ (3 * l + i + j0) * 4)})) := by
  rw [pts, pts, Set.disjoint_left]
  intro x hx1 hx2
  simp only [mem_ofPred_eq, mem_Ioo] at hx1 hx2
  have : (2 : ℝ) ^ (3 * k + i + j0) * 8 ≤ 2 ^ (3 * l + i + j0) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [hx1.2, hx2.1]

/-- A sum over the first `3 m` integers splits into the three classes modulo three. -/
theorem sum_three (f : ℕ → ℝ) (m : ℕ) : ∑ k ∈ Finset.range (3 * m), f k =
    ∑ k ∈ Finset.range m, f (3 * k) + ∑ k ∈ Finset.range m, f (3 * k + 1) +
      ∑ k ∈ Finset.range m, f (3 * k + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 3 by ring, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
    ring

/-- The capacity of the dyadic part of the complement is at most the capacity, in a slightly
larger annulus, of the part of the complement in the closure of a middle annulus. -/
theorem shell_le (U : Window) (j : ℕ) :
    capacity (shellWindow j) (shellPart U j) ≤
      capacity (win {z : ℂ | ‖z - 0‖ ∈ Ioo ((2 : ℝ) ^ j * (1 / 2)) (2 ^ j * 4)})
        ((points U)ᶜ ∩ closure (points (win {z : ℂ | ‖z - 0‖ ∈
          Ioo ((2 : ℝ) ^ j * (3 / 4)) (2 ^ j * 3)}))) := by
  have hr : (0 : ℝ) < 2 ^ j := by positivity
  have e1 : (2 : ℝ) ^ (j + 1) = 2 ^ j * 2 := by ring
  have e2 : (2 : ℝ) ^ (j + 2) = 2 ^ j * 4 := by ring
  have hW : shellWindow j = win {z : ℂ | ‖z - 0‖ ∈ Ioo ((2 : ℝ) ^ j * (1 / 2)) (2 ^ j * 4)} := by
    unfold shellWindow
    congr 1
    ext z
    simp only [mem_ofPred_eq, sub_zero, mem_Ioo, e2]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hcl : closure (points (win {z : ℂ | ‖z - 0‖ ∈
      Ioo ((2 : ℝ) ^ j * (3 / 4)) (2 ^ j * 3)})) ⊆
      {z : ℂ | ‖z‖ ∈ Icc ((2 : ℝ) ^ j * (3 / 4)) (2 ^ j * 3)} := by
    rw [pts]
    refine closure_minimal (fun z hz => ?_) (isClosed_Icc.preimage continuous_norm)
    simp only [mem_ofPred_eq, sub_zero] at hz
    exact Ioo_subset_Icc_self hz
  rw [hW]
  refine IGBlueprint.Lib.N26_1.capacity_mono ?_ (IGBlueprint.Lib.N26_1Fin.exists_plateau ?_ ?_)
  · rintro x ⟨hx1, hx⟩
    simp only [mem_ofPred_eq, e1] at hx1
    refine ⟨hx, subset_closure ?_⟩
    rw [pts]
    simp only [mem_ofPred_eq, sub_zero, mem_Ioo]
    constructor <;> linarith [hx1.1, hx1.2]
  · refine (isCompact_closedBall (0 : ℂ) (2 ^ j * 3)).of_isClosed_subset
      (U.isOpen.isClosed_compl.inter isClosed_closure) fun x hx => ?_
    have := hcl hx.2
    simp only [mem_ofPred_eq, mem_Icc] at this
    rw [mem_closedBall, dist_zero_right]
    exact this.2
  · intro x hx
    have := hcl hx.2
    simp only [mem_ofPred_eq, mem_Icc] at this
    rw [pts]
    simp only [mem_ofPred_eq, sub_zero, mem_Ioo]
    constructor <;> linarith [this.1, this.2]

/-- Connected compact sets through one point which reach arbitrarily far have divergent capacity. -/
theorem crossing (U : Window) (ht : notThinAtInfinity U) (z : ℂ) (K : ℕ → Set ℂ)
    (hK : ∀ n, IsCompact (K n) ∧ IsPreconnected (K n) ∧ K n ⊆ points U)
    (hz : ∀ n, z ∈ K n) (hmono : Monotone K)
    (hfar : ∀ R : ℝ, ∃ n, ∃ v ∈ K n, R < ‖v‖) :
    Tendsto (fun n => capacity U (K n)) atTop atTop := by
  obtain ⟨C, hC, hring⟩ := IGBlueprint.Lib.N39_1.ring_bound (a := 1 / 2) (a' := 3 / 4) (b' := 3)
    (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, ‖z‖ < (2 : ℝ) ^ j0 * (1 / 2) := by
    obtain ⟨j0, h⟩ := pow_unbounded_of_one_lt (2 * ‖z‖) (by norm_num : (1 : ℝ) < 2)
    exact ⟨j0, by linarith⟩
  set b : ℕ → ℝ := fun k => capacity (shellWindow (k + j0)) (shellPart U (k + j0)) with hbdef
  have hb0 : ∀ k, 0 ≤ b k := fun k => cap_nonneg _ _
  have hb : ¬ Summable b := fun h => ht ((summable_nat_add_iff j0).1 h)
  -- The sum over the first `3 m` dyadic parts is bounded by the capacity of a far reaching set.
  have key : ∀ n m : ℕ, (∃ v ∈ K n, (2 : ℝ) ^ (3 * m + j0) * 4 ≤ ‖v‖) →
      ∑ k ∈ Finset.range (3 * m), b k ≤ 3 * C * capacity U (K n) := by
    rintro n m ⟨v, hvK, hv⟩
    have part : ∀ i : ℕ, i < 3 →
        ∑ k ∈ Finset.range m, b (3 * k + i) ≤ C * capacity U (K n) := by
      intro i hi
      have hr := hring U 0 (K n) (hK n).1 (hK n).2.2 m
        (fun k => (2 : ℝ) ^ (3 * (k : ℕ) + i + j0)) ?_ ?_
      · rw [← Fin.sum_univ_eq_sum_range (fun k => b (3 * k + i)) m]
        exact le_trans (Finset.sum_le_sum fun k _ => shell_le U (3 * (k : ℕ) + i + j0)) hr
      · intro k
        have hk := k.isLt
        refine ⟨by positivity, fun s hs => cross (hK n).2.1 (hz n) hvK ?_ ?_⟩
        · have : (2 : ℝ) ^ j0 ≤ 2 ^ (3 * (k : ℕ) + i + j0) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith [hs.1]
        · have : (2 : ℝ) ^ (3 * (k : ℕ) + i + j0) ≤ 2 ^ (3 * m + j0) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith [hs.2]
      · intro k l hkl
        rcases lt_or_gt_of_ne hkl with h | h
        · exact disj i j0 (Fin.lt_def.1 h)
        · exact (disj i j0 (Fin.lt_def.1 h)).symm
    have p0 := part 0 (by norm_num)
    simp only [add_zero] at p0
    rw [sum_three]
    linarith [part 1 (by norm_num), part 2 (by norm_num)]
  rw [Filter.tendsto_atTop]
  intro T
  obtain ⟨N, hN⟩ : ∃ N, 3 * C * T < ∑ k ∈ Finset.range N, b k := by
    by_contra hcon
    exact hb (summable_of_sum_range_le hb0 fun N => not_lt.1 fun h => hcon ⟨N, h⟩)
  have hN3 : ∑ k ∈ Finset.range N, b k ≤ ∑ k ∈ Finset.range (3 * N), b k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => hb0 k
  obtain ⟨n0, v, hvK, hv⟩ := hfar ((2 : ℝ) ^ (3 * N + j0) * 4)
  filter_upwards [eventually_ge_atTop n0] with n hn
  have h := key n N ⟨v, hmono hn hvK, hv.le⟩
  exact (lt_of_mul_lt_mul_left (hN.trans_le (hN3.trans h)) (by positivity)).le

end IGBlueprint.PrintedIV.Crossing
