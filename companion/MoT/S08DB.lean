import MoT.S08CC
import MoT.S08CA

/-!
# Piece 8d, part B: repeats towards both ends

`w < k/2`: almost surely there are repeats before and after each time. Towards `-∞` by the clean loops of node 28.1, towards `+∞` by the
stationarity of the law. `w ≥ k/2`: there are no repeats.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real

namespace MoT.S08D
open MoT.S08C

variable {p : Seed}

theorem ae_early (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
    ∀ᵐ a ∂p.rayLaw, ∀ m, ∃ v ∈ repeatTimes a.η, v < m := by
  obtain ⟨⟨Z, -, hZ⟩, -⟩ := n28_1 p hp hk hc
  filter_upwards [hZ] with a h m
  obtain ⟨n, hn⟩ := (h.2.eventually_lt_atBot m).exists
  obtain ⟨s, u, -, hu, -⟩ := h.1 n
  exact ⟨Z n a, ⟨u, hu.1, hu.2.1⟩, hn⟩

/-- There is a collision after `m`. -/
def Late (m : ℝ) : Set PlaneRay := {a | ∃ v > m, a.X v = 0 ∨ a.X v = 2 * π}

theorem late_anti {m m' : ℝ} (h : m ≤ m') : Late m' ⊆ Late m := fun _ ⟨v, hv, hx⟩ => ⟨v, h.trans_lt hv, hx⟩

/-- For continuous `X` the event is given by the rational times. -/
theorem late_iff {a : PlaneRay} (ha : Continuous a.X) (m : ℝ) :
    a ∈ Late m ↔ ∃ n : ℕ, ∀ j : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Ioo (m + 1 / (n + 1)) (m + n + 2) ∧
      |a.X q * (a.X q - 2 * π)| < 1 / (j + 1) := by
  have hf : Continuous fun v => |a.X v * (a.X v - 2 * π)| := (ha.mul (ha.sub continuous_const)).abs
  constructor
  · rintro ⟨v, hv, hx⟩
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.2 hv)
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge (v - m)
    refine ⟨max n₁ n₂, fun j => ?_⟩
    have h0 : |a.X v * (a.X v - 2 * π)| = 0 := by rcases hx with h | h <;> simp [h]
    have h1 : {u | |a.X u * (a.X u - 2 * π)| < 1 / ((j : ℝ) + 1)} ∈ 𝓝 v :=
      (isOpen_lt hf continuous_const).mem_nhds (by show |a.X v * (a.X v - 2 * π)| < _; rw [h0]; positivity)
    have h2 : Ioo (m + 1 / ((max n₁ n₂ : ℕ) + 1 : ℝ)) (m + (max n₁ n₂ : ℕ) + 2) ∈ 𝓝 v := by
      refine Ioo_mem_nhds ?_ ?_
      · have h3 : 1 / (((max n₁ n₂ : ℕ) : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_left _ _)
        linarith
      · have h3 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right _ _
        linarith
    obtain ⟨u, ⟨q, rfl⟩, hu1, hu2⟩ := Rat.isDenseEmbedding_coe_real.dense.inter_nhds_nonempty (inter_mem h1 h2)
    exact ⟨q, hu2, hu1⟩
  · rintro ⟨n, hn⟩
    have hK : IsCompact (Icc (m + 1 / ((n : ℝ) + 1)) (m + n + 2)) := isCompact_Icc
    obtain ⟨q0, hq0, -⟩ := hn 0
    obtain ⟨v, hv, hmin⟩ := hK.exists_isMinOn ⟨_, Ioo_subset_Icc_self hq0⟩ hf.continuousOn
    have h0 : |a.X v * (a.X v - 2 * π)| = 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt ((abs_nonneg _).lt_of_ne' hne)
      obtain ⟨q, hq, hqj⟩ := hn j
      exact absurd (hmin (Ioo_subset_Icc_self hq)) (not_le.2 (hqj.trans hj))
    refine ⟨v, lt_of_lt_of_le (lt_add_of_pos_right m (by positivity)) hv.1, ?_⟩
    rcases mul_eq_zero.1 (abs_eq_zero.1 h0) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

theorem nullMeas_late {P : Measure PlaneRay} (hc : ∀ᵐ a ∂P, Continuous a.X) (m : ℝ) : NullMeasurableSet (Late m) P := by
  have hm : MeasurableSet {a : PlaneRay | ∃ n : ℕ, ∀ j : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Ioo (m + 1 / (n + 1)) (m + n + 2) ∧
      |a.X q * (a.X q - 2 * π)| < 1 / (j + 1)} := by
    simp only [ofPred_exists, ofPred_forall]
    refine .iUnion fun n => .iInter fun j => .iUnion fun q => ?_
    by_cases hq : (q : ℝ) ∈ Ioo (m + 1 / ((n : ℝ) + 1)) (m + n + 2)
    · have hX : Measurable fun a : PlaneRay => a.X q := N22_1Fin.measurable_rayX q
      have hf : Measurable fun a : PlaneRay => |a.X q * (a.X q - 2 * π)| := (hX.mul (hX.sub_const _)).abs
      simpa only [hq, true_and] using measurableSet_lt hf measurable_const
    · simp only [hq, false_and, ofPred_false, MeasurableSet.empty]
  refine ⟨_, hm, ?_⟩
  filter_upwards [hc] with a ha
  exact propext (late_iff ha m)

theorem ae_late (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
    ∀ᵐ a ∂p.rayLaw, ∀ m, ∃ v ∈ repeatTimes a.η, m < v := by
  have hP := N24_5.planeLaw_rayLaw hp
  have := hP.1
  have hX : ∀ᵐ a ∂p.rayLaw, Continuous a.X := hP.2.1.mono fun a h => h.2.1
  have hN (m : ℝ) := nullMeas_late hX m
  have hshift (m t : ℝ) : p.rayLaw (Late (m + t)) = p.rayLaw (Late m) := by
    have h1 := (hP.2.2 t).1
    have h2 : (fun a : PlaneRay => a.viewedAt t) ⁻¹' Late m = Late (m + t) := by
      ext a
      constructor
      · rintro ⟨v, hv, hx⟩; exact ⟨v + t, by simpa using hv, by simpa [PlaneRay.viewedAt, add_comm] using hx⟩
      · rintro ⟨v, hv, hx⟩
        exact ⟨v - t, by show m < v - t; have : m + t < v := hv; linarith, by simpa [PlaneRay.viewedAt] using hx⟩
    have h3 := Measure.map_apply₀ (N24_5.measurable_viewedAt t).aemeasurable (h1.symm ▸ hN m)
    rw [h1, h2] at h3
    exact h3.symm
  have hall : p.rayLaw (⋃ n : ℕ, Late (-(n : ℝ))) = 1 := by
    refine (prob_compl_eq_zero_iff₀ (.iUnion fun n => hN _)).1 ?_
    have : ∀ᵐ a ∂p.rayLaw, a ∈ ⋃ n : ℕ, Late (-(n : ℝ)) := by
      filter_upwards [ae_early hp hk hc, ae_ln hp hk] with a h1 h2
      obtain ⟨v, hv, -⟩ := h1 0
      rw [repeatTimes_eq h2] at hv
      obtain ⟨n, hn⟩ := exists_nat_gt (-v)
      exact mem_iUnion.2 ⟨n, v, by show -(n : ℝ) < v; linarith, hv⟩
    exact this
  have h1 (m : ℝ) : p.rayLaw (Late m) = 1 := by
    rw [← hall, Monotone.measure_iUnion fun i j hij => late_anti (neg_le_neg (by exact_mod_cast hij))]
    refine le_antisymm (le_iSup_of_le 0 (by rw [← hshift m (-(0 : ℕ) - m)]; simp)) (iSup_le fun n => ?_)
    rw [← hshift m (-(n : ℝ) - m)]; simp
  have h2 : ∀ᵐ a ∂p.rayLaw, ∀ n : ℕ, a ∈ Late n := ae_all_iff.2 fun n => (prob_compl_eq_zero_iff₀ (hN n)).2 (h1 n)
  filter_upwards [h2, ae_ln hp hk] with a h h3 m
  obtain ⟨n, hn⟩ := exists_nat_ge m
  obtain ⟨v, hv, hx⟩ := h n
  exact ⟨v, by rw [repeatTimes_eq h3]; exact hx, hn.trans_lt hv⟩

theorem ae_none (hp : p.good) (hk : p.q < 4) (hc : avoid p.q ≤ p.ρ) : ∀ᵐ a ∂p.rayLaw, repeatTimes a.η = ∅ := by
  filter_upwards [N23_1.ae_simple_lift_of_avoid hp hk hc] with a h
  exact eq_empty_of_forall_notMem fun v ⟨u, hu, he⟩ => hu.ne (h.2.1 he)

end MoT.S08D
