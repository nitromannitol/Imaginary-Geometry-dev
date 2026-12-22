import IGBlueprint.Lib.N29_8CutsDefs

/-! The cuts of the selected branch (node 29.8), from stops at the dyadic original
times of the second ray. What is asked of each stop is its own record, eligible
event, curve time and field law; this module chooses the countably many stops and
proves that later cuts know the earlier ones and that the cut times become dense. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_8

variable {Ω : Type}

/-- Cut `k` of level `n`: the dyadic time `-n + k / 2 ^ n`, stopped at `n`. -/
def stopTime (n k : ℕ) : ℝ := min (-(n : ℝ) + k / 2 ^ n) n

theorem stopTime_mono (n : ℕ) {j k : ℕ} (hjk : j ≤ k) : stopTime n j ≤ stopTime n k := by
  unfold stopTime
  gcongr

theorem eventually_stopTime {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ∃ k, stopTime n k ∈ Ioo a b := by
  have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < b - a :=
    h0.eventually_lt_const (sub_pos.2 hab)
  have h2 : ∀ᶠ n : ℕ in atTop, max |a| |b| ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2] with n hn hm
  have ha : 0 ≤ a + n := by
    have := neg_abs_le a
    have := (le_max_left |a| |b|).trans hm
    linarith
  have hb : b ≤ n := (le_abs_self b).trans ((le_max_right _ _).trans hm)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨⌊(a + n) * 2 ^ n⌋₊ + 1, ?_⟩
  set k : ℝ := ((⌊(a + n) * 2 ^ n⌋₊ + 1 : ℕ) : ℝ) with hk
  have hk1 : (a + n) * 2 ^ n < k := by
    rw [hk, Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  have hk2 : k ≤ (a + n) * 2 ^ n + 1 := by
    rw [hk, Nat.cast_add_one]
    gcongr
    exact Nat.floor_le (mul_nonneg ha h2n.le)
  have hlo : a + n < k / 2 ^ n := (lt_div_iff₀ h2n).2 hk1
  have hhi : k / 2 ^ n ≤ a + n + (1 / 2) ^ n := by
    rw [div_le_iff₀ h2n, add_mul, ← mul_pow]
    norm_num
    exact hk2
  have hv : -(n : ℝ) + k / 2 ^ n < b := by linarith
  have hs : stopTime n (⌊(a + n) * 2 ^ n⌋₊ + 1) = -(n : ℝ) + k / 2 ^ n :=
    min_eq_left (hv.le.trans hb)
  rw [hs]
  exact ⟨by linarith, hv⟩

variable [mΩ : MeasurableSpace Ω] {Q : Measure Ω}

/-- The cuts, from one statement for every stop of the second ray. -/
theorem cuts_of_stops {p : Seed} {d : ℝ} {Y : Ω → HField} {X : Ω → HalfPath}
    {W : Ω → ℝ≥0 → ℝ} (E : ℝ → Set Ω) (R : ℝ → Ω → ℝ≥0) (G : ℝ → MeasurableSpace Ω)
    (htests : ∀ u, Tests Q p d Y X W (R u) (E u) (G u))
    (hknown : ∀ u, Known Q (G u) (E u))
    (hG : ∀ u v, u ≤ v → ∀ A, Known Q (G u) A → Known Q (G v) A)
    (hmono : ∀ u v, u ≤ v → ∀ᵐ x ∂Q, x ∈ E u → x ∈ E v → R u x ≤ R v x)
    (hpath : ∀ u (s : ℝ≥0) (B : Set ℂ), MeasurableSet B →
      Known Q (G u) (E u ∩ {x | s ≤ R u x ∧ (X x).η s ∈ B}))
    (hdense : ∀ᵐ x ∂Q, ∀ t ε : ℝ≥0, 0 < ε → ∃ a b : ℝ, a < b ∧
      ∀ u ∈ Ioo a b, x ∈ E u ∧ t < R u x ∧ R u x < t + ε) :
    Cuts Q p d Y X W (fun n k => E (stopTime n k)) (fun n k => R (stopTime n k))
      (fun n k => G (stopTime n k)) := by
  refine ⟨fun n k => htests _, fun n k => hknown _, fun n j k hjk => ?_,
    fun n k s B hB => hpath _ s B hB, ?_⟩
  · have hu := stopTime_mono n hjk.le
    refine ⟨hmono _ _ hu, fun s => ?_⟩
    -- the earlier stop knows whether its curve time is after `s`
    have hj : Known Q (G (stopTime n j))
        (E (stopTime n j) ∩ {x | s < R (stopTime n j) x}) := by
      have hq : DenseRange (TopologicalSpace.denseSeq ℝ≥0) :=
        TopologicalSpace.denseRange_denseSeq ℝ≥0
      have h (i : {i : ℕ // s < TopologicalSpace.denseSeq ℝ≥0 i}) :=
        hpath (stopTime n j) (TopologicalSpace.denseSeq ℝ≥0 i) univ MeasurableSet.univ
      choose B hB hb using h
      refine ⟨⋃ i, B i, @MeasurableSet.iUnion _ _ (G (stopTime n j)) _ _ hB, ?_⟩
      filter_upwards [ae_all_iff.2 hb] with x hx
      rw [mem_iUnion]
      constructor
      · rintro ⟨hE, hs⟩
        obtain ⟨y, ⟨i, rfl⟩, hi⟩ := hq.exists_between hs
        exact ⟨⟨i, hi.1⟩, (hx _).1 ⟨hE, hi.2.le, mem_univ _⟩⟩
      · rintro ⟨i, hi⟩
        obtain ⟨hE, hle, -⟩ := (hx i).2 hi
        exact ⟨hE, i.2.trans_le hle⟩
    obtain ⟨A, hA, ha⟩ := hknown (stopTime n k)
    obtain ⟨A', hA', ha'⟩ := hG _ _ hu _ hj
    refine ⟨A ∩ A', @MeasurableSet.inter _ (G (stopTime n k)) _ _ hA hA', ?_⟩
    filter_upwards [ha, ha'] with x h1 h2
    rw [inter_assoc]
    exact and_congr h1 h2
  · filter_upwards [hdense] with x hx t ε hε
    obtain ⟨a, b, hab, h⟩ := hx t ε hε
    filter_upwards [eventually_stopTime hab] with n ⟨k, hk⟩
    exact ⟨k, h _ hk⟩

end IGBlueprint.Lib.N29_8

end
