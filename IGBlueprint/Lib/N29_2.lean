import IGBlueprint.Lib.MathlibAll

/-!
# Node 29.2: additive Borel halves of the line

The last step of the printed proof of 29.2: let `A` be a Borel set of reals that is closed under
addition, with `A` and `-A` partitioning the nonzero reals. If `A` contains a positive number,
then `A` is the open positive half-line.

The printed argument:
* `A` is closed under multiplication by positive rationals;
* `A` has positive measure, so some section `A ∩ (c - A)` has positive measure (Fubini);
* by Steinhaus, `c + (E - E) ⊆ A` contains an interval around `c`;
* by rational scaling, `A` contains the open half-line of the sign of `c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N29_2

/-- The hypotheses: `A` is additive and `A`, `-A` partition the nonzero reals. -/
structure Half (A : Set ℝ) : Prop where
  add : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A
  zero : (0 : ℝ) ∉ A
  part : ∀ x : ℝ, x ≠ 0 → (x ∈ A ↔ -x ∉ A)

variable {A : Set ℝ}

theorem Half.nsmul (hA : Half A) {x : ℝ} (hx : x ∈ A) (n : ℕ) : ((n : ℝ) + 1) * x ∈ A := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := hA.add _ ih x hx
    convert this using 1
    push_cast
    ring

theorem Half.ne_zero (hA : Half A) {x : ℝ} (hx : x ∈ A) : x ≠ 0 := by
  rintro rfl
  exact hA.zero hx

theorem Half.not_neg (hA : Half A) {x : ℝ} (hx : x ∈ A) : -x ∉ A :=
  (hA.part x (hA.ne_zero hx)).1 hx

theorem Half.div (hA : Half A) {x : ℝ} (hx : x ∈ A) (n : ℕ) : x / ((n : ℝ) + 1) ∈ A := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hne : x / ((n : ℝ) + 1) ≠ 0 := div_ne_zero (hA.ne_zero hx) hn
  by_contra h
  have h1 : -(x / ((n : ℝ) + 1)) ∈ A := by
    by_contra h2
    exact h ((hA.part _ hne).2 h2)
  have h3 := hA.nsmul h1 n
  have : ((n : ℝ) + 1) * -(x / ((n : ℝ) + 1)) = -x := by field_simp
  rw [this] at h3
  exact hA.not_neg hx h3

/-- Closure under positive rational scaling. -/
theorem Half.qsmul (hA : Half A) {x : ℝ} (hx : x ∈ A) {q : ℚ} (hq : 0 < q) : (q : ℝ) * x ∈ A := by
  have hnum : 0 < q.num := Rat.num_pos.2 hq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q.num = (m : ℤ) + 1 := ⟨(q.num - 1).toNat, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, q.den = d + 1 := ⟨q.den - 1, by have := q.den_pos; omega⟩
  have h1 := hA.nsmul (hA.div hx d) m
  have hq' : (q : ℝ) = ((m : ℝ) + 1) / ((d : ℝ) + 1) := by
    rw [← Rat.num_div_den q]
    push_cast
    rw [hm, hd]
    push_cast
    ring
  rw [hq']
  convert h1 using 1
  ring

theorem Half.volume_pos (hA : Half A) (hm : MeasurableSet A) : 0 < volume A := by
  by_contra h
  push Not at h
  have h0 : volume A = 0 := le_antisymm h (zero_le)
  have hneg : volume (-A) = 0 := by rw [Measure.measure_neg]; exact h0
  have hcov : (univ : Set ℝ) ⊆ A ∪ -A ∪ {0} := by
    intro x _
    by_cases hx : x = 0
    · exact Or.inr hx
    · by_cases hxA : x ∈ A
      · exact Or.inl (Or.inl hxA)
      · exact Or.inl (Or.inr (by
          show -x ∈ A
          by_contra h2
          exact hxA ((hA.part x hx).2 h2)))
  have := measure_mono (μ := volume) hcov
  rw [Real.volume_univ] at this
  have h2 : volume (A ∪ -A ∪ {0}) = 0 := by
    apply le_antisymm _ zero_le
    calc volume (A ∪ -A ∪ {0}) ≤ volume (A ∪ -A) + volume ({0} : Set ℝ) := measure_union_le _ _
      _ ≤ volume A + volume (-A) + volume ({0} : Set ℝ) := by
          gcongr
          exact measure_union_le _ _
      _ = 0 := by rw [h0, hneg, Real.volume_singleton]; simp
  rw [h2] at this
  exact absurd this (by simp)

/-- Some section `A ∩ (c - A)` has positive measure. -/
theorem exists_section_pos (hm : MeasurableSet A) (hpos : 0 < volume A) :
    ∃ c : ℝ, 0 < volume (A ∩ (fun y => c - y) ⁻¹' A) := by
  by_contra h
  push Not at h
  have hzero : ∀ c : ℝ, ∫⁻ y, A.indicator 1 y * A.indicator 1 (c - y) = 0 := by
    intro c
    have h1 : (fun y => A.indicator (1 : ℝ → ℝ≥0∞) y * A.indicator 1 (c - y)) =
        (A ∩ (fun y => c - y) ⁻¹' A).indicator 1 := by
      funext y
      by_cases hy : y ∈ A <;> by_cases hy' : c - y ∈ A <;>
        simp [indicator, hy, hy', mem_inter_iff, mem_preimage]
    have hS : MeasurableSet (A ∩ (fun y => c - y) ⁻¹' A) :=
      hm.inter (hm.preimage (measurable_const.sub measurable_id))
    rw [h1, lintegral_indicator_one hS]
    exact le_antisymm (h c) zero_le
  have hmeas : Measurable (Function.uncurry fun (c y : ℝ) =>
      A.indicator (1 : ℝ → ℝ≥0∞) y * A.indicator 1 (c - y)) := by
    apply Measurable.mul
    · exact (measurable_one.indicator hm).comp measurable_snd
    · exact (measurable_one.indicator hm).comp (measurable_fst.sub measurable_snd)
  have hswap := lintegral_lintegral_swap (μ := volume) (ν := volume) hmeas.aemeasurable
  simp only [hzero, lintegral_zero] at hswap
  have hinner : ∀ y : ℝ, ∫⁻ c, A.indicator (1 : ℝ → ℝ≥0∞) y * A.indicator 1 (c - y) =
      A.indicator 1 y * volume A := by
    intro y
    rw [lintegral_const_mul' _ _ (by by_cases hy : y ∈ A <;> simp [indicator, hy])]
    congr 1
    rw [lintegral_sub_right_eq_self (fun c => A.indicator (1 : ℝ → ℝ≥0∞) c) y,
      lintegral_indicator_one hm]
  simp only [hinner] at hswap
  rw [lintegral_mul_const _ (measurable_one.indicator hm), lintegral_indicator_one hm] at hswap
  exact (mul_ne_zero hpos.ne' hpos.ne') hswap.symm

/-- `A` contains an open interval around a nonzero point. -/
theorem Half.exists_ball (hA : Half A) (hm : MeasurableSet A) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ δ > 0, Metric.ball c δ ⊆ A := by
  obtain ⟨c, hc⟩ := exists_section_pos hm (hA.volume_pos hm)
  set E := A ∩ (fun y => c - y) ⁻¹' A
  have hE : MeasurableSet E := hm.inter (hm.preimage (measurable_const.sub measurable_id : Measurable fun y : ℝ => c - y))
  have hst := Measure.sub_mem_nhds_zero_of_addHaar_pos volume E hE hc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hst
  have hsub : Metric.ball c δ ⊆ A := by
    intro z hz
    have : z - c ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, ← Real.dist_eq]
      exact hz
    obtain ⟨e₁, he₁, e₂, he₂, hd⟩ := hball this
    have h := hA.add e₁ he₁.1 (c - e₂) he₂.2
    have : e₁ + (c - e₂) = z := by
      have : e₁ - e₂ = z - c := hd
      linarith
    rwa [this] at h
  refine ⟨c, ?_, δ, hδ, hsub⟩
  rintro rfl
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hc.ne'
  have h2 : (0 : ℝ) - x ∈ A := hx.2
  rw [zero_sub] at h2
  exact hA.not_neg hx.1 h2

/-- An interval of positive (or negative) numbers in `A` spreads to the whole half-line. -/
theorem Half.spread (hA : Half A) {c δ : ℝ} (hδ : 0 < δ) (hball : Metric.ball c δ ⊆ A) {y : ℝ}
    (hy : 0 < y * c) : y ∈ A := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  -- choose a positive rational `r` with `|r y - c| < δ`
  have hpos : 0 < c / y := by
    have : c / y = (y * c) / (y * y) := by field_simp
    rw [this]
    exact div_pos hy (mul_self_pos.2 hy0)
  set ε := min (c / y) (δ / |y|)
  have hε : 0 < ε := lt_min hpos (div_pos hδ (abs_pos.2 hy0))
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show c / y - ε < c / y + ε by linarith)
  have hr0 : (0 : ℝ) < r := by
    have := min_le_left (c / y) (δ / |y|)
    linarith
  have hmem : (r : ℝ) * y ∈ A := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : |(r : ℝ) - c / y| < δ / |y| := by
      rw [abs_lt]
      have := min_le_right (c / y) (δ / |y|)
      constructor <;> linarith
    have h2 : (r : ℝ) * y - c = ((r : ℝ) - c / y) * y := by field_simp
    rw [h2, abs_mul]
    calc |(r : ℝ) - c / y| * |y| < δ / |y| * |y| :=
          mul_lt_mul_of_pos_right h1 (abs_pos.2 hy0)
      _ = δ := by field_simp
  have hq : (0 : ℚ) < r⁻¹ := inv_pos.2 (by exact_mod_cast hr0)
  have := hA.qsmul hmem hq
  push_cast at this
  rwa [← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul] at this

/-- **An additive Borel half of the nonzero reals containing a positive number is the open
positive half-line.** -/
theorem Half.eq_Ioi (hA : Half A) (hm : MeasurableSet A) {T : ℝ} (hT : 0 < T) (hTA : T ∈ A) :
    A = Ioi 0 := by
  obtain ⟨c, hc0, δ, hδ, hball⟩ := hA.exists_ball hm
  have hcpos : 0 < c := by
    rcases lt_or_gt_of_ne hc0 with hneg | hpos
    · exfalso
      have : -T ∈ A := hA.spread hδ hball (by nlinarith)
      exact hA.not_neg hTA this
    · exact hpos
  ext y
  constructor
  · intro hy
    rcases lt_trichotomy y 0 with hlt | heq | hgt
    · exfalso
      have : -y ∈ A := hA.spread hδ hball (by nlinarith)
      exact hA.not_neg hy this
    · exact absurd (heq ▸ hy) hA.zero
    · exact hgt
  · intro hy
    exact hA.spread hδ hball (mul_pos hy hcpos)

end IGBlueprint.Lib.N29_2
