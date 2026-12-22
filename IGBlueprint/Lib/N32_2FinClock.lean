import IGBlueprint.Lib.N32_2FinDefs

/-!
# Node 32.2, step 4: the clock

The curve `η` has no double points except on a null set and fills a set with interior points in every time interval. The area
`V a b` of a time interval is then additive, positive and small for short intervals. So the signed area counted from the time
`t₀` is an increasing continuous function, and it is onto `ℝ` since both sides of `t₀` have infinite area.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N32_2Fin

/-- The area of a time interval. -/
def ivl (η : ℝ → ℂ) (a b : ℝ) : ℝ := (volume (η '' Icc a b)).toReal

section Clock

variable {η : ℝ → ℂ}

theorem ivl_top (hη : Continuous η) (a b : ℝ) : volume (η '' Icc a b) ≠ ⊤ :=
  (isCompact_Icc.image hη).measure_lt_top.ne

theorem ivl_nonneg (a b : ℝ) : 0 ≤ ivl η a b := ENNReal.toReal_nonneg

theorem ivl_of_le {a b : ℝ} (h : b ≤ a) : ivl η a b = 0 := by
  have : volume (η '' Icc a b) = 0 := by
    refine Set.Subsingleton.measure_zero ?_ _
    exact (subsingleton_Icc_of_ge h).image η
  rw [ivl, this, ENNReal.toReal_zero]

theorem ivl_add (hη : Continuous η) (hd : volume {p | ∃ s t, s ≠ t ∧ η s = p ∧ η t = p} = 0) {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) : ivl η a c = ivl η a b + ivl η b c := by
  have h1 : η '' Icc a c = η '' Icc a b ∪ η '' Icc b c := by rw [← image_union, Icc_union_Icc_eq_Icc hab hbc]
  have h2 : volume (η '' Icc a b ∩ η '' Icc b c) = 0 := by
    refine measure_mono_null (t := {p | ∃ s t, s ≠ t ∧ η s = p ∧ η t = p} ∪ {η b}) ?_
      (measure_union_null hd (measure_singleton _))
    rintro x ⟨⟨s, hs, h1⟩, t, ht, h2⟩
    rcases eq_or_ne s t with rfl | hst
    · right; rw [← h1, le_antisymm hs.2 ht.1]; rfl
    · exact Or.inl ⟨s, t, hst, h1, h2⟩
  have h3 := measure_union_add_inter (μ := volume) (η '' Icc a b) (isCompact_Icc.image hη).isClosed.measurableSet
    (t := η '' Icc b c)
  rw [h2, add_zero, ← h1] at h3
  rw [ivl, h3, ENNReal.toReal_add (ivl_top hη _ _) (ivl_top hη _ _)]; rfl

theorem ivl_pos (hη : Continuous η) (hi : ∀ s t, s < t → (interior (η '' Icc s t)).Nonempty) {a b : ℝ} (hab : a < b) :
    0 < ivl η a b :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ (hi a b hab)).ne' (ivl_top hη _ _)

/-- Short time intervals have small area. -/
theorem ivl_small (hη : Continuous η) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b, t - δ < a → b < t + δ → ivl η a b < ε := by
  have h0 : volume ({η t} : Set ℂ) < ENNReal.ofReal ε := by rw [measure_singleton]; exact ENNReal.ofReal_pos.2 hε
  obtain ⟨U, hU, hUo, hlt⟩ := Set.exists_isOpen_lt_of_lt _ _ h0
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 ((hUo.preimage hη).mem_nhds (hU rfl))
  refine ⟨δ, hδ, fun a b ha hb' => ?_⟩
  have h1 : volume (η '' Icc a b) < ENNReal.ofReal ε := by
    refine (measure_mono (image_subset_iff.2 fun s hs => hb ?_)).trans_lt hlt
    rw [Real.ball_eq_Ioo]; exact ⟨ha.trans_le hs.1, hs.2.trans_lt hb'⟩
  exact (ENNReal.lt_ofReal_iff_toReal_lt (ivl_top hη _ _)).1 h1

/-- The signed area counted from the time `t₀`. -/
def sgn (η : ℝ → ℂ) (t₀ t : ℝ) : ℝ := ivl η t₀ t - ivl η t t₀

theorem sgn_sub (hη : Continuous η) (hd : volume {p | ∃ s t, s ≠ t ∧ η s = p ∧ η t = p} = 0) (t₀ : ℝ) {s t : ℝ}
    (hst : s ≤ t) : sgn η t₀ t - sgn η t₀ s = ivl η s t := by
  unfold sgn
  rcases le_total t₀ s with h | h
  · rw [ivl_of_le h, ivl_of_le (h.trans hst), ivl_add hη hd h hst]; ring
  rcases le_total t₀ t with h' | h'
  · rw [ivl_of_le h, ivl_of_le h', ivl_add hη hd h h']; ring
  · rw [ivl_of_le h, ivl_of_le h', ivl_add hη hd hst h']; ring

theorem sgn_cont (hη : Continuous η) (hd : volume {p | ∃ s t, s ≠ t ∧ η s = p ∧ η t = p} = 0) (t₀ : ℝ) :
    Continuous (sgn η t₀) := by
  refine Metric.continuous_iff.2 fun t ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := ivl_small hη t hε
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [Real.dist_eq, abs_lt] at hs ⊢
  rcases le_total s t with hst | hst
  · have h1 := h s t (by linarith) (by linarith)
    have h2 := sgn_sub hη hd t₀ hst
    have h3 := ivl_nonneg (η := η) s t
    constructor <;> linarith
  · have h1 := h t s (by linarith) (by linarith)
    have h2 := sgn_sub hη hd t₀ hst
    have h3 := ivl_nonneg (η := η) t s
    constructor <;> linarith

/-- Increasing time intervals which fill a set of infinite area have unbounded area. -/
theorem ivl_large (hη : Continuous η) {a b : ℕ → ℝ} (ha : Antitone a) (hb : Monotone b) {J : Set ℝ}
    (hJ : J ⊆ ⋃ n, Icc (a n) (b n)) (h : volume (η '' J) = ⊤) (M : ℝ) : ∃ n, M ≤ ivl η (a n) (b n) := by
  by_contra hcon
  push Not at hcon
  have h1 : volume (⋃ n, η '' Icc (a n) (b n)) ≤ ENNReal.ofReal M := by
    have hm : Monotone fun n => η '' Icc (a n) (b n) := fun m n hmn => image_mono (Icc_subset_Icc (ha hmn) (hb hmn))
    rw [hm.measure_iUnion]
    exact iSup_le fun n => ((ENNReal.lt_ofReal_iff_toReal_lt (ivl_top hη _ _)).2 (hcon n)).le
  have h2 : volume (η '' J) ≤ ENNReal.ofReal M := by
    refine (measure_mono ?_).trans h1
    rw [← image_iUnion]; exact image_mono hJ
  rw [h] at h2
  exact ENNReal.ofReal_ne_top (top_le_iff.1 h2)

end Clock

/-- **Step 4: the clock.** -/
theorem clockStep : ClockStep := by
  intro η hη hi hd t₀ hlo hhi
  have hmono : StrictMono (sgn η t₀) := fun s t hst => by
    have h1 := sgn_sub hη hd t₀ hst.le
    have h2 := ivl_pos hη hi hst
    linarith
  have hsurj : Function.Surjective (sgn η t₀) := fun y => by
    refine mem_range_of_exists_le_of_exists_ge (sgn_cont hη hd t₀) ?_ ?_
    · obtain ⟨n, hn⟩ := ivl_large hη (a := fun n => t₀ - n) (b := fun _ => t₀) (J := Iic t₀)
        (fun m n hmn => by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
                           show t₀ - n ≤ t₀ - m; linarith) monotone_const
        (fun t ht => by obtain ⟨n, hn⟩ := exists_nat_ge (t₀ - t)
                        exact mem_iUnion.2 ⟨n, by linarith, ht⟩) hlo (-y)
      refine ⟨t₀ - n, ?_⟩
      have h1 := ivl_of_le (η := η) (a := t₀) (b := t₀ - n) (by linarith [n.cast_nonneg (α := ℝ)])
      unfold sgn; linarith
    · obtain ⟨n, hn⟩ := ivl_large hη (a := fun _ => t₀) (b := fun n => t₀ + n) (J := Ici t₀) antitone_const
        (fun m n hmn => by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
                           show t₀ + m ≤ t₀ + n; linarith)
        (fun t ht => by obtain ⟨n, hn⟩ := exists_nat_ge (t - t₀)
                        exact mem_iUnion.2 ⟨n, ht, by linarith⟩) hhi y
      refine ⟨t₀ + n, ?_⟩
      have h1 := ivl_of_le (η := η) (a := t₀ + n) (b := t₀) (by linarith [n.cast_nonneg (α := ℝ)])
      unfold sgn; linarith
  refine ⟨StrictMono.orderIsoOfSurjective _ hmono hsurj, sub_self _, fun s t hst => ?_⟩
  show _ = ENNReal.ofReal (sgn η t₀ t - sgn η t₀ s)
  rw [sgn_sub hη hd t₀ hst, ivl, ENNReal.ofReal_toReal (ivl_top hη _ _)]

end IGBlueprint.Lib.N32_2Fin
