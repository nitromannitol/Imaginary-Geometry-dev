import IGBlueprint.Lib.N32_2FinDefs

/-!
# Node 32.2, step 8: the contour is read from the order of its marks

The marks `q k` are visited at the dense times `T k`, and the curve is parametrized by area. So `T j - T i` is the area of the
closure of the marks between `i` and `j`, which is a measurable function of the order of the marks (`ara`). With `T i₀ = 0`
this gives all times (`tim`), and the curve at the time `t` is the limit of marks whose times are close to `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N32_2Fin

open IGBlueprint

/-- The labels between `i` and `j`. -/
def btw (C : ℕ → ℕ → Bool) (i j : ℕ) : Set ℕ := {k | C k i = false ∧ C j k = false}

/-- The area of the closure of the marks between `i` and `j`. -/
def ara (q : ℕ → ℂ) (C : ℕ → ℕ → Bool) (i j : ℕ) : ℝ := (volume (closure (q '' btw C i j))).toReal

/-- The time of the mark `i`, counted from the mark `i₀`. -/
def tim (q : ℕ → ℂ) (i₀ : ℕ) (C : ℕ → ℕ → Bool) (i : ℕ) : ℝ := ara q C i₀ i - ara q C i i₀

theorem meas_entry (i j : ℕ) (b : Bool) : MeasurableSet {C : ℕ → ℕ → Bool | C i j = b} := by
  have h : Measurable fun C : ℕ → ℕ → Bool => C i j := (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact h (measurableSet_singleton b)

theorem meas_ara (q : ℕ → ℂ) (i j : ℕ) : Measurable fun C => ara q C i j := by
  have hs : MeasurableSet {x : (ℕ → ℕ → Bool) × ℂ | x.2 ∈ closure (q '' btw x.1 i j)} := by
    have e : {x : (ℕ → ℕ → Bool) × ℂ | x.2 ∈ closure (q '' btw x.1 i j)} =
        ⋂ n : ℕ, ⋃ k : ℕ, ({C : ℕ → ℕ → Bool | C k i = false} ∩ {C | C j k = false}) ×ˢ Metric.ball (q k) (1 / (n + 1)) := by
      ext ⟨C, z⟩
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_prod, mem_inter_iff, Metric.mem_ball]
      rw [Metric.mem_closure_iff]
      constructor
      · intro h n
        obtain ⟨_, ⟨k, hk, rfl⟩, hd⟩ := h (1 / (n + 1)) Nat.one_div_pos_of_nat
        exact ⟨k, hk, hd⟩
      · intro h ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨k, hk, hd⟩ := h n
        exact ⟨q k, ⟨k, hk, rfl⟩, hd.trans hn⟩
    rw [e]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
      ((meas_entry k i false).inter (meas_entry j k false)).prod measurableSet_ball
  exact (measurable_measure_prodMk_left (ν := volume) hs).ennreal_toReal

theorem meas_tim (q : ℕ → ℂ) (i₀ i : ℕ) : Measurable fun C => tim q i₀ C i := (meas_ara q i₀ i).sub (meas_ara q i i₀)

/-- The label `k` is good for the time `t` with precision `n`, or there is no good label. -/
def nearMark (q : ℕ → ℂ) (i₀ : ℕ) (t : ℝ) (n : ℕ) (C : ℕ → ℕ → Bool) (k : ℕ) : Prop :=
  |tim q i₀ C k - t| < 1 / (n + 1) ∨ ∀ m, ¬ |tim q i₀ C m - t| < 1 / (n + 1)

theorem near_ex (q : ℕ → ℂ) (i₀ : ℕ) (t : ℝ) (n : ℕ) (C : ℕ → ℕ → Bool) : ∃ k, nearMark q i₀ t n C k := by
  by_cases h : ∃ k, |tim q i₀ C k - t| < 1 / (n + 1)
  · exact h.imp fun k hk => Or.inl hk
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

open scoped Classical in
/-- The first good label. -/
def fstMark (q : ℕ → ℂ) (i₀ : ℕ) (t : ℝ) (n : ℕ) (C : ℕ → ℕ → Bool) : ℕ := Nat.find (near_ex q i₀ t n C)

theorem meas_fstMark (q : ℕ → ℂ) (i₀ : ℕ) (t : ℝ) (n : ℕ) : Measurable (fstMark q i₀ t n) := by
  classical
  have h1 : ∀ k, MeasurableSet {C : ℕ → ℕ → Bool | |tim q i₀ C k - t| < 1 / (n + 1)} := fun k =>
    measurableSet_lt (continuous_abs.measurable.comp ((meas_tim q i₀ k).sub_const t)) measurable_const
  refine measurable_find _ fun k => ?_
  have e : {C | nearMark q i₀ t n C k} = {C | |tim q i₀ C k - t| < 1 / (n + 1)} ∪ ⋂ m, {C | |tim q i₀ C m - t| < 1 / (n + 1)}ᶜ := by
    ext C; simp only [nearMark, mem_ofPred_eq, mem_union, mem_iInter, mem_compl_iff]
  rw [e]
  exact (h1 k).union (MeasurableSet.iInter fun m => (h1 m).compl)

/-- The curve read from the order of the marks. -/
def rdr (q : ℕ → ℂ) (i₀ : ℕ) (C : ℕ → ℕ → Bool) (t : ℝ) : ℂ :=
  (limsup (fun n => (q (fstMark q i₀ t n C)).re) atTop : ℝ) + (limsup (fun n => (q (fstMark q i₀ t n C)).im) atTop : ℝ) * Complex.I

theorem meas_rdr (q : ℕ → ℂ) (i₀ : ℕ) (t : ℝ) : Measurable fun C => rdr q i₀ C t := by
  have h : ∀ n, Measurable fun C => q (fstMark q i₀ t n C) := fun n => (measurable_of_countable q).comp (meas_fstMark q i₀ t n)
  exact (Complex.measurable_ofReal.comp (Measurable.limsup fun n => Complex.measurable_re.comp (h n))).add
    ((Complex.measurable_ofReal.comp (Measurable.limsup fun n => Complex.measurable_im.comp (h n))).mul_const _)

section Curve

variable {q : ℕ → ℂ} {C : ℕ → ℕ → Bool} {η : ℝ → ℂ} {T : ℕ → ℝ}

/-- The marks between `i` and `j` are dense in the time interval. -/
theorem closure_btw (hη : Continuous η) (hT : DenseRange T) (hC : ∀ i j, C i j = true ↔ T i < T j) (hq : ∀ i, η (T i) = q i)
    {i j : ℕ} (hij : T i ≤ T j) : closure (q '' btw C i j) = η '' Icc (T i) (T j) := by
  have hb : ∀ k, k ∈ btw C i j ↔ T k ∈ Icc (T i) (T j) := fun k => by
    show (C k i = false ∧ C j k = false) ↔ _
    rw [← Bool.not_eq_true, ← Bool.not_eq_true, hC, hC, not_lt, not_lt]; rfl
  refine subset_antisymm (closure_minimal ?_ (isCompact_Icc.image hη).isClosed) ?_
  · rintro _ ⟨k, hk, rfl⟩; exact ⟨T k, (hb k).1 hk, hq k⟩
  have h1 : Icc (T i) (T j) ⊆ closure (T '' btw C i j) := by
    rcases hij.eq_or_lt with h | h
    · rw [← h, Icc_self, singleton_subset_iff]
      exact subset_closure ⟨i, (hb i).2 ⟨le_rfl, hij⟩, rfl⟩
    · rw [← closure_Ioo h.ne]
      refine closure_minimal ((hT.open_subset_closure_inter isOpen_Ioo).trans (closure_mono ?_)) isClosed_closure
      rintro _ ⟨ht, k, rfl⟩
      exact ⟨k, (hb k).2 (Ioo_subset_Icc_self ht), rfl⟩
  calc η '' Icc (T i) (T j) ⊆ η '' closure (T '' btw C i j) := image_mono h1
    _ ⊆ closure (η '' (T '' btw C i j)) := image_closure_subset_closure_image hη
    _ = closure (q '' btw C i j) := by rw [image_image]; simp only [hq]

theorem ara_eq (hη : Continuous η) (hT : DenseRange T) (hC : ∀ i j, C i j = true ↔ T i < T j) (hq : ∀ i, η (T i) = q i)
    (ha : ∀ s t, s ≤ t → volume (η '' Icc s t) = ENNReal.ofReal (t - s)) (i j : ℕ) : ara q C i j = max (T j - T i) 0 := by
  rcases le_or_gt (T i) (T j) with h | h
  · rw [ara, closure_btw hη hT hC hq h, ha _ _ h, ENNReal.toReal_ofReal (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h)]
  · have e : btw C i j = ∅ := by
      refine eq_empty_of_forall_notMem fun k hk => ?_
      have h1 : ¬ T k < T i := by rw [← hC, hk.1]; exact Bool.false_ne_true
      have h2 : ¬ T j < T k := by rw [← hC, hk.2]; exact Bool.false_ne_true
      linarith
    rw [ara, e, image_empty, closure_empty, measure_empty, ENNReal.toReal_zero, max_eq_right (by linarith)]

theorem tim_eq (hη : Continuous η) (hT : DenseRange T) (hC : ∀ i j, C i j = true ↔ T i < T j) (hq : ∀ i, η (T i) = q i)
    (ha : ∀ s t, s ≤ t → volume (η '' Icc s t) = ENNReal.ofReal (t - s)) {i₀ : ℕ} (h0 : T i₀ = 0) (i : ℕ) :
    tim q i₀ C i = T i := by
  rw [tim, ara_eq hη hT hC hq ha, ara_eq hη hT hC hq ha, h0, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]

theorem fst_near (hT : DenseRange T) {i₀ : ℕ} (h : ∀ i, tim q i₀ C i = T i) (t : ℝ) (n : ℕ) :
    |T (fstMark q i₀ t n C) - t| < 1 / (n + 1) := by
  classical
  have h1 : nearMark q i₀ t n C (fstMark q i₀ t n C) := Nat.find_spec (near_ex q i₀ t n C)
  rcases h1 with h1 | h1
  · rwa [h] at h1
  · obtain ⟨m, hm⟩ := hT.exists_dist_lt t (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    refine absurd ?_ (h1 m)
    rwa [h, ← Real.dist_eq, dist_comm]

theorem rdr_eq (hη : Continuous η) (hT : DenseRange T) (hq : ∀ i, η (T i) = q i) {i₀ : ℕ} (h : ∀ i, tim q i₀ C i = T i)
    (t : ℝ) : rdr q i₀ C t = η t := by
  have h1 : Tendsto (fun n => T (fstMark q i₀ t n C)) atTop (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (fst_near hT h t n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n => q (fstMark q i₀ t n C)) atTop (𝓝 (η t)) := by
    refine ((hη.tendsto t).comp h1).congr fun n => ?_
    exact hq _
  have h3 := ((Complex.continuous_re.tendsto _).comp h2).limsup_eq
  have h4 := ((Complex.continuous_im.tendsto _).comp h2).limsup_eq
  simp only [Function.comp_def] at h3 h4
  rw [rdr, h3, h4, Complex.re_add_im]

end Curve

/-- **Step 8: the contour is read from the order of its marks.** -/
theorem readStep : ReadStep := fun q i₀ =>
  ⟨rdr q i₀, meas_rdr q i₀, fun _C _c _T hη ha hT hC hq h0 => funext fun t =>
    rdr_eq hη hT hq (tim_eq hη hT hC hq ha h0) t⟩

end IGBlueprint.Lib.N32_2Fin
