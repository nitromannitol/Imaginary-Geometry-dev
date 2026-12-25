import IGBlueprint.Lib.PrintedP4Full3Root

/-! The record of a line up to an earlier time is a measurable function of the earlier time and
of the record up to a later time, for a boundary line which is continuous and for a fine
interior line. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib

/-! ### Boundary lines -/

/-- Rational times just below `x`. -/
def ratBelow (x : ℝ≥0) (n : ℕ) : ℚ≥0 := (⌊x * (n + 1)⌋₊ : ℚ≥0) / (n + 1)

theorem coe_ratBelow (x : ℝ≥0) (n : ℕ) :
    ((ratBelow x n : ℚ≥0) : ℝ≥0) = (⌊x * (n + 1)⌋₊ : ℝ≥0) / (n + 1) := by
  simp [ratBelow]

theorem ratBelow_le (x : ℝ≥0) (n : ℕ) : ((ratBelow x n : ℚ≥0) : ℝ≥0) ≤ x := by
  rw [coe_ratBelow, div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

theorem tendsto_ratBelow (x : ℝ≥0) :
    Tendsto (fun n => ((ratBelow x n : ℚ≥0) : ℝ≥0)) atTop (𝓝 x) := by
  have h1 : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 x) := by
    have := (tendsto_const_nhds (x := x) (f := atTop)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    rwa [tsub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
    (fun n => ratBelow_le x n)
  have hn : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
  show x - 1 / ((n : ℝ≥0) + 1) ≤ ((ratBelow x n : ℚ≥0) : ℝ≥0)
  rw [coe_ratBelow, tsub_le_iff_right, ← add_div, le_div_iff₀ hn]
  exact (Nat.lt_floor_add_one _).le

theorem measurable_eval_ratBelow (n : ℕ) :
    Measurable fun p : (ℚ≥0 → ℂ) × ℝ≥0 => p.1 (ratBelow p.2 n) := by
  have h : Measurable fun x : ℝ≥0 => ⌊x * (n + 1)⌋₊ :=
    Nat.measurable_floor.comp (measurable_id.mul_const _)
  have he : Measurable fun y : (ℚ≥0 → ℂ) × ℕ => y.1 ((y.2 : ℚ≥0) / (n + 1)) :=
    measurable_from_prod_countable_left fun m => by
      show Measurable fun f : (ℚ≥0 → ℂ) => f ((m : ℚ≥0) / (n + 1))
      exact measurable_pi_apply _
  exact he.comp (measurable_fst.prodMk (h.comp measurable_snd))

/-- The record up to `t`, read from a record up to a later time. -/
def cutL (t : ℝ≥0∞) (x : ℝ≥0∞ × (ℚ≥0 → ℂ)) : ℝ≥0∞ × (ℚ≥0 → ℂ) :=
  (if x.1 ≤ t then x.1 else ⊤,
    fun q => if ((q : ℝ≥0) : ℝ≥0∞) ≤ min t x.1 then x.2 q
      else limUnder atTop (fun n => x.2 (ratBelow (min t x.1).toNNReal n)))

theorem measurable_cutL :
    Measurable fun p : ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ)) => cutL p.1 p.2 := by
  refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_snd.fst measurable_fst) measurable_snd.fst
      measurable_const
  have hm : Measurable fun p : ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ)) => min p.1 p.2.1 :=
    measurable_fst.min measurable_snd.fst
  refine Measurable.ite (measurableSet_le measurable_const hm)
    ((measurable_pi_apply q).comp measurable_snd.snd) ?_
  refine (StronglyMeasurable.limUnder (f := fun n (p : ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) =>
    p.2.2 (ratBelow (min p.1 p.2.1).toNNReal n)) fun n => ?_).measurable
  exact ((measurable_eval_ratBelow n).comp
    (measurable_snd.snd.prodMk hm.ennreal_toNNReal)).stronglyMeasurable

theorem cutL_linePast {Ω : Type} (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (ω : Ω)
    (hc : ContinuousOn (η ω) {u : ℝ≥0 | (u : ℝ≥0∞) ≤ ζ ω}) (t T : ℝ≥0∞) (h : t < T) :
    cutL t (linePast η ζ T ω) = linePast η ζ t ω := by
  have h1 : (linePast η ζ T ω).1 ≤ t ↔ ζ ω ≤ t := by
    unfold linePast
    dsimp only
    split_ifs with hT
    · rfl
    · exact ⟨fun c => absurd (top_le_iff.1 c ▸ h) not_top_lt, fun c => absurd (c.trans h.le) hT⟩
  have h2 : min t (linePast η ζ T ω).1 = min t (ζ ω) := by
    unfold linePast
    dsimp only
    split_ifs with hT
    · rfl
    · rw [min_top_right, min_eq_left (h.le.trans (not_le.1 hT).le)]
  refine Prod.ext ?_ (funext fun q => ?_)
  · show (if _ then _ else _) = if ζ ω ≤ t then ζ ω else ⊤
    by_cases hz : ζ ω ≤ t
    · rw [ite_eq_left (h1.2 hz), ite_eq_left hz]
      show (if ζ ω ≤ T then ζ ω else ⊤) = ζ ω
      rw [ite_eq_left (hz.trans h.le)]
    · rw [ite_eq_right (mt h1.1 hz), ite_eq_right hz]
  · show (if ((q : ℝ≥0) : ℝ≥0∞) ≤ min t (linePast η ζ T ω).1 then _ else _)
      = η ω (min (min ((q : ℝ≥0) : ℝ≥0∞) t) (ζ ω)).toNNReal
    rw [h2]
    split_ifs with hq
    · show η ω (min (min ((q : ℝ≥0) : ℝ≥0∞) T) (ζ ω)).toNNReal = _
      have a1 : ((q : ℝ≥0) : ℝ≥0∞) ≤ t := hq.trans (min_le_left _ _)
      rw [min_eq_left (a1.trans h.le), min_eq_left a1]
    · have hm : min t (ζ ω) < ((q : ℝ≥0) : ℝ≥0∞) := not_le.1 hq
      set m : ℝ≥0 := (min t (ζ ω)).toNNReal with hmdef
      have hmt : (m : ℝ≥0∞) = min t (ζ ω) := ENNReal.coe_toNNReal (ne_top_of_lt hm)
      have hr : ∀ n, (((ratBelow m n : ℚ≥0) : ℝ≥0) : ℝ≥0∞) ≤ min t (ζ ω) := fun n => by
        rw [← hmt]
        exact ENNReal.coe_le_coe.2 (ratBelow_le _ _)
      have e : ∀ n, (linePast η ζ T ω).2 (ratBelow m n) = η ω ((ratBelow m n : ℚ≥0) : ℝ≥0) := by
        intro n
        show η ω (min (min _ T) (ζ ω)).toNNReal = _
        rw [min_eq_left (((hr n).trans (min_le_left _ _)).trans h.le),
          min_eq_left ((hr n).trans (min_le_right _ _)), ENNReal.toNNReal_coe]
      have hlim : Tendsto (fun n => η ω ((ratBelow m n : ℚ≥0) : ℝ≥0)) atTop (𝓝 (η ω m)) := by
        have hmS : m ∈ {u : ℝ≥0 | (u : ℝ≥0∞) ≤ ζ ω} := by
          show (m : ℝ≥0∞) ≤ ζ ω
          rw [hmt]
          exact min_le_right _ _
        refine (hc m hmS).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_ratBelow m, ?_⟩)
        exact Eventually.of_forall fun n => (hr n).trans (min_le_right _ _)
      rw [(hlim.congr fun n => (e n).symm).limUnder_eq]
      have : min (min ((q : ℝ≥0) : ℝ≥0∞) t) (ζ ω) = min t (ζ ω) := by
        rw [min_assoc, min_eq_right hm.le]
      rw [this]

/-! ### Interior lines -/

/-- Rational times just below a real time. -/
def ratUnder (t : ℝ) (n : ℕ) : ℚ := (⌊t * (n + 1)⌋ : ℚ) / (n + 1)

theorem coe_ratUnder (t : ℝ) (n : ℕ) :
    ((ratUnder t n : ℚ) : ℝ) = (⌊t * (n + 1)⌋ : ℝ) / (n + 1) := by
  simp [ratUnder]

theorem ratUnder_le (t : ℝ) (n : ℕ) : ((ratUnder t n : ℚ) : ℝ) ≤ t := by
  rw [coe_ratUnder, div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem tendsto_ratUnder (t : ℝ) : Tendsto (fun n => ((ratUnder t n : ℚ) : ℝ)) atTop (𝓝 t) := by
  have h1 : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
    (fun n => ratUnder_le t n)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  show t - 1 / ((n : ℝ) + 1) ≤ ((ratUnder t n : ℚ) : ℝ)
  rw [coe_ratUnder, le_div_iff₀ hn, sub_mul, one_div_mul_cancel hn.ne']
  linarith [Int.lt_floor_add_one (t * ((n : ℝ) + 1))]

theorem measurable_eval_ratUnder (n : ℕ) :
    Measurable fun p : (ℚ → ℂ) × ℝ => p.1 (ratUnder p.2 n) := by
  have h : Measurable fun t : ℝ => ⌊t * (n + 1)⌋ :=
    Int.measurable_floor.comp (measurable_id.mul_const _)
  have he : Measurable fun y : (ℚ → ℂ) × ℤ => y.1 ((y.2 : ℚ) / (n + 1)) :=
    measurable_from_prod_countable_left fun m => by
      show Measurable fun f : (ℚ → ℂ) => f ((m : ℚ) / (n + 1))
      exact measurable_pi_apply _
  exact he.comp (measurable_fst.prodMk (h.comp measurable_snd))

/-- The lifted logarithm up to ray time `t`, read from one up to a later time. -/
def cutR (t : ℝ) (g : ℚ → ℂ) (q : ℚ) : ℂ :=
  if (q : ℝ) ≤ t then g q
  else if ∃ r : ℚ, t < r ∧ g r ≠ 0 then limUnder atTop (fun n => g (ratUnder t n)) else 0

theorem measurable_cutR : Measurable fun p : ℝ × (ℚ → ℂ) => cutR p.1 p.2 := by
  refine measurable_pi_iff.2 fun q => ?_
  have hg : ∀ r : ℚ, Measurable fun p : ℝ × (ℚ → ℂ) => p.2 r := fun r =>
    (measurable_pi_apply r).comp measurable_snd
  refine Measurable.ite (measurableSet_le measurable_const measurable_fst) (hg q)
    (Measurable.ite ?_ ?_ measurable_const)
  · simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun r => ?_
    exact (measurableSet_lt measurable_fst measurable_const).inter
      (hg r (measurableSet_singleton 0)).compl
  refine (StronglyMeasurable.limUnder (f := fun n (p : ℝ × (ℚ → ℂ)) => p.2 (ratUnder p.1 n))
    fun n => ?_).measurable
  exact ((measurable_eval_ratUnder n).comp
    (measurable_snd.prodMk measurable_fst)).stronglyMeasurable

/-- `F` on an initial set of times `I` without a largest element, continuous there, not constantly
zero on any interval of it, and zero outside. Then `F (min q t)` is recovered from `F (min q T)`. -/
theorem cutR_min (I : Set ℝ) (F : ℝ → ℂ) (hdown : ∀ s t : ℝ, s ≤ t → t ∈ I → s ∈ I)
    (hopen : ∀ t ∈ I, ∃ s ∈ I, t < s) (hc : ContinuousOn F I) (h0 : ∀ t ∉ I, F t = 0)
    (hne : ∀ a b : ℝ, a < b → b ∈ I → ∃ u : ℚ, (u : ℝ) ∈ Ioo a b ∧ F u ≠ 0)
    (t : ℝ) (m : ℝ → ℝ) (hm : ∀ q : ℝ, q ≤ t → m q = q) (hm' : ∀ q : ℝ, t < q → t < m q)
    (hT : ∃ T : ℝ, t < T ∧ ∀ q ≤ T, m q = q)
    (g : ℚ → ℂ) (hg : ∀ q : ℚ, g q = F (m q)) (q : ℚ) : cutR t g q = F (min (q : ℝ) t) := by
  unfold cutR
  split_ifs with hq hlive
  · rw [hg, hm _ hq, min_eq_left hq]
  · rw [min_eq_right (not_le.1 hq).le]
    have htI : t ∈ I := by
      obtain ⟨r, hr, hgr⟩ := hlive
      by_contra h
      refine hgr ?_
      rw [hg]
      exact h0 _ fun c => h (hdown _ _ (hm' _ hr).le c)
    have hmem : ∀ n, ((ratUnder t n : ℚ) : ℝ) ∈ I := fun n => hdown _ _ (ratUnder_le t n) htI
    have hlim : Tendsto (fun n => F (ratUnder t n)) atTop (𝓝 (F t)) :=
      (hc t htI).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_ratUnder t, Eventually.of_forall hmem⟩)
    refine (hlim.congr fun n => ?_).limUnder_eq
    rw [hg, hm _ (ratUnder_le t n)]
  · rw [min_eq_right (not_le.1 hq).le]
    by_cases htI : t ∈ I
    swap
    · exact (h0 t htI).symm
    obtain ⟨s, hsI, hts⟩ := hopen t htI
    obtain ⟨T, htT, hmT⟩ := hT
    obtain ⟨u, hu, hFu⟩ := hne t (min s T) (lt_min hts htT) (hdown _ _ (min_le_left _ _) hsI)
    refine absurd ⟨u, hu.1, ?_⟩ hlive
    rwa [hg, hmT _ (hu.2.le.trans (min_le_right _ _))]

end IGBlueprint.PrintedIV
