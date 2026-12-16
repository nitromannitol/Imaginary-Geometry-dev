import IGBlueprint.Lib.MathlibAll

/-!
# Node 1.1, step 5: localizing exit times

"Stop on bounds for time, `X` and `∫ dt/X`" (IG.tex 333). For a continuous adapted real process
`Y`, the capped exit time `exitT Y k = min (k, first time |Y| ≥ k)` is a stopping time for any
filtration (`isStoppingTime_exitT`): the event `exitT ≤ s` is read off countably many times in
`[0, s]` (`exists_le_iff_dense`). Before it, `|Y| ≤ k` when `|Y 0| ≤ k` (`abs_le_of_le_exitT`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N1_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A countable dense set of times in `[0, s]`, containing `s`. -/
def denseUpTo (s : ℝ≥0) : Set ℝ≥0 := insert s (range fun q : ℚ => min (Real.toNNReal q) s)

theorem countable_denseUpTo (s : ℝ≥0) : (denseUpTo s).Countable :=
  (countable_range _).insert s

theorem le_of_mem_denseUpTo {s d : ℝ≥0} (hd : d ∈ denseUpTo s) : d ≤ s := by
  rcases hd with rfl | ⟨q, rfl⟩
  · exact le_rfl
  · exact min_le_right _ _

/-- A continuous path reaches the level `k` on `[0, s]` iff it comes within `1/(n+1)` of it at
times of the countable set, for every `n`. -/
theorem exists_le_iff_dense {f : ℝ≥0 → ℝ} (hf : Continuous f) (s : ℝ≥0) (k : ℝ) :
    (∃ u ≤ s, k ≤ f u) ↔ ∀ n : ℕ, ∃ d ∈ denseUpTo s, k - 1 / ((n : ℝ) + 1) < f d := by
  constructor
  · rintro ⟨u, hus, hku⟩ n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuous_iff.1 hf u _ hpos
    rcases hus.lt_or_eq with hlt | rfl
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (u : ℝ) < min ((u : ℝ) + δ) s from
        lt_min (by linarith) (by exact_mod_cast hlt))
      have hq0 : (0 : ℝ) ≤ q := le_trans u.2 hq1.le
      have hqs : (q : ℝ) ≤ s := (hq2.trans_le (min_le_right _ _)).le
      have hd : min (Real.toNNReal q) s = Real.toNNReal q := by
        apply min_eq_left
        rw [Real.toNNReal_le_iff_le_coe]
        exact hqs
      refine ⟨Real.toNNReal q, by rw [← hd]; exact mem_insert_of_mem _ ⟨q, rfl⟩, ?_⟩
      have hdist : dist (Real.toNNReal q) u < δ := by
        rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_of_nonneg (by linarith)]
        have := hq2.trans_le (min_le_left _ _)
        linarith
      have := hδf _ hdist
      rw [Real.dist_eq] at this
      have := (abs_lt.1 this).1
      linarith
    · exact ⟨u, mem_insert _ _, by linarith⟩
  · intro h
    obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (show (0 : ℝ≥0) ≤ s by simp))
      hf.continuousOn
    refine ⟨u, hu.2, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    obtain ⟨d, hd, hdk⟩ := h n
    have := hmax ⟨show (0 : ℝ≥0) ≤ d by simp, le_of_mem_denseUpTo hd⟩
    simp only [mem_setOf_eq] at this
    linarith

/-- The exit time of `|Y|` from `[0, k)`, capped at `k`. -/
def exitT (Y : ℝ≥0 → Ω → ℝ) (k : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf ({s | (k : ℝ) ≤ |Y s ω|} ∪ {k})

theorem exitT_mem {Y : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (Y · ω)) (k : ℝ≥0) (ω : Ω) :
    exitT Y k ω ∈ ({s | (k : ℝ) ≤ |Y s ω|} ∪ {k}) := by
  refine IsClosed.csInf_mem ?_ ⟨k, Or.inr rfl⟩ (OrderBot.bddBelow _)
  exact (isClosed_le continuous_const (hc ω).abs).union isClosed_singleton

theorem exitT_le (Y : ℝ≥0 → Ω → ℝ) (k : ℝ≥0) (ω : Ω) : exitT Y k ω ≤ k :=
  csInf_le (OrderBot.bddBelow _) (Or.inr rfl)

theorem exitT_le_iff {Y : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (Y · ω)) (k s : ℝ≥0) (ω : Ω) :
    exitT Y k ω ≤ s ↔ k ≤ s ∨ ∃ u ≤ s, (k : ℝ) ≤ |Y u ω| := by
  constructor
  · intro h
    rcases exitT_mem hc k ω with hm | hm
    · exact Or.inr ⟨_, h, hm⟩
    · rw [mem_singleton_iff] at hm
      exact Or.inl (hm ▸ h)
  · rintro (h | ⟨u, hu, hk⟩)
    · exact (exitT_le Y k ω).trans h
    · have hle : exitT Y k ω ≤ u := csInf_le (OrderBot.bddBelow _)
        (show u ∈ ({s | (k : ℝ) ≤ |Y s ω|} ∪ {k}) from Or.inl hk)
      exact hle.trans hu

/-- **The capped exit time is a stopping time.** -/
theorem isStoppingTime_exitT {𝓖 : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ s, Measurable[𝓖 s] (Y s)) (hc : ∀ ω, Continuous (Y · ω)) (k : ℝ≥0) :
    IsStoppingTime 𝓖 (fun ω => (exitT Y k ω : WithTop ℝ≥0)) := by
  intro s
  have hset : {ω | (exitT Y k ω : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} =
      {ω | k ≤ s} ∪ ⋂ n : ℕ, ⋃ d ∈ denseUpTo s,
        {ω | (k : ℝ) - 1 / ((n : ℝ) + 1) < |Y d ω|} := by
    ext ω
    simp only [mem_setOf_eq, WithTop.coe_le_coe, mem_union, mem_iInter, mem_iUnion,
      exists_prop]
    rw [exitT_le_iff hc, exists_le_iff_dense (hc ω).abs]
  rw [hset]
  refine MeasurableSet.union (MeasurableSet.const _) (MeasurableSet.iInter fun n => ?_)
  refine MeasurableSet.biUnion (countable_denseUpTo s) fun d hd => ?_
  have hm : Measurable[𝓖 s] (Y d) := (hY d).mono (𝓖.mono (le_of_mem_denseUpTo hd)) le_rfl
  have hma : Measurable[𝓖 s] fun ω => |Y d ω| := continuous_abs.measurable.comp hm
  exact hma measurableSet_Ioi

/-- The exit times increase with the level. -/
theorem exitT_mono (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : Monotone fun k => exitT Y k ω := by
  intro k k' hkk'
  refine le_csInf ⟨k', Or.inr rfl⟩ fun s hs => ?_
  rcases hs with hs | hs
  · have hs' : (k' : ℝ) ≤ |Y s ω| := hs
    have hk : (k : ℝ) ≤ |Y s ω| := le_trans (NNReal.coe_le_coe.2 hkk') hs'
    exact csInf_le (OrderBot.bddBelow _)
      (show s ∈ ({s | (k : ℝ) ≤ |Y s ω|} ∪ {k}) from Or.inl hk)
  · rw [mem_singleton_iff] at hs
    exact (exitT_le Y k ω).trans (hs ▸ hkk')

/-- The exit times of a continuous path tend to infinity. -/
theorem tendsto_exitT {Y : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (Y · ω)) (ω : Ω) :
    Tendsto (fun k : ℕ => exitT Y (k : ℝ≥0) ω) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  obtain ⟨Kb, hKb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ≥0) C)
    (hc ω).continuousOn
  obtain ⟨n, hn⟩ := exists_nat_ge (max (C : ℝ) (Kb + 1))
  filter_upwards [eventually_ge_atTop n] with k hk
  by_contra hlt
  rw [not_le] at hlt
  have hkn : (max (C : ℝ) (Kb + 1)) ≤ k := hn.trans (by exact_mod_cast hk)
  rcases exitT_mem hc (k : ℝ≥0) ω with hm | hm
  · have hb := hKb _ ⟨show (0 : ℝ≥0) ≤ exitT Y (k : ℝ≥0) ω by simp, hlt.le⟩
    rw [Real.norm_eq_abs] at hb
    simp only [mem_setOf_eq, NNReal.coe_natCast] at hm
    have := le_max_right (C : ℝ) (Kb + 1)
    linarith
  · rw [mem_singleton_iff] at hm
    rw [hm] at hlt
    have h1 : (C : ℝ) ≤ k := (le_max_left _ _).trans hkn
    have h2 : ((k : ℝ≥0) : ℝ) < C := by exact_mod_cast hlt
    simp only [NNReal.coe_natCast] at h2
    linarith

/-- **Before the exit time the process stays bounded.** -/
theorem abs_le_of_le_exitT {Y : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (Y · ω)) {k : ℝ≥0}
    {ω : Ω} (h0 : |Y 0 ω| ≤ k) {u : ℝ≥0} (hu : u ≤ exitT Y k ω) : |Y u ω| ≤ k := by
  have hlt : ∀ v < exitT Y k ω, |Y v ω| < k := fun v hv => by
    by_contra hge
    have hge' : (k : ℝ) ≤ |Y v ω| := (not_lt.1 hge)
    have hle : exitT Y k ω ≤ v := csInf_le (OrderBot.bddBelow _)
      (show v ∈ ({s | (k : ℝ) ≤ |Y s ω|} ∪ {k}) from Or.inl hge')
    exact absurd hle (not_le.2 hv)
  rcases hu.lt_or_eq with h | rfl
  · exact (hlt u h).le
  · rcases (show (0 : ℝ≥0) ≤ exitT Y k ω by simp).lt_or_eq with hpos | h0'
    · have hT : Tendsto (fun v => |Y v ω|) (𝓝[<] exitT Y k ω) (𝓝 |Y (exitT Y k ω) ω|) :=
        ((hc ω).abs.tendsto _).mono_left nhdsWithin_le_nhds
      haveI : (𝓝[<] exitT Y k ω).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      exact le_of_tendsto hT (eventually_nhdsWithin_of_forall fun v hv => (hlt v hv).le)
    · rw [← h0']
      exact h0

end IGBlueprint.Lib.N1_1
