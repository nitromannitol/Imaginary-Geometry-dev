import IGBlueprint.Lib.N80_1ZRot
import IGBlueprint.Lib.N80_1ZSep
import IGBlueprint.Lib.N80_1Levels

/-! Taken over from the other group (`80.1/Sep80Red.lean`, commit 2e96c945), texts and names unchanged. -/


/-! # 80.1: the grown cuts miss a given null set of capacities at almost every level

From `Ordered` (for one field the grown cuts at two levels are nested), `Grow` and the Lipschitz bound. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QSep80

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QRoot80

/-- The Gaussian law of a marked cut is a probability. -/
def GaussianProb (p : PairParameters) : Prop := ∀ I : AnnularCut, I.marked → IsProbabilityMeasure (I.gaussian p)

/-- From `lines_nested`, with equality of the capacities for equal levels. -/
def Ordered (p : PairParameters) (I : AnnularCut) : Prop :=
  ∀ s ∈ Ioo 0 I.modulus, ∀ s' ∈ Ioo 0 I.modulus, ∀ᵐ h ∂I.gaussian p,
    ∀ J J', I.grownIn p h s J → I.grownIn p h s' J' →
      (s' < s → J.stub.StrictPrefix J'.stub) ∧ (s' = s → J.time = J'.time)

theorem measurable_time : Measurable (fun I : AnnularCut => I.time) := by
  have h : Measurable (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
    comap_measurable _
  exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp h))

theorem ae_fst_of_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SFinite μ]
    (κ : Kernel α β) [IsMarkovKernel κ] {Q : α → Prop} (h : ∀ᵐ ω ∂(μ ⊗ₘ κ), Q ω.1) : ∀ᵐ x ∂μ, Q x := by
  rw [ae_iff] at h
  set N := toMeasurable (μ ⊗ₘ κ) {ω : α × β | ¬ Q ω.1} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : (μ ⊗ₘ κ) N = 0 := by rw [hN, measure_toMeasurable]; exact h
  rw [Measure.compProd_apply hNm, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hNm)] at h0
  filter_upwards [h0] with x hx
  by_contra hQ
  have hsub : (univ : Set β) ⊆ Prod.mk x ⁻¹' N := fun y _ => subset_toMeasurable (μ ⊗ₘ κ) _ hQ
  have h1 := measure_mono (μ := κ x) hsub
  rw [measure_univ] at h1
  change κ x (Prod.mk x ⁻¹' N) = 0 at hx
  rw [hx] at h1
  exact one_ne_zero (le_antisymm h1 bot_le)

theorem ae_compProd_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SFinite μ]
    (κ : Kernel α β) [IsMarkovKernel κ] {Q : α → Prop} (h : ∀ᵐ x ∂μ, Q x) : ∀ᵐ ω ∂(μ ⊗ₘ κ), Q ω.1 := by
  have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd _ _
  rw [← hfst] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- For any auxiliary variable: a set of capacities of no length is missed by the grown cuts at almost every level. -/
theorem ae_level_time (p : PairParameters) (M : OuterObservation) (hgp : GaussianProb p) (gr : Grow p M)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) (hM : I.outer = M) (ord : Ordered p I)
    {Y : Type*} [MeasurableSpace Y] (κ : Kernel (Fld I.window) Y) [IsMarkovKernel κ]
    (N : Set (ℝ × (Fld I.window × Y))) (hN : MeasurableSet N)
    (h0 : ∀ᵐ ω ∂(I.gaussian p ⊗ₘ κ), ∀ᵐ t ∂(volume : Measure ℝ), (t, ω) ∉ N) :
    ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)), ∀ᵐ ω ∂(I.gaussian p ⊗ₘ κ),
      ∀ J, I.grownIn p ω.1 s J → (J.time, ω) ∉ N := by
  have := hgp I hI
  have hfst : (I.gaussian p ⊗ₘ κ).map Prod.fst = I.gaussian p := Measure.fst_compProd _ _
  set F : ℝ → Fld I.window → AnnularCut := fun s => I.unselectedGrowth p s with hF
  have hgr : ∀ s ∈ Ioo 0 I.modulus, I.grows p s (F s) := fun s h => gr I hI hs hM s h
  have hcut : ∀ {h s J}, I.grownIn p h s J →
      J.marked ∧ J.outer = M ∧ J.modulus = s := by
    rintro h s J ⟨A, -, ho, hm, hmod, -⟩
    exact ⟨hm, ho.trans hM, hmod⟩
  have htime : ∀ s ∈ Ioo 0 I.modulus, ∀ᵐ h ∂I.gaussian p, ∀ J, I.grownIn p h s J → J.time = (F s h).time := by
    intro s hsm
    filter_upwards [ord s hsm s hsm, (hgr s hsm).2.1] with h ho hF J hJ
    exact (ho J (F s h) hJ hF).2 rfl
  set τ : ℝ → Fld I.window × Y → ℝ := fun s ω => (F s ω.1).time with hτ
  have hτm : ∀ s ∈ Ioo 0 I.modulus, AEMeasurable (τ s) (I.gaussian p ⊗ₘ κ) := by
    intro s hsm
    have h1 : AEMeasurable (fun h => (F s h).time) (I.gaussian p) :=
      measurable_time.comp_aemeasurable (hgr s hsm).1
    rw [← hfst] at h1
    exact h1.comp_measurable measurable_fst
  have hord : ∀ s ∈ Ioo 0 I.modulus, ∀ s' ∈ Ioo 0 I.modulus, s' < s →
      ∀ᵐ ω ∂(I.gaussian p ⊗ₘ κ), τ s ω < τ s' ω := by
    intro s hsm s' hsm' hlt
    refine ae_compProd_fst (I.gaussian p) κ (Q := fun h => (F s h).time < (F s' h).time) ?_
    filter_upwards [ord s hsm s' hsm', (hgr s hsm).2.1, (hgr s' hsm').2.1] with h ho h1 h2
    have hp := (ho _ _ h1 h2).1 hlt
    obtain ⟨e, hg, he⟩ := IGBlueprint.QClock.cut_ray (F s' h) (hcut h2).1
    exact (IGBlueprint.QClock.earlier (F s h) (F s' h) (hcut h1).1 hg he hp).1
  have hrat : ∀ᵐ h ∂I.gaussian p, ∀ q q' : ℚ, (q : ℝ) ∈ Ioo 0 I.modulus → (q' : ℝ) ∈ Ioo 0 I.modulus →
      I.grownIn p h q (F q h) ∧ (q' < q → (F q h).stub.StrictPrefix (F q' h).stub ∧
        (F q h).time < (F q' h).time) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun q' => ?_
    by_cases hq : (q : ℝ) ∈ Ioo 0 I.modulus ∧ (q' : ℝ) ∈ Ioo 0 I.modulus
    swap
    · exact Eventually.of_forall fun h h1 h2 => absurd ⟨h1, h2⟩ hq
    obtain ⟨hq, hq'⟩ := hq
    filter_upwards [ord _ hq _ hq', (hgr _ hq).2.1, (hgr _ hq').2.1] with h ho h1 h2 _ _
    refine ⟨h1, fun hlt => ?_⟩
    have hp := (ho _ _ h1 h2).1 (by exact_mod_cast hlt)
    obtain ⟨e, hg, he⟩ := IGBlueprint.QClock.cut_ray (F q' h) (hcut h2).1
    exact ⟨hp, (IGBlueprint.QClock.earlier (F q h) (F q' h) (hcut h1).1 hg he hp).1⟩
  have hlip : ∀ᵐ ω ∂(I.gaussian p ⊗ₘ κ), ∀ q1 q2 : ℚ, (q1 : ℝ) ∈ Ioo 0 I.modulus →
      (q2 : ℝ) ∈ Ioo 0 I.modulus → ∃ L : ℝ, 0 < L ∧ ∀ q q' : ℚ, q ∈ Icc q1 q2 → q' ∈ Icc q1 q2 → q' < q →
        (q : ℝ) - q' ≤ L * (τ q' ω - τ q ω) := by
    refine ae_compProd_fst (I.gaussian p) κ (Q := fun h => ∀ q1 q2 : ℚ, (q1 : ℝ) ∈ Ioo 0 I.modulus →
      (q2 : ℝ) ∈ Ioo 0 I.modulus → ∃ L : ℝ, 0 < L ∧ ∀ q q' : ℚ, q ∈ Icc q1 q2 → q' ∈ Icc q1 q2 → q' < q →
        (q : ℝ) - q' ≤ L * ((F q' h).time - (F q h).time)) ?_
    filter_upwards [hrat] with h hr q1 q2 h1 h2
    by_cases h12 : q1 ≤ q2
    swap
    · exact ⟨1, one_pos, fun q q' hq _ _ => absurd (hq.1.trans hq.2) h12⟩
    have hmem : ∀ q ∈ Icc q1 q2, (q : ℝ) ∈ Ioo 0 I.modulus := fun q hq =>
      ⟨h1.1.trans_le (by exact_mod_cast hq.1), lt_of_le_of_lt (by exact_mod_cast hq.2) h2.2⟩
    have hlt : ∀ q ∈ Icc q1 q2, ∀ q' ∈ Icc q1 q2, q' < q → (F q h).time < (F q' h).time :=
      fun q hq q' hq' h => ((hr q q' (hmem q hq) (hmem q' hq')).2 h).2
    have hle : ∀ q ∈ Icc q1 q2, ∀ q' ∈ Icc q1 q2, q' ≤ q → (F q h).time ≤ (F q' h).time := by
      intro q hq q' hq' hh
      rcases hh.lt_or_eq with hh | hh
      · exact (hlt q hq q' hq' hh).le
      · rw [hh]
    set K : Set ℝ := (fun q : ℚ => (F q h).time) '' Icc q1 q2 with hK
    have hex : ∀ t : ℝ, ∃ q : ℚ, t ∈ K → q ∈ Icc q1 q2 ∧ (F q h).time = t := by
      intro t
      by_cases ht : t ∈ K
      · obtain ⟨q, hq, he⟩ := ht
        exact ⟨q, fun _ => ⟨hq, he⟩⟩
      · exact ⟨q1, fun h => absurd h ht⟩
    choose n hn using hex
    have hq1 : q1 ∈ Icc q1 q2 := left_mem_Icc.2 h12
    have hq2 : q2 ∈ Icc q1 q2 := right_mem_Icc.2 h12
    have hKs : K ⊆ Icc (F q2 h).time (F q1 h).time := by
      rintro t ⟨q, hq, rfl⟩
      exact ⟨hle q2 hq2 q hq hq.2, hle q hq q1 hq1 hq.1⟩
    have hgrown : ∀ q ∈ Icc q1 q2, I.grownIn p h q (F q h) := fun q hq => (hr q q (hmem q hq) (hmem q hq)).1
    have hC : ∀ t ∈ K, (F (n t) h).marked ∧ (F (n t) h).time = t ∧ (F (n t) h).outer = I.outer := by
      intro t ht
      have h := hcut (hgrown _ (hn t ht).1)
      exact ⟨h.1, (hn t ht).2, h.2.1.trans hM.symm⟩
    have hpre : ∀ t u : ℝ, t ∈ K → u ∈ K → t < u → (F (n t) h).stub.StrictPrefix (F (n u) h).stub := by
      intro t u ht hu htu
      have hlt' : n u < n t := by
        by_contra hc
        have := hle (n u) (hn u hu).1 (n t) (hn t ht).1 (not_lt.1 hc)
        rw [(hn t ht).2, (hn u hu).2] at this
        exact absurd htu (not_lt.2 this)
      exact ((hr (n t) (n u) (hmem _ (hn t ht).1) (hmem _ (hn u hu).1)).2 hlt').1
    obtain ⟨L, hL0, hL⟩ := IGBlueprint.QClock.lipOn I.outer (fun t => F (n t) h) K (F q2 h).time (F q1 h).time
      ⟨q2, hq2, rfl⟩ ⟨q1, hq1, rfl⟩ hKs hC hpre
    refine ⟨L, hL0, fun q q' hq hq' hqq => ?_⟩
    have htK : (F q h).time ∈ K := ⟨q, hq, rfl⟩
    have huK : (F q' h).time ∈ K := ⟨q', hq', rfl⟩
    have htu := hlt q hq q' hq' hqq
    have key : ∀ r ∈ Icc q1 q2, (F (n (F r h).time) h).modulus = r := by
      intro r hr'
      have htr : (F r h).time ∈ K := ⟨r, hr', rfl⟩
      have e : n (F r h).time = r := by
        obtain ⟨hm, he⟩ := hn _ htr
        rcases lt_trichotomy (n (F r h).time) r with hh | hh | hh
        · exact absurd (hlt r hr' _ hm hh) (by rw [he]; exact lt_irrefl _)
        · exact hh
        · exact absurd (hlt _ hm r hr' hh) (by rw [he]; exact lt_irrefl _)
      rw [e]
      exact (hcut (hgrown r hr')).2.2
    have h := hL _ _ htK huK htu
    rwa [key q hq, key q' hq'] at h
  have key := IGBlueprint.Lib.N80Levels.ae_level_notMem (I.gaussian p ⊗ₘ κ) (lo := 0) (hi := I.modulus)
    τ hτm N hN hord hlip h0
  filter_upwards [key, ae_restrict_mem measurableSet_Ioo] with s hsk hsm
  filter_upwards [hsk, ae_compProd_fst (I.gaussian p) κ (htime s hsm)] with ω h1 h3 J hJg
  rw [h3 J hJg]
  exact h1

end IGBlueprint.QSep80
