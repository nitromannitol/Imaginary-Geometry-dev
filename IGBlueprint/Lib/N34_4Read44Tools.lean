import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N27_4_CapBasics

/-!
# Node 34.4: measurable readings used by the slot

First zeros of random continuous gaps, the gap between a curve and an initial piece of another
one, the inverse of a chart on a compact set, and the argument increment along a path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

/-- The first zero in `[l, 1]` of a gap, with the value `1` if there is none. -/
def firstZero44 (F : ℝ → ℝ) (l : ℝ) : ℝ :=
  sInf (insert (1 : ℝ) {t : ℝ | t ∈ Icc l 1 ∧ F t = 0})

theorem bddBelow_firstZero44 (F : ℝ → ℝ) (l : ℝ) :
    BddBelow (insert (1 : ℝ) {t : ℝ | t ∈ Icc l 1 ∧ F t = 0}) :=
  ⟨min l 1, fun x hx => hx.elim (fun h => h ▸ min_le_right _ _)
    fun h => (min_le_left _ _).trans h.1.1⟩

theorem firstZero44_eq {F : ℝ → ℝ} {l x : ℝ} (hx : x ∈ Icc l 1) (h0 : F x = 0)
    (hbefore : ∀ y ∈ Ico l x, F y ≠ 0) : firstZero44 F l = x := by
  refine le_antisymm (csInf_le (bddBelow_firstZero44 F l) (mem_insert_of_mem _ ⟨hx, h0⟩)) ?_
  refine le_csInf (insert_nonempty _ _) fun y hy => ?_
  rcases hy with rfl | hy
  · exact hx.2
  · by_contra h
    exact hbefore y ⟨hy.1.1, not_le.1 h⟩ hy.2

theorem measurable_firstZero44 {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ} {l : Ω → ℝ}
    (hl : Measurable l) (hc : ∀ ω, Continuous (F ω)) (h0 : ∀ ω t, 0 ≤ F ω t)
    (hm : ∀ g : Ω → ℝ, Measurable g → Measurable fun ω => F ω (g ω)) :
    Measurable fun ω => firstZero44 (F ω) (l ω) := by
  -- a zero in `[l, s]` is read by an infimum over rationals
  have hz : ∀ s : ℝ, MeasurableSet {ω | ∃ t ∈ Icc (l ω) s, F ω t = 0} := by
    intro s
    let J : Ω → ℝ := fun ω => ⨅ r : ℚ, F ω (max (l ω) (min (r : ℝ) s))
    have hJm : Measurable J :=
      Measurable.iInf fun r => hm _ (hl.max measurable_const)
    have he : {ω | ∃ t ∈ Icc (l ω) s, F ω t = 0} = {ω | l ω ≤ s} ∩ {ω | J ω = 0} := by
      ext ω
      have hbdd : BddBelow (range fun r : ℚ => F ω (max (l ω) (min (r : ℝ) s))) :=
        ⟨0, by rintro _ ⟨r, rfl⟩; exact h0 _ _⟩
      have hJ0 : 0 ≤ J ω := le_ciInf fun r => h0 _ _
      constructor
      · rintro ⟨t, ht, hFt⟩
        refine ⟨ht.1.trans ht.2, le_antisymm ?_ hJ0⟩
        have hcont : Continuous fun x => F ω (max (l ω) (min x s)) :=
          (hc ω).comp (continuous_const.max (continuous_id.min continuous_const))
        have hle : ∀ x : ℝ, J ω ≤ F ω (max (l ω) (min x s)) := by
          have hcl : IsClosed {x : ℝ | J ω ≤ F ω (max (l ω) (min x s))} :=
            isClosed_le continuous_const hcont
          intro x
          have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
          exact hd.induction_on (p := fun x => J ω ≤ F ω (max (l ω) (min x s))) x hcl
            fun r => ciInf_le hbdd r
        have h1 := hle t
        rwa [min_eq_left ht.2, max_eq_right ht.1, hFt] at h1
      · rintro ⟨hls, hJ⟩
        have hls' : l ω ≤ s := hls
        obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hls')
          (hc ω).continuousOn
        refine ⟨t, ht, le_antisymm ?_ (h0 _ _)⟩
        rw [← show J ω = 0 from hJ]
        refine le_ciInf fun r => hmin ⟨le_max_left _ _, max_le hls' (min_le_right _ _)⟩
    rw [he]
    exact (measurableSet_le hl measurable_const).inter (hJm (measurableSet_singleton 0))
  refine measurable_of_Iio fun a => ?_
  have he : (fun ω => firstZero44 (F ω) (l ω)) ⁻¹' Iio a =
      {_ω | (1 : ℝ) < a} ∪ ⋃ s : ℚ, {_ω | (s : ℝ) < a ∧ (s : ℝ) ≤ 1} ∩
        {ω | ∃ t ∈ Icc (l ω) (s : ℝ), F ω t = 0} := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      obtain ⟨t, ht, hta⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) h
      rcases ht with rfl | ht
      · exact Or.inl hta
      · by_cases h1 : (1 : ℝ) < a
        · exact Or.inl h1
        rcases ht.1.2.lt_or_eq with ht1 | ht1
        · obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (lt_min hta ht1)
          exact Or.inr ⟨s, ⟨hs2.trans_le (min_le_left _ _), (hs2.trans_le (min_le_right _ _)).le⟩,
            t, ⟨ht.1.1, hs1.le⟩, ht.2⟩
        · refine Or.inr ⟨1, ?_, t, ⟨ht.1.1, ?_⟩, ht.2⟩
          · rw [Rat.cast_one, ← ht1]
            exact ⟨hta, le_rfl⟩
          · rw [Rat.cast_one]
            exact ht.1.2
    · rintro (h | ⟨s, ⟨hsa, hs1⟩, t, ht, hFt⟩)
      · exact (csInf_le (bddBelow_firstZero44 _ _) (mem_insert _ _)).trans_lt h
      · exact (csInf_le (bddBelow_firstZero44 _ _)
          (mem_insert_of_mem _ ⟨⟨ht.1, ht.2.trans hs1⟩, hFt⟩)).trans_lt (ht.2.trans_lt hsa)
  rw [he]
  exact (MeasurableSet.const _).union
    (MeasurableSet.iUnion fun s => (MeasurableSet.const _).inter (hz s))

/-- The gap of a point from the piece of the curve `c` up to the time `u`. -/
def curveGap44 (c : Curve) (u : ℝ) (p : Sph) : ℝ :=
  letI : MetricSpace Sph := CurveBorel.sphMetric
  infDist p (c.run '' Icc 0 u)

theorem curveGap44_nonneg (c : Curve) (u : ℝ) (p : Sph) : 0 ≤ curveGap44 c u p := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  exact infDist_nonneg

theorem curveGap44_eq_zero {c : Curve} {u : ℝ} (hu : 0 ≤ u) {p : Sph} :
    curveGap44 c u p = 0 ↔ p ∈ c.run '' Icc 0 u := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  have hcl : IsClosed (c.run '' Icc 0 u) :=
    (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
  exact (hcl.mem_iff_infDist_zero ((nonempty_Icc.2 hu).image _)).symm

theorem continuous_curveGap44_comp (c : Curve) (u : ℝ) {q : ℝ → Sph} (hq : Continuous q) :
    Continuous fun t => curveGap44 c u (q t) := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  exact (continuous_infDist_pt (c.run '' Icc 0 u)).comp hq

theorem measurable_curveGap44 {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Curve} {u : Ω → ℝ}
    {p : Ω → Sph} (hc : Measurable c) (hu : Measurable u) (hu0 : ∀ ω, 0 ≤ u ω)
    (hp : Measurable p) : Measurable fun ω => curveGap44 (c ω) (u ω) (p ω) := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  have hrun : Measurable (fun q : ℝ × Curve => q.2.run q.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t c => c.run t)
      (fun c => N17_2Window.continuous_run c) N1_1.measurable_run
  have he : (fun ω => curveGap44 (c ω) (u ω) (p ω)) =
      fun ω => ⨅ r : ℚ, dist (p ω) ((c ω).run (max 0 (min (r : ℝ) (u ω)))) := by
    funext ω
    have hbdd : BddBelow (range fun r : ℚ => dist (p ω) ((c ω).run (max 0 (min (r : ℝ) (u ω))))) :=
      ⟨0, by rintro _ ⟨r, rfl⟩; exact dist_nonneg⟩
    have hne : (c ω).run '' Icc 0 (u ω) ≠ ∅ := ((nonempty_Icc.2 (hu0 ω)).image _).ne_empty
    refine le_antisymm (le_ciInf fun r => infDist_le_dist_of_mem
      ⟨_, ⟨le_max_left _ _, max_le (hu0 ω) (min_le_right _ _)⟩, rfl⟩) ?_
    refine (le_infDist (nonempty_iff_ne_empty.2 hne)).2 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hy
    have hcont : Continuous fun x : ℝ => dist (p ω) ((c ω).run (max 0 (min x (u ω)))) :=
      continuous_const.dist ((N17_2Window.continuous_run _).comp
        (continuous_const.max (continuous_id.min continuous_const)))
    have hle : ∀ x : ℝ, (⨅ r : ℚ, dist (p ω) ((c ω).run (max 0 (min (r : ℝ) (u ω))))) ≤
        dist (p ω) ((c ω).run (max 0 (min x (u ω)))) := by
      intro x
      have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
      exact hd.induction_on (p := fun x => (⨅ r : ℚ,
        dist (p ω) ((c ω).run (max 0 (min (r : ℝ) (u ω))))) ≤
          dist (p ω) ((c ω).run (max 0 (min x (u ω))))) x (isClosed_le continuous_const hcont)
        fun r => ciInf_le hbdd r
    have h1 := hle x
    rwa [min_eq_left hx.2, max_eq_right hx.1] at h1
  rw [he]
  exact Measurable.iInf fun r => (measurable_dist.comp (hp.prodMk
    (hrun.comp ((measurable_const.max (measurable_const.min hu)).prodMk hc))))

/-- The inverse of a chart `g` on a compact set, read along the sequence `z`. -/
def chartInv44 (M : Set ℂ) (z : ℕ → M) (g : ℂ → ℂ) (y : ℂ) : ℂ :=
  limUnder atTop fun n : ℕ =>
    if h : ∃ j, ‖g (z j) - y‖ < (⨅ i, ‖g (z i) - y‖) + 1 / ((n : ℝ) + 1)
    then (z (Nat.find h) : ℂ) else 0

theorem chartInv44_apply {M : Set ℂ} [CompactSpace M] {z : ℕ → M} (hz : DenseRange z)
    {g : ℂ → ℂ} (hg : ContinuousOn g M) (hinj : InjOn g M) {x : ℂ} (hx : x ∈ M) :
    chartInv44 M z g (g x) = x := by
  haveI : Nonempty M := ⟨⟨x, hx⟩⟩
  have hbdd : BddBelow (range fun i => ‖g (z i) - g x‖) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact norm_nonneg _⟩
  have hcont : Continuous fun p : M => ‖g p - g x‖ :=
    (hg.restrict.sub continuous_const).norm
  have hinf : (⨅ i, ‖g (z i) - g x‖) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_ciInf fun i => norm_nonneg _)
    have hopen : IsOpen {p : M | ‖g p - g x‖ < ε} := isOpen_lt hcont continuous_const
    obtain ⟨i, hi⟩ := hz.exists_mem_open hopen ⟨⟨x, hx⟩, by simpa using hε⟩
    rw [zero_add]
    exact (ciInf_le hbdd i).trans (le_of_lt hi)
  have hex : ∀ n : ℕ, ∃ j, ‖g (z j) - g x‖ <
      (⨅ i, ‖g (z i) - g x‖) + 1 / ((n : ℝ) + 1) := fun n =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  refine Tendsto.limUnder_eq ?_
  have h1 : Tendsto (fun n : ℕ => z (Nat.find (hex n))) atTop (𝓝 (⟨x, hx⟩ : M)) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨b, -, ms, hms, hb⟩ := isCompact_univ.tendsto_subseq
      (x := fun n => z (Nat.find (hex (ns n)))) fun _ => mem_univ _
    refine ⟨ms, ?_⟩
    have h2 : Tendsto (fun n => ‖g (z (Nat.find (hex (ns (ms n))))) - g x‖) atTop
        (𝓝 ‖g b - g x‖) := (hcont.tendsto b).comp hb
    have h3 : Tendsto (fun n => ‖g (z (Nat.find (hex (ns (ms n))))) - g x‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hns.comp hms.tendsto_atTop))
      have h4 := (Nat.find_spec (hex (ns (ms n)))).le
      exact h4.trans (le_of_eq (by rw [hinf, zero_add]; rfl))
    have h5 : g b = g x := by
      have h6 := tendsto_nhds_unique h2 h3
      rwa [norm_eq_zero, sub_eq_zero] at h6
    have h7 : b = (⟨x, hx⟩ : M) := Subtype.ext (hinj b.2 hx h5)
    rw [← h7]
    exact hb
  refine (continuous_subtype_val.tendsto (⟨x, hx⟩ : M)).comp h1 |>.congr fun n => ?_
  change ((z (Nat.find (hex n)) : M) : ℂ) = _
  rw [dif_pos (hex n)]

theorem measurable_chartInv44 {Ω : Type*} [MeasurableSpace Ω] {M : Set ℂ}
    (z : ℕ → M) {g : Ω → ℂ → ℂ} {y : Ω → ℂ}
    (hg : ∀ x ∈ M, Measurable fun ω => g ω x) (hy : Measurable y) :
    Measurable fun ω => chartInv44 M z (g ω) (y ω) := by
  refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
  have hm : ∀ j, Measurable fun ω => ‖g ω (z j) - y ω‖ := fun j =>
    ((hg _ (z j).2).sub hy).norm
  have hi : Measurable fun ω => ⨅ i, ‖g ω (z i) - y ω‖ := Measurable.iInf hm
  have hset : ∀ j, MeasurableSet {ω | ‖g ω (z j) - y ω‖ <
      (⨅ i, ‖g ω (z i) - y ω‖) + 1 / ((n : ℝ) + 1)} := fun j =>
    measurableSet_lt (hm j) (hi.add_const _)
  have hex : MeasurableSet {ω | ∃ j, ‖g ω (z j) - y ω‖ <
      (⨅ i, ‖g ω (z i) - y ω‖) + 1 / ((n : ℝ) + 1)} := by
    rw [setOf_exists]
    exact MeasurableSet.iUnion hset
  refine Measurable.dite (s := {ω | ∃ j, ‖g ω (z j) - y ω‖ <
    (⨅ i, ‖g ω (z i) - y ω‖) + 1 / ((n : ℝ) + 1)})
    (f := fun ω => ((z (Nat.find ω.2) : M) : ℂ)) (g := fun _ => 0) ?_ measurable_const hex
  have hfind := measurable_find (α := {ω : Ω // ∃ j, ‖g ω (z j) - y ω‖ <
      (⨅ i, ‖g ω (z i) - y ω‖) + 1 / ((n : ℝ) + 1)}) (p := fun ω j => ‖g ω.1 (z j) - y ω.1‖ <
      (⨅ i, ‖g ω.1 (z i) - y ω.1‖) + 1 / ((n : ℝ) + 1)) (fun ω => ω.2)
    fun j => measurable_subtype_coe (hset j)
  exact (measurable_from_nat (f := fun j => ((z j : M) : ℂ))).comp hfind

/-- The argument increment of a path, as the limit of the increments over fine subdivisions. -/
def windArg44 (γ : ℝ → ℂ) : ℝ :=
  limUnder atTop fun N : ℕ => ∑ m ∈ Finset.range (N + 1),
    (γ (((m : ℝ) + 1) / ((N : ℝ) + 1)) / γ ((m : ℝ) / ((N : ℝ) + 1))).arg

theorem measurable_windArg44 {Ω : Type*} [MeasurableSpace Ω] {γ : Ω → ℝ → ℂ}
    (hγ : ∀ τ : ℝ, Measurable fun ω => γ ω τ) : Measurable fun ω => windArg44 (γ ω) :=
  (StronglyMeasurable.limUnder fun N =>
    (Finset.measurable_sum (Finset.range (N + 1)) fun _ _ =>
      Complex.measurable_arg.comp ((hγ _).div (hγ _))).stronglyMeasurable).measurable

theorem windArg44_eq {γ : ℝ → ℂ} {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, ArgOf (a τ) (γ τ)) : windArg44 γ = a 1 - a 0 := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (EventuallyEq.symm ?_))
  have huc : UniformContinuousOn a (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous ha
  obtain ⟨δ, hδ, hsub⟩ := Metric.uniformContinuousOn_iff.1 huc Real.pi Real.pi_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hstep : ∀ m ∈ Finset.range (N + 1),
      (γ (((m : ℝ) + 1) / ((N : ℝ) + 1)) / γ ((m : ℝ) / ((N : ℝ) + 1))).arg =
        a (((m : ℝ) + 1) / ((N : ℝ) + 1)) - a ((m : ℝ) / ((N : ℝ) + 1)) := by
    intro m hm
    have hm' : (m : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Finset.mem_range.1 hm
    set u := (m : ℝ) / ((N : ℝ) + 1) with hu
    set v := ((m : ℝ) + 1) / ((N : ℝ) + 1) with hv
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNpos).2 (by linarith)⟩
    have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNpos).2 hm'⟩
    have hd : dist v u < δ := by
      rw [Real.dist_eq, show v - u = 1 / ((N : ℝ) + 1) by rw [hu, hv]; ring,
        abs_of_nonneg (by positivity)]
      rw [div_lt_iff₀ hNpos]
      have h1 : 1 / δ < (N : ℝ) + 1 :=
        hN₀.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
      rw [div_lt_iff₀ hδ] at h1
      linarith [mul_comm δ ((N : ℝ) + 1)]
    have hlt : |a v - a u| < Real.pi := by
      simpa [Real.dist_eq] using hsub v hvI u huI hd
    obtain ⟨hu0, huz⟩ := h u huI
    obtain ⟨hv0, hvz⟩ := h v hvI
    have hr : γ v / γ u = ((‖γ v‖ / ‖γ u‖ : ℝ) : ℂ) * cis (a v - a u) := by
      have h1 : cis (a v - a u) = cis (a v) / cis (a u) := by
        unfold cis
        rw [← Complex.exp_sub]
        congr 1
        push_cast
        ring
      have h2 : (‖γ u‖ : ℂ) ≠ 0 := by
        simpa using hu0
      have h3 : cis (a u) ≠ 0 := by
        unfold cis
        exact Complex.exp_ne_zero _
      rw [h1]
      conv_lhs => rw [hvz, huz]
      push_cast
      rw [mul_div_mul_comm]
    have hpos : 0 < ‖γ v‖ / ‖γ u‖ := div_pos (norm_pos_iff.2 hv0) (norm_pos_iff.2 hu0)
    rw [hr]
    unfold cis
    rw [Complex.arg_real_mul _ hpos, Complex.arg_exp_mul_I]
    have h4 := abs_lt.1 hlt
    exact (toIocMod_eq_self Real.two_pi_pos).2
      ⟨h4.1, by linarith [h4.2]⟩
  change (∑ m ∈ Finset.range (N + 1),
    (γ (((m : ℝ) + 1) / ((N : ℝ) + 1)) / γ ((m : ℝ) / ((N : ℝ) + 1))).arg) = a 1 - a 0
  rw [Finset.sum_congr rfl hstep]
  have h1 := Finset.sum_range_sub (fun m : ℕ => a ((m : ℝ) / ((N : ℝ) + 1))) (N + 1)
  have h2 : ∀ m : ℕ, ((m : ℝ) + 1) / ((N : ℝ) + 1) = (((m + 1 : ℕ)) : ℝ) / ((N : ℝ) + 1) :=
    fun m => by push_cast; ring
  simp only [h2]
  rw [h1]
  have h3 : (((N + 1 : ℕ)) : ℝ) / ((N : ℝ) + 1) = 1 := by
    push_cast
    exact div_self hNpos.ne'
  rw [h3]
  simp

end IGBlueprint.Lib.N34_4
