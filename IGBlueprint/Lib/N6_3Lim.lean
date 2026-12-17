import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.CurveRepMeasurable

/-!
# Node 6.3: measurable limits of sphere charts and the readings they give

Let `C a n` be continuous maps of the sphere that are measurable in a parameter `a` at every
point. The set `ucS C` of parameters where `C a n` is uniformly Cauchy is measurable: it is
tested on a countable dense set. There the uniform limit `limC C a` is continuous. `chartOf C a`
is this limit on `ucS C` and the identity elsewhere. It is jointly measurable
(`measurable_chartOf`), and so is the reading `readOf C a x = x.rev` in the chart
(`measurable_readOf`). If `C a n` converges uniformly to a continuous `f`, then `chartOf C a = f`
and `readOf C a x = x.rev.map f` (`readOf_eq`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N6_3Lim

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

/-- A countable dense set of the sphere. -/
def dense0 : Set Sph := (TopologicalSpace.exists_countable_dense Sph).choose

theorem countable_dense0 : dense0.Countable :=
  (TopologicalSpace.exists_countable_dense Sph).choose_spec.1

theorem dense_dense0 : Dense dense0 :=
  (TopologicalSpace.exists_countable_dense Sph).choose_spec.2

variable {α : Type*} [mα : MeasurableSpace α]

/-- The parameters where the charts are uniformly Cauchy, tested on `dense0`. -/
def ucS (C : α → ℕ → Sph → Sph) : Set α :=
  ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ n : ℕ, ⋂ p : dense0,
    {a | N ≤ m → N ≤ n → dist (C a m p) (C a n p) ≤ 1 / ((k : ℝ) + 1)}

theorem mem_ucS {C : α → ℕ → Sph → Sph} {a : α} :
    a ∈ ucS C ↔ ∀ k : ℕ, ∃ N : ℕ, ∀ m n : ℕ, ∀ p : dense0,
      N ≤ m → N ≤ n → dist (C a m p) (C a n p) ≤ 1 / ((k : ℝ) + 1) := by
  simp only [ucS, mem_iInter, mem_iUnion, mem_setOf_eq]

theorem measurableSet_ucS {C : α → ℕ → Sph → Sph} (hmeas : ∀ n p, Measurable fun a => C a n p) :
    MeasurableSet (ucS C) := by
  haveI : Countable dense0 := countable_dense0.to_subtype
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun p => ?_
  by_cases h : N ≤ m ∧ N ≤ n
  · have e : {a | N ≤ m → N ≤ n → dist (C a m p) (C a n p) ≤ 1 / ((k : ℝ) + 1)} =
        {a | dist (C a m p) (C a n p) ≤ 1 / ((k : ℝ) + 1)} := by
      ext a
      simp [h.1, h.2]
    rw [e]
    exact measurableSet_le ((hmeas m p).dist (hmeas n p)) measurable_const
  · have e : {a | N ≤ m → N ≤ n → dist (C a m p) (C a n p) ≤ 1 / ((k : ℝ) + 1)} = univ := by
      ext a
      simp only [mem_setOf_eq, mem_univ, iff_true]
      intro hm hn
      exact absurd ⟨hm, hn⟩ h
    rw [e]
    exact MeasurableSet.univ

/-- The pointwise limit of the charts. -/
def limC (C : α → ℕ → Sph → Sph) (a : α) (p : Sph) : Sph :=
  limUnder atTop fun n => C a n p

theorem tendstoUniformly_of_mem {C : α → ℕ → Sph → Sph} (hcont : ∀ a n, Continuous (C a n))
    {a : α} (ha : a ∈ ucS C) : TendstoUniformly (C a) (limC C a) atTop := by
  have hU : UniformCauchySeqOn (C a) atTop univ := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := (mem_ucS.1 ha) k
    refine ⟨N, fun m hm n hn p _ => ?_⟩
    have hcl : IsClosed {p | dist (C a m p) (C a n p) ≤ 1 / ((k : ℝ) + 1)} :=
      isClosed_le ((hcont a m).dist (hcont a n)) continuous_const
    have hsub : dense0 ⊆ {p | dist (C a m p) (C a n p) ≤ 1 / ((k : ℝ) + 1)} :=
      fun q hq => hN m n ⟨q, hq⟩ hm hn
    have hp : p ∈ closure dense0 := by rw [dense_dense0.closure_eq]; exact mem_univ _
    exact lt_of_le_of_lt (hcl.closure_subset_iff.2 hsub hp) hk
  have hpt : ∀ p ∈ univ, Tendsto (fun n => C a n p) atTop (𝓝 (limC C a p)) := fun p hp => by
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hU.cauchySeq hp)
    exact tendsto_nhds_limUnder ⟨y, hy⟩
  exact tendstoUniformlyOn_univ.1 (hU.tendstoUniformlyOn_of_tendsto hpt)

theorem continuous_limC {C : α → ℕ → Sph → Sph} (hcont : ∀ a n, Continuous (C a n))
    {a : α} (ha : a ∈ ucS C) : Continuous (limC C a) :=
  (tendstoUniformly_of_mem hcont ha).continuous (Frequently.of_forall fun n => hcont a n)

/-- The limit chart: the uniform limit on `ucS C`, the identity elsewhere. -/
def chartOf (C : α → ℕ → Sph → Sph) (a : α) : C(Sph, Sph) :=
  if h : a ∈ ucS C ∧ Continuous (limC C a) then ⟨limC C a, h.2⟩ else ContinuousMap.id Sph

theorem chartOf_apply {C : α → ℕ → Sph → Sph} (hcont : ∀ a n, Continuous (C a n)) (a : α)
    (p : Sph) : chartOf C a p = if a ∈ ucS C then limC C a p else p := by
  unfold chartOf
  by_cases ha : a ∈ ucS C
  · rw [dif_pos ⟨ha, continuous_limC hcont ha⟩, if_pos ha]
    rfl
  · rw [dif_neg fun h => ha h.1, if_neg ha]
    rfl

theorem measurable_uncurry {C : α → ℕ → Sph → Sph} (hcont : ∀ a n, Continuous (C a n))
    (hmeas : ∀ n p, Measurable fun a => C a n p) (n : ℕ) :
    Measurable fun q : α × Sph => C q.1 n q.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun p a => C a n p)
    (fun a => hcont a n) fun p => hmeas n p
  exact h.comp measurable_swap

/-- **The limit chart is jointly measurable.** -/
theorem measurable_chartOf {C : α → ℕ → Sph → Sph} (hcont : ∀ a n, Continuous (C a n))
    (hmeas : ∀ n p, Measurable fun a => C a n p) :
    Measurable fun q : α × Sph => chartOf C q.1 q.2 := by
  have hS : MeasurableSet {q : α × Sph | q.1 ∈ ucS C} :=
    measurable_fst (measurableSet_ucS hmeas)
  refine measurable_of_tendsto_metrizable
    (f := fun n (q : α × Sph) => if q.1 ∈ ucS C then C q.1 n q.2 else q.2)
    (fun n => Measurable.ite hS (measurable_uncurry hcont hmeas n) measurable_snd) ?_
  rw [tendsto_pi_nhds]
  intro q
  rw [chartOf_apply hcont]
  by_cases hq : q.1 ∈ ucS C
  · simp only [if_pos hq]
    exact (tendstoUniformly_of_mem hcont hq).tendsto_at q.2
  · simp only [if_neg hq]
    exact tendsto_const_nhds

/-- If the charts converge uniformly to a continuous map, the limit chart is that map. -/
theorem chartOf_eq {C : α → ℕ → Sph → Sph} (hcont : ∀ a n, Continuous (C a n)) {a : α}
    {f : Sph → Sph} (hf : TendstoUniformly (C a) f atTop) : ⇑(chartOf C a) = f := by
  have ha : a ∈ ucS C := by
    refine mem_ucS.2 fun k => ?_
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) / 2 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hf _ hk)
    refine ⟨N, fun m n p hm hn => ?_⟩
    have h1 := hN m hm p
    have h2 := hN n hn p
    rw [dist_comm] at h1
    linarith [dist_triangle (C a m p) (f p) (C a n p)]
  funext p
  rw [chartOf_apply hcont, if_pos ha]
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨f p, hf.tendsto_at p⟩) (hf.tendsto_at p)

/-! ### The reading in the limit chart -/

/-- The reversed curve read in the limit chart. -/
def readOf (C : α → ℕ → Sph → Sph) (a : α) (x : Curve) : Curve :=
  Curve.ofRaw ((chartOf C a).comp (N17_2Rev.revRaw x.rep))

/-- **The reading in the limit chart is jointly measurable.** -/
theorem measurable_readOf {C : α → ℕ → Sph → Sph} (hcont : ∀ a n, Continuous (C a n))
    (hmeas : ∀ n p, Measurable fun a => C a n p) :
    Measurable fun q : α × Curve => readOf C q.1 q.2 := by
  refine continuous_ofRaw.measurable.comp (ContinuousMap.measurable_iff_eval.2 fun u => ?_)
  have hr : Measurable fun q : α × Curve => q.2.rep (unitInterval.symm u) :=
    (continuous_eval_const _).measurable.comp
      (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  exact (measurable_chartOf hcont hmeas).comp (measurable_fst.prodMk hr)

theorem readOf_eq {C : α → ℕ → Sph → Sph} (hcont : ∀ a n, Continuous (C a n)) {a : α}
    {f : Sph → Sph} (hfc : Continuous f) (hf : TendstoUniformly (C a) f atTop) (x : Curve) :
    readOf C a x = x.rev.map f := by
  rw [N17_2Rev.rev_eq, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _)
    hfc.continuousOn]
  unfold readOf
  congr 1
  ext u
  show chartOf C a _ = f _
  rw [chartOf_eq hcont hf]

end IGBlueprint.Lib.N6_3Lim
