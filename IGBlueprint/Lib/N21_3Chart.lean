import IGBlueprint.Lib.N21_3Kern
import IGBlueprint.Lib.N21_3Env
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N21_3Char

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
open scoped Classical

/-! # Node 21.3, item 1(a): the chart at a cut is a measurable function of the record

For a plane pair law `J` with admissible rays almost surely, a cut `s` and `z ∈ 𝔻`, the value
`recipChart (x.1.inv s) z` of the reciprocal exterior chart agrees `J`-almost surely with a
function measurable for the record σ-algebra `readSigma J (record ρ s)`
(`exists_measurable_recipChart`, and `exists_measurable_recipChart_recFilt` for `recFilt`).

Route.
* The hull is read from the record through countably many values of the ray: the finite sets
  `{0} ∪ {η(min(q_i, s)) | i ≤ n}` (`gridNC`), `q_i` an enumeration of `ℚ`, converge in the
  Hausdorff metric to the closure of the trace when `η` is continuous with `η → 0` at `-∞`
  (`tendsto_gridNC`). So the hull is a measurable map into `NonemptyCompacts ℂ` with its Borel
  σ-algebra (`measurable_hullMap`).
* On the hulls with a normalized exterior map the chart value is sequentially continuous in the
  Hausdorff metric (kernel continuity, `tendstoLocallyUniformlyOn_recipChart`), hence agrees there
  with a Borel function (`exists_measurable_eqOn`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-! ### Finite hulls -/

/-- The finite hull `{0} ∪ range a`. -/
def finNC {m : ℕ} (a : Fin m → ℂ) : NonemptyCompacts ℂ :=
  ⟨⟨insert 0 (range a), ((finite_range a).insert 0).isCompact⟩, insert_nonempty _ _⟩

theorem coe_finNC {m : ℕ} (a : Fin m → ℂ) : (finNC a : Set ℂ) = insert 0 (range a) := rfl

theorem dist_finNC_le {m : ℕ} (a b : Fin m → ℂ) : dist (finNC a) (finNC b) ≤ dist a b := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_finNC, coe_finNC]
  refine hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
  · rintro x (rfl | ⟨i, rfl⟩)
    · exact ⟨0, mem_insert _ _, by rw [dist_self]; exact dist_nonneg⟩
    · exact ⟨b i, mem_insert_of_mem _ ⟨i, rfl⟩, dist_le_pi_dist a b i⟩
  · rintro x (rfl | ⟨i, rfl⟩)
    · exact ⟨0, mem_insert _ _, by rw [dist_self]; exact dist_nonneg⟩
    · exact ⟨a i, mem_insert_of_mem _ ⟨i, rfl⟩, by rw [dist_comm]; exact dist_le_pi_dist a b i⟩

theorem continuous_finNC (m : ℕ) : Continuous (finNC (m := m)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
    rw [NNReal.coe_one, one_mul]; exact dist_finNC_le a b).continuous

/-! ### The hull of a ray read from countably many values -/

/-- Rational times, cut at `s`. -/
def tq (s : ℝ) (i : ℕ) : ℝ := min ((((Encodable.decode (α := ℚ) i).getD 0 : ℚ)) : ℝ) s

theorem tq_le (s : ℝ) (i : ℕ) : tq s i ≤ s := min_le_right _ _

/-- The finite hull read at the first `n + 1` rational times. -/
def gridNC (e : PlaneRay) (s : ℝ) (n : ℕ) : NonemptyCompacts ℂ :=
  finNC fun i : Fin (n + 1) => e.η (tq s i)

/-- Rays read through their hulls. -/
def GoodRay (e : PlaneRay) : Prop := Continuous e.η ∧ Tendsto e.η atBot (𝓝 0)

theorem isCompact_closure_trace {e : PlaneRay} (he : GoodRay e) (s : ℝ) :
    IsCompact (closure (e.trace s)) := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (he.2.eventually (closedBall_mem_nhds (0 : ℂ) one_pos))
  have hsub : e.trace s ⊆ closedBall 0 1 ∪ e.η '' Icc (min a s) s := by
    rintro x (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inl (mem_closedBall_self zero_le_one)
    · by_cases hua : u ≤ a
      · exact Or.inl (ha u hua)
      · exact Or.inr ⟨u, ⟨(min_le_left _ _).trans (not_le.1 hua).le, hu⟩, rfl⟩
  have hb : Bornology.IsBounded (closedBall (0 : ℂ) 1 ∪ e.η '' Icc (min a s) s) :=
    isBounded_closedBall.union (isCompact_Icc.image he.1).isBounded
  exact (hb.subset hsub).isCompact_closure

/-- The closure of the trace, as a nonempty compact set when it is compact. -/
def hullNC (e : PlaneRay) (s : ℝ) : NonemptyCompacts ℂ :=
  if h : IsCompact (closure (e.trace s)) then
    ⟨⟨closure (e.trace s), h⟩, (insert_nonempty _ _).closure⟩
  else finNC (m := 0) Fin.elim0

theorem coe_hullNC {e : PlaneRay} (he : GoodRay e) (s : ℝ) :
    (hullNC e s : Set ℂ) = closure (e.trace s) := by
  rw [hullNC, dif_pos (isCompact_closure_trace he s)]; rfl

theorem gridNC_subset (e : PlaneRay) (s : ℝ) (n : ℕ) : (gridNC e s n : Set ℂ) ⊆ e.trace s := by
  rintro x (rfl | ⟨i, rfl⟩)
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨_, tq_le s i, rfl⟩

theorem gridNC_mono (e : PlaneRay) (s : ℝ) : Monotone fun n => (gridNC e s n : Set ℂ) := by
  intro m n hmn
  rintro x (rfl | ⟨i, rfl⟩)
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨Fin.castLE (Nat.add_le_add_right hmn 1) i, rfl⟩

theorem subset_closure_range_tq (s : ℝ) : Iic s ⊆ closure (range (tq s)) := by
  intro u hu
  have hf : Continuous fun x : ℝ => min x s := continuous_id.min continuous_const
  have h1 : u ∈ (fun x : ℝ => min x s) '' closure (range ((↑) : ℚ → ℝ)) :=
    ⟨u, by rw [Rat.denseRange_cast.closure_range]; exact mem_univ _, min_eq_left hu⟩
  have h2 := image_closure_subset_closure_image hf h1
  have h3 : (fun x : ℝ => min x s) '' range ((↑) : ℚ → ℝ) = range (tq s) := by
    ext y
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨Encodable.encode q, by simp only [tq, Encodable.encodek, Option.getD_some]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨(Encodable.decode (α := ℚ) i).getD 0, rfl⟩, rfl⟩
  rwa [h3] at h2

theorem closure_trace_subset {e : PlaneRay} (he : GoodRay e) (s : ℝ) :
    closure (e.trace s) ⊆ closure (⋃ n, (gridNC e s n : Set ℂ)) := by
  refine closure_minimal ?_ isClosed_closure
  rintro x (rfl | ⟨u, hu, rfl⟩)
  · exact subset_closure (mem_iUnion.2 ⟨0, mem_insert _ _⟩)
  · have h1 := image_closure_subset_closure_image he.1 ⟨u, subset_closure_range_tq s hu, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨i, mem_insert_of_mem _ ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩⟩

/-- **The finite hulls converge to the hull.** -/
theorem tendsto_gridNC {e : PlaneRay} (he : GoodRay e) (s : ℝ) :
    Tendsto (gridNC e s) atTop (𝓝 (hullNC e s)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hK := isCompact_closure_trace he s
  filter_upwards [eventually_forall_exists_dist_lt hK (gridNC_mono e s)
    (closure_trace_subset he s) (half_pos hε)] with n hn
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_hullNC he s]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_) (half_lt_self hε)
  · intro x hx
    exact ⟨x, subset_closure (gridNC_subset e s n hx), by rw [dist_self]; exact (half_pos hε).le⟩
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := hn y hy
    exact ⟨z, hz, hyz.le⟩

/-! ### Kernel continuity in the Hausdorff metric -/

theorem hConv_of_tendsto {L : ℕ → NonemptyCompacts ℂ} {K : NonemptyCompacts ℂ}
    (h : Tendsto L atTop (𝓝 K)) : HConv (fun n => (L n : Set ℂ)) (K : Set ℂ) := by
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with n hn
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hn
  have hne : Metric.hausdorffEDist (L n : Set ℂ) (K : Set ℂ) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (L n).nonempty K.nonempty
      (L n).isCompact.isBounded K.isCompact.isBounded
  exact ⟨fun z hz => exists_dist_lt_of_hausdorffDist_lt hz hn hne,
    fun y hy => exists_dist_lt_of_hausdorffDist_lt' hy hn hne⟩

/-- The chart value of the normalized exterior map of a hull at capacity `s`. -/
def chartFn (s : ℝ) (z : ℂ) (K : NonemptyCompacts ℂ) : ℂ :=
  recipChart (exteriorInverse (K : Set ℂ) s) z

/-- Hulls containing `0` with a normalized exterior map at capacity `s`. -/
def chartSet (s : ℝ) : Set (NonemptyCompacts ℂ) :=
  {K | (0 : ℂ) ∈ (K : Set ℂ) ∧ reciprocalDisk (K : Set ℂ) s (exteriorInverse (K : Set ℂ) s)}

theorem tendsto_chartFn (s : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {K : NonemptyCompacts ℂ}
    (hK : K ∈ chartSet s) (L : ℕ → NonemptyCompacts ℂ) (hL : ∀ n, L n ∈ chartSet s)
    (hLt : Tendsto L atTop (𝓝 K)) :
    Tendsto (fun n => chartFn s z (L n)) atTop (𝓝 (chartFn s z K)) :=
  (tendstoLocallyUniformlyOn_recipChart (fun n => (hL n).2) hK.2 (fun n => (hL n).1) hK.1
    K.isCompact (hConv_of_tendsto hLt)).tendsto_at hz

/-! ### Measurability -/

/-- The Borel σ-algebra of the Hausdorff metric on nonempty compact sets. -/
@[reducible] def ncSigma : MeasurableSpace (NonemptyCompacts ℂ) := borel _

section Meas

attribute [local instance] ncSigma

theorem ncBorel : BorelSpace (NonemptyCompacts ℂ) := ⟨rfl⟩

attribute [local instance] ncBorel

theorem exists_measurable_chartFn (s : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ ψ : NonemptyCompacts ℂ → ℂ, Measurable ψ ∧ ∀ K ∈ chartSet s, ψ K = chartFn s z K :=
  exists_measurable_eqOn fun K hK L hL hLt => tendsto_chartFn s hz hK L hL hLt

variable {Ω H Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Y]

theorem measurable_readSigma (P : Measure Ω) {F : Ω → H} {g : H → Y} (hg : Measurable g)
    {h : Ω → Y} (hh : Measurable h) (hgh : ∀ x, h x = g (F x)) :
    Measurable[readSigma P F] h := by
  intro B hB
  refine MeasurableSpace.measurableSet_generateFrom ⟨hh hB, F ⁻¹' (g ⁻¹' B),
    ⟨g ⁻¹' B, hg hB, rfl⟩, .of_forall fun x => ?_⟩
  simp only [mem_preimage, hgh]

theorem measurableSet_readSigma_of_ae (P : Measure Ω) (F : Ω → H) {A : Set Ω}
    (hA : MeasurableSet A) (h : ∀ᵐ x ∂P, x ∈ A) : MeasurableSet[readSigma P F] A :=
  MeasurableSpace.measurableSet_generateFrom ⟨hA, univ, MeasurableSet.univ,
    h.mono fun x hx => by simp [hx]⟩

end Meas

section Plane

attribute [local instance] ncSigma ncBorel

variable {p : Seed}

theorem measurable_rayObs : Measurable fun a : PlaneRay =>
    (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
  Measurable.of_comap_le le_rfl

theorem measurable_rayη (u : ℝ) : Measurable fun x : PlanePair p => x.1.η u :=
  (measurable_pi_apply u).comp
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_rayObs))).comp
      measurable_fst)

theorem measurable_rayFlag : Measurable fun x : PlanePair p =>
    decide (Continuous x.1.U ∧ Continuous x.1.η) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    measurable_rayObs)))).comp measurable_fst

theorem measurable_η_record (J : Measure (PlanePair p)) (ρ : ℝ) {s u : ℝ} (hu : u ≤ s) :
    Measurable[readSigma J fun x : PlanePair p => x.1.record ρ s] fun x => x.1.η u := by
  refine measurable_readSigma J (g := fun r : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => (r.2.1 u).2.2)
    ?_ (measurable_rayη u) fun x => ?_
  · exact measurable_snd.comp (measurable_snd.comp
      ((measurable_pi_apply u).comp (measurable_fst.comp measurable_snd)))
  · simp [PlaneRay.record, PlaneRay.past, min_eq_left hu]

/-- Rays with continuous driver and trace, the trace tending to `0` in the past, read
countably. -/
def goodSet (p : Seed) : Set (PlanePair p) :=
  {x | (Continuous x.1.U ∧ Continuous x.1.η) ∧
    ∀ k : ℕ, ∃ N : ℕ, ∀ q : {q : ℚ // (q : ℝ) ≤ -(N : ℝ)},
      ‖x.1.η (q.1 : ℝ)‖ ≤ 1 / ((k : ℝ) + 1)}

theorem measurableSet_goodSet : MeasurableSet (goodSet p) := by
  have e : goodSet p = {x : PlanePair p | Continuous x.1.U ∧ Continuous x.1.η} ∩
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ q : {q : ℚ // (q : ℝ) ≤ -(N : ℝ)},
        {x : PlanePair p | ‖x.1.η (q.1 : ℝ)‖ ≤ 1 / ((k : ℝ) + 1)} := by
    ext x; simp [goodSet]
  rw [e]
  refine MeasurableSet.inter ?_ ?_
  · have : {x : PlanePair p | Continuous x.1.U ∧ Continuous x.1.η} =
        (fun x : PlanePair p => decide (Continuous x.1.U ∧ Continuous x.1.η)) ⁻¹' {true} := by
      ext x; simp
    rw [this]; exact measurable_rayFlag (measurableSet_singleton true)
  · refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter
      fun q => ?_
    exact measurableSet_le (measurable_norm.comp (measurable_rayη _)) measurable_const

theorem goodRay_of_mem {x : PlanePair p} (hx : x ∈ goodSet p) : GoodRay x.1 := by
  refine ⟨hx.1.2, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hx.2 k
  have hcl : IsClosed {u : ℝ | ‖x.1.η u‖ ≤ 1 / ((k : ℝ) + 1)} :=
    isClosed_le (continuous_norm.comp hx.1.2) continuous_const
  have hsub : Iio (-(N : ℝ)) ⊆ {u : ℝ | ‖x.1.η u‖ ≤ 1 / ((k : ℝ) + 1)} := by
    refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio).trans
      (closure_minimal ?_ hcl)
    rintro _ ⟨hu, ⟨q, rfl⟩⟩
    exact hN ⟨q, (mem_Iio.1 hu).le⟩
  rw [eventually_atBot]
  refine ⟨-(N : ℝ) - 1, fun u hu => ?_⟩
  rw [dist_zero_right]
  exact (hsub (show u < -(N : ℝ) by linarith)).trans_lt hk

theorem mem_goodSet_of_admissible {x : PlanePair p} (hx : x.1.admissible) : x ∈ goodSet p := by
  have hU : Continuous x.1.U := continuous_iff_continuousAt.2 fun u =>
    ((hx.2 (u + 1)).1.2.1).continuousAt (Iic_mem_nhds (by linarith))
  have hη : Continuous x.1.η := continuous_iff_continuousAt.2 fun u =>
    ((hx.2 (u + 1)).1.2.2.1).continuousAt (Iic_mem_nhds (by linarith))
  refine ⟨⟨hU, hη⟩, fun k => ?_⟩
  have ht := (hx.2 0).1.1
  obtain ⟨a, ha⟩ := eventually_atBot.1
    (ht.eventually (closedBall_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))
  obtain ⟨N, hN⟩ := exists_nat_ge (-a)
  refine ⟨N, fun q => ?_⟩
  have := ha q.1 (by linarith [q.2])
  simpa [mem_closedBall, dist_zero_right] using this

/-- The hull of the ray at the cut, read from the record. -/
def hullMap (s : ℝ) (x : PlanePair p) : NonemptyCompacts ℂ := by
  classical
  exact if x ∈ goodSet p then hullNC x.1 s else finNC (m := 0) Fin.elim0

/-- **The hull is a measurable function of the record.** -/
theorem measurable_hullMap (J : Measure (PlanePair p)) (hJ : ∀ᵐ x ∂J, x.1.admissible)
    (ρ s : ℝ) :
    Measurable[readSigma J fun x : PlanePair p => x.1.record ρ s] (hullMap s) := by
  classical
  have hG : MeasurableSet[readSigma J fun x : PlanePair p => x.1.record ρ s] (goodSet p) :=
    measurableSet_readSigma_of_ae J _ measurableSet_goodSet
      (hJ.mono fun x hx => mem_goodSet_of_admissible hx)
  set f : ℕ → PlanePair p → NonemptyCompacts ℂ := fun n x =>
    if x ∈ goodSet p then gridNC x.1 s n else finNC (m := 0) Fin.elim0 with hf
  have hfm : ∀ n, Measurable[readSigma J fun x : PlanePair p => x.1.record ρ s] (f n) := by
    intro n
    refine Measurable.ite hG ?_ measurable_const
    have hpi : Measurable[readSigma J fun x : PlanePair p => x.1.record ρ s]
        fun x : PlanePair p => fun i : Fin (n + 1) => x.1.η (tq s i) :=
      (@measurable_pi_iff (PlanePair p) (Fin (n + 1)) (fun _ => ℂ)
        (readSigma J fun x : PlanePair p => x.1.record ρ s) _ _).2
        fun i => measurable_η_record J ρ (tq_le s i)
    exact @Measurable.comp _ _ _ (readSigma J fun x : PlanePair p => x.1.record ρ s) _ _ _ _
      (continuous_finNC _).measurable hpi
  refine @measurable_of_tendsto_metrizable (PlanePair p) (NonemptyCompacts ℂ)
    (readSigma J fun x : PlanePair p => x.1.record ρ s) _ _ _ _ f (hullMap s) hfm ?_
  refine tendsto_pi_nhds.2 fun x => ?_
  by_cases hx : x ∈ goodSet p
  · simp only [hf, hullMap, if_pos hx]
    exact tendsto_gridNC (goodRay_of_mem hx) s
  · simp only [hf, hullMap, if_neg hx]
    exact tendsto_const_nhds

theorem hullMap_eq {x : PlanePair p} (hx : x.1.admissible) (s : ℝ) :
    (hullMap s x : Set ℂ) = x.1.trace s := by
  classical
  have hg := mem_goodSet_of_admissible hx
  rw [hullMap, if_pos hg, coe_hullNC (goodRay_of_mem hg),
    (isClosed_trace_of_admissible hx s).closure_eq]

/-- **Item 1(a): the chart at the cut is a measurable function of the record.** -/
theorem exists_measurable_recipChart (J : Measure (PlanePair p))
    (hJ : ∀ᵐ x ∂J, x.1.admissible) (ρ s : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ g : PlanePair p → ℂ, Measurable[readSigma J fun x : PlanePair p => x.1.record ρ s] g ∧
      ∀ᵐ x ∂J, g x = recipChart (x.1.inv s) z := by
  obtain ⟨ψ, hψ, hψe⟩ := exists_measurable_chartFn s hz
  refine ⟨ψ ∘ hullMap s, hψ.comp (measurable_hullMap J hJ ρ s), ?_⟩
  filter_upwards [hJ] with x hx
  have he := hullMap_eq hx s
  have hmem : hullMap s x ∈ chartSet s := by
    refine ⟨?_, ?_⟩
    · rw [he]; exact mem_insert _ _
    · rw [he]; exact reciprocalDisk_inv hx s
  rw [Function.comp_apply, hψe _ hmem, chartFn, he]
  rfl

theorem exists_measurable_recipChart_recFilt (J : Measure (PlanePair p))
    (hJ : ∀ᵐ x ∂J, x.1.admissible) (s : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ g : PlanePair p → ℂ, Measurable[recFilt J p.ρ s] g ∧
      ∀ᵐ x ∂J, g x = recipChart (x.1.inv s) z :=
  exists_measurable_recipChart J hJ p.ρ s hz

end Plane

end IGBlueprint.Lib.N21_3
