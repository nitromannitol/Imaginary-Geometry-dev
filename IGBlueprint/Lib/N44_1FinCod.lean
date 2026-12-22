import IGBlueprint.Lib.N44_1FinDefs
import IGBlueprint.Lib.N15_3Return

/-!
# Node 44.1: a measurable rule gives the curve from the order of its visits

`curve_eq`: two curves with dense times of the same order and the same values at these times are equal (a monotone change of the
clock). `same_of_order`: a curve with dense visits is determined by the order of the visits. `meas_dense`: dense visits are a
measurable event. `codeStep`: by Lusin–Souslin the inverse of the code is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N44_1Fin

namespace Cod

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### Two curves with the same order -/

/-- **A change of the clock from dense times.** -/
theorem raw_eq {p q : RawCurve} {t s : ℕ → unitInterval} (ht : DenseRange t) (hs : DenseRange s)
    (h : ∀ i j, t i < t j ↔ s i < s j) (hv : ∀ i, p (t i) = q (s i)) : Curve.ofRaw p = Curve.ofRaw q := by
  have hle : ∀ i j, t i ≤ t j ↔ s i ≤ s j := fun i j => by rw [← not_lt, ← not_lt, h]
  let F : unitInterval → ℝ := fun x => sSup (insert (0 : ℝ) {r : ℝ | ∃ i, t i ≤ x ∧ r = s i})
  have hbd : ∀ x, BddAbove (insert (0 : ℝ) {r : ℝ | ∃ i, t i ≤ x ∧ r = s i}) := fun x => by
    refine ⟨1, ?_⟩
    rintro _ (rfl | ⟨i, -, rfl⟩)
    exacts [zero_le_one, (s i).2.2]
  have hF : ∀ x, F x ∈ unitInterval := fun x => by
    refine ⟨le_csSup (hbd x) (mem_insert _ _), csSup_le ⟨0, mem_insert _ _⟩ ?_⟩
    rintro _ (rfl | ⟨i, -, rfl⟩)
    exacts [zero_le_one, (s i).2.2]
  let ψ : unitInterval → unitInterval := fun x => ⟨F x, hF x⟩
  have hm : Monotone ψ := fun x y hxy => by
    refine csSup_le_csSup (hbd y) ⟨0, mem_insert _ _⟩ (insert_subset_insert ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, hi.trans hxy, rfl⟩
  have hts : ∀ i, ψ (t i) = s i := fun i => by
    refine Subtype.ext (le_antisymm (csSup_le ⟨0, mem_insert _ _⟩ ?_) (le_csSup (hbd _) (mem_insert_of_mem _ ⟨i, le_rfl, rfl⟩)))
    rintro _ (rfl | ⟨j, hj, rfl⟩)
    exacts [(s i).2.1, (hle j i).1 hj]
  have hd : DenseRange ψ := hs.mono (by rintro _ ⟨i, rfl⟩; exact ⟨t i, hts i⟩)
  have hc : Continuous ψ := hm.continuous_of_denseRange hd
  have hsurj : Function.Surjective ψ := by
    rw [← range_eq_univ, ← (isCompact_range hc).isClosed.closure_eq]
    exact hd.closure_range
  refine N6_3.ofRaw_comp_mono hc hm ?_ ?_ ?_
  · obtain ⟨x, hx⟩ := hsurj 0
    exact le_antisymm ((hm (show 0 ≤ x from x.2.1)).trans hx.le) (ψ 0).2.1
  · obtain ⟨x, hx⟩ := hsurj 1
    exact le_antisymm (ψ 1).2.2 (hx.ge.trans (hm (show x ≤ 1 from x.2.2)))
  · have := ht.equalizer p.continuous (q.continuous.comp hc) (funext fun i => ?_)
    · exact fun u => congrFun this u
    · show p (t i) = q (ψ (t i))
      rw [hts, hv]

theorem dense_times {T : ℕ → ℝ} (hT : ∀ i, T i ∈ unitInterval) (h : unitInterval ⊆ closure (range T)) :
    DenseRange fun i => (⟨T i, hT i⟩ : unitInterval) := by
  refine Subtype.dense_iff.2 ?_
  rwa [← range_comp]

/-- **Two curves with dense times of the same order and the same values.** -/
theorem curve_eq {c d : Curve} {t s : ℕ → ℝ} (ht : ∀ i, t i ∈ unitInterval) (hs : ∀ i, s i ∈ unitInterval)
    (hdt : unitInterval ⊆ closure (range t)) (hds : unitInterval ⊆ closure (range s)) (h : ∀ i j, t i < t j ↔ s i < s j)
    (hv : ∀ i, c.run (t i) = d.run (s i)) : c = d := by
  rw [← N17_2Chart.ofRaw_rep c, ← N17_2Chart.ofRaw_rep d]
  refine raw_eq (dense_times ht hdt) (dense_times hs hds) h fun i => ?_
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
  exact hv i

/-! ### The visits -/

variable {z : SeedList} {c : Curve}

theorem visit_mem (c : Curve) (v : ℂ) : c.firstTime {pt v} ∈ unitInterval := N37_3.firstTime_mem c _

/-- The first time of a visited seed is its only visit. -/
theorem visit_run (hc : c.denseVisits z) (i : ℕ) : c.run (c.firstTime {pt (z i)}) = pt (z i) := by
  obtain ⟨t, ht⟩ := (hc.1 i).exists
  obtain ⟨u, hu, h⟩ := N2_9.exists_first (isClosed_singleton (x := pt (z i))) c
    ⟨⟨t, ht.1⟩, by rw [← N17_2Chart.run_coe]; exact ht.2⟩
  rw [← hu, N17_2Chart.run_coe]
  exact h

theorem visit_only (hc : c.denseVisits z) {i : ℕ} {t : ℝ} (ht : t ∈ unitInterval) (h : c.run t = pt (z i)) :
    t = c.firstTime {pt (z i)} :=
  (hc.1 i).unique ⟨ht, h⟩ ⟨visit_mem c _, visit_run hc i⟩

/-- **The order of the visits determines the curve.** -/
theorem same_of_order {d : Curve} (hc : c.denseVisits z) (hd : d.denseVisits z) (h : c.visitOrder z = d.visitOrder z) : c = d :=
  curve_eq (fun _ => visit_mem c _) (fun _ => visit_mem d _) hc.2 hd.2 (fun i j => iff_of_eq (congrFun (congrFun h i) j))
    fun i => (visit_run hc i).trans (visit_run hd i).symm

/-! ### Measurability -/

theorem dense_iff_rat {T : ℕ → ℝ} : unitInterval ⊆ closure (range T) ↔
    ∀ q : ℚ, (q : ℝ) ∈ unitInterval → ∀ n : ℕ, ∃ i, dist (q : ℝ) (T i) < 1 / ((n : ℝ) + 1) := by
  constructor
  · exact fun h q hq => Metric.mem_closure_range_iff_nat.1 (h hq)
  · intro h
    have h1 : Ioo (0 : ℝ) 1 ⊆ closure (Ioo 0 1 ∩ range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
    have h2 : Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ) ⊆ closure (range T) := by
      rintro _ ⟨h3, q, rfl⟩
      exact Metric.mem_closure_range_iff_nat.2 (h q (Ioo_subset_Icc_self h3))
    show Icc (0 : ℝ) 1 ⊆ _
    rw [← closure_Ioo (zero_ne_one (α := ℝ))]
    exact closure_minimal (h1.trans (closure_minimal h2 isClosed_closure)) isClosed_closure

theorem meas_first (v : ℂ) : Measurable fun c : Curve => c.firstTime {pt v} := N2_9.measurable_firstTime isClosed_singleton

theorem meas_dense (z : SeedList) : MeasurableSet {c : Curve | c.denseVisits z} := by
  have e : {c : Curve | c.denseVisits z} = (⋂ i, {c : Curve | c.visits (pt (z i)) = 1}) ∩
      ⋂ q : ℚ, ⋂ _ : (q : ℝ) ∈ unitInterval, ⋂ n : ℕ, ⋃ i, {c : Curve | dist (q : ℝ) (c.firstTime {pt (z i)}) < 1 / ((n : ℝ) + 1)} := by
    ext c
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
    refine and_congr (forall_congr' fun i => ?_) dense_iff_rat
    rw [Curve.visits, encard_eq_one]
    constructor
    · rintro ⟨t, h1, h2⟩
      exact ⟨t, Subset.antisymm (fun s hs => h2 s hs) (singleton_subset_iff.2 h1)⟩
    · rintro ⟨t, h⟩
      exact ⟨t, h ▸ mem_singleton t, fun s hs => by rwa [h] at hs⟩
  rw [e]
  refine (MeasurableSet.iInter fun i => N15_3R.measurableSet_visits_one _).inter (MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => ?_)
  exact measurableSet_lt (measurable_const.dist (meas_first _)) measurable_const

theorem meas_code (z : SeedList) : Measurable fun c : Curve => orderCode (c.visitOrder z) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_to_bool ?_
  have e : (fun c : Curve => orderCode (c.visitOrder z) i j) ⁻¹' {true} =
      {c : Curve | c.firstTime {pt (z i)} < c.firstTime {pt (z j)}} := by
    ext c
    exact decide_eq_true_iff
  rw [e]
  exact measurableSet_lt (meas_first _) (meas_first _)

theorem code_inj {r r' : LeafOrder} (h : orderCode r = orderCode r') : r = r' :=
  funext fun i => funext fun j => propext (decide_eq_decide.1 (congrFun (congrFun h i) j))

end Cod

open Cod

/-- **A measurable rule gives the curve from the order of its visits.** -/
theorem codeStep : CodeStep := by
  intro z _
  have : StandardBorelSpace {c : Curve | c.denseVisits z} := (meas_dense z).standardBorel
  let g : {c : Curve | c.denseVisits z} → ℕ → ℕ → Bool := fun c => orderCode (c.1.visitOrder z)
  have hg : MeasurableEmbedding g := ((meas_code z).comp measurable_subtype_coe).measurableEmbedding fun a b h =>
    Subtype.ext (same_of_order a.2 b.2 (code_inj h))
  refine ⟨Function.extend g Subtype.val fun _ => default, hg.measurable_extend measurable_subtype_coe measurable_const,
    fun c _ hc => ?_⟩
  exact hg.injective.extend_apply Subtype.val _ ⟨c, hc⟩

end IGBlueprint.Lib.N44_1Fin
