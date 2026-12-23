import IGBlueprint.Lib.S2_N11_4NormalChart
import IGBlueprint.Lib.N11_4RdgMeas

/-!
# Node 11.4, the arrival: the last point over a moving closed set is measurable

`exists_measurable_last`: maps `Φ z` and nonempty closed sets `L z` depend measurably on `z`. Where `Φ z` is continuous and
`b > 0` is the last `y` with `Φ z (σ y) ∈ L z`, the chosen function is `b`. Only values at rational points are used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNRat

namespace IGBlueprint
namespace Lib.N11_4Arw

open IGBlueprint.Lib.N11_4F

local instance borelSph_lst : BorelSpace Sph := ⟨rfl⟩
local instance metricSph_lst : MetricSpace Sph := CurveBorel.sphMetric

theorem continuous_realPt : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

/-- Up to every precision there is a rational point between `q` and `n` whose value is near `L`. -/
def Seen (φ : ℝ → Sph) (L : Set Sph) (q n : ℕ → ℚ) (i : ℕ) : Prop :=
  ∀ m : ℕ, ∃ y : ℚ, q i ≤ y ∧ y ≤ n i ∧ ∃ j : ℕ, dist (φ y) (TopologicalSpace.denseSeq Sph j) < 1 / ((m : ℝ) + 1) ∧
    (L ∩ Metric.ball (TopologicalSpace.denseSeq Sph j) (1 / ((m : ℝ) + 1))).Nonempty

theorem seen_of_mem {φ : ℝ → Sph} (hφ : Continuous φ) {L : Set Sph} {q n : ℕ → ℚ} {i : ℕ} {b : ℝ} (hb : φ b ∈ L)
    (h1 : (q i : ℝ) < b) (h2 : b < n i) : Seen φ L q n i := by
  intro m
  have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq Sph).exists_dist_lt (φ b) hε
  have hO : IsOpen {y : ℝ | dist (φ y) (TopologicalSpace.denseSeq Sph j) < 1 / ((m : ℝ) + 1)} :=
    isOpen_lt (hφ.dist continuous_const) continuous_const
  obtain ⟨y, hy, y', rfl⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open (hO.inter isOpen_Ioo) ⟨b, hj, h1, h2⟩ |>.elim
    fun y hy => (⟨(y : ℝ), hy, y, rfl⟩ : ∃ x : ℝ, x ∈ _ ∧ ∃ y : ℚ, (y : ℝ) = x)
  exact ⟨y', by exact_mod_cast hy.2.1.le, by exact_mod_cast hy.2.2.le, j, hy.1, φ b, hb, hj⟩

theorem mem_of_seen {φ : ℝ → Sph} (hφ : Continuous φ) {L : Set Sph} (hL : IsClosed L) {q n : ℕ → ℚ} {i : ℕ}
    (h : Seen φ L q n i) : ∃ y : ℝ, (q i : ℝ) ≤ y ∧ φ y ∈ L := by
  choose y h1 h2 j hj w hw using h
  obtain ⟨x, hx, ψ, hψ, hlim⟩ := (isCompact_Icc (a := (q i : ℝ)) (b := n i)).tendsto_subseq
    fun m => (⟨by exact_mod_cast h1 m, by exact_mod_cast h2 m⟩ : ((y m : ℚ) : ℝ) ∈ Icc (q i : ℝ) (n i))
  refine ⟨x, hx.1, ?_⟩
  have h3 : Tendsto (fun m => φ (y (ψ m))) atTop (𝓝 (φ x)) := (hφ.tendsto x).comp hlim
  have h0 : Tendsto (fun m : ℕ => 1 / ((ψ m : ℝ) + 1) + 1 / ((ψ m : ℝ) + 1)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hψ.tendsto_atTop
    simpa using this.add this
  have h4 : Tendsto (fun m => dist (φ (y (ψ m))) (w (ψ m))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) h0
    have h5 : dist (w (ψ m)) _ < _ := (hw (ψ m)).2
    exact (dist_triangle_right _ _ _).trans (add_le_add (hj (ψ m)).le h5.le)
  exact hL.mem_of_tendsto ((tendsto_iff_of_dist h4).1 h3) (Eventually.of_forall fun m => (hw (ψ m)).1)

theorem measurableSet_seen {Z : Type*} [MeasurableSpace Z] {φ : Z → ℝ → Sph} (hφ : ∀ y, Measurable fun z => φ z y)
    {L : Z → Set Sph} (hL : ∀ V : Set Sph, IsOpen V → MeasurableSet {z | (L z ∩ V).Nonempty}) (q n : ℕ → ℚ) (i : ℕ) :
    MeasurableSet {z | Seen (φ z) (L z) q n i} := by
  simp only [Seen, ofPred_forall, ofPred_exists, ofPred_and]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun y => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (MeasurableSet.iUnion fun j => ?_))
  exact (measurableSet_lt ((hφ y).dist measurable_const) measurable_const).inter (hL _ Metric.isOpen_ball)

/-- **The last point over `L z` is measurable.** -/
theorem exists_measurable_last {Z : Type*} [MeasurableSpace Z] {φ : Z → ℝ → Sph} (hφ : ∀ y, Measurable fun z => φ z y)
    {L : Z → Set Sph} (hL : ∀ V : Set Sph, IsOpen V → MeasurableSet {z | (L z ∩ V).Nonempty}) :
    ∃ β : Z → ℝ, Measurable β ∧ ∀ z, Continuous (φ z) → IsClosed (L z) → ∀ b > 0, φ z b ∈ L z →
      (∀ y > b, φ z y ∉ L z) → β z = b := by
  classical
  obtain ⟨p, hp⟩ := exists_surjective_nat (ℚ × ℚ)
  set q : ℕ → ℚ := fun i => (p i).1
  set n : ℕ → ℚ := fun i => (p i).2
  refine ⟨fun z => (⨆ i, if Seen (φ z) (L z) q n i then ENNReal.ofReal (q i) else 0).toReal,
    (Measurable.iSup fun i => Measurable.ite (measurableSet_seen hφ hL q n i) measurable_const measurable_const).ennreal_toReal,
    fun z hc hcl b hb hbL hlast => ?_⟩
  have : (⨆ i, if Seen (φ z) (L z) q n i then ENNReal.ofReal (q i) else 0) = ENNReal.ofReal b := by
    refine le_antisymm (iSup_le fun i => ?_) (le_of_forall_lt fun c hc' => ?_)
    · split_ifs with h
      · obtain ⟨y, h1, h2⟩ := mem_of_seen hc hcl h
        exact ENNReal.ofReal_le_ofReal (h1.trans (not_lt.1 fun h3 => hlast y h3 h2))
      · exact zero_le
    · have hct : c ≠ ∞ := (hc'.trans_le le_top).ne
      have h1 : c.toReal < b := (ENNReal.lt_ofReal_iff_toReal_lt hct).1 hc'
      obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn h1
      obtain ⟨v, hv⟩ := exists_rat_gt b
      obtain ⟨i, hi⟩ := hp (u, v)
      have hqi : q i = u := congrArg Prod.fst hi
      have hni : n i = v := congrArg Prod.snd hi
      refine lt_of_lt_of_le ?_ (le_iSup _ i)
      have hs : Seen (φ z) (L z) q n i := seen_of_mem hc hbL (by rw [hqi]; exact hu2) (by rw [hni]; exact hv)
      simp only [hs, ite_true]
      rw [hqi]
      exact (ENNReal.lt_ofReal_iff_toReal_lt hct).2 hu1
  show ENNReal.toReal _ = b
  rw [this, ENNReal.toReal_ofReal hb.le]

end Lib.N11_4Arw
end IGBlueprint
