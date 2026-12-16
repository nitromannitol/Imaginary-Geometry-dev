import IGBlueprint.Lib.N6_2
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.CurveRepMeasurable

/-!
# Node 6.2: the parts

* Transport of measurable almost sure events from every run to `stageLaw`.
* The measurable event `Seen` (good stage, start at `0`, end point not the start unless the trace
  returns to `0`), almost sure for `stageLaw` since every run is generated almost surely.
* The node's event is the preimage under `Curve.rep` of a Borel set of raw curves: the shore is a
  countable union of compact sets, and hitting a closed set at a time of a closed set of times is a
  closed condition on `C(I, Sph)`.
* The node from its core (no return to `0`, visits to the shore at arbitrarily small capacity
  times) and the measurability of `Curve.rep`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_2Parts

open IGBlueprint

attribute [local instance] IGBlueprint.Lib.PathMeasurable.sph_borel

/-! ### Transport to the stage law -/

/-- An event that is measurable and almost sure for every run is almost sure for `stageLaw`. -/
theorem ae_stageLaw_of {q : ℝ} {w : Word} (hex : ∃ μ, IsStageLaw q w μ) {S : Set Stage}
    (hS : MeasurableSet S)
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs q w e.law X → ∀ᵐ ω ∂e.law, X ω ∈ S) :
    ∀ᵐ a ∂stageLaw q w, a ∈ S := by
  obtain ⟨e, X, hR, hX, hmap⟩ := Classical.epsilon_spec hex
  have e1 : stageLaw q w = e.law.map X := hmap.symm
  rw [e1]
  exact (ae_map_iff hX (p := fun a => a ∈ S) hS).2 (h e X hR)

/-- For an ordinary parameter and a ready word, a stage law exists. -/
theorem stageLaw_exists {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∃ μ, IsStageLaw k w μ :=
  StageLaw.exists_isStageLaw hk.1 hw.1

/-! ### The deterministic stage facts, as a measurable event -/

/-- Good stages starting at `0` whose end point is not `pt 0` unless the trace is `0` at some
positive integer time. -/
def Seen : Set Stage :=
  PathMeasurable.good ∩ {a | a.η 0 = 0} ∩
    ({a | PathMeasurable.endPt a ≠ pt 0} ∪ ⋃ q : ℕ, {a | a.η ((q : ℝ≥0) + 1) = 0})

theorem measurableSet_seen : MeasurableSet Seen := by
  refine (PathMeasurable.measurableSet_good.inter ?_).inter
    ((PathMeasurable.measurable_endPt (measurableSet_singleton (pt 0))).compl.union
      (MeasurableSet.iUnion fun q => ?_))
  · exact PathMeasurable.measurable_eta_at 0 (measurableSet_singleton 0)
  · exact PathMeasurable.measurable_eta_at _ (measurableSet_singleton 0)

theorem seen_of_generated {a : Stage} (hg : a.generated) : a ∈ Seen := by
  have hη := N4_3Start.eta_continuous hg
  refine ⟨⟨PathMeasurable.good_of_generated hg, hg.1.1⟩, ?_⟩
  by_cases h : PathMeasurable.endPt a = pt 0
  · refine Or.inr ?_
    rw [PathMeasurable.endPt_eq hη] at h
    unfold Stage.endPoint at h
    split_ifs at h with htop
    · exact absurd h (OnePoint.infty_ne_coe (0 : ℂ))
    · refine mem_iUnion.2 ⟨⌈a.life.toNNReal⌉₊, ?_⟩
      show a.η ((⌈a.life.toNNReal⌉₊ : ℝ≥0) + 1) = 0
      rw [hg.2.2.1 ((⌈a.life.toNNReal⌉₊ : ℝ≥0) + 1) ?_]
      · exact OnePoint.coe_injective h
      · exact (ENNReal.coe_toNNReal htop).symm.le.trans
          (ENNReal.coe_le_coe.2 ((Nat.le_ceil _).trans le_self_add))
  · exact Or.inl h

/-! ### The node's event is Borel when `Curve.rep` is measurable -/

/-- Raw curves visiting `A` at arbitrarily small positive times. -/
def Early (A : Set Sph) : Set RawCurve :=
  {f | ∀ n : ℕ, ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) < 1 / ((n : ℝ) + 1) ∧ f t ∈ A}

/-- Times in `[1/(j+1), 1/(n+1) − 1/(j+1)]`. -/
def Cj (n j : ℕ) : Set unitInterval :=
  {t | 1 / ((j : ℝ) + 1) ≤ (t : ℝ) ∧ (t : ℝ) + 1 / ((j : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1)}

/-- The compact pieces of the shore. -/
def Km (s : Side) (m : ℕ) : Set Sph :=
  realPt '' {x : ℝ | 1 / ((m : ℝ) + 1) ≤ s.sign * x ∧ s.sign * x ≤ (m : ℝ) + 1}

theorem isClosed_Cj (n j : ℕ) : IsClosed (Cj n j) :=
  (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le (continuous_subtype_val.add continuous_const) continuous_const)

theorem isCompact_band (s : Side) (m : ℕ) :
    IsCompact {x : ℝ | 1 / ((m : ℝ) + 1) ≤ s.sign * x ∧ s.sign * x ≤ (m : ℝ) + 1} := by
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const (continuous_const.mul continuous_id)).inter
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)
  · refine (Metric.isBounded_Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)).subset ?_
    rintro x ⟨h1, h2⟩
    cases s
    · simp only [Side.sign] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · simp only [Side.sign] at h1 h2
      exact ⟨by linarith, by linarith⟩

theorem isClosed_Km (s : Side) (m : ℕ) : IsClosed (Km s m) :=
  ((isCompact_band s m).image
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal : Continuous realPt)).isClosed

/-- Hitting a closed set at a time of a closed set of times is a closed condition. -/
theorem isClosed_hit {C : Set unitInterval} {K : Set Sph} (hC : IsClosed C) (hK : IsClosed K) :
    IsClosed {f : RawCurve | ∃ t ∈ C, f t ∈ K} := by
  have h : IsClosed {p : RawCurve × unitInterval | p.2 ∈ C ∧ p.1 p.2 ∈ K} :=
    (hC.preimage continuous_snd).inter (hK.preimage continuous_eval)
  have e : {f : RawCurve | ∃ t ∈ C, f t ∈ K} =
      Prod.fst '' {p : RawCurve × unitInterval | p.2 ∈ C ∧ p.1 p.2 ∈ K} := by
    ext f
    constructor
    · rintro ⟨t, ht, hf⟩
      exact ⟨(f, t), ⟨ht, hf⟩, rfl⟩
    · rintro ⟨⟨g, t⟩, ⟨ht, hg⟩, rfl⟩
      exact ⟨t, ht, hg⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ h

theorem measurableSet_early (s : Side) : MeasurableSet (Early s.physicalRay) := by
  have e : Early s.physicalRay = ⋂ n : ℕ, ⋃ m : ℕ, ⋃ j : ℕ,
      {f : RawCurve | ∃ t ∈ Cj n j, f t ∈ Km s m} := by
    ext f
    simp only [Early, mem_iInter, mem_iUnion, mem_setOf_eq]
    refine forall_congr' fun n => ⟨?_, ?_⟩
    · rintro ⟨t, ht0, htn, x, hx, hfx⟩
      have hx' : 0 < s.sign * x := hx
      have hd : 0 < min (t : ℝ) (1 / ((n : ℝ) + 1) - t) := lt_min ht0 (by linarith)
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd
      obtain ⟨m1, hm1⟩ := exists_nat_one_div_lt hx'
      obtain ⟨m2, hm2⟩ := exists_nat_ge (s.sign * x)
      have hc1 : (m1 : ℝ) ≤ (max m1 m2 : ℕ) := by exact_mod_cast le_max_left m1 m2
      have hc2 : (m2 : ℝ) ≤ (max m1 m2 : ℕ) := by exact_mod_cast le_max_right m1 m2
      have hm : 1 / (((max m1 m2 : ℕ) : ℝ) + 1) ≤ 1 / ((m1 : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hj1 := min_le_left (t : ℝ) (1 / ((n : ℝ) + 1) - t)
      have hj2 := min_le_right (t : ℝ) (1 / ((n : ℝ) + 1) - t)
      refine ⟨max m1 m2, j, t, ⟨by linarith, by linarith⟩, x, ⟨by linarith, by linarith⟩, hfx⟩
    · rintro ⟨m, j, t, ⟨hj1, hj2⟩, x, ⟨hx1, hx2⟩, hfx⟩
      have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hx : x ∈ s.ray := show 0 < s.sign * x by linarith
      exact ⟨t, by linarith, by linarith, x, hx, hfx⟩
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun j =>
    (isClosed_hit (isClosed_Cj n j) (isClosed_Km s m)).measurableSet

theorem one_div_succ_le_one (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_one (by positivity)]
  linarith

/-- The node's event is the preimage of `Early` under `Curve.rep`. -/
theorem event_eq (s : Side) :
    {c : Curve | ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay} =
      Curve.rep ⁻¹' Early s.physicalRay := by
  ext c
  simp only [mem_setOf_eq, mem_preimage, Early]
  constructor
  · intro h n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, ⟨ht0, ht1⟩, hc⟩ := h _ hn
    rw [min_eq_right (one_div_succ_le_one n)] at ht1
    have hI : t ∈ unitInterval := ⟨ht0.le, by linarith [one_div_succ_le_one n]⟩
    refine ⟨⟨t, hI⟩, ht0, ht1, ?_⟩
    rw [Curve.run, dif_pos hI] at hc
    exact hc
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨t, ht0, ht1, hc⟩ := h n
    refine ⟨t, ⟨ht0, lt_min (by linarith [one_div_succ_le_one n]) (by linarith)⟩, ?_⟩
    rw [Curve.run, dif_pos t.2]
    exact hc

theorem measurableSet_event (s : Side) (hrepm : Measurable Curve.rep) :
    MeasurableSet {c : Curve | ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay} := by
  rw [event_eq]
  exact hrepm (measurableSet_early s)

/-! ### Assembly -/

/-- **Node 6.2 from its core.** Everything but two inputs is proved: the measurability of
`Curve.rep` (for the node's event) and the probabilistic core: almost surely the trace does not
return to `0` and visits the shore at arbitrarily small capacity times. -/
theorem n6_2_of_core (k : ℝ) (w : Word) (s : Side) (hk : ordinary k) (hw : w.ready)
    (hrepm : Measurable Curve.rep)
    (hcore : ∀ᵐ a ∂stageLaw k w, (∀ v : ℝ≥0, 0 < v → a.η v ≠ 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧ pt (a.η v) ∈ s.physicalRay) :
    ∀ᵐ c ∂chordal k w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay := by
  have hseen : ∀ᵐ a ∂stageLaw k w, a ∈ Seen :=
    ae_stageLaw_of (stageLaw_exists hk hw) measurableSet_seen fun e X hR =>
      hR.2.2.mono fun ω h => seen_of_generated h.2
  refine N6_2.n6_2_of_parts k w s (PathMeasurable.aemeasurable_path hk.1 hw.1)
    (measurableSet_event s hrepm) ?_
  filter_upwards [hseen, hcore] with a ha hc
  obtain ⟨⟨hgood, h0⟩, hend⟩ := ha
  obtain ⟨hη, hT⟩ := hgood
  have hne : a.endPoint ≠ pt 0 := by
    rcases hend with h | h
    · have h' : PathMeasurable.endPt a ≠ pt 0 := h
      rwa [PathMeasurable.endPt_eq hη] at h'
    · obtain ⟨q, hq⟩ := mem_iUnion.1 h
      have hq' : a.η ((q : ℝ≥0) + 1) = 0 := hq
      exact absurd hq' (hc.1 ((q : ℝ≥0) + 1) (by positivity))
  exact ⟨PathMeasurable.fromTime_continuousOn_good ⟨hη, hT⟩, N4_3Rep.hasRep _, h0, hc.1, hne,
    hc.2⟩

/-- **Node 6.2 from its probabilistic core alone** (`Curve.rep` is measurable,
`IGBlueprint.Lib.CurveRepMeasurable.measurable_rep`). -/
theorem n6_2_of_ae (k : ℝ) (w : Word) (s : Side) (hk : ordinary k) (hw : w.ready)
    (hcore : ∀ᵐ a ∂stageLaw k w, (∀ v : ℝ≥0, 0 < v → a.η v ≠ 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧ pt (a.η v) ∈ s.physicalRay) :
    ∀ᵐ c ∂chordal k w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay :=
  n6_2_of_core k w s hk hw CurveRepMeasurable.measurable_rep hcore

end IGBlueprint.Lib.N6_2Parts
