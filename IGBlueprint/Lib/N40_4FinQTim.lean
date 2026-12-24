import IGBlueprint.Lib.N40_4FinQDet
import IGBlueprint.Lib.N40_4FinQHld
import IGBlueprint.Lib.N40_4FinQPth

/-!
# Node 40.4: the first time at a random point, and the changes in terms of measurable data

`aem_first`: the first time at which a random path is at a random point is measurable. `lt_marks`: the number of the changes in the gap in
terms of the points `wpt`. `back_eq`: an equality of curves in the chart in terms of the curves in the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc between_eq)
open IGBlueprint.Lib.N42_4Fin (Crs ck ck_mem ck_lt packed_ck)
open TopologicalSpace (denseRange_denseSeq)

theorem first_iff {E : Type} [MetricSpace E] {X : ℝ≥0 → E} (hX : Continuous X) {z : E} {τ : ℝ≥0} (h0 : 0 < τ) (h1 : X τ = z)
    (h2 : ∀ t, X t = z → τ ≤ t) (s : ℝ≥0) : τ ≤ s ↔ 0 < s ∧ ∀ m : ℕ, ∃ n, dq n ≤ s ∧ dist (X (dq n)) z < 1 / ((m : ℝ) + 1) := by
  constructor
  · intro hs
    refine ⟨h0.trans_le hs, fun m => ?_⟩
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h3 : IsOpen (Iio s ∩ {t | dist (X t) z < 1 / ((m : ℝ) + 1)}) := isOpen_Iio.inter (isOpen_lt (by fun_prop) continuous_const)
    have h4 : τ ∈ closure (Iio s) := by rw [closure_Iio' (a := s) ⟨0, h0.trans_le hs⟩]; exact hs
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h4 {t | dist (X t) z < 1 / ((m : ℝ) + 1)} (isOpen_lt (by fun_prop) continuous_const)
      (by show dist (X τ) z < _; rw [h1, dist_self]; exact hpos)
    obtain ⟨n, hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open h3 ⟨y, hy2, hy1⟩
    exact ⟨n, le_of_lt hn.1, hn.2⟩
  · rintro ⟨-, h3⟩
    choose n hn1 hn2 using h3
    obtain ⟨t, ht, φ, hφ, hl⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).tendsto_subseq fun m => ⟨bot_le, hn1 m⟩
    have h4 : Tendsto (fun m => X (dq (n m))) atTop (𝓝 z) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => (hn2 m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have h5 : X t = z := tendsto_nhds_unique ((hX.tendsto t).comp hl) (h4.comp hφ.tendsto_atTop)
    exact (h2 t h5).trans ht.2

/-- **The first time at a random point is measurable.** -/
theorem aem_first {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {E : Type} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {X : ℝ≥0 → Ω → E} (hX : ∀ t, AEMeasurable (X t) ν) {z : Ω → E} (hz : AEMeasurable z ν) {τ : Ω → ℝ≥0}
    (h : ∀ᵐ ω ∂ν, Continuous (fun t => X t ω) ∧ 0 < τ ω ∧ X (τ ω) ω = z ω ∧ ∀ t, X t ω = z ω → τ ω ≤ t) : AEMeasurable τ ν := by
  refine NullMeasurable.aemeasurable ?_
  refine @measurable_of_Iic _ _ _ _ _ (NullMeasurableSpace.instMeasurableSpace (μ := ν)) _ _ _ _ fun s => ?_
  have e : ∀ᵐ ω ∂ν, (τ ω ≤ s ↔ 0 < s ∧ ∀ m : ℕ, ∃ n, dq n ≤ s ∧ dist (X (dq n) ω) (z ω) < 1 / ((m : ℝ) + 1)) :=
    h.mono fun ω ⟨a1, a2, a3, a4⟩ => first_iff a1 a2 a3 a4 s
  have h1 : NullMeasurableSet {ω | 0 < s ∧ ∀ m : ℕ, ∃ n, dq n ≤ s ∧ dist (X (dq n) ω) (z ω) < 1 / ((m : ℝ) + 1)} ν := by
    have e2 : {ω | 0 < s ∧ ∀ m : ℕ, ∃ n, dq n ≤ s ∧ dist (X (dq n) ω) (z ω) < 1 / ((m : ℝ) + 1)} =
        {_ω : Ω | 0 < s} ∩ ⋂ m : ℕ, ⋃ n : ℕ, {_ω : Ω | dq n ≤ s} ∩ {ω | dist (X (dq n) ω) (z ω) < 1 / ((m : ℝ) + 1)} := by
      ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    rw [e2]
    exact (MeasurableSet.const _).nullMeasurableSet.inter (NullMeasurableSet.iInter fun m => NullMeasurableSet.iUnion fun n =>
      (MeasurableSet.const _).nullMeasurableSet.inter (nullMeasurableSet_lt ((hX _).dist hz) aemeasurable_const))
  exact h1.congr (e.mono fun ω h => propext h.symm)

variable {p : Seed} {u : StrictPlan} {l : Lens} {h : PlaneField} {S S' : ℝ} {i : ℕ}

theorem wpt_eq {j : ℕ} (hj : j < (run u p h).stages.length) :
    wpt u p j h = pt (lineArc (line u p h).pos (ck ((run u p h).stages[j]).2)) := by
  unfold wpt
  rw [List.getElem?_eq_getElem hj]
  exact packed_ck _

theorem marks_wpt (hu : u.valid) (hL : ProperLine (line u p h).pos) (C : Crs l (line u p h).pos S S') (hi : i < (marks u p l h).length) :
    (marks u p l h).getD i (pt 0) = wpt u p (before u p l h + i) h := by
  obtain ⟨hj, a1, -⟩ := (chg hu hL C).2.1 i hi
  rw [a1, wpt_eq hj]

/-- **The number of the changes in the gap.** -/
theorem lt_marks (hu : u.valid) (hL : ProperLine (line u p h).pos) (C : Crs l (line u p h).pos S S') :
    i < (marks u p l h).length ↔ before u p l h + i < (run u p h).stages.length ∧
      wpt u p (before u p l h + i) h ∈ closure l.room ∧ wpt u p (before u p l h + i) h ≠ l.exit := by
  obtain ⟨-, a2, a3⟩ := chg hu hL C
  constructor
  · intro hi
    obtain ⟨hj, -, b2⟩ := a2 i hi
    refine ⟨hj, ?_, ?_⟩
    · rw [wpt_eq hj]; exact (C.mem _ (Ioo_subset_Icc_self (ck_mem _))).2 (Ioo_subset_Icc_self b2)
    · rw [wpt_eq hj]
      intro he
      exact b2.2.ne (C.exit_eq hL (Ioo_subset_Icc_self (ck_mem _)) he.symm)
  · rintro ⟨hj, b1, b2⟩
    by_contra hge
    have hm : before u p l h + (marks u p l h).length < (run u p h).stages.length := by omega
    have h1 := a3 hm
    have h2 : ck ((run u p h).stages[before u p l h + (marks u p l h).length]).2 ≤ ck ((run u p h).stages[before u p l h + i]).2 := by
      rcases Nat.eq_or_lt_of_le (not_lt.1 hge) with h3 | h3
      · simp only [h3]; exact le_rfl
      · exact (ck_lt.2 (List.pairwise_iff_getElem.1 (N42_4Fin.stg (p := p) (h := h) u hu).sorted _ _ hm hj (by omega))).le
    rw [wpt_eq hj] at b1 b2
    have h3 := (C.mem _ (Ioo_subset_Icc_self (ck_mem _))).1 b1
    exact b2 (by rw [C.exit, h3.2.antisymm (h1.trans h2)])

theorem piece_sub {b : Passage} (hb : ProperLine b.pos) (C : Crs l b.pos S S') {V : ℝ} (hV : V ∈ Ioc S S') :
    (b.packedLine.between l.entry (pt (lineArc b.pos V))).trace ⊆ closure l.room := by
  have hV1 : V ∈ Icc (0 : ℝ) 1 := C.sub ⟨hV.1.le, hV.2⟩
  rw [C.entry, (between_eq hb C.hS hV1 hV.1).1]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact (C.mem x ⟨C.hS.1.trans hx.1, hx.2.trans hV1.2⟩).2 ⟨hx.1, hx.2.trans hV.2⟩

theorem map_self' {c : Curve} {f : SphereMap} (h : ∀ x ∈ c.trace, f x = x) : c.map f = c := by
  have h1 : c.map f = Curve.ofFun c.run := N1_2.ofFun_congr fun s hs => h _ ⟨s, hs, rfl⟩
  rw [h1, N1_2.ofFun_eq_ofRaw (q := c.rep) fun u => (N1_2.run_eq_rep c u).symm, N17_2Chart.ofRaw_rep]

/-- **Equal curves in the chart are equal curves in the plane.** -/
theorem back_eq (hv : l.valid) {P c : Curve} (hP : P.trace ⊆ closure half) (hc : c.trace ⊆ closure l.room) :
    P = c.map (InverseOn l.chart (closure half)) ↔ P.map l.chart = c := by
  have hb := hv.2.2.2.1
  have hinv : ∀ x ∈ closure l.room, InverseOn l.chart (closure half) x ∈ closure half ∧ l.chart (InverseOn l.chart (closure half) x) = x :=
    fun x hx => by
      obtain ⟨z, hz, he⟩ := hb.surjOn hx
      exact Classical.epsilon_spec (p := fun z => z ∈ closure half ∧ l.chart z = x) ⟨z, hz, he⟩
  constructor
  · rintro rfl
    rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc (N29_8Prop.continuousOn_inverse hv)
      (fun x hx => (hinv x hx).1) hv.2.2.1]
    exact map_self' fun x hx => (hinv x (hc hx)).2
  · rintro rfl
    rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hP hv.2.2.1 hb.mapsTo (N29_8Prop.continuousOn_inverse hv)]
    exact (map_self' fun x hx => N6_4Fin.inverseOn_eq hb.injOn (hP hx)).symm

end IGBlueprint.Lib.N40_4Fin
