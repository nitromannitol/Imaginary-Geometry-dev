import IGBlueprint.Lib.N43_3FinDefs
import IGBlueprint.Lib.N42_1FinVisit
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N8_4FinRem
import IGBlueprint.Lib.N15_3Ins
import IGBlueprint.Lib.StrongMarkovVisit
import IGBlueprint.Lib.N5_2FinR

/-!
# Node 43.3: a chord crosses the last interval, at a regular point

For a word whose cumulatives exceed `crit k`: a given nonzero real point is not on the chord (`ae_miss_pt`; a passive mark is
inserted there), and the chord meets `[q, ∞)` if the right total is below `avoid k` and no cumulative before `q` is at most
`-2` (`ae_meets`; a passive mark is inserted far out, then 2.6).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin.Cho

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_3
open IGBlueprint.Lib.N42_1Fin (StrandOK Reg ae_strand)
open IGBlueprint.Lib.N7_3Fin (Facts)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {k : ℝ} {v : Word}

/-- A real point of the completed path is met up to the lifetime. -/
theorem exists_time {y : Stage} (hg : y.generated) {x : ℝ} (hx : realPt x ∈ y.path.trace) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ y.life ∧ y.η t = (x : ℂ) := by
  have key : ∀ t : ℝ≥0, y.η t = (x : ℂ) → ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ y.life ∧ y.η t = (x : ℂ) := fun t ht => by
    rcases le_total (t : ℝ≥0∞) y.life with h | h
    · exact ⟨t, h, ht⟩
    · exact ⟨y.life.toNNReal, ENNReal.coe_toNNReal_le_self, by rw [← hg.2.2.1 t h]; exact ht⟩
  rw [N9_2Path.trace_path hg] at hx
  obtain ⟨u, -, hu⟩ := hx
  unfold Stage.fromTime at hu
  split_ifs at hu with h
  · exact key _ (OnePoint.coe_injective hu)
  · unfold Stage.endPoint at hu
    split_ifs at hu with h'
    · exact absurd hu.symm (OnePoint.coe_ne_infty _)
    · exact key _ (OnePoint.coe_injective hu)

/-- A passive mark at a given nonzero point. -/
theorem exists_ins (hk : 0 < k) (hv : v.ordered) {x : ℝ} (hx : x ≠ 0) : ∃ (v' : Word) (s : Side), v'.ordered ∧
    (∀ e r, v'.cum e r = v.cum e r) ∧ chordal k v' = chordal k v ∧ x ∈ s.ray ∧ x ∈ v'.sites s ∧
    ∀ y ∈ v'.sites s, y = x ∨ y ∈ v.sites s := by
  rcases hx.lt_or_gt with h | h
  · obtain ⟨n, hn, hlo, hhi⟩ := exists_split (f := fun i => -v.xL i) (fun i j hij => neg_le_neg (hv.1 hij)) (-x)
    have ha := fun i hi => neg_le_neg_iff.mp (hlo i hi)
    have hb := fun i hi => neg_le_neg_iff.mp (hhi i hi).le
    refine ⟨insL v n x, .left, ordered_insL hv hn h.le ha hb, cum_insL v hn x, chordal_insL hk hv hn h.le ha hb,
      by show 0 < Side.left.sign * x; simp only [Side.sign]; linarith, ⟨0, ?_⟩, ?_⟩
    · exact (List.mem_insertIdx hn).2 (.inl rfl)
    · rintro y ⟨b, hb'⟩
      rcases (List.mem_insertIdx hn).1 hb' with e | e
      · exact .inl (congrArg Prod.fst e)
      · exact .inr ⟨b, e⟩
  · obtain ⟨n, hn, hlo, hhi⟩ := exists_split hv.2.2.1 x
    have hb := fun i hi => (hhi i hi).le
    refine ⟨insR v n x, .right, ordered_insR hv hn h.le hlo hb, cum_insR v hn x, chordal_insR hk hv hn h.le hlo hb,
      by show 0 < Side.right.sign * x; simp only [Side.sign]; linarith, ⟨0, ?_⟩, ?_⟩
    · exact (List.mem_insertIdx hn).2 (.inl rfl)
    · rintro y ⟨b, hb'⟩
      rcases (List.mem_insertIdx hn).1 hb' with e | e
      · exact .inl (congrArg Prod.fst e)
      · exact .inr ⟨b, e⟩

theorem base_of_ready (hw : v.ready) (e : Side) : -2 < v.cum e 0 := by
  by_contra h
  refine hw.2 ?_
  have key : ∀ {n : ℕ} (f g : Fin n → ℝ), (∑ i, if |f i| ≤ 0 then g i else 0) = ∑ i with f i = 0, g i := by
    intro n f g
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => if_congr abs_nonpos_iff rfl rfl
  cases e
  · exact .inl ((key v.xL v.ρL).symm.le.trans (not_lt.1 h))
  · exact .inr ((key v.xR v.ρR).symm.le.trans (not_lt.1 h))

theorem measurableSet_meets {A : Set Sph} (hA : IsClosed A) : MeasurableSet {c : Curve | (c.trace ∩ A).Nonempty} := by
  have e : {c : Curve | (c.trace ∩ A).Nonempty} =
      Curve.rep ⁻¹' {p : RawCurve | ∃ t : unitInterval, (t : ℝ) ≤ 1 ∧ p t ∈ A} := by
    ext c
    constructor
    · rintro ⟨_, hp, hA⟩
      rw [N17_2Ends.trace_eq_range] at hp
      obtain ⟨t, rfl⟩ := hp
      exact ⟨t, t.2.2, hA⟩
    · rintro ⟨t, -, ht⟩
      exact ⟨c.rep t, by rw [N17_2Ends.trace_eq_range]; exact ⟨t, rfl⟩, ht⟩
  rw [e]
  exact CurveRepMeasurable.measurable_rep (N37_3.isClosed_meets hA 1).measurableSet

/-- **A given nonzero real point is not on the chord.** -/
theorem ae_miss_pt (hk : flowing k) (hw : v.ready) (hc : ∀ s : Side, ∀ x ∈ s.ray, crit k < v.cum s |x|) {x : ℝ}
    (hx : x ≠ 0) : ∀ᵐ y ∂stageLaw k v, realPt x ∉ y.path.trace := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨v', s, ho, hcum, hch, hs, hsite, -⟩ := exists_ins hk.1 hw.1 hx
  have hw' : v'.ready := N5_2Fin.ready_of_cum ho fun e => by rw [hcum]; exact base_of_ready hw e
  have h1 : ∀ᵐ y ∂stageLaw k v', realPt x ∉ y.path.trace := by
    filter_upwards [ae_strand hk hw' fun s x hx => by rw [hcum]; exact hc s x hx] with y hy hm
    obtain ⟨t, ht, e⟩ := exists_time hy.reg.gen hm
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h0 | h0
    · have h2 : y.η 0 = 0 := hy.reg.gen.1.1
      rw [← h0] at e
      exact hx (by exact_mod_cast e.symm.trans h2)
    · exact (hy.visit t h0 ht s x hs e).1 hsite
  have hm : MeasurableSet {c : Curve | realPt x ∉ c.trace} := by
    convert (measurableSet_meets (isClosed_singleton (x := realPt x))).compl using 1
    ext c
    simp [inter_singleton_nonempty]
  have h2 : ∀ᵐ c ∂chordal k v', realPt x ∉ c.trace :=
    (ae_map_iff (PathMeasurable.aemeasurable_path hk.1 ho) hm).2 h1
  rw [hch] at h2
  exact ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw.1) h2

theorem measurableSet_meets_ray (q : ℝ) : MeasurableSet {c : Curve | ∃ x ≥ q, realPt x ∈ c.trace} := by
  have e : {c : Curve | ∃ x ≥ q, realPt x ∈ c.trace} = ⋃ n : ℕ, {c : Curve | (c.trace ∩ realPt '' Icc q n).Nonempty} := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, _, h, x, ⟨hx, hn⟩, rfl⟩
    · rintro ⟨n, _, h, x, hx, rfl⟩
      exact ⟨x, hx.1, h⟩
  rw [e]
  refine .iUnion fun n => measurableSet_meets ?_
  exact (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed

/-- The integrated path of almost every stage. -/
theorem ae_path_mem (hk : 0 < k) (hw : v.ready) {P : Stage → Prop} (h : ∀ᵐ y ∂stageLaw k v, P y)
    {E : Set Curve} (hE : MeasurableSet E)
    (hP : ∀ (y : Stage) (b : ℝ≥0 → ℝ), P y → InteractingSLE.IsIntegratedSLEPath k v.xL v.xR v.ρL v.ρR y.W
      (fun i t => y.toDrive.left v i t) (fun i t => y.toDrive.right v i t) b y.life → y.path ∈ E) :
    ∀ᵐ c ∂chordal k v, c ∈ E := by
  have hS : IsStageLaw k v (stageLaw k v) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hB⟩, hae⟩, hXa, hlaw⟩ := hS
  have := hB.1
  have hp : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]; exact PathMeasurable.aemeasurable_path hk hw.1
  have hch : chordal k v = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp hXa]
  rw [← hlaw] at h
  rw [hch]
  refine (ae_map_iff (p := (· ∈ E)) (hp.comp_aemeasurable hXa) hE).2 ?_
  filter_upwards [hB.2.2.2.2.2, ae_of_ae_map hXa h] with ω h1 h2 using hP _ _ h2 h1

/-- **The chord meets `[q, ∞)`.** -/
theorem ae_meets (hk : flowing k) (hw : v.ready) {q : ℝ} (hq : 0 < q)
    (hl : ∀ r, 0 ≤ r → -2 < v.cum .left r) (hr : ∀ r, 0 ≤ r → r < q → -2 < v.cum .right r)
    (ht : v.total .right < avoid k) : ∀ᵐ y ∂stageLaw k v, ∃ x ≥ q, realPt x ∈ y.path.trace := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  -- a mark beyond everything
  obtain ⟨p, hp⟩ : ∃ p : ℝ, q ≤ p ∧ ∀ y ∈ v.sites .right, y ≤ p := by
    have hf : (v.sites .right).Finite := by
      refine ((v.right.map Prod.fst).toFinset.finite_toSet).subset ?_
      rintro y ⟨b, hb⟩
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, hb, rfl⟩)
    obtain ⟨M, hM⟩ := hf.bddAbove
    exact ⟨max q M, le_max_left _ _, fun y hy => (hM hy).trans (le_max_right _ _)⟩
  have hp0 : 0 < p := hq.trans_le hp.1
  obtain ⟨v', s, ho, hcum, hch, hs, hsite, hall⟩ := exists_ins hk.1 hw.1 hp0.ne'
  obtain rfl : s = .right := by
    cases s
    · have : 0 < Side.left.sign * p := hs
      simp only [Side.sign] at this; linarith
    · rfl
  have hw' : v'.ready := N5_2Fin.ready_of_cum ho fun e => by rw [hcum]; exact base_of_ready hw e
  have htot : ∀ e : Side, v'.total e = v.total e := fun e => by
    obtain ⟨r, h1, h2⟩ := ((N8_4Fin.cum_total v' e).and (N8_4Fin.cum_total v e)).exists
    rw [← h1, ← h2, hcum]
  have hltot : -2 < v'.total .left := by
    obtain ⟨r, h1, h2⟩ := ((N8_4Fin.cum_total v .left).and (eventually_ge_atTop 0)).exists
    rw [htot, ← h1]; exact hl r h2
  have h26 := n2_6 k v' hk.1 hw' (by rw [htot]; exact ht) hltot p ⟨hsite, fun y hy => by
    rcases hall y hy with e | e
    · exact e.le
    · exact hp.2 y e⟩
  have h1 : ∀ᵐ c ∂chordal k v', c ∈ {c : Curve | ∃ x ≥ q, realPt x ∈ c.trace} := by
    refine ae_path_mem hk.1 hw' (((N7_2Fin.ae_facts hk' hw').and (N42_1Fin.ae_inj hk hw')).and h26) (measurableSet_meets_ray q) ?_
    rintro y b ⟨⟨hF', hi⟩, h2⟩ hb
    have hF : Facts v' y := ⟨hF'.1, hF'.2.1, hF'.2.2.1, hF'.2.2.2.1, hF'.2.2.2.2.1⟩
    have hR : Reg v' y := ⟨hF.frozen, hF.gen, hF.zero, hF.trans, hi⟩
    rcases h2 with h2 | ⟨t, h2⟩ | ⟨h2, -⟩
    · exact absurd h2 hp0.ne'
    · obtain ⟨⟨h3, h4, -⟩, h5⟩ := hF.simple.2.2 .right p hs t h2
      have h4' : 0 < (y.η t).re := by simpa [Side.ray, Side.sign] using h4
      rw [abs_of_pos hp0, abs_of_pos h4'] at h5
      refine ⟨(y.η t).re, hp.1.trans h5, ?_⟩
      have h6 : realPt (y.η t).re = pt (y.η t) := congrArg pt (Complex.ext (by simp) (by simpa using h3.symm))
      rw [h6]; exact N42_1Fin.mem_path hF.gen t
    · have hD := (N7_3Fin.dies_of (s := .right) hw' hb hF (fun r hr => by rw [hcum]; exact hl r hr) h2).2
      have hT : ((y.life.toNNReal : ℝ≥0) : ℝ≥0∞) = y.life := ENNReal.coe_toNNReal h2.ne
      obtain ⟨x, hx, hx'⟩ := hD.land
      have hx0 : 0 < x := by simpa [Side.sign] using hx
      have h3 : v'.cum .right |x| ≤ -2 := by
        exact N5_2Fin.dead_end ho hF.gen hF.frozen hb hT hx hx' fun t ht => (hR.swallow hD.pos hT.le hx hx').2.2.2 t ht
      refine ⟨x, ?_, ?_⟩
      · by_contra hn
        have := hr x hx0.le (not_le.1 hn)
        rw [hcum, abs_of_pos hx0] at h3; linarith
      · have := N42_1Fin.mem_path hF.gen y.life.toNNReal
        rw [hx'] at this; exact this
  rw [hch] at h1
  exact ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw.1) h1

end IGBlueprint.Lib.N43_3Fin.Cho
