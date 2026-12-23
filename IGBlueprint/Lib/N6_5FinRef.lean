import IGBlueprint.Lib.N6_5FinTwo
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Ends
import IGBlueprint.Lib.N6_2Germ
import IGBlueprint.Lib.N6_1Final
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N6_6Compose
import IGBlueprint.Lib.N4_5Completed
import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.N6_3Hid
import IGBlueprint.Lib.N6_4Hloc
import IGBlueprint.Lib.N6_3Root
import IGBlueprint.Lib.N6_5Complete

/-!
# Node 6.5: the two-end reference

* `H63`: the frozen statement of node 6.3, used as a hypothesis;
* `far_of`: under 6.3 a chordal law with total weight below the threshold on a side has late
  contacts with this side;
* `germ_same`: under 6.3 the germ sets are trivial with a common value for the reversed law and
  for the law of the reversed word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N15_4Fin (ft_mem)
open N6_3 (iso_exchange)
open N1_1 (cmap map_eq_cmap map_eq_cmap' measurable_cmap)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- The statement of node 6.3. -/
def H63 : Prop := ∀ (k : ℝ) (w : Word), flowing k → w.legal →
  EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w)

/-- Contacts with a shore at arbitrarily early times, on first visits. -/
def Early (σ : Side) : Set Curve :=
  ⋂ n : ℕ, ⋃ q : {q : ℚ × ℚ // (0 : ℝ) < q.1},
    {c : Curve | c.firstTime (bar σ q.1.1 q.1.2) < 1 / ((n : ℝ) + 1)}

theorem measurableSet_early (σ : Side) : MeasurableSet (Early σ) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (N2_9.measurable_firstTime (isClosed_bar _ _ _)) measurable_const

theorem early_iff {σ : Side} {c : Curve} : c ∈ Early σ ↔
    ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ico 0 ε, t < 1 ∧ c.run t ∈ σ.physicalRay := by
  constructor
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, hq⟩ := mem_iUnion.1 (mem_iInter.1 h n)
    have h1 : c.firstTime (bar σ q.1.1 q.1.2) < 1 := lt_of_lt_of_le hq
      ((div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    refine ⟨_, ⟨(ft_mem _ c).1, lt_trans hq hn⟩, h1, ?_⟩
    obtain ⟨r, hr, he⟩ := first_spec (isClosed_bar _ _ _) h1
    refine ⟨σ.sign * r, ?_, he⟩
    show 0 < σ.sign * (σ.sign * r)
    rw [sign_sq]; exact q.2.trans_le hr.1
  · intro h
    refine mem_iInter.2 fun n => mem_iUnion.2 ?_
    obtain ⟨t, ht, ht1, x, hx, he⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
    have hx' : 0 < σ.sign * x := hx
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hx'
    obtain ⟨b, hb⟩ := exists_rat_gt (σ.sign * x)
    refine ⟨⟨(a, b), ha⟩, lt_of_le_of_lt (first_le ⟨ht.1, ht1.le⟩ ?_) ht.2⟩
    exact ⟨σ.sign * x, ⟨ha'.le, hb.le⟩, by show realPt _ = _; rw [sign_sq]; exact he⟩

theorem early_part {σ : Side} {c : Curve} {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) :
    c.part 0 T ∈ Early σ ↔ c ∈ Early σ := by
  have hTI : T ∈ I := ⟨hT.le, hT1⟩
  have hrun : ∀ u ∈ I, (c.part 0 T).run u = c.run (T * u) := fun u hu => by
    rw [N61_1.run_of_mem hu, N1_1.rep_part c hTI, N61_1.run_of_mem (unitInterval.mul_mem hTI hu)]
    rfl
  rw [early_iff, early_iff]
  constructor
  · intro h ε hε
    obtain ⟨t, ht, ht1, hr⟩ := h ε hε
    have hle : T * t ≤ t := mul_le_of_le_one_left ht.1 hT1
    refine ⟨T * t, ⟨mul_nonneg hT.le ht.1, hle.trans_lt ht.2⟩, hle.trans_lt ht1, ?_⟩
    rwa [← hrun t ⟨ht.1, ht1.le⟩]
  · intro h ε hε
    obtain ⟨t, ht, ht1, hr⟩ := h (T * min ε 1) (mul_pos hT (lt_min hε one_pos))
    have h1 : t / T < min ε 1 := by rw [div_lt_iff₀ hT, mul_comm]; exact ht.2
    have h2 : t / T < 1 := h1.trans_le (min_le_right _ _)
    refine ⟨t / T, ⟨div_nonneg ht.1 hT.le, h1.trans_le (min_le_left _ _)⟩, h2, ?_⟩
    rw [hrun _ ⟨div_nonneg ht.1 hT.le, h2.le⟩, mul_div_cancel₀ _ hT.ne']
    exact hr

theorem early_stub {σ : Side} {c : Curve} {r : ℝ} (hr : 0 < r) :
    c.stub r ∈ Early σ ↔ c ∈ Early σ := by
  rw [N6_3.stub_eq]
  exact early_part (N6_3.firstTime_outside_pos c hr) (ft_mem _ c).2

/-- The exchange of the two ends of a pair. -/
def turn (p : Curve × Curve) : Curve × Curve := (cmap iso_exchange p.2, cmap iso_exchange p.1)

theorem measurable_turn : Measurable turn :=
  ((measurable_cmap iso_exchange).comp measurable_snd).prodMk
    ((measurable_cmap iso_exchange).comp measurable_fst)

theorem GermSet.turn {A : Set (Curve × Curve)} (h : GermSet A) : GermSet (turn ⁻¹' A) := by
  intro r hr
  obtain ⟨B, hB, rfl⟩ := h r hr
  refine ⟨N6_5Fin.turn ⁻¹' B, measurable_turn hB, ?_⟩
  ext p
  show N6_5Fin.turn (stubs r p) ∈ B ↔ stubs r (N6_5Fin.turn p) ∈ B
  have : stubs r (N6_5Fin.turn p) = N6_5Fin.turn (stubs r p) :=
    Prod.ext (N6_3.stub_cmap iso_exchange _ _) (N6_3.stub_cmap iso_exchange _ _)
  rw [this]

theorem invol (c : Curve) : cmap iso_exchange (cmap iso_exchange c) = c :=
  N1_1.cmap_invol iso_exchange N3_2.exchange_exchange c

theorem rev_rev (c : Curve) : c.rev.rev = c := by
  rw [N17_2Rev.rev_eq c, N17_2Rev.rev_ofRaw]
  conv_rhs => rw [← N1_2.ofRaw_rep (N4_3Rep.hasRep c)]
  congr 1
  ext u
  simp [N17_2Rev.revRaw_apply]

theorem rev_cmap (c : Curve) : (cmap iso_exchange c).rev = cmap iso_exchange c.rev := by
  conv_lhs => rw [← N1_2.ofRaw_rep (N4_3Rep.hasRep c)]
  rw [N1_1.cmap_ofRaw, N17_2Rev.rev_ofRaw, N17_2Rev.rev_eq, N1_1.cmap_ofRaw]
  rfl

theorem changeEnds_cmap (c : Curve) : changeEnds c = cmap iso_exchange c.rev :=
  map_eq_cmap iso_exchange _

theorem changeEnds_invol (c : Curve) : changeEnds (changeEnds c) = c := by
  rw [changeEnds_cmap, changeEnds_cmap, rev_cmap, invol, rev_rev]

theorem turn_pair (c : Curve) : turn (c, c.rev) = (changeEnds c, (changeEnds c).rev) := by
  rw [changeEnds_cmap, rev_cmap, rev_rev]
  rfl

theorem twoEnds_reverse (μ : Measure Curve) : twoEnds (reverseLaw μ) = (twoEnds μ).map turn := by
  unfold twoEnds reverseLaw
  rw [Measure.map_map measurable_pair N17_2Rev.measurable_changeEnds,
    Measure.map_map measurable_turn measurable_pair]
  congr 1
  funext c
  exact (turn_pair c).symm

theorem cum_check_opp (w : Word) (t : Side) : w.check.cum t.opp 0 = w.total t := by
  have e : w.check.atSide t.opp = w.checkSide t := by cases t <;> rfl
  rw [N6_3.cum_eq', e, N7_1K.cum_checkSide w t le_rfl, N7_1H.total_eq]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  rw [ite_eq_left]
  by_cases h : m.1 = 0
  · exact Or.inl h
  · exact Or.inr (inv_pos.2 (abs_pos.2 h))

theorem total_check_opp (w : Word) (t : Side) : w.check.total t.opp = w.cum t 0 := by
  have e : w.check.atSide t.opp = w.checkSide t := by cases t <;> rfl
  rw [N7_1H.total_eq, e, N6_3.cum_eq']
  unfold Word.checkSide
  rw [List.map_cons, List.sum_cons, N7_1H.sum_tail, N7_1H.total_eq]
  have : ∀ l : Marks, (l.map Prod.snd).sum + (l.map fun m => if m.1 ≠ 0 then -m.2 else 0).sum =
      (l.map fun p => if |p.1| ≤ 0 then p.2 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      by_cases h : a.1 = 0 <;> simp [h] <;> ring
  exact this _

theorem inChart_cmap (μ : Measure Curve) : inChart exchange μ = μ.map (cmap iso_exchange) := by
  unfold inChart
  rw [map_eq_cmap' iso_exchange]

theorem prob_chordal {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.legal) :
    IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk hw.1

theorem cum_lower {w : Word} (hw : w.legal) (s : Side) : -2 < w.cum s 0 := hw.2 s 0 le_rfl

theorem total_lower {w : Word} (hw : w.legal) (s : Side) : -2 < w.total s := by
  rw [← cum_check_opp]; exact (N7_1K.legal_check hw).2 _ 0 le_rfl

theorem reference_check {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.legal) :
    endReference k w.check = (endReference k w).map turn := by
  have p1 : IsProbabilityMeasure (adjLaw k (w.cum .left 0) (w.cum .right 0)) :=
    prob_chordal hk (N7_1.legal_adj (cum_lower hw _) (cum_lower hw _))
  have p2 : IsProbabilityMeasure (adjLaw k (w.total .right) (w.total .left)) :=
    prob_chordal hk (N7_1.legal_adj (total_lower hw _) (total_lower hw _))
  have m := measurable_cmap iso_exchange
  unfold endReference
  rw [show w.check.cum .left 0 = w.total .right from cum_check_opp w .right,
    show w.check.cum .right 0 = w.total .left from cum_check_opp w .left,
    show w.check.total .right = w.cum .left 0 from total_check_opp w .left,
    show w.check.total .left = w.cum .right 0 from total_check_opp w .right,
    inChart_cmap, inChart_cmap]
  have e : turn = Prod.map (cmap iso_exchange) (cmap iso_exchange) ∘ Prod.swap := rfl
  rw [e, ← Measure.map_map (m.prodMap m) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map _ _ m m, Measure.map_map m m]
  have e2 : cmap iso_exchange ∘ cmap iso_exchange = id := funext invol
  rw [e2, Measure.map_id]

theorem prob_twoEnds {μ : Measure Curve} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (twoEnds μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_pair.aemeasurable).2 inferInstance

/-- **Germ sets under the two laws of node 6.5.** -/
theorem germ_same (h63 : H63) {k : ℝ} {w : Word} (hk : flowing k) (hw : w.legal)
    {A : Set (Curve × Curve)} (hA : GermSet A) :
    twoEnds (chordal k w.check) A = twoEnds (reverseLaw (chordal k w)) A ∧
      ZeroOne (twoEnds (chordal k w.check)) A := by
  obtain ⟨h1, h2⟩ := (h63 k w.check hk (N7_1K.legal_check hw)).2 A (hA.joint _)
  obtain ⟨h3, -⟩ := (h63 k w hk hw).2 _ (hA.turn.joint _)
  refine ⟨?_, h2⟩
  rw [h1, reference_check hk.1 hw, Measure.map_apply measurable_turn hA.measurable, ← h3,
    twoEnds_reverse, Measure.map_apply measurable_turn hA.measurable]

theorem exchange_ray {σ : Side} {z : Sph} (hz : z ∈ σ.physicalRay) :
    exchange z ∈ σ.opp.physicalRay := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hx' : 0 < σ.sign * x := hx
  have h0 : x ≠ 0 := fun h => by rw [h, mul_zero] at hx'; exact lt_irrefl _ hx'
  refine ⟨-x⁻¹, ?_, ?_⟩
  · show 0 < σ.opp.sign * -x⁻¹
    rw [N6_6.opp_sign, neg_mul_neg]
    have : σ.sign * x⁻¹ = (σ.sign * x) * (x⁻¹ * x⁻¹) := by field_simp
    rw [this]
    exact mul_pos hx' (mul_self_pos.2 (inv_ne_zero h0))
  · show realPt (-x⁻¹) = exchange (pt (x : ℂ))
    rw [N6_3.exchange_pt (by exact_mod_cast h0)]
    show pt _ = pt _
    push_cast
    rfl

/-- Early contacts of the reversed curve are late contacts. -/
theorem far_of_early {σ : Side} {c : Curve} (hc : Good c)
    (h : changeEnds c ∈ Early σ.opp) : Far σ c := by
  intro s hs
  obtain ⟨f, hf, hsur, hr⟩ := N6_6Exchange.reverse_clock hc.1
  by_cases hs0 : s < 0
  · obtain ⟨t, ht, ht1, hray⟩ := early_iff.1 h 1 one_pos
    obtain ⟨u, hu⟩ := hsur ⟨t, ht.1, ht1.le⟩
    have h3 := exchange_ray hray
    rw [opp_opp, show t = (f u : ℝ) from (congrArg Subtype.val hu).symm, hr,
      N3_2.exchange_exchange] at h3
    refine ⟨u, ⟨hs0.trans_le u.2.1, lt_of_le_of_ne u.2.2 fun h4 => ?_⟩, h3⟩
    rw [h4, show c.run 1 = pole from hc.2.2.1] at h3
    obtain ⟨x, -, hx⟩ := h3
    exact OnePoint.coe_ne_infty _ hx
  · have hsI : s ∈ I := ⟨not_lt.1 hs0, hs.le⟩
    have hpos : (0 : ℝ) < f ⟨s, hsI⟩ := lt_of_le_of_lt (f ⟨1, zero_le_one, le_rfl⟩).2.1
      (hf (show (⟨s, hsI⟩ : I) < ⟨1, zero_le_one, le_rfl⟩ from hs))
    obtain ⟨t, ht, ht1, hray⟩ := early_iff.1 h _ hpos
    obtain ⟨u, hu⟩ := hsur ⟨t, ht.1, ht1.le⟩
    have htu : t = (f u : ℝ) := (congrArg Subtype.val hu).symm
    have h3 := exchange_ray hray
    rw [opp_opp, htu, hr, N3_2.exchange_exchange] at h3
    have h5 : (⟨s, hsI⟩ : I) < u := hf.lt_iff_gt.1 (show f u < f ⟨s, hsI⟩ from by
      have := ht.2
      rw [htu] at this
      exact this)
    refine ⟨u, ⟨h5, lt_of_le_of_ne u.2.2 fun h4 => ?_⟩, h3⟩
    rw [h4, show c.run 1 = pole from hc.2.2.1] at h3
    obtain ⟨x, -, hx⟩ := h3
    exact OnePoint.coe_ne_infty _ hx

theorem ae_early {k : ℝ} {w : Word} {σ : Side} (hk : flowing k) (hw : w.legal)
    (h : w.cum σ 0 < avoid k) : ∀ᵐ c ∂chordal k w, c ∈ Early σ := by
  filter_upwards [IGBlueprint.Lib.N6_2Germ.n6_2_full k w σ (flow_ordinary hk) (N5_2.ready_of_legal hw) h] with c hc
  refine early_iff.2 fun ε hε => ?_
  obtain ⟨t, ht, hr⟩ := hc ε hε
  exact ⟨t, ⟨ht.1.le, ht.2.trans_le (min_le_right _ _)⟩, ht.2.trans_le (min_le_left _ _), hr⟩

/-- **Late contacts.** -/
theorem far_of (h63 : H63) {k : ℝ} {w : Word} {σ : Side} (hk : flowing k) (hw : w.legal)
    (h : w.total σ < avoid k) : ∀ᵐ c ∂chordal k w, Good c → Far σ c := by
  have p0 := prob_chordal hk.1 hw
  have p1 : IsProbabilityMeasure (adjLaw k (w.cum .left 0) (w.cum .right 0)) :=
    prob_chordal hk.1 (N7_1.legal_adj (cum_lower hw _) (cum_lower hw _))
  have hl := N7_1.legal_adj (total_lower hw .right) (total_lower hw .left)
  have p2 : IsProbabilityMeasure (adjLaw k (w.total .right) (w.total .left)) :=
    prob_chordal hk.1 hl
  have m := measurable_cmap iso_exchange
  set A : Set (Curve × Curve) := {p | cmap iso_exchange p.2 ∈ Early σ.opp} with hA
  have hAm : MeasurableSet A := (m.comp measurable_snd) (measurableSet_early _)
  have hgerm : GermSet A := by
    intro r hr
    refine ⟨A, hAm, ?_⟩
    ext p
    show cmap iso_exchange (p.2.stub r) ∈ Early σ.opp ↔ cmap iso_exchange p.2 ∈ Early σ.opp
    rw [← N6_3.stub_cmap]
    exact early_stub hr
  have h1 := ((h63 k w hk hw).2 A (hgerm.joint _)).1
  have h2 : endReference k w A = 1 := by
    unfold endReference
    have e : A = univ ×ˢ {c | cmap iso_exchange c ∈ Early σ.opp} := by ext p; simp [hA]
    rw [inChart_cmap, e, Measure.prod_prod, measure_univ, one_mul]
    refine (Measure.map_apply m (m (measurableSet_early σ.opp))).trans ?_
    have e2 : cmap iso_exchange ⁻¹' (cmap iso_exchange ⁻¹' Early σ.opp) = Early σ.opp := by
      ext c
      show cmap iso_exchange (cmap iso_exchange c) ∈ Early σ.opp ↔ c ∈ Early σ.opp
      rw [invol]
    rw [e2, ← prob_compl_eq_zero_iff (measurableSet_early _)]
    refine ae_early hk hl ?_
    rw [N15_2.cum_adj _ _ _ le_rfl]
    cases σ
    · exact h
    · exact h
  rw [h2, twoEnds_apply hAm] at h1
  have h3 := (prob_compl_eq_zero_iff (measurable_pair hAm)).2 h1
  filter_upwards [ae_iff.2 h3] with c hc hg
  refine far_of_early hg ?_
  rw [changeEnds_cmap]
  exact hc

end IGBlueprint.Lib.N6_5Fin
