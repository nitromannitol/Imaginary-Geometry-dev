import IGBlueprint.Lib.N9_4MirrorShield
import IGBlueprint.Lib.N9_4Defs
import IGBlueprint.Lib.N14_1Between
import IGBlueprint.Lib.N7_4RemainingBridge
import IGBlueprint.Lib.N7_4PassChart
import IGBlueprint.Lib.N8_2ArcCharts
import IGBlueprint.Lib.N7_3

/-!
# Node 9.4: the neutral shield is the boundary ray

For the wall which is constantly zero both passes are pure connectors, so the walk is
deterministic and the shield on either side is the boundary ray of that side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_4

open IGBlueprint IGBlueprint.Lib.N9_4Mirror

theorem neutral_cum (k : ℝ) (s : Side) : (passWord k s (.constant 0)).cum s 0 = -2 := by
  have e : (passWord k s (.constant 0)).atSide s = [(0, -2)] := by
    cases s <;>
      simp [passWord, Word.atSide, Side.select, Wall.marks, Wall.change, Wall.constant]
  have key : ∀ l : Marks, l = [(0, -2)] →
      (∑ i : Fin l.length, if |(l.get i).1| ≤ (0 : ℝ) then (l.get i).2 else 0) = -2 := by
    rintro l rfl
    simp
  exact key _ e

theorem neutral_sites (k : ℝ) (s : Side) : (passWord k s (.constant 0)).sites s ∩ s.ray = ∅ := by
  have e : (passWord k s (.constant 0)).atSide s = [(0, -2)] := by
    cases s <;>
      simp [passWord, Word.atSide, Side.select, Wall.marks, Wall.change, Wall.constant]
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨⟨b, hb⟩, hr⟩ := hx
  rw [e, List.mem_singleton, Prod.mk.injEq] at hb
  rw [hb.1] at hr
  exact (lt_irrefl (0 : ℝ)) (by simpa [Side.ray] using hr)

theorem neutral_not_ready (k : ℝ) (s : Side) : ¬ (passWord k s (.constant 0)).ready := by
  rintro ⟨-, h⟩
  exact h ((N15_1.threshold_iff_cum _).2 (by
    cases s
    · exact Or.inl (neutral_cum k .left).le
    · exact Or.inr (neutral_cum k .right).le))

/-- A pass along the zero wall is a single connector: its arc is the boundary ray. -/
theorem neutral_arc (k : ℝ) (s : Side) (h : HField) :
    (upPass k s (.constant 0) h).arc = alongRay s := by
  set p := upPass k s (.constant 0) h with hp
  have h1 : p.cursor 1 = (Cursor.beginPass k s (.constant 0) h).complete (alongRay s) := by
    change (Cursor.beginPass k s (.constant 0) h).step k s = _
    unfold Cursor.step
    rw [if_neg (by simp [Cursor.beginPass]),
      if_neg (show ¬ (Cursor.beginPass k s (.constant 0) h).w.ready from neutral_not_ready k s)]
    unfold Cursor.connect
    exact if_pos (neutral_sites k s)
  have hlen : p.length = 1 := by
    have hmem : (p.cursor 1).done = true := by rw [h1]; rfl
    refine le_antisymm (Nat.sInf_le hmem) (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
    have h2 := Nat.sInf_mem (s := {n | (p.cursor n).done = true}) ⟨1, hmem⟩
    change (p.cursor p.length).done = true at h2
    rw [h0] at h2
    exact Bool.false_ne_true h2
  unfold Pass.arc
  rw [hlen, h1]
  change (Curve.const (pt 0)).join ((alongRay s).map id) = alongRay s
  rw [N7_3Base.curve_map_id]
  exact N7_3Geometry.const_join_eq (N14_1.alongRay_start s)

theorem neutral_flip : (Wall.constant 0).flip = Wall.constant 0 := by
  have h : (∑ i, (Wall.constant 0).diff i) = 0 :=
    Finset.sum_eq_zero fun i _ => absurd i.2 (by simp [Wall.constant])
  simp [Wall.flip, Wall.reverse, Wall.change, Wall.constant, Wall.top]
  try exact h

theorem neutral_valid : (Wall.constant 0).valid :=
  ⟨fun i => by exact absurd i.2 (by simp [Wall.constant]),
    fun i => by exact absurd i.2 (by simp [Wall.constant])⟩

/-- The zero wall leaves the zero wall behind. -/
theorem neutral_remaining (k : ℝ) (s : Side) (h : HField) :
    (upPass k s (.constant 0) h).remaining = Wall.constant 0 := by
  set p := upPass k s (.constant 0) h with hp
  have hval : ∀ r, (Wall.constant 0).val r = 0 := fun r => by
    have hsum : (∑ i : (Wall.constant 0).Idx,
        if (Wall.constant 0).pos i ≤ r then (Wall.constant 0).diff i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => absurd i.2 (by simp [Wall.constant])
    rw [Wall.val, hsum, add_zero]
    rfl
  have hd : p.describes (.constant 0) := by
    refine ⟨neutral_valid, fun i => absurd i.2 (by simp [Wall.constant]),
      Eventually.of_forall fun r => ?_⟩
    rw [hval]
    unfold Pass.exposed
    split_ifs
    · exact (hval _).symm
    · rfl
  have hr : p.describes p.remaining := Classical.epsilon_spec (p := p.describes) ⟨_, hd⟩
  refine N7_4.wall_eq_of_ae_val hr.1 neutral_valid hr.2.1 hd.2.1 ?_
  filter_upwards [hr.2.2, hd.2.2] with r a b
  rw [a, b]

theorem neutral_curve_eq {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (h0 : c.run 0 = d.run 0) (h1 : c.run 1 = d.run 1) (ho : c.openTrace = d.openTrace) :
    c = d := by
  have htr : ∀ e : Curve, e.trace = insert (e.run 0) (insert (e.run 1) e.openTrace) := by
    intro e
    apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with a | ht₀
      · subst t; exact mem_insert _ _
      rcases ht.2.eq_or_lt with a | ht₁
      · subst t; exact mem_insert_of_mem _ (mem_insert _ _)
      exact mem_insert_of_mem _ (mem_insert_of_mem _ ⟨t, ⟨ht₀, ht₁⟩, rfl⟩)
    · refine insert_subset (N9_8.run_mem_trace _ _) (insert_subset (N9_8.run_mem_trace _ _) ?_)
      exact image_mono Ioo_subset_Icc_self
  have ht : c.trace = d.trace := by rw [htr c, htr d, h0, h1, ho]
  have he := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hc) (N7_1C.injective_rep hd)
    (by rw [← N7_1C.trace_eq_range, ← N7_1C.trace_eq_range, ht])
    (by rw [N7_1C.rep_zero, N7_1C.rep_zero]; exact h0)
    (by rw [N7_1C.rep_one, N7_1C.rep_one]; exact h1)
  rwa [N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep] at he

theorem neutral_halfChord (s : Side) : halfChord (alongRay s) :=
  ⟨N14_1.alongRay_start s, N14_1.alongRay_finish s, alongRay_trace s⟩

/-- Changing the ends exchanges the two boundary rays. -/
theorem changeEnds_alongRay (s : Side) : changeEnds (alongRay s) = alongRay s.opp := by
  have hs : (alongRay s).Simple := N7_4.alongRay_simple s
  have hc := N6_5.halfChord_changeEnds (neutral_halfChord s)
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have h3 := N17_2Raw.trace_rev_subset isClosed_closure (alongRay_trace s)
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hsim : (changeEnds (alongRay s)).Simple := N6_6Pocket.simple_changeEnds hs
  refine neutral_curve_eq hsim (N7_4.alongRay_simple _)
    (hc.1.trans (N14_1.alongRay_start _).symm) (hc.2.1.trans (N14_1.alongRay_finish _).symm) ?_
  have htr : ∀ e : Curve, e.Simple → e.run 0 = pt 0 → e.run 1 = pole →
      e.openTrace = e.trace \ {pt 0, pole} := by
    intro e he e0 e1
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      have htI : t ∈ unitInterval := Ioo_subset_Icc_self ht
      refine ⟨⟨t, htI, rfl⟩, ?_⟩
      rintro (a | a)
      · exact (ne_of_gt ht.1) (he htI ⟨le_rfl, zero_le_one⟩ (a.trans e0.symm))
      · exact (ne_of_lt ht.2) (he htI ⟨zero_le_one, le_rfl⟩ (a.trans e1.symm))
    · rintro ⟨⟨t, ht, rfl⟩, hz⟩
      refine ⟨t, ⟨ht.1.lt_of_ne fun a => hz (Or.inl (a ▸ e0)),
        ht.2.lt_of_ne fun a => hz (Or.inr (a.symm ▸ e1))⟩, rfl⟩
  have hinj : Function.Injective exchange := N7_1C.exchange_injective
  have himg : exchange '' ({pt 0, pole} : Set Sph) = {pt 0, pole} := by
    rw [image_pair, N7_4.exchange_pt_zero, N7_4.exchange_pole, pair_comm]
  have ho : ∀ t : Side, (alongRay t).openTrace = t.physicalRay := N14_1.alongRay_openTrace
  rw [ho s.opp, ← N7_4.exchange_physicalRay s, ← ho s, htr _ hsim hc.1 hc.2.1,
    htr _ (N7_4.alongRay_simple s) (N14_1.alongRay_start s) (N14_1.alongRay_finish s),
    image_diff hinj, himg, N6_6Pocket.trace_changeEnds]

/-- A pocket chart of a chord which misses the left ray fixes that ray as a curve. -/
theorem neutral_pocket_ray {M : Curve} (hM : FreeOn .left M) :
    (alongRay .left).map (incident M Side.left.sign).chart = alongRay .left := by
  obtain ⟨-, hq, hside, -⟩ := N7_4.incident_side_of_free hM.simple hM.chord hM.disj
  set q := incident M Side.left.sign
  have hgood : N4_5I.Good M := ⟨hM.simple, hM.chord.1, hM.chord.2.1, hM.chord.2.2,
    N6_6Rec.rec_of_simple hM.simple hM.chord.1 hM.chord.2.1 hM.chord.2.2⟩
  have hB := N14_1.isBetween_pocket hgood hM.disj hq hside
  have hc : ContinuousOn q.chart (closure half) := hB.1.1.1.2
  have hi : InjOn q.chart (closure half) := hB.1.2
  have h0 : q.chart (pt 0) = pt 0 := hB.1.1.2.1.trans (N14_1.alongRay_start _)
  have h1 : q.chart pole = pole := hB.1.1.2.2.trans (N14_1.alongRay_finish _)
  obtain ⟨hs, hst, hfi, hop⟩ := N7_4.map_ends_and_openTrace isClosed_closure.isCompact
    (alongRay_trace .left) hc hi (N7_4.alongRay_simple .left)
  refine neutral_curve_eq hs (N7_4.alongRay_simple .left) ?_ ?_ ?_
  · change ((alongRay .left).map q.chart).start = (alongRay .left).start
    rw [hst, N14_1.alongRay_start]
    exact h0
  · change ((alongRay .left).map q.chart).finish = (alongRay .left).finish
    rw [hfi, N14_1.alongRay_finish]
    exact h1
  · rw [hop]
    have hbl := hB.2.2.2.1
    unfold bank at hbl
    rw [N14_1.alongRay_openTrace] at hbl ⊢
    exact hbl

/-- The two arcs of the left walk along the zero wall. -/
theorem neutral_passes (k : ℝ) (h : HField) :
    bothPasses k .left (.constant 0) h = (alongRay .left, (alongRay .right).map exchange) := by
  set p := upPass k .left (.constant 0) h with hp
  have harc : p.arc = alongRay .left := neutral_arc k .left h
  have hdown : p.down.arc = alongRay .right := by
    have e : p.down = upPass p.k .right (.constant 0) p.turnedField := by
      unfold Pass.down upPass
      rw [show p.remaining = Wall.constant 0 from neutral_remaining k .left h, neutral_flip]
      rfl
    rw [e]
    exact neutral_arc _ _ _
  have hret : p.retained = incident (alongRay .left) 1 := by
    unfold Pass.retained
    rw [harc]
    congr 1
  have hd : p.downArc = (alongRay .right).map exchange := by
    unfold Pass.downArc
    rw [hdown, hret]
    refine N17_2Chart.map_congr (alongRay_trace .right) fun z hz => ?_
    exact N8_2Arc.alongRay_chart (N17_2Raw.mapsTo_exchange hz)
  change (p.arc, p.downArc) = _
  rw [harc, hd]

/-- The left shield of the zero wall is the negative ray. -/
theorem neutral_shield_left {k : ℝ} (hk : 0 < k) {M : Curve} (hM : FreeOn .left M) :
    shieldLaw k .left (.constant 0) M = Measure.dirac (alongRay .left) := by
  have hin : (Wall.constant 0).inSide (incident M Side.left.sign) = Wall.constant 0 := by
    simp [Wall.inSide, Wall.constant]
  set q := incident M Side.left.sign with hq
  have hdir : directWalkLaw k .left (.constant 0)
      = Measure.dirac (alongRay .left, (alongRay .right).map exchange) := by
    unfold directWalkLaw
    have e : bothPasses k .left (.constant 0)
        = fun _ => (alongRay .left, (alongRay .right).map exchange) :=
      funext fun h => neutral_passes k h
    have := N7_3Base.isProbabilityMeasure_word_field hk (passWord k .left (.constant 0))
    rw [e, Measure.map_const, measure_univ, one_smul]
  have hbuf : bufferedWalks k .left (.constant 0) M
      = Measure.dirac ((alongRay .left).map q.chart, ((alongRay .right).map exchange).map q.chart) := by
    unfold bufferedWalks
    dsimp only
    rw [← hq, hin, hdir]
    have hae : (fun ab : WalkPair => (ab.1.map q.chart, ab.2.map q.chart))
        =ᵐ[Measure.dirac (alongRay .left, (alongRay .right).map exchange)]
        fun _ => ((alongRay .left).map q.chart, ((alongRay .right).map exchange).map q.chart) :=
      ae_eq_dirac _
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  have hsm : Measurable shield := N17_2Rev.continuous_rev.measurable.comp measurable_snd
  unfold shieldLaw
  rw [hbuf, Measure.map_dirac' hsm]
  congr 1
  change (((alongRay .right).map exchange).map q.chart).rev = alongRay .left
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have h2 : ((alongRay .right).map exchange).trace ⊆ closure half := by
    rw [N17_2Chart.map_eq hK (alongRay_trace .right) hex, N19_2.trace_ofRaw]
    rintro _ ⟨v, rfl⟩
    exact N17_2Raw.mapsTo_exchange (alongRay_trace .right (N17_2Chart.rep_mem_trace _ v))
  have hgood : N4_5I.Good M := ⟨hM.simple, hM.chord.1, hM.chord.2.1, hM.chord.2.2,
    N6_6Rec.rec_of_simple hM.simple hM.chord.1 hM.chord.2.1 hM.chord.2.2⟩
  obtain ⟨-, hoq, hside, -⟩ := N7_4.incident_side_of_free hM.simple hM.chord hM.disj
  have hc : ContinuousOn q.chart (closure half) :=
    (N14_1.isBetween_pocket hgood hM.disj hoq hside).1.1.1.2
  rw [N3_2.rev_map hK h2 hc, N3_2.rev_map hK (alongRay_trace .right) hex]
  change (changeEnds (alongRay .right)).map q.chart = alongRay .left
  rw [changeEnds_alongRay]
  exact neutral_pocket_ray hM

/-- The right shield of the zero wall is the positive ray. -/
theorem neutral_shield_right {k : ℝ} (hk : ordinary k) {M : Curve} (hM : FreeOn .right M) :
    shieldLaw k .right (.constant 0) M = Measure.dirac (alongRay .right) := by
  have h73 : N7_4.N7_3At k := fun s u hu => N7_3.n7_3_strict k s u hk hu
  have hM' : FreeOn .left (M.map mirror) := hM.mirror
  have h := shieldLaw_mirror hk h73 (s := .left) neutral_valid hM'
  rw [N6_5.map_mirror_mirror, neutral_shield_left hk.1 hM'] at h
  change shieldLaw k Side.left.opp (.constant 0) M = _
  rw [h, Measure.map_dirac' N15_5.measurable_map_mirror]
  exact congrArg Measure.dirac (alongRay_mirror .left).symm

end IGBlueprint.Lib.N9_4
