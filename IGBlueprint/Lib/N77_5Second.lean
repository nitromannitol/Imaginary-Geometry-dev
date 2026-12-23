import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N77_3FinFirst
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N29_5FinCurve
import IGBlueprint.Lib.N29_2LineDeck
import IGBlueprint.Lib.N29_11LiftRules
import IGBlueprint.Lib.N34_4PinchEnd
import IGBlueprint.Lib.N17_2Glue
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N29_1SharedArc
import IGBlueprint.Lib.N34_4PocketRoom
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N10_7Later
import IGBlueprint.Lib.N1_2Clock
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N17_2

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-!
# Node 77.5: support of the second path given the first one

For an `OrderedResampling` pair and every lift of a curve `Y` ordered next to the held lift of the first
path, the conditional law of the second path charges each neighbourhood of `Y`. In each of the finitely many
large lenses this is the support theorem `77.3 (1)` and independence; in the small lenses every ordered curve
is close. `support_second` carries this to the conditional laws given any data of the first path.
-/

namespace IGBlueprint.Lib.N77_5Second

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet Above)
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)

/-! ### 1. A lift ordered between two lines runs along neither of them -/

theorem exists_clock {R : ℝ → ℝ} (hc : ContinuousOn R unitInterval) (hi : InjOn R unitInterval) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u : unitInterval, R u = R 0 + (R 1 - R 0) * (e u : ℝ) := by
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hne : R 1 - R 0 ≠ 0 := sub_ne_zero.2 (fun h => one_ne_zero (hi h1 h0 h))
  let f := fun u : ℝ => (R u - R 0) / (R 1 - R 0)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := div_self hne
  have hfc : ContinuousOn f unitInterval := (hc.sub continuousOn_const).div_const _
  have hfi : InjOn f unitInterval := by
    intro a ha b hb he
    apply hi ha hb
    have hh : R a - R 0 = R b - R 0 := (div_left_inj' hne).1 he
    linarith
  have hfm : StrictMonoOn f unitInterval := by
    apply ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one _ hfc hfi
    rw [hf0, hf1]
    exact zero_le_one
  let g (u : unitInterval) : unitInterval := ⟨f u, by
    refine ⟨?_, ?_⟩
    · rw [← hf0]; exact hfm.monotoneOn h0 u.2 u.2.1
    · rw [← hf1]; exact hfm.monotoneOn u.2 h1 u.2.2⟩
  have hgm : StrictMono g := fun u v huv => hfm u.2 v.2 huv
  have hgs : Function.Surjective g := by
    intro u
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hfc
      (show (u : ℝ) ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; exact u.2)
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  refine ⟨hgm.orderIsoOfSurjective g hgs, fun u => ?_⟩
  change R u = R 0 + (R 1 - R 0) * f u
  dsimp only [f]
  field_simp
  ring

/-- A closed arc of one proper lift inside another one is a piece of that other one. -/
theorem piece_of_arc {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    {s t : ℝ} (hst : s < t) (hsub : a.pos '' Icc s t ⊆ range b.pos) :
    ∃ u v : ℝ, u ≠ v ∧ a.piece s t = b.piece u v := by
  let ATime := fun u : ℝ => s + (t-s)*u
  have hAc : Continuous ATime := continuous_const.add (continuous_const.mul continuous_id)
  have hAi : Function.Injective ATime := by
    intro u v he
    exact mul_left_cancel₀ (sub_ne_zero.2 hst.ne') (add_left_cancel he)
  have hMap : MapsTo ATime unitInterval (Icc s t) := by
    intro u hu
    have hst' : 0 ≤ t-s := sub_nonneg.2 hst.le
    have h1 : 0 ≤ (t-s)*u := mul_nonneg hst' hu.1
    have h2 : (t-s)*u ≤ t-s := mul_le_of_le_one_right hst' hu.2
    change s ≤ s+(t-s)*u ∧ s+(t-s)*u ≤ t
    exact ⟨by linarith, by linarith⟩
  let R := Function.invFun b.pos ∘ a.pos ∘ ATime
  have hR (u : ℝ) (hu : u ∈ unitInterval) : b.pos (R u) = a.pos (ATime u) :=
    Function.invFun_eq (hsub (mem_image_of_mem _ (hMap hu)))
  have hRc : ContinuousOn R unitInterval :=
    (N29_1.continuousOn_time hb).comp (ha.cont.comp hAc).continuousOn fun u hu =>
      hsub (mem_image_of_mem _ (hMap hu))
  have hRi : InjOn R unitInterval := by
    intro u hu v hv he
    apply hAi
    apply ha.inj
    rw [← hR u hu, ← hR v hv, he]
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, he⟩ := exists_clock hRc hRi
  have hpt : Continuous pt := OnePoint.continuous_coe
  let A : RawCurve := ⟨fun u => pt (a.pos (ATime u)),
    hpt.comp (ha.cont.comp (hAc.comp continuous_subtype_val))⟩
  let B : RawCurve := ⟨fun u => pt (b.pos (R 0 + (R 1 - R 0) * u)),
    hpt.comp (hb.cont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩
  have hcost : matchCost A B = 0 := N1_2.matchCost_eq_zero_of e fun u => by
    change pt (a.pos (ATime u)) = pt (b.pos (R 0 + (R 1 - R 0) * (e u : ℝ)))
    rw [← he u, hR u u.2]
  have haeq : a.piece s t = Curve.ofRaw A := N17_2Chart.ofFun_eq fun u => rfl
  have hbeq : b.piece (R 0) (R 1) = Curve.ofRaw B := N17_2Chart.ofFun_eq fun u => rfl
  refine ⟨R 0, R 1, fun h => one_ne_zero (hRi h1 h0 h.symm), ?_⟩
  rw [haeq, hbeq]
  exact Quot.sound hcost

theorem shared_of_arc {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    (hIa : a.I = univ) (hIb : b.I = univ) {s t : ℝ} (hst : s < t)
    (hsub : a.pos '' Icc s t ⊆ range b.pos) : a.sharedAny b := by
  obtain ⟨u, v, huv, he⟩ := piece_of_arc ha hb hst hsub
  exact ⟨s, by simp [hIa], t, by simp [hIa], u, by simp [hIb], v, by simp [hIb], hst, huv, he⟩

/-- The same with the roles exchanged: the arc is read on the second lift. -/
theorem shared_of_arc_rev {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    (hIa : a.I = univ) (hIb : b.I = univ) {s t : ℝ} (hst : s < t)
    (hsub : b.pos '' Icc s t ⊆ range a.pos) : a.sharedAny b := by
  let R := Function.invFun a.pos ∘ b.pos
  have hR (u : ℝ) (hu : u ∈ Icc s t) : a.pos (R u) = b.pos u :=
    Function.invFun_eq (hsub (mem_image_of_mem _ hu))
  have hc : ContinuousOn R (Icc s t) :=
    (N29_1.continuousOn_time ha).comp hb.cont.continuousOn fun u hu => hsub (mem_image_of_mem _ hu)
  have hne : R s ≠ R t := by
    intro he
    exact hst.ne (hb.inj (by rw [← hR s ⟨le_rfl, hst.le⟩, ← hR t ⟨hst.le, le_rfl⟩, he]))
  have hcover : Icc (min (R s) (R t)) (max (R s) (R t)) ⊆ R '' Icc s t := by
    rcases le_total (R s) (R t) with h | h
    · simpa [min_eq_left h, max_eq_right h] using intermediate_value_Icc hst.le hc
    · simpa [min_eq_right h, max_eq_left h] using intermediate_value_Icc' hst.le hc
  refine shared_of_arc ha hb hIa hIb (min_lt_max.mpr hne) ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, rfl⟩ := hcover hu
  exact ⟨v, (hR v hv).symm⟩

/-- Three proper lines, the middle one sharing no piece with the outer ones. -/
structure Triple (a b c : Passage) : Prop where
  ha : a.line
  hb : b.line
  hc : c.line
  ab : Above a.pos b.pos
  bc : range b.pos ⊆ closure (downSet c.pos)
  nab : ¬ a.sharedAny b
  nbc : ¬ b.sharedAny c

variable {a b c : Passage}

theorem pl {a : Passage} (h : a.line) : ProperLine a.pos := N29_5.properLine_of_line h

theorem no_run (h : Triple a b c) {s t : ℝ} (hst : s < t) :
    ¬ b.pos '' Icc s t ⊆ range a.pos ∪ range c.pos := by
  intro hsub
  by_cases hA : b.pos '' Icc s t ⊆ range a.pos
  · exact h.nab (shared_of_arc_rev (pl h.ha) (pl h.hb) h.ha.1 h.hb.1 hst hA)
  obtain ⟨_, ⟨u, hu, rfl⟩, huA⟩ := not_subset.1 hA
  have ho : IsOpen (b.pos ⁻¹' (range a.pos)ᶜ) :=
    (N29_11.isClosed_range_line (pl h.ha)).isOpen_compl.preimage (pl h.hb).cont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho u huA
  have hlt : max s (u - ε / 2) < min t (u + ε / 2) :=
    max_lt (lt_min hst (by linarith [hu.1])) (lt_min (by linarith [hu.2]) (by linarith))
  refine h.nbc (shared_of_arc (pl h.hb) (pl h.hc) h.hb.1 h.hc.1 hlt ?_)
  rintro _ ⟨x, hx, rfl⟩
  have hxI : x ∈ Icc s t := ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
  have hxA : b.pos x ∉ range a.pos := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 := (le_max_right s (u - ε / 2)).trans hx.1
    have h2 := hx.2.trans (min_le_right t (u + ε / 2))
    constructor <;> linarith
  exact (hsub (mem_image_of_mem _ hxI)).resolve_left hxA

theorem mem_upSet {a : Passage} (ha : ProperLine a.pos) {z : ℂ} (hz : z ∉ range a.pos)
    (hc : z ∈ closure (upSet a.pos)) : z ∈ upSet a.pos := by
  have ho : IsOpen (connectedComponentIn (range a.pos)ᶜ z) :=
    (N29_11.isClosed_range_line ha).isOpen_compl.connectedComponentIn
  obtain ⟨w, hw, hwu⟩ := mem_closure_iff.1 hc _ ho (mem_connectedComponentIn hz)
  show ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (y * Complex.I)
  filter_upwards [show ∀ᶠ y : ℝ in atTop, w ∈ connectedComponentIn (range a.pos)ᶜ (y * Complex.I)
    from hwu] with y hy
  rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq hw]
  exact mem_connectedComponentIn hz

theorem mem_downSet {a : Passage} (ha : ProperLine a.pos) {z : ℂ} (hz : z ∉ range a.pos)
    (hc : z ∈ closure (downSet a.pos)) : z ∈ downSet a.pos := by
  have ho : IsOpen (connectedComponentIn (range a.pos)ᶜ z) :=
    (N29_11.isClosed_range_line ha).isOpen_compl.connectedComponentIn
  obtain ⟨w, hw, hwu⟩ := mem_closure_iff.1 hc _ ho (mem_connectedComponentIn hz)
  show ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range a.pos)ᶜ (y * Complex.I)
  filter_upwards [show ∀ᶠ y : ℝ in atBot, w ∈ connectedComponentIn (range a.pos)ᶜ (y * Complex.I)
    from hwu] with y hy
  rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq hw]
  exact mem_connectedComponentIn hz

theorem isOpen_upSet {a : Passage} (ha : ProperLine a.pos) : IsOpen (upSet a.pos) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have hz' : ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (y * Complex.I) := hz
  have hza : z ∉ range a.pos := by
    obtain ⟨y, hy⟩ := hz'.exists
    exact connectedComponentIn_subset _ _ hy
  have ho : IsOpen (connectedComponentIn (range a.pos)ᶜ z) :=
    (N29_11.isClosed_range_line ha).isOpen_compl.connectedComponentIn
  refine mem_of_superset (ho.mem_nhds (mem_connectedComponentIn hza)) fun w hw => ?_
  show ∀ᶠ y : ℝ in atTop, w ∈ connectedComponentIn (range a.pos)ᶜ (y * Complex.I)
  filter_upwards [hz'] with y hy
  rw [connectedComponentIn_eq hy]
  exact hw

theorem isOpen_downSet {a : Passage} (ha : ProperLine a.pos) : IsOpen (downSet a.pos) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have hz' : ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range a.pos)ᶜ (y * Complex.I) := hz
  have hza : z ∉ range a.pos := by
    obtain ⟨y, hy⟩ := hz'.exists
    exact connectedComponentIn_subset _ _ hy
  have ho : IsOpen (connectedComponentIn (range a.pos)ᶜ z) :=
    (N29_11.isClosed_range_line ha).isOpen_compl.connectedComponentIn
  refine mem_of_superset (ho.mem_nhds (mem_connectedComponentIn hza)) fun w hw => ?_
  show ∀ᶠ y : ℝ in atBot, w ∈ connectedComponentIn (range a.pos)ᶜ (y * Complex.I)
  filter_upwards [hz'] with y hy
  rw [connectedComponentIn_eq hy]
  exact hw

def gap (a c : Passage) : Set ℂ := upSet a.pos ∩ downSet c.pos

theorem isOpen_gap {a c : Passage} (ha : a.line) (hc : c.line) : IsOpen (gap a c) :=
  (isOpen_upSet (pl ha)).inter (isOpen_downSet (pl hc))

theorem mem_gap (h : Triple a b c) {x : ℝ} (hx : b.pos x ∉ range a.pos ∪ range c.pos) :
    b.pos x ∈ gap a c :=
  ⟨mem_upSet (pl h.ha) (fun e => hx (Or.inl e)) (h.ab (mem_range_self x)),
    mem_downSet (pl h.hc) (fun e => hx (Or.inr e)) (h.bc (mem_range_self x))⟩

theorem exists_gap (h : Triple a b c) {s t : ℝ} (hst : s < t) : ∃ x ∈ Icc s t, b.pos x ∈ gap a c := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hn⟩ := not_subset.1 (no_run h hst)
  exact ⟨x, hx, mem_gap h hn⟩

/-! ### 2. The packed lines -/

theorem lt_mono {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s < t) :
    lt s < lt t := by
  have h1 : (0 : ℝ) < 1 - s := by linarith [hs.2]
  have h2 : (0 : ℝ) < 1 - t := by linarith [ht.2]
  refine Real.log_lt_log (div_pos hs.1 h1) ?_
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

theorem lt_continuousOn : ContinuousOn lt (Ioo (0 : ℝ) 1) := by
  intro x hx
  have h1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
  have h2 : x / (1 - x) ≠ 0 := div_ne_zero hx.1.ne' h1
  exact ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1).log h2).continuousWithinAt

/-- Every parameter interval of the middle line meets the gap. -/
theorem exists_param (h : Triple a b c) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    ∃ x ∈ Icc p q, b.pos (lt x) ∈ gap a c := by
  have hpI : p ∈ Ioo (0 : ℝ) 1 := ⟨hp, hpq.trans hq⟩
  have hqI : q ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans hpq, hq⟩
  obtain ⟨y, hy, hg⟩ := exists_gap h (lt_mono hpI hqI hpq)
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hpq.le
    (lt_continuousOn.mono fun z hz => ⟨hp.trans_le hz.1, hz.2.trans_lt hq⟩) hy
  exact ⟨x, hx, hg⟩

theorem inner_interval {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ q < 1 ∧ s < p ∧ q < t :=
  ⟨s + (t - s) / 3, s + 2 * (t - s) / 3, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem packed_openEmbedding : IsOpenEmbedding packed := by
  have h : IsOpenEmbedding pk := IsOpenEmbedding.of_continuous_injective_isOpenMap
    N29_5Fin.continuous_pk N29_5Fin.pk_injective N29_5Fin.isOpenMap_pk
  exact OnePoint.isOpenEmbedding_coe.comp h

theorem mem_closure_packed {S : Set ℂ} {z : ℂ} : packed z ∈ closure (packed '' S) ↔ z ∈ closure S := by
  rw [packed_openEmbedding.isInducing.closure_eq_preimage_closure_image S]
  rfl

theorem arc_mid {b : Passage} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    pt (lineArc b.pos s) = packed (b.pos (lt s)) := by
  rw [N29_5Fin.lineArc_mid hs]
  rfl

theorem arc_inj {a : Passage} (ha : a.line) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : pt (lineArc a.pos s) = pt (lineArc a.pos t)) : s = t :=
  N29_5Fin.lineArc_injOn (pl ha) hs ht (OnePoint.coe_injective h)

/-! ### 3. The lenses on the lines -/

/-- Where the lens sits on the line `a`, in the parameter of `lineArc`. -/
structure Span (l : Lens) (a : Passage) (s t : ℝ) : Prop where
  s0 : s ∈ Icc (0 : ℝ) 1
  t1 : t ∈ Icc (0 : ℝ) 1
  lt : s < t
  entry : l.entry = pt (lineArc a.pos s)
  exit : l.exit = pt (lineArc a.pos t)

theorem entry_ne_exit {l : Lens} (hv : l.valid) : l.entry ≠ l.exit := by
  intro h
  have h0 : pt 0 ∈ closure half := N10_7.mem_closure_half_pt (by simp)
  have h1 : pole ∈ closure half := N17_2Chart.pole_mem
  exact OnePoint.coe_ne_infty (0 : ℂ) (hv.2.2.2.1.injOn h0 h1 h)

theorem exists_span {l : Lens} (hv : l.valid) {a : Passage} (ha : a.line)
    (h : a.packedLine.precedes l.entry l.exit) : ∃ s t, Span l a s t := by
  obtain ⟨s, hs, es⟩ := N29_5Fin.packed_point (pl ha) h.1
  obtain ⟨t, ht, et⟩ := N29_5Fin.packed_point (pl ha) h.2.1
  have h' := h
  rw [es, et, N29_5Fin.precedes_iff (pl ha) hs ht] at h'
  refine ⟨s, t, hs, ht, lt_of_le_of_ne h' fun e => entry_ne_exit hv ?_, es, et⟩
  rw [es, et, e]

theorem precedes_span {l j : Lens} {a : Passage} (ha : a.line) {s t s' t' : ℝ} (h : Span l a s t)
    (h' : Span j a s' t') : a.packedLine.precedes l.exit j.entry ↔ t ≤ s' := by
  rw [h.exit, h'.entry]
  exact N29_5Fin.precedes_iff (pl ha) h.t1 h'.s0

theorem between_span {l : Lens} {a : Passage} (ha : a.line) {s t : ℝ} (h : Span l a s t) :
    (a.packedLine.between l.entry l.exit).trace = pt '' (lineArc a.pos '' Icc s t) ∧
      (a.packedLine.between l.entry l.exit).openTrace = pt '' (lineArc a.pos '' Ioo s t) := by
  rw [h.entry, h.exit]
  exact N29_5Fin.between_eq (pl ha) h.s0 h.t1 h.lt

theorem room_closed (l : Lens) (hv : l.valid) : l.chart '' closure half = closure l.room :=
  hv.2.2.2.1.image_eq

/-- A point of the middle line in the closed room lies in the lens' span. -/
theorem mem_span {l : Lens} {b : Passage} (hb : b.line) {s t : ℝ} (h : Span l b s t)
    (hx : l.crosses b.packedLine) {x : ℝ} (hxI : x ∈ Icc (0 : ℝ) 1)
    (hm : pt (lineArc b.pos x) ∈ closure l.room) : x ∈ Icc s t := by
  have h1 : pt (lineArc b.pos x) ∈ (b.packedLine.between l.entry l.exit).trace := by
    rw [hx.2.1]
    refine ⟨?_, hm⟩
    rw [N29_5Fin.packed_trace (pl hb)]
    exact ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
  rw [(between_span hb h).1] at h1
  obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := h1
  have := arc_inj hb ⟨h.s0.1.trans hy.1, hy.2.trans h.t1.2⟩ hxI he
  exact this ▸ hy

theorem span_room {l : Lens} {b : Passage} (hb : b.line) {s t : ℝ} (h : Span l b s t)
    (hx : l.crosses b.packedLine) {x : ℝ} (hxI : x ∈ Icc s t) : pt (lineArc b.pos x) ∈ closure l.room := by
  have h1 : pt (lineArc b.pos x) ∈ (b.packedLine.between l.entry l.exit).trace := by
    rw [(between_span hb h).1]
    exact ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
  rw [hx.2.1] at h1
  exact h1.2

/-- Two different components of the gap have disjoint spans on the middle line. -/
theorem span_disjoint (h : Triple a b c) {l j : Lens} (hl : IsComp (gap a c) (points l.dom))
    (hj : IsComp (gap a c) (points j.dom)) (hne : points l.dom ≠ points j.dom)
    {s t s' t' : ℝ} (S : Span l b s t) (S' : Span j b s' t') (hx : l.crosses b.packedLine)
    (hy : j.crosses b.packedLine) : t ≤ s' ∨ t' ≤ s := by
  by_contra hn
  rw [not_or, not_le, not_le] at hn
  have hm : max s s' < min t t' := max_lt (lt_min S.lt hn.2) (lt_min hn.1 S'.lt)
  obtain ⟨p, q, hp, hpq, hq, h1, h2⟩ := inner_interval (le_max_of_le_left S.s0.1) hm
    ((min_le_left _ _).trans S.t1.2)
  have hsub : b.pos '' Icc (lt p) (lt q) ⊆ range a.pos ∪ range c.pos := by
    rintro _ ⟨y, hy', rfl⟩
    obtain ⟨x, hx', rfl⟩ := intermediate_value_Icc hpq.le
      (lt_continuousOn.mono fun z hz => ⟨hp.trans_le hz.1, hz.2.trans_lt hq⟩) hy'
    have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans_le hx'.1, hx'.2.trans_lt hq⟩
    by_contra hn'
    have hg := mem_gap h hn'
    have key : ∀ {m : Lens} {u v : ℝ}, IsComp (gap a c) (points m.dom) → Span m b u v →
        m.crosses b.packedLine → x ∈ Icc u v →
        points m.dom = connectedComponentIn (gap a c) (b.pos (lt x)) := by
      intro m u v hm' Sm hxm hxu
      have hcl : b.pos (lt x) ∈ closure (points m.dom) := by
        rw [← mem_closure_packed, ← arc_mid hxI]
        exact span_room h.hb Sm hxm hxu
      obtain ⟨z, hz, e⟩ := hm'
      have ho : IsOpen (connectedComponentIn (gap a c) (b.pos (lt x))) :=
        (isOpen_gap h.ha h.hc).connectedComponentIn
      obtain ⟨w, hw, hwm⟩ := mem_closure_iff.1 hcl _ ho (mem_connectedComponentIn hg)
      rw [e] at hwm ⊢
      rw [connectedComponentIn_eq hwm, ← connectedComponentIn_eq hw]
    have hxs : x ∈ Icc s t :=
      ⟨(le_max_left s s').trans (h1.le.trans hx'.1), hx'.2.trans (h2.le.trans (min_le_left _ _))⟩
    have hxs' : x ∈ Icc s' t' :=
      ⟨(le_max_right s s').trans (h1.le.trans hx'.1), hx'.2.trans (h2.le.trans (min_le_right _ _))⟩
    exact hne ((key hl S hx hxs).trans (key hj S' hy hxs').symm)
  exact no_run h (lt_mono ⟨hp, hpq.trans hq⟩ ⟨hp.trans hpq, hq⟩ hpq) hsub

/-- A vertex of one lens is not inside the outer wall of another one. -/
theorem no_vertex {a c : Passage} (ha : a.line) (hc : c.line) (hac : Above a.pos c.pos) {l j : Lens}
    (hl : l.incident a c) (e : Passage) (he : e = a ∨ e = c) {s t : ℝ} (S : Span l e s t)
    (ho : (e.packedLine.between l.entry l.exit).openTrace ⊆ closure l.room)
    {x : ℝ} (hx : x ∈ Ioo s t) (hv : pt (lineArc e.pos x) = j.entry ∨ pt (lineArc e.pos x) = j.exit)
    (hja : pt (lineArc e.pos x) ∈ a.packedLine.trace)
    (hjc : pt (lineArc e.pos x) ∈ c.packedLine.trace) : False := by
  have hel : e.line := by rcases he with rfl | rfl <;> assumption
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨S.s0.1.trans_lt hx.1, hx.2.trans_le S.t1.2⟩
  have hcl : pt (lineArc e.pos x) ∈ closure l.room := by
    refine ho ?_
    rw [(between_span hel S).2]
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [arc_mid hxI] at hcl hja hjc
  have h1 := N34_4.pinch_is_end l a c ha hc hl hac (e.pos (lt x)) (mem_closure_packed.1 hcl)
    ((N34_4.packed_mem_line a (pl ha) _).1 hja) ((N34_4.packed_mem_line c (pl hc) _).1 hjc)
  rw [← arc_mid hxI] at h1
  have hxc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxI
  rcases h1 with h1 | h1
  · rw [S.entry] at h1
    exact hx.1.ne' (arc_inj hel hxc S.s0 h1)
  · rw [S.exit] at h1
    exact hx.2.ne (arc_inj hel hxc S.t1 h1)

/-- Two different components have disjoint spans on either wall. -/
theorem wall_disjoint {a b c : Passage} (h : Triple a b c) (hac : Above a.pos c.pos) {l j : Lens}
    (hl : l.incident a c) (hj : j.incident a c) (hne : points l.dom ≠ points j.dom)
    (e : Passage) (he : e = a ∨ e = c) {s t s' t' : ℝ} (S : Span l e s t) (S' : Span j e s' t')
    (ho : (e.packedLine.between l.entry l.exit).openTrace ⊆ closure l.room)
    (ho' : (e.packedLine.between j.entry j.exit).openTrace ⊆ closure j.room)
    (hx : l.crosses b.packedLine) (hy : j.crosses b.packedLine) : t ≤ s' ∨ t' ≤ s := by
  have hel : e.line := by rcases he with rfl | rfl; exacts [h.ha, h.hc]
  have vert : ∀ m : Lens, m.incident a c → (m.entry ∈ a.packedLine.trace ∧ m.entry ∈ c.packedLine.trace) ∧
      m.exit ∈ a.packedLine.trace ∧ m.exit ∈ c.packedLine.trace := fun m hm =>
    ⟨⟨hm.2.2.1.1, hm.2.2.2.1.1⟩, hm.2.2.1.2.1, hm.2.2.2.1.2.1⟩
  by_contra hn
  rw [not_or, not_le, not_le] at hn
  have entry : ∀ {m n : Lens} {u v u' v' : ℝ}, m.incident a c → n.incident a c → Span m e u v →
      Span n e u' v' → (e.packedLine.between m.entry m.exit).openTrace ⊆ closure m.room →
      u < u' → u' < v → False := by
    intro m n u v u' v' hm hn' Sm Sn hom h1 h2
    have v := vert n hn'
    rw [Sn.entry] at v
    exact no_vertex h.ha h.hc hac hm e he Sm hom ⟨h1, h2⟩ (Or.inl Sn.entry.symm) v.1.1 v.1.2
  have exit : ∀ {m n : Lens} {u v u' v' : ℝ}, m.incident a c → n.incident a c → Span m e u v →
      Span n e u' v' → (e.packedLine.between m.entry m.exit).openTrace ⊆ closure m.room →
      u < v' → v' < v → False := by
    intro m n u v u' v' hm hn' Sm Sn hom h1 h2
    have v := vert n hn'
    rw [Sn.exit] at v
    exact no_vertex h.ha h.hc hac hm e he Sm hom ⟨h1, h2⟩ (Or.inr Sn.exit.symm) v.2.1 v.2.2
  rcases lt_trichotomy s s' with h1 | h1 | h1
  · exact entry hl hj S S' ho h1 hn.1
  · rcases lt_trichotomy t t' with h2 | h2 | h2
    · exact exit hj hl S' S ho' (h1 ▸ S.lt) h2
    · have eentry : l.entry = j.entry := by rw [S.entry, S'.entry, h1]
      have eexit : l.exit = j.exit := by rw [S.exit, S'.exit, h2]
      obtain ⟨u, v, Sb⟩ := exists_span hl.1 h.hb hx.1
      have Sb' : Span j b u v := ⟨Sb.s0, Sb.t1, Sb.lt, eentry ▸ Sb.entry, eexit ▸ Sb.exit⟩
      have hg : ∀ m : Lens, m.incident a c → IsComp (gap a c) (points m.dom) := fun m hm => hm.2.1
      rcases span_disjoint h (hg l hl) (hg j hj) hne Sb Sb' hx hy with h3 | h3 <;>
        exact absurd Sb.lt (not_lt.2 h3)
    · exact exit hl hj S S' ho (h1 ▸ S'.lt) h2
  · exact entry hj hl S' S ho' h1 hn.2

/-! ### 4. A lens with short walls is small -/

theorem in_ball {U : Set ℂ} (hUo : IsOpen U) (hb : Bornology.IsBounded U) {x0 : ℂ} {r : ℝ}
    (hf : frontier U ⊆ Metric.closedBall x0 r) : U ⊆ Metric.closedBall x0 r := by
  intro y hy
  by_contra hn
  rw [Metric.mem_closedBall, not_le] at hn
  have hr : 0 ≤ r := by
    by_contra hr
    rw [not_le] at hr
    have e : frontier U = ∅ := subset_empty_iff.1 (hf.trans (Metric.closedBall_eq_empty.2 hr).subset)
    have hcl : IsClopen U := isClopen_iff_frontier_eq_empty.2 e
    rcases isClopen_iff.1 hcl with h | h
    · rw [h] at hy; exact hy
    · rw [h] at hb
      exact NormedSpace.unbounded_univ ℝ ℂ hb
  have hy0 : y - x0 ≠ 0 := by
    rw [← norm_pos_iff, ← dist_eq_norm]; exact hr.trans_lt hn
  let f := fun τ : ℝ => x0 + (τ : ℂ) * (y - x0)
  have hfc : Continuous f := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hpre : IsPreconnected (f '' Ici 1) := isPreconnected_Ici.image _ hfc.continuousOn
  have h1 : (f '' Ici 1 ∩ U).Nonempty := ⟨y, ⟨1, self_mem_Ici, by simp [f]⟩, hy⟩
  have h2 : (f '' Ici 1 \ U).Nonempty := by
    obtain ⟨M, hM⟩ := hb.subset_closedBall x0
    let τ := max 1 ((M + 1) / ‖y - x0‖)
    refine ⟨f τ, ⟨τ, (le_max_left _ _ : (1 : ℝ) ≤ max 1 ((M + 1) / ‖y - x0‖)), rfl⟩, fun h => ?_⟩
    have h3 := hM h
    rw [Metric.mem_closedBall, dist_eq_norm] at h3
    simp only [f, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h3
    have h4 : (M + 1) / ‖y - x0‖ ≤ |τ| := (le_max_right _ _).trans (le_abs_self _)
    have h5 := (div_le_iff₀ (norm_pos_iff.2 hy0)).1 h4
    linarith
  have h7 : (f '' Ici 1 ∩ frontier U).Nonempty := by
    by_contra hne
    have hsub : f '' Ici 1 ⊆ U ∪ (closure U)ᶜ := by
      intro w hw
      by_cases hwU : w ∈ U
      · exact Or.inl hwU
      refine Or.inr fun hcl => hne ⟨w, hw, ?_⟩
      rw [(‹IsOpen U›).frontier_eq]
      exact ⟨hcl, hwU⟩
    have h8 : (f '' Ici 1 ∩ (closure U)ᶜ).Nonempty := by
      obtain ⟨w, hw, hwU⟩ := h2
      exact ⟨w, hw, (hsub hw).resolve_left hwU⟩
    obtain ⟨w, -, hwU, hwc⟩ := hpre U _ ‹IsOpen U› isClosed_closure.isOpen_compl hsub h1 h8
    exact hwc (subset_closure hwU)
  obtain ⟨z, ⟨τ, hτ, rfl⟩, hz⟩ := h7
  have h3 := hf hz
  rw [Metric.mem_closedBall, dist_eq_norm] at h3
  simp only [f, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h3
  rw [dist_eq_norm] at hn
  have h6 : 1 * ‖y - x0‖ ≤ |τ| * ‖y - x0‖ :=
    mul_le_mul_of_nonneg_right (le_trans hτ (le_abs_self _)) (norm_nonneg _)
  linarith

theorem closure_half_sub {h : Sph} (hh : h ∈ closure half) (hn : h ∉ half) :
    h = pole ∨ ∃ x : ℝ, h = realPt x := by
  induction h using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe w =>
    refine Or.inr ⟨w.re, ?_⟩
    have h1 : w ∈ closure QuantumZipper.H := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact hh
    have h2 : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
    rw [h2] at h1
    have h3 : ¬ 0 < w.im := fun h => hn ⟨w, h, rfl⟩
    have h4 : w.im = 0 := le_antisymm (not_lt.1 h3) h1
    have e : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [h4])
    show pt w = pt (w.re : ℂ)
    rw [e]

/-- The closed room lies over a small disk if both walls of the lens are short. -/
theorem room_small {a c : Passage} (ha : a.line) (hc : c.line) {l : Lens} (hl : l.incident a c)
    {α β γ δ : ℝ} (A : Span l a α β) (C : Span l c γ δ) {r : ℝ}
    (hA : ∀ x ∈ Icc α β, dist (lineArc a.pos x) (lineArc a.pos α) ≤ r)
    (hC : ∀ x ∈ Icc γ δ, dist (lineArc c.pos x) (lineArc a.pos α) ≤ r) :
    closure l.room ⊆ pt '' Metric.closedBall (lineArc a.pos α) r := by
  have hroom : l.room = pt '' (pk '' points l.dom) := by
    rw [image_image]; rfl
  have hclosed : IsClosed (pt '' Metric.closedBall (lineArc a.pos α) r) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  refine closure_minimal ?_ hclosed
  rw [hroom]
  refine image_mono (in_ball (N29_5Fin.isOpenMap_pk _ l.dom.isOpen) ?_ ?_)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_
    rintro _ ⟨z, -, rfl⟩
    rw [mem_closedBall_zero_iff]
    have h1 := N29_5Fin.pk_mem z
    have h2 := Complex.norm_le_abs_re_add_abs_im (pk z)
    have h3 : |(pk z).re| + |(pk z).im| < 1 := h1
    linarith
  · intro y hy
    have hUo : IsOpen (pk '' points l.dom) := N29_5Fin.isOpenMap_pk _ l.dom.isOpen
    have hy' : y ∈ closure (pk '' points l.dom) \ (pk '' points l.dom) := by
      rw [← hUo.frontier_eq]; exact hy
    replace hy := hy'
    have hcl : pt y ∈ closure l.room := by
      rw [hroom]
      exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hy.1)
    rw [← room_closed l hl.1] at hcl
    obtain ⟨h, hh, e⟩ := hcl
    have hn : h ∉ half := by
      intro hn
      have h1 : l.chart h ∈ l.room := hl.1.2.1 hn
      rw [e, hroom] at h1
      obtain ⟨w, hw, ew⟩ := h1
      exact hy.2 (OnePoint.coe_injective ew ▸ hw)
    have key : ∀ (f : ℝ → ℂ) (u v : ℝ), pt y ∈ pt '' (lineArc f '' Icc u v) →
        (∀ x ∈ Icc u v, dist (lineArc f x) (lineArc a.pos α) ≤ r) →
        y ∈ Metric.closedBall (lineArc a.pos α) r := by
      rintro f u v ⟨_, ⟨x, hx, rfl⟩, ew⟩ hf
      rw [← OnePoint.coe_injective ew]
      exact hf x hx
    have wall : ∀ (s : Side) (e' : Passage) (u v : ℝ), e'.line → Span l e' u v →
        (e'.packedLine.between l.entry l.exit).openTrace = bank l.chart s →
        ∀ x : ℝ, 0 < s.sign * x → h = realPt x → pt y ∈ pt '' (lineArc e'.pos '' Icc u v) := by
      intro s e' u v he' S hw x hx ex
      have h1 : pt y ∈ bank l.chart s := ⟨h, ⟨x, hx, ex.symm⟩, e⟩
      rw [← hw, (between_span he' S).2] at h1
      exact image_mono (image_mono Ioo_subset_Icc_self) h1
    rcases closure_half_sub hh hn with rfl | ⟨x, ex⟩
    · refine key a.pos α β ?_ hA
      rw [← e]
      exact ⟨_, ⟨β, right_mem_Icc.2 A.lt.le, rfl⟩, A.exit.symm⟩
    · rcases lt_trichotomy x 0 with hx | hx | hx
      · have hs : 0 < Side.left.sign * x := by
          have e1 : Side.left.sign = -1 := rfl
          rw [e1]; linarith
        exact key c.pos γ δ (wall .left c γ δ hc C hl.2.2.2.2.2 x hs ex) hC
      · refine key a.pos α β ?_ hA
        have e0 : l.chart h = l.entry := by rw [ex, hx]; rfl
        rw [← e, e0]
        exact ⟨_, ⟨α, left_mem_Icc.2 A.lt.le, rfl⟩, A.entry.symm⟩
      · have hs : 0 < Side.right.sign * x := by
          have e1 : Side.right.sign = 1 := rfl
          rw [e1]; linarith
        exact key a.pos α β (wall .right a α β ha A hl.2.2.2.2.1 x hs ex) hA

theorem openTrace_closure {l : Lens} (hv : l.valid) (s : Side) : bank l.chart s ⊆ closure l.room := by
  rw [← room_closed l hv]
  refine image_mono ?_
  rintro _ ⟨x, -, rfl⟩
  exact N10_7.mem_closure_half_pt (by simp)

/-- Disjoint intervals of length at least `η` in `[0,1]` are finitely many. -/
theorem finite_long {ι : Type} (A : Set ι) (s t : ι → ℝ) {η : ℝ} (hη : 0 < η)
    (hI : ∀ i ∈ A, 0 ≤ s i ∧ t i ≤ 1) (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → t i ≤ s j ∨ t j ≤ s i) :
    {i | i ∈ A ∧ η ≤ t i - s i}.Finite := by
  have hinj : InjOn (fun i => ⌊s i / η⌋) {i | i ∈ A ∧ η ≤ t i - s i} := by
    intro i hi j hj he
    by_contra hne
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor he
    rw [div_sub_div_same, abs_div, abs_of_pos hη, div_lt_one hη, abs_lt] at h1
    rcases hd i hi.1 j hj.1 hne with h | h
    · linarith [hi.2]
    · linarith [hj.2]
  refine Finite.of_finite_image ((finite_Icc (0 : ℤ) ⌊1 / η⌋).subset ?_) hinj
  rintro _ ⟨i, hi, rfl⟩
  have h1 := (hI i hi.1).1
  have h2 := (hI i hi.1).2
  exact ⟨Int.floor_nonneg.2 (div_nonneg h1 hη.le),
    Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hi.2]) hη.le)⟩

/-! ### 5. The deterministic comparison of two ordered lifts -/

/-- What an ordered lift `b` between `a` and `c` does in the lenses of the family `L`. -/
structure Ordered (a b c : Passage) {ι : Type} (L : ι → Lens) : Prop where
  triple : Triple a b c
  crosses : ∀ i, (L i).crosses b.packedLine
  order : ∀ i j, a.packedLine.precedes (L i).exit (L j).entry →
    b.packedLine.precedes (L i).exit (L j).entry

structure Lenses (a c : Passage) {ι : Type} (L : ι → Lens) : Prop where
  inc : ∀ i, (L i).incident a c
  inj : Function.Injective fun i => points (L i).dom
  all : ∀ U, IsComp (gap a c) U → ∃ i, points (L i).dom = U

/-- The packed traces of an ordered lift lie in the closed gap. -/
theorem trace_gap (h : Triple a b c) : b.packedLine.trace ⊆ closure (packed '' gap a c) := by
  rw [N29_5Fin.packed_trace (pl h.hb), image_image]
  have hc : ContinuousOn (fun s => pt (lineArc b.pos s)) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (N29_5Fin.lineArc_continuousOn (pl h.hb))
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, x ∈ closure {s | s ∈ Ioo (0 : ℝ) 1 ∧ b.pos (lt s) ∈ gap a c} := by
    intro x hx
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hlt : max 0 (x - ε / 2) < min 1 (x + ε / 2) :=
      max_lt (lt_min one_pos (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
    obtain ⟨p, q, hp, hpq, hq, h1, h2⟩ := inner_interval (le_max_left _ _) hlt (min_le_left _ _)
    obtain ⟨y, hy, hg⟩ := exists_param h hp hpq hq
    refine ⟨y, ⟨⟨hp.trans_le hy.1, hy.2.trans_lt hq⟩, hg⟩, ?_⟩
    have h3 : x - ε / 2 < y := (le_max_right _ _).trans_lt (h1.trans_le hy.1)
    have h4 : y < x + ε / 2 := (hy.2.trans_lt h2).trans_le (min_le_right _ _)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  rintro _ ⟨x, hx, rfl⟩
  have hsub : {s | s ∈ Ioo (0 : ℝ) 1 ∧ b.pos (lt s) ∈ gap a c} ⊆ Icc 0 1 :=
    fun s hs => Ioo_subset_Icc_self hs.1
  refine closure_mono ?_ ((hc x hx).mono hsub |>.mem_closure_image (hd x hx))
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, hs.2, (arc_mid hs.1).symm⟩

theorem data_of {ι : Type} {L : ι → Lens} (h : Ordered a b c L) (hL : Lenses a c L)
    {e : ι → ℕ} (he : Function.Injective e) [Nonempty ι] (s t : ι → ℝ) (S : ∀ i, Span (L i) b (s i) (t i))
    (φ : ℝ → ℝ) (P : N29_5Fin.Par b.packedLine (fun t => pt (lineArc b.pos t)) φ) :
    N17_2Glue.Data (range e) (fun n => φ (s (Function.invFun e n)))
      (fun n => φ (t (Function.invFun e n))) := by
  have inv : ∀ i, Function.invFun e (e i) = i := Function.leftInverse_invFun he
  have dj : ∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i := fun i j hij =>
    span_disjoint h.triple (hL.inc i).2.1 (hL.inc j).2.1 (fun e' => hij (hL.inj e')) (S i) (S j)
      (h.crosses i) (h.crosses j)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    simp only [inv]
    exact ⟨(P.mem _ (S i).s0).1, P.mono (S i).s0 (S i).t1 (S i).lt, (P.mem _ (S i).t1).2⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    simp only [inv]
    rcases dj i j (fun h => hij (congrArg e h)) with h1 | h1
    · exact Or.inl (P.mono.monotoneOn (S i).t1 (S j).s0 h1)
    · exact Or.inr (P.mono.monotoneOn (S j).t1 (S i).s0 h1)
  · intro u v hu huv hv
    obtain ⟨x, hx, ex⟩ := P.surj u ⟨hu, huv.le.trans hv⟩
    obtain ⟨y, hy, ey⟩ := P.surj v ⟨hu.trans huv.le, hv⟩
    have hxy : x < y := (P.mono.lt_iff_lt hx hy).1 (by rw [ex, ey]; exact huv)
    obtain ⟨p, q, hp, hpq, hq, h1, h2⟩ := inner_interval hx.1 hxy hy.2
    obtain ⟨z, hz, hg⟩ := exists_param h.triple hp hpq hq
    have hzI : z ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans_le hz.1, hz.2.trans_lt hq⟩
    obtain ⟨i, hi⟩ := hL.all _ ⟨_, hg, rfl⟩
    have hroom : pt (lineArc b.pos z) ∈ (L i).room := by
      rw [arc_mid hzI]
      refine mem_image_of_mem _ ?_
      rw [show points (L i).dom = connectedComponentIn (gap a c) (b.pos (lt z)) from hi]
      exact mem_connectedComponentIn hg
    have hzs : z ∈ Ioo (s i) (t i) := by
      have ho : IsOpen (L i).room := packed_openEmbedding.isOpenMap _ (L i).dom.isOpen
      have hc : ContinuousWithinAt (fun w => pt (lineArc b.pos w)) (Icc 0 1) z :=
        (OnePoint.continuous_coe.comp_continuousOn (N29_5Fin.lineArc_continuousOn (pl h.triple.hb))) z
          (Ioo_subset_Icc_self hzI)
      have h3 : ∀ᶠ w in 𝓝 z, w ∈ Icc (s i) (t i) := by
        have h4 := hc.continuousAt (Icc_mem_nhds hzI.1 hzI.2)
        filter_upwards [h4 (ho.mem_nhds hroom), Icc_mem_nhds hzI.1 hzI.2] with w hw hwI
        exact mem_span h.triple.hb (S i) (h.crosses i) hwI (subset_closure hw)
      have h5 : z ∈ interior (Icc (s i) (t i)) := mem_interior_iff_mem_nhds.2 h3
      rwa [interior_Icc] at h5
    have hzI' : z ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hzI
    refine ⟨e i, ⟨i, rfl⟩, φ z, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [← ex]; exact P.mono hx hzI' (h1.trans_le hz.1)
    · rw [← ey]; exact P.mono hzI' hy (hz.2.trans_lt h2)
    · simp only [inv]; exact P.mono (S i).s0 hzI' hzs.1
    · simp only [inv]; exact P.mono hzI' (S i).t1 hzs.2

/-- Two ordered lifts whose pieces are close in every lens are close. -/
theorem fd_le_of_lenses {ι : Type} [Countable ι] [Nonempty ι] {L : ι → Lens} {b b' : Passage}
    (h : Ordered a b c L) (h' : Ordered a b' c L) (hac : Above a.pos c.pos) (hL : Lenses a c L) {ε : ℝ}
    (hp : ∀ i, (b.packedLine.between (L i).entry (L i).exit).fd
      (b'.packedLine.between (L i).entry (L i).exit) ≤ ε) :
    b.packedLine.fd b'.packedLine ≤ ε := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have inv : ∀ i, Function.invFun e (e i) = i := Function.leftInverse_invFun he
  have sp : ∀ (d : Passage) (hd : Ordered a d c L), ∃ s t : ι → ℝ, ∀ i, Span (L i) d (s i) (t i) := by
    intro d hd
    choose s t hst using fun i => exists_span (hL.inc i).1 hd.triple.hb (hd.crosses i).1
    exact ⟨s, t, hst⟩
  obtain ⟨s, t, S⟩ := sp b h
  obtain ⟨s', t', S'⟩ := sp b' h'
  obtain ⟨α, β, A⟩ : ∃ α β : ι → ℝ, ∀ i, Span (L i) a (α i) (β i) := by
    choose α β hαβ using fun i => exists_span (hL.inc i).1 h.triple.ha (hL.inc i).2.2.1
    exact ⟨α, β, hαβ⟩
  obtain ⟨φ, P⟩ := N29_5Fin.packed_par (pl h.triple.hb)
  obtain ⟨φ', P'⟩ := N29_5Fin.packed_par (pl h'.triple.hb)
  have wall : ∀ i, (a.packedLine.between (L i).entry (L i).exit).openTrace ⊆ closure (L i).room := by
    intro i
    rw [(hL.inc i).2.2.2.2.1]
    exact openTrace_closure (hL.inc i).1 _
  have dj : ∀ i j, i ≠ j → β i ≤ α j ∨ β j ≤ α i := fun i j hij =>
    wall_disjoint h.triple hac (hL.inc i) (hL.inc j) (fun e' => hij (hL.inj e')) a (Or.inl rfl) (A i) (A j)
      (wall i) (wall j) (h.crosses i) (h.crosses j)
  have transfer : ∀ (d d' : Passage) (hd : Ordered a d c L) (hd' : Ordered a d' c L) (u v u' v' : ι → ℝ),
      (∀ i, Span (L i) d (u i) (v i)) → (∀ i, Span (L i) d' (u' i) (v' i)) → ∀ i j, i ≠ j →
      v i ≤ u j → v' i ≤ u' j := by
    intro d d' hd hd' u v u' v' U U' i j hij h1
    rcases dj i j hij with h2 | h2
    · exact (precedes_span hd'.triple.hb (U' i) (U' j)).1
        (hd'.order i j ((precedes_span h.triple.ha (A i) (A j)).2 h2))
    · have h3 := (precedes_span hd.triple.hb (U j) (U i)).1
        (hd.order j i ((precedes_span h.triple.ha (A j) (A i)).2 h2))
      linarith [(U i).lt, (U j).lt]
  refine N17_2Glue.fd_le_of_pieces (data_of h hL he s t S φ P) (data_of h' hL he s' t' S' φ' P') ?_ ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hij' : i ≠ j := fun h => hij (congrArg e h)
    simp only [inv]
    rw [P.mono.le_iff_le (S i).t1 (S j).s0, P'.mono.le_iff_le (S' i).t1 (S' j).s0]
    exact ⟨transfer b b' h h' s t s' t' S S' i j hij', transfer b' b h' h s' t' s t S' S i j hij'⟩
  · rintro _ ⟨i, rfl⟩
    simp only [inv]
    have key : ∀ (d : Passage) (hd : d.line) (u v : ℝ), Span (L i) d u v → ∀ ψ : ℝ → ℝ,
        N29_5Fin.Par d.packedLine (fun t => pt (lineArc d.pos t)) ψ →
        d.packedLine.part (ψ u) (ψ v) = d.packedLine.between (L i).entry (L i).exit := by
      intro d hd u v U ψ Q
      have e1 : ∀ x ∈ Icc (0 : ℝ) 1, d.packedLine.firstTime {pt (lineArc d.pos x)} = ψ x :=
        fun x hx => by rw [← Q.run x hx]; exact N29_5Fin.firstTime_run Q.simple (Q.mem x hx)
      unfold Curve.between
      rw [U.entry, U.exit, e1 u U.s0, e1 v U.t1]
    rw [key b h.triple.hb _ _ (S i) φ P, key b' h'.triple.hb _ _ (S' i) φ' P']
    exact hp i

/-! ### 6. Support in one set of lenses -/

theorem sdist_le_norm (z w : ℂ) : sdist (pt z) (pt w) ≤ Real.pi * ‖z - w‖ := by
  refine (IGBlueprint.Lib.CurveBorel.sdist_le_pi_mul _ _).trans
    (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  have h1 : ∀ v : ℂ, 1 ≤ Real.sqrt (1 + ‖v‖ ^ 2) := fun v => by
    rw [Real.one_le_sqrt]; linarith [sq_nonneg ‖v‖]
  show ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) ≤ ‖z - w‖
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (h1 z) (h1 w))

theorem translate_zero (a : Passage) : a.translate 0 = a := by
  have e : deck 0 ∘ a.pos = a.pos := by
    funext t; simp [deck]
  unfold Passage.translate
  rw [e]

theorem line_translate {a : Passage} (ha : a.line) (i : ℤ) : (a.translate i).line := by
  have h := N29_2.properLine_deck (pl ha) i
  exact ⟨ha.1, h.cont, h.inj, h.lo, h.hi⟩

theorem triple_of {a b : Passage} {A : DirectedPair} (h : orderedLifts a b A) :
    Triple a b (a.translate 1) ∧ Above a.pos (a.translate 1).pos ∧
      logPartition a b (a.translate 1) := by
  have h0 := h.2.2 0
  simp only [translate_zero, zero_add] at h0
  obtain ⟨hab, hbc, n1, n2, hlp⟩ := h0
  have ha : a.line := h.1.1
  have hb : b.line := h.2.1.1
  have hc := line_translate ha 1
  have t : Triple a b (a.translate 1) := ⟨ha, hb, hc, hab.2.2.2, hbc.2.2.1, n1, n2⟩
  exact ⟨t, N29_1.Above.trans (pl ha) (pl hb) hab.2.2.2 hbc.2.2.2, hlp⟩

theorem measurableSet_fd (c : Curve) (r : ℝ) : MeasurableSet {d : Curve | c.fd d < r} :=
  MeasurableSpace.measurableSet_generateFrom ⟨c, r, rfl⟩

/-- A map which is the identity on the trace does not change a curve. -/
theorem map_id_on {c : Curve} {f : SphereMap} {K : Set Sph} (hK : IsCompact K) (hc : c.trace ⊆ K)
    (hf : EqOn f id K) : c.map f = c := by
  have hfc : ContinuousOn f K := continuousOn_id.congr hf
  rw [N17_2Chart.map_eq hK hc hfc]
  refine Eq.trans (congrArg Curve.ofRaw ?_) (N17_2Chart.ofRaw_rep c)
  ext u : 1
  exact hf (hc (N17_2Chart.rep_mem_trace c u))

/-- **The conditional law of the second path charges every neighbourhood of an ordered curve.** -/
theorem support_of_components (p : PairParameters) (hp : p.good) (X : Curve) (M : Measure Curve)
    (h : pairComponents p X M) (Y : Curve)
    (hY : orderedLifts (heldLift X) (relativeLift (heldLift X) Y) (X, Y)) : supportAt M Y := by
  unfold pairComponents at h
  simp only at h
  generalize ha' : heldLift X = a at h hY
  generalize hbY : relativeLift a Y = b at hY
  obtain ⟨hall, hlaw, hind, hae⟩ := h
  intro ε hε
  refine ⟨_, measurableSet_fd Y ε, subset_rfl, ?_⟩
  obtain ⟨T, hac, hlp⟩ := triple_of hY
  have hca := T.hc
  have haX : a.packedLine.map expPacked = X := hY.1.2
  have hbY' : b.packedLine.map expPacked = Y := hY.2.1.2
  -- the lenses, one for each component of the gap
  let ι := {U : Set ℂ // IsComp (gap a (a.translate 1)) U}
  have pick : ∀ U : ι, ∃ l : Lens, l.incident a (a.translate 1) ∧ l.scaled ∧ points l.dom = U.1 := by
    intro U
    obtain ⟨l, hl, e⟩ := hall U.1 U.2
    exact ⟨l, hl.1, hl.2, e⟩
  choose L hinc hsc hdom using pick
  have hL : Lenses a (a.translate 1) L :=
    ⟨hinc, fun U V e => Subtype.ext (by
      have e' : points (L U).dom = points (L V).dom := e
      rwa [hdom, hdom] at e'), fun U hU => ⟨⟨U, hU⟩, hdom _⟩⟩
  have hne : Nonempty ι := by
    obtain ⟨x, -, hx⟩ := exists_gap T zero_lt_one
    exact ⟨⟨_, _, hx, rfl⟩⟩
  have hcount : Countable ι := by
    have hr : ∀ U : ι, ∃ q : ℕ, TopologicalSpace.denseSeq ℂ q ∈ U.1 := by
      intro U
      obtain ⟨z, hz, e⟩ := U.2
      have ho : IsOpen U.1 := e ▸ (isOpen_gap T.ha T.hc).connectedComponentIn
      exact (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open ho
        ⟨z, e ▸ mem_connectedComponentIn hz⟩
    choose q hq using hr
    refine Function.Injective.countable (f := q) fun U V e => Subtype.ext ?_
    have h1 := hq U
    have h2 := hq V
    rw [e] at h1
    obtain ⟨z, -, eu⟩ := U.2
    obtain ⟨w, -, ev⟩ := V.2
    rw [eu] at h1 ⊢
    rw [ev] at h2 ⊢
    rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]
  have ordOf : ∀ d : Passage, logPartition a d (a.translate 1) → Triple a d (a.translate 1) →
      Ordered a d (a.translate 1) L := by
    intro d hd Td
    exact ⟨Td, fun U => hd.2.2.2.2.2.1 _ (hinc U),
      fun U V e => (hd.2.2.2.2.2.2 _ _ (hinc U) (hinc V) e).2⟩
  have hb := ordOf b hlp T
  -- the compact set which carries all ordered lines
  set K := closure (packed '' gap a (a.translate 1)) with hKdef
  have hK : IsCompact K := isClosed_closure.isCompact
  have hexp : ContinuousOn expPacked K := by
    refine (N34_3.continuousOn_expPacked_gap (closure (gap a (a.translate 1)))).mono ?_
    exact N34_3.closure_packed_gap (pl T.ha) (pl T.hc)
  obtain ⟨δ, hδ, hδ'⟩ := N17_2Chart.matchCost_comp_le hK hexp (half_pos hε)
  -- walls
  obtain ⟨α, β, A⟩ : ∃ α β : ι → ℝ, ∀ U, Span (L U) a (α U) (β U) := by
    choose α β hh using fun U => exists_span (hinc U).1 T.ha (hinc U).2.2.1
    exact ⟨α, β, hh⟩
  obtain ⟨γ, κ, C⟩ : ∃ γ κ : ι → ℝ, ∀ U, Span (L U) (a.translate 1) (γ U) (κ U) := by
    choose γ κ hh using fun U => exists_span (hinc U).1 T.hc (hinc U).2.2.2.1
    exact ⟨γ, κ, hh⟩
  set ρ := δ / 32 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hρ' : ∀ z w : ℂ, dist z w < ρ → sdist (pt z) (pt w) < δ / 8 := by
    intro z w hzw
    rw [dist_eq_norm, hρdef] at hzw
    refine (sdist_le_norm z w).trans_lt ?_
    nlinarith [Real.pi_le_four, norm_nonneg (z - w), Real.pi_pos]
  have short : ∀ e : Passage, e.line → ∃ η > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      dist x y < η → dist (lineArc e.pos x) (lineArc e.pos y) < min (ρ / 3) 1 := by
    intro e he
    exact Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous
      (N29_5Fin.lineArc_continuousOn (pl he))) _ (lt_min (by linarith) one_pos)
  obtain ⟨η1, hη1, h1⟩ := short a T.ha
  obtain ⟨η2, hη2, h2⟩ := short _ T.hc
  have small : ∀ U, β U - α U < η1 → κ U - γ U < η2 → sDiam (closure (L U).room) ≤ δ / 4 := by
    intro U hA hC
    set x0 := lineArc a.pos (α U) with hx0
    have hx1 : lineArc (a.translate 1).pos (γ U) = x0 := by
      apply OnePoint.coe_injective
      exact (C U).entry.symm.trans (A U).entry
    have hr := room_small T.ha T.hc (hinc U) (A U) (C U) (r := min (ρ / 3) 1) (by
      intro x hx
      refine (h1 x ⟨(A U).s0.1.trans hx.1, hx.2.trans (A U).t1.2⟩ _ (A U).s0 ?_).le
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]) (by
      intro x hx
      rw [← hx0, ← hx1]
      refine (h2 x ⟨(C U).s0.1.trans hx.1, hx.2.trans (C U).t1.2⟩ _ (C U).s0 ?_).le
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2])
    refine Real.sSup_le ?_ (by linarith)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hr hx
    obtain ⟨w, hw, rfl⟩ := hr hy
    refine (hρ' z w ?_).le.trans (by linarith)
    have h3 := dist_triangle_right z w x0
    rw [Metric.mem_closedBall] at hz hw
    linarith [min_le_left (ρ / 3) 1]
  -- the large lenses
  set F : Set ι := {U | δ / 4 < sDiam (closure (L U).room)} with hF
  have wallA : ∀ U, (a.packedLine.between (L U).entry (L U).exit).openTrace ⊆ closure (L U).room := by
    intro U
    rw [(hinc U).2.2.2.2.1]
    exact openTrace_closure (hinc U).1 _
  have wallC : ∀ U, ((a.translate 1).packedLine.between (L U).entry (L U).exit).openTrace ⊆
      closure (L U).room := by
    intro U
    rw [(hinc U).2.2.2.2.2]
    exact openTrace_closure (hinc U).1 _
  have hpts : ∀ U V : ι, U ≠ V → points (L U).dom ≠ points (L V).dom := fun U V h e => h (hL.inj e)
  have hFf : F.Finite := by
    have f1 := finite_long (univ : Set ι) α β hη1 (fun U _ => ⟨(A U).s0.1, (A U).t1.2⟩)
      (fun U _ V _ h => wall_disjoint T hac (hinc U) (hinc V) (hpts U V h) a (Or.inl rfl) (A U) (A V)
        (wallA U) (wallA V) (hb.crosses U) (hb.crosses V))
    have f2 := finite_long (univ : Set ι) γ κ hη2 (fun U _ => ⟨(C U).s0.1, (C U).t1.2⟩)
      (fun U _ V _ h => wall_disjoint T hac (hinc U) (hinc V) (hpts U V h) _ (Or.inr rfl) (C U) (C V)
        (wallC U) (wallC V) (hb.crosses U) (hb.crosses V))
    refine (f1.union f2).subset fun U hU => ?_
    by_contra hn
    simp only [mem_union, mem_setOf_eq, mem_univ, true_and, not_or, not_le] at hn
    exact absurd (small U hn.1 hn.2) (not_le.2 hU)
  -- the event in the large lenses
  let part := fun (U : ι) (B : Curve) => (L U).traversal (relativeLift a B).packedLine
  let g := fun U : ι => InverseOn (L U).chart (closure half)
  let Z := fun U : ι => (b.packedLine.between (L U).entry (L U).exit).map (g U)
  have hh : IsCompact (closure half) := N6_4Fin.cpt_half
  have chart : ∀ U : ι, ContinuousOn (L U).chart (closure half) := fun U => (hinc U).1.2.2.1
  have hbij : ∀ U : ι, BijOn (L U).chart (closure half) (closure (L U).room) := fun U => (hinc U).1.2.2.2.1
  have gspec : ∀ U : ι, ∀ y ∈ closure (L U).room, g U y ∈ closure half ∧ (L U).chart (g U y) = y := by
    intro U y hy
    obtain ⟨x, hx, e⟩ := (hbij U).surjOn hy
    exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ (L U).chart x = y) ⟨x, hx, e⟩
  have gleft : ∀ U : ι, ∀ x ∈ closure half, g U ((L U).chart x) = x := by
    intro U x hx
    have h3 := gspec U _ ((hbij U).mapsTo hx)
    exact (hbij U).injOn h3.1 hx h3.2
  have gcont : ∀ U : ι, ContinuousOn (g U) (closure (L U).room) := by
    intro U
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨(L U).chart '' (closure half ∩ t),
      ((hh.inter_right ht).image_of_continuousOn ((chart U).mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨h3, h4⟩
      have h5 := gspec U y h4
      exact ⟨⟨g U y, ⟨h5.1, h3⟩, h5.2⟩, h4⟩
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, h4⟩
      refine ⟨?_, h4⟩
      show g U ((L U).chart x) ∈ t
      rw [gleft U x hx]; exact hxt
  have hroomc : ∀ U : ι, IsCompact (closure (L U).room) := fun U => isClosed_closure.isCompact
  have btw : ∀ (d : Passage), Ordered a d (a.translate 1) L → ∀ U,
      (d.packedLine.between (L U).entry (L U).exit).trace ⊆ closure (L U).room := by
    intro d hd U
    rw [(hd.crosses U).2.1]
    exact inter_subset_right
  have back : ∀ (d : Passage), Ordered a d (a.translate 1) L → ∀ U,
      ((d.packedLine.between (L U).entry (L U).exit).map (g U)).map (L U).chart =
        d.packedLine.between (L U).entry (L U).exit := by
    intro d hd U
    rw [N17_2Chart.map_map (hroomc U) hh (btw d hd U) (gcont U)
      (fun y hy => (gspec U y hy).1) (chart U)]
    exact map_id_on (hroomc U) (btw d hd U) fun y hy => (gspec U y hy).2
  have gtrace : ∀ (d : Passage), Ordered a d (a.translate 1) L → ∀ U,
      ((d.packedLine.between (L U).entry (L U).exit).map (g U)).trace ⊆ closure half := by
    intro d hd U
    rw [N6_4Fin.trace_map_on (hroomc U) (btw d hd U) (gcont U)]
    rintro _ ⟨y, hy, rfl⟩
    exact (gspec U y (btw d hd U hy)).1
  have modulus : ∀ U : ι, ∃ η > 0, ∀ (q r : RawCurve) (hq : ∀ u, q u ∈ closure half)
      (hr : ∀ u, r u ∈ closure half), matchCost q r < η →
      matchCost (N17_2Chart.comp (L U).chart q (chart U) hq)
        (N17_2Chart.comp (L U).chart r (chart U) hr) ≤ δ / 4 :=
    fun U => N17_2Chart.matchCost_comp_le hh (chart U) (by linarith)
  choose η hη hmod using modulus
  -- each large lens has positive probability
  have hZ : ∀ U : ι, (Z U).Simple ∧ IsChord half (pt 0) pole (Z U) := by
    intro U
    obtain ⟨u, v, S⟩ := exists_span (hinc U).1 T.hb (hb.crosses U).1
    have hsimple : (b.packedLine.between (L U).entry (L U).exit).Simple := by
      obtain ⟨φ, P⟩ := N29_5Fin.packed_par (pl T.hb)
      have e1 : ∀ x ∈ Icc (0 : ℝ) 1, b.packedLine.firstTime {pt (lineArc b.pos x)} = φ x :=
        fun x hx => by rw [← P.run x hx]; exact N29_5Fin.firstTime_run P.simple (P.mem x hx)
      unfold Curve.between
      rw [S.entry, S.exit, e1 u S.s0, e1 v S.t1]
      exact N4_5B.simple_part P.simple (P.mem u S.s0).1 (P.mono S.s0 S.t1 S.lt) (P.mem v S.t1).2
    have hi : InjOn (g U) (closure (L U).room) := by
      intro x hx y hy e
      rw [← (gspec U x hx).2, ← (gspec U y hy).2, e]
    refine ⟨N9_3Fin.simple_map' (hroomc U) hsimple (btw b hb U) (gcont U) hi, ?_, ?_,
      gtrace b hb U⟩
    · show ((b.packedLine.between (L U).entry (L U).exit).map (g U)).start = pt 0
      have h3 : (b.packedLine.between (L U).entry (L U).exit).start = (L U).chart (pt 0) := by
        show (b.packedLine.part _ _).start = (L U).entry
        rw [N1_1J.part_start, S.entry]
        obtain ⟨φ, P⟩ := N29_5Fin.packed_par (pl T.hb)
        rw [← P.run u S.s0, N29_5Fin.firstTime_run P.simple (P.mem u S.s0)]
      rw [N17_2Chart.map_eq (hroomc U) (btw b hb U) (gcont U), N4_3Rep.start_ofRaw,
        N17_2Chart.comp_apply]
      have h4 : (b.packedLine.between (L U).entry (L U).exit).rep 0 = (L U).chart (pt 0) :=
        (N17_2Chart.run_coe _ 0).symm.trans h3
      rw [h4]
      exact gleft U _ (N10_7.mem_closure_half_pt (by simp))
    · show ((b.packedLine.between (L U).entry (L U).exit).map (g U)).finish = pole
      have h3 : (b.packedLine.between (L U).entry (L U).exit).finish = (L U).chart pole := by
        show (b.packedLine.part _ _).finish = (L U).exit
        rw [N1_1J.part_finish, S.exit]
        obtain ⟨φ, P⟩ := N29_5Fin.packed_par (pl T.hb)
        rw [← P.run v S.t1, N29_5Fin.firstTime_run P.simple (P.mem v S.t1)]
      rw [N17_2Chart.map_eq (hroomc U) (btw b hb U) (gcont U), N4_3Rep.finish_ofRaw,
        N17_2Chart.comp_apply]
      have h4 : (b.packedLine.between (L U).entry (L U).exit).rep 1 = (L U).chart pole :=
        (N17_2Chart.run_coe _ 1).symm.trans h3
      rw [h4]
      exact gleft U _ N17_2Chart.pole_mem
  have hlam : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hl : -2 < p.left := by
    have : 0 < (p.r - p.d) / lam p.q := div_pos (by linarith [hp.2.2]) hlam
    unfold PairParameters.left
    linarith
  have hr : -2 < p.right := by
    have : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
    unfold PairParameters.right
    linarith
  have mlaw : ∀ U, HasLawOn M (part U) (chordal p.q p.word) := fun U => hlaw (L U) ⟨hinc U, hsc U⟩
  have pos : ∀ U, 0 < M (part U ⁻¹' {d | (Z U).fd d < η U}) := by
    intro U
    have h3 := N77_3Fin.first (q := p.q) (l := p.left) (r := p.right) hp.1 hl hr (Z U) (hZ U).1 (hZ U).2
    obtain ⟨S, hSm, hSs, hS0⟩ := h3 (η U) (hη U)
    have h4 : 0 < chordal p.q p.word {d | (Z U).fd d < η U} :=
      hS0.trans_le (measure_mono hSs)
    rw [← (mlaw U).2, Measure.map_apply_of_aemeasurable (mlaw U).1 (measurableSet_fd _ _)] at h4
    exact h4
  -- independence
  haveI := hFf.fintype
  set E : Set Curve := ⋂ U ∈ F, part U ⁻¹' {d | (Z U).fd d < η U} with hE
  have hEpos : 0 < M E := by
    let n := Fintype.card F
    let q : Fin n → ι := fun i => ((Fintype.equivFin F).symm i).1
    have hq : Function.Injective q := Subtype.val_injective.comp (Fintype.equivFin F).symm.injective
    have hi := hind n (fun i => L (q i)) (fun i => ⟨hinc _, hsc _⟩) (by
      intro i j e
      apply hq
      apply hL.inj
      show points (L (q i)).dom = points (L (q j)).dom
      exact congrArg points e)
    have h3 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hi) Finset.univ
      (sets := fun i => {d | (Z (q i)).fd d < η (q i)}) (fun i _ => measurableSet_fd _ _)
    have h4 : E = ⋂ i ∈ (Finset.univ : Finset (Fin n)), part (q i) ⁻¹' {d | (Z (q i)).fd d < η (q i)} := by
      ext B
      simp only [hE, mem_iInter, Finset.mem_univ, true_implies]
      constructor
      · intro h i
        exact h (q i) ((Fintype.equivFin F).symm i).2
      · intro h U hU
        have e : q (Fintype.equivFin F ⟨U, hU⟩) = U := by simp [q]
        have h5 := h (Fintype.equivFin F ⟨U, hU⟩)
        rwa [e] at h5
    rw [h4, h3]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (pos (q i)).ne')
  -- a sample in the event is close
  have good : ∀ᵐ B ∂M, B ∈ E → Y.fd B < ε := by
    filter_upwards [hae] with B hB hBE
    obtain ⟨hB1, -, -⟩ := hB
    set d := relativeLift a B with hd
    obtain ⟨Td, -, hlpd⟩ := triple_of hB1
    have hdB : d.packedLine.map expPacked = B := hB1.2.1.2
    have hdo := ordOf d hlpd Td
    have close : b.packedLine.fd d.packedLine ≤ δ / 2 := by
      refine fd_le_of_lenses hb hdo hac hL fun U => ?_
      by_cases hU : U ∈ F
      · have h3 : (Z U).fd ((d.packedLine.between (L U).entry (L U).exit).map (g U)) < η U := by
          have h4 := mem_iInter₂.1 hBE U hU
          exact h4
        have t1 := gtrace b hb U
        have t2 := gtrace d hdo U
        have h5 := N17_2Raw.fd_map hh t1 t2 (chart U)
        rw [back b hb U, back d hdo U] at h5
        rw [h5]
        refine (hmod U _ _ _ _ ?_).trans (by linarith)
        have h6 : ∀ c c' : Curve, c.fd c' = matchCost c.rep c'.rep := fun c c' => by
          conv_lhs => rw [← N17_2Chart.ofRaw_rep c, ← N17_2Chart.ofRaw_rep c']
          exact IGBlueprint.Lib.fd_ofRaw _ _
        rwa [h6] at h3
      · have h3 : sDiam (closure (L U).room) ≤ δ / 4 := not_lt.1 hU
        refine (N17_2Glue.fd_le_sDiam (btw b hb U) (btw d hdo U) ?_).trans (h3.trans (by linarith))
        refine ⟨Real.pi, ?_⟩
        rintro _ ⟨x, -, y, -, rfl⟩
        unfold sdist
        have := Real.arcsin_le_pi_div_two
          (x.elim (y.elim 0 (fun w => 1 / Real.sqrt (1 + ‖w‖ ^ 2)))
            (fun z => y.elim (1 / Real.sqrt (1 + ‖z‖ ^ 2))
              (fun w => ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)))))
        linarith
    have t1 : b.packedLine.trace ⊆ K := trace_gap T
    have t2 : d.packedLine.trace ⊆ K := trace_gap Td
    have h5 := N17_2Raw.fd_map hK t1 t2 hexp
    rw [hbY', hdB] at h5
    rw [h5]
    refine (hδ' _ _ _ _ ?_).trans_lt (half_lt_self hε)
    have h6 : b.packedLine.fd d.packedLine = matchCost b.packedLine.rep d.packedLine.rep := by
      conv_lhs => rw [← N17_2Chart.ofRaw_rep b.packedLine, ← N17_2Chart.ofRaw_rep d.packedLine]
      exact IGBlueprint.Lib.fd_ofRaw _ _
    rw [← h6]
    exact close.trans_lt (by linarith)
  exact hEpos.trans_le (measure_mono_ae good)

/-! ### 7. Conditional laws given data of the first path -/

/-- A function of the first path which is measurable for the pair is measurable for its law. -/
theorem aemeasurable_fst {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    (P : Measure DirectedPair) [IsFiniteMeasure P] (g : Curve → D)
    (h : AEMeasurable (fun x : DirectedPair => g x.1) P) : AEMeasurable g (P.map Prod.fst) := by
  obtain ⟨g', hg', he⟩ := h
  obtain ⟨e, hme⟩ := MeasureTheory.exists_measurableEmbedding_real D
  have hdis : P.fst ⊗ₘ P.condKernel = P := P.disintegrate P.condKernel
  have h1 : ∀ᵐ x ∂P.fst, ∀ᵐ y ∂P.condKernel x, g x = g' (x, y) := by
    refine Measure.ae_ae_of_ae_compProd (p := fun z => g z.1 = g' z) ?_
    rw [hdis]; exact he
  let f := fun x => ∫ y, e (g' (x, y)) ∂P.condKernel x
  have hf : Measurable f :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := P.condKernel)
      (f := fun z : DirectedPair => e (g' z)) (hme.measurable.comp hg').stronglyMeasurable).measurable
  refine ⟨hme.invFun ∘ f, hme.measurable_invFun.comp hf, ?_⟩
  change ∀ᵐ x ∂P.fst, g x = hme.invFun (f x)
  filter_upwards [h1] with x hx
  have h2 : f x = e (g x) := by
    have h3 : (fun y => e (g' (x, y))) =ᵐ[P.condKernel x] fun _ => e (g x) := by
      filter_upwards [hx] with y hy
      rw [hy]
    simp only [f]
    rw [integral_congr_ae h3]
    simp
  rw [h2, hme.leftInverse_invFun]

/-- The conditional law of the second path given the first one, under the conditional laws of the pair
given data of the first path. -/
theorem conditional_of_data {D : Type*} [MeasurableSpace D] (P : Measure DirectedPair)
    [IsProbabilityMeasure P] (R₁ : Curve → Measure Curve → Prop)
    (h : Conditional P Prod.fst Prod.snd R₁) (R : Curve → D) (hR : Measurable R) (T : Set Curve)
    (hT : MeasurableSet T) (K : Kernel D DirectedPair) [IsMarkovKernel K]
    (hK : (((P.restrict {x | x.1 ∈ T}).map fun x => R x.1) ⊗ₘ K) =
      (P.restrict {x | x.1 ∈ T}).map fun x => (R x.1, x)) :
    ∀ᵐ w ∂((P.restrict {x | x.1 ∈ T}).map fun x => R x.1), Conditional (K w) Prod.fst Prod.snd R₁ := by
  obtain ⟨K₁, ⟨-, -, hm, hprob, hrect⟩, hR₁⟩ := h
  set Q := P.restrict {x | x.1 ∈ T} with hQ
  set ν := Q.map fun x => R x.1 with hν
  have hmR : Measurable fun x : DirectedPair => R x.1 := hR.comp measurable_fst
  have hmT : MeasurableSet {x : DirectedPair | x.1 ∈ T} := measurable_fst hT
  -- a Markov version of the conditional law
  obtain ⟨κ, hκ, hκe⟩ : ∃ κ : Kernel Curve Curve, IsMarkovKernel κ ∧
      ∀ᵐ x ∂P.map Prod.fst, K₁ x = κ x := by
    have hmk := hm.measurable_mk
    set f := hm.mk K₁ with hf
    have hfe : K₁ =ᵐ[P.map Prod.fst] f := hm.ae_eq_mk
    have hS : MeasurableSet {x | f x univ = 1} := Measure.measurable_coe MeasurableSet.univ
      |>.comp hmk (measurableSet_singleton 1)
    let c : Curve := Curve.const (pt 0)
    let f' : Curve → Measure Curve := fun x => if f x univ = 1 then f x else Measure.dirac c
    have hf' : Measurable f' := Measurable.ite hS hmk measurable_const
    refine ⟨⟨f', hf'⟩, ⟨fun x => ?_⟩, ?_⟩
    · show IsProbabilityMeasure (f' x)
      by_cases hx : f x univ = 1
      · simp only [f', hx, if_true]; exact ⟨hx⟩
      · simp only [f', hx, if_false]; infer_instance
    · filter_upwards [hfe, hprob] with x h1 h2
      have h3 : f x univ = 1 := by rw [← h1]; exact h2.measure_univ
      show K₁ x = f' x
      simp only [f', h3, if_true]; exact h1
  have hmRx : Measurable fun x : DirectedPair => (R x.1, x) := hmR.prodMk measurable_id
  have down : ∀ N : Set Curve, P.map Prod.fst N = 0 → ∀ᵐ w ∂ν, (K w).map Prod.fst N = 0 := by
    intro N hN
    obtain ⟨M, hNM, hMm, hM0⟩ := exists_measurable_superset_of_null hN
    have h1 : (ν ⊗ₘ K) (univ ×ˢ (Prod.fst ⁻¹' M)) = 0 := by
      rw [hK, Measure.map_apply hmRx
        (MeasurableSet.univ.prod (measurable_fst hMm))]
      refine le_antisymm ?_ bot_le
      refine (Measure.restrict_apply_le _ _).trans ?_
      have e : (fun x : DirectedPair => (R x.1, x)) ⁻¹' (univ ×ˢ (Prod.fst ⁻¹' M)) = Prod.fst ⁻¹' M := by
        ext x; simp
      rw [e, ← Measure.map_apply measurable_fst hMm, hM0]
    rw [Measure.compProd_apply_prod MeasurableSet.univ (measurable_fst hMm), Measure.restrict_univ,
      lintegral_eq_zero_iff (K.measurable_coe (measurable_fst hMm))] at h1
    filter_upwards [h1] with w hw
    refine measure_mono_null hNM ?_
    rw [Measure.map_apply measurable_fst hMm]
    exact hw
  have downp : ∀ q : Curve → Prop, (∀ᵐ x ∂P.map Prod.fst, q x) →
      ∀ᵐ w ∂ν, ∀ᵐ x ∂(K w).map Prod.fst, q x := fun q hq => down _ hq
  have hrec : ∀ A B : Set Curve, MeasurableSet A → MeasurableSet B →
      ∀ᵐ w ∂ν, K w (A ×ˢ B) = ∫⁻ x in Prod.fst ⁻¹' A, κ x.1 B ∂K w := by
    intro A B hA hB
    have hkB : Measurable fun x : DirectedPair => κ x.1 B := (κ.measurable_coe hB).comp measurable_fst
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (K.measurable_coe (hA.prod hB)) ?_ ?_
    · have h0 := (hkB.indicator (measurable_fst hA)).lintegral_kernel (κ := K)
      simpa only [lintegral_indicator (measurable_fst hA)] using h0
    intro s hs _
    have hsT : MeasurableSet (T ∩ R ⁻¹' s ∩ A) := (hT.inter (hR hs)).inter hA
    have lhs : ∫⁻ w in s, K w (A ×ˢ B) ∂ν = P {x | x.1 ∈ T ∩ R ⁻¹' s ∩ A ∧ x.2 ∈ B} := by
      rw [← Measure.compProd_apply_prod hs (hA.prod hB), hK,
        Measure.map_apply hmRx (hs.prod (hA.prod hB)), hQ,
        Measure.restrict_apply' hmT]
      congr 1
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_setOf_eq]
      tauto
    have rhs : ∫⁻ w in s, ∫⁻ x in Prod.fst ⁻¹' A, κ x.1 B ∂K w ∂ν =
        ∫⁻ x in Prod.fst ⁻¹' (T ∩ R ⁻¹' s ∩ A), κ x.1 B ∂P := by
      have h1 := Measure.setLIntegral_compProd (μ := ν) (κ := K)
        (f := fun z : D × DirectedPair => κ z.2.1 B) (hkB.comp measurable_snd) hs (measurable_fst hA)
      rw [← h1, hK, setLIntegral_map (hs.prod (measurable_fst hA)) (by exact hkB.comp measurable_snd)
        hmRx, hQ, Measure.restrict_restrict (hmRx
        (hs.prod (measurable_fst hA)))]
      have e : ((fun x : DirectedPair => (R x.1, x)) ⁻¹' (s ×ˢ (Prod.fst ⁻¹' A))) ∩ {x | x.1 ∈ T} =
          Prod.fst ⁻¹' (T ∩ R ⁻¹' s ∩ A) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_setOf_eq]
        tauto
      rw [e]
    have lintegral_fix : ∫⁻ x in Prod.fst ⁻¹' (T ∩ R ⁻¹' s ∩ A), κ x.1 B ∂P =
        ∫⁻ x in Prod.fst ⁻¹' (T ∩ R ⁻¹' s ∩ A), K₁ x.1 B ∂P := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hκe] with x hx
      rw [hx]
    rw [lhs, rhs, lintegral_fix]
    exact hrect _ B hsT hB
  -- all rectangles at once
  have hall : ∀ᵐ w ∂ν, K w = (K w).map Prod.fst ⊗ₘ κ := by
    have : SecondCountableTopology Curve := UniformSpace.secondCountable_of_separable Curve
    obtain ⟨C, hCc, -, hCg⟩ := TopologicalSpace.exists_countable_basis Curve
    set G := generatePiSystem C with hG
    have hGc : G.Countable := by
      have e : G ⊆ (fun F : Finset (Set Curve) => ⋂₀ (F : Set (Set Curve))) '' {F | ↑F ⊆ C} := by
        intro t ht
        induction ht with
        | base h => exact ⟨{_}, by simpa using h, by simp⟩
        | inter _ _ _ i1 i2 =>
          obtain ⟨F1, h1, rfl⟩ := i1
          obtain ⟨F2, h2, rfl⟩ := i2
          refine ⟨F1 ∪ F2, ?_, ?_⟩
          · simp only [mem_setOf_eq, Finset.coe_union, union_subset_iff]; exact ⟨h1, h2⟩
          · simp only [Finset.coe_union, sInter_union]
      refine Countable.mono e (Countable.image ?_ _)
      haveI := hCc.to_subtype
      have h1 : {F : Finset (Set Curve) | ↑F ⊆ C} ⊆
          range (fun F : Finset C => F.map (Function.Embedding.subtype _)) := by
        intro F hF
        refine ⟨F.subtype (· ∈ C), ?_⟩
        exact Finset.subtype_map_of_mem hF
      exact (countable_range _).mono h1
    set G' := insert univ G with hG'
    have hGm : ∀ t ∈ G', MeasurableSet t := by
      intro t ht
      rcases ht with rfl | ht
      · exact MeasurableSet.univ
      exact MeasurableSpace.generateFrom_le (fun u hu => (hCg.isOpen hu).measurableSet) _
        (generateFrom_measurableSet_of_generatePiSystem t ht)
    have hGpi : IsPiSystem G' := (isPiSystem_generatePiSystem C).insert_univ
    have hGgen : (borel Curve) = MeasurableSpace.generateFrom G' := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun t ht => ?_)
      · rw [hCg.borel_eq_generateFrom]
        exact MeasurableSpace.generateFrom_mono fun t ht => Or.inr (subset_generatePiSystem_self C ht)
      · have := hGm t ht
        rwa [BorelSpace.measurable_eq (α := Curve)] at this
    have h1 : ∀ᵐ w ∂ν, ∀ A ∈ G', ∀ B ∈ G', K w (A ×ˢ B) = ∫⁻ x in Prod.fst ⁻¹' A, κ x.1 B ∂K w :=
      (ae_ball_iff (hGc.insert _)).2 fun A hA => (ae_ball_iff (hGc.insert _)).2 fun B hB =>
        hrec A B (hGm A hA) (hGm B hB)
    filter_upwards [h1] with w hw
    have hgen : (Prod.instMeasurableSpace : MeasurableSpace DirectedPair) =
        MeasurableSpace.generateFrom (image2 (· ×ˢ ·) G' G') := by
      have h2 : (inferInstance : MeasurableSpace Curve) = MeasurableSpace.generateFrom G' :=
        (BorelSpace.measurable_eq (α := Curve)).trans hGgen
      have hsp : IsCountablySpanning G' := ⟨fun _ => univ, fun _ => mem_insert _ _, iUnion_const univ⟩
      exact (generateFrom_eq_prod h2.symm h2.symm hsp hsp).symm
    refine ext_of_generate_finite _ hgen (hGpi.prod hGpi) ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      rw [hw A hA B hB, Measure.compProd_apply_prod (hGm A hA) (hGm B hB),
        setLIntegral_map (hGm A hA) (κ.measurable_coe (hGm B hB)) measurable_fst]
    · have e : (univ : Set DirectedPair) = univ ×ˢ univ := univ_prod_univ.symm
      haveI : IsProbabilityMeasure ((K w).map Prod.fst) :=
        (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
      rw [measure_univ, measure_univ]
  filter_upwards [hall, downp _ (ae_iff.2 (ae_iff.1 hκe)), downp _ hR₁] with w h1 h2 h3
  refine ⟨K₁, ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
    κ.measurable.aemeasurable.congr (h2.mono fun x h => h.symm), ?_, ?_⟩, h3⟩
  · filter_upwards [h2] with x hx
    rw [hx]; infer_instance
  · intro A B hA hB
    have e : K w {ω | ω.1 ∈ A ∧ ω.2 ∈ B} = ((K w).map Prod.fst ⊗ₘ κ) (A ×ˢ B) := by
      conv_lhs => rw [h1]
      rfl
    rw [e, Measure.compProd_apply_prod hA hB, setLIntegral_map hA (κ.measurable_coe hB) measurable_fst]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with x hx
    rw [hx]

/-- **Support of the second path given the first one, under almost every conditional law given data of
the first path.** -/
theorem support_second (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) {D : Type} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    (R : Curve → D) (T : Set Curve) (hR : AEMeasurable (fun x : DirectedPair => R x.1) P)
    (hT : NullMeasurableSet {x : DirectedPair | x.1 ∈ T} P) (K : Kernel D DirectedPair) [IsMarkovKernel K]
    (hK : (((P.restrict {x | x.1 ∈ T}).map fun x => R x.1) ⊗ₘ K) =
      (P.restrict {x | x.1 ∈ T}).map fun x => (R x.1, x)) :
    ∀ᵐ w ∂((P.restrict {x | x.1 ∈ T}).map fun x => R x.1),
      Conditional (K w) Prod.fst Prod.snd
        (fun X M => ∀ Y, orderedLifts (heldLift X) (relativeLift (heldLift X) Y) (X, Y) → supportAt M Y) := by
  haveI := hP.1
  -- measurable versions of the data
  obtain ⟨R', hR', hRe⟩ := aemeasurable_fst P R hR
  have hTa : AEMeasurable (fun x : DirectedPair => decide (x.1 ∈ T)) P := by
    have h1 : NullMeasurable (fun x : DirectedPair => decide (x.1 ∈ T)) P := by
      intro s _
      have e : (fun x : DirectedPair => decide (x.1 ∈ T)) ⁻¹' s =
          (if true ∈ s then {x | x.1 ∈ T} else ∅) ∪ (if false ∈ s then {x | x.1 ∈ T}ᶜ else ∅) := by
        ext x
        by_cases hx : x.1 ∈ T <;> by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;> simp [hx, h1, h2]
      rw [e]
      refine NullMeasurableSet.union ?_ ?_
      · split_ifs; exacts [hT, nullMeasurableSet_empty]
      · split_ifs; exacts [hT.compl, nullMeasurableSet_empty]
    exact h1.aemeasurable
  obtain ⟨t, ht, hte⟩ := aemeasurable_fst P (fun c => decide (c ∈ T)) hTa
  have hTe : ∀ᵐ x ∂P, x.1 ∈ T ↔ t x.1 = true := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hte] with x hx
    rw [← hx, decide_eq_true_iff]
  set T' := {c | t c = true} with hT'
  have hT'm : MeasurableSet T' := ht (measurableSet_singleton true)
  have hQ : P.restrict {x | x.1 ∈ T} = P.restrict {x | x.1 ∈ T'} :=
    Measure.restrict_congr_set (hTe.mono fun x h => propext h)
  have hRQ : ∀ᵐ x ∂P.restrict {x | x.1 ∈ T'}, R x.1 = R' x.1 :=
    ae_restrict_of_ae (ae_of_ae_map measurable_fst.aemeasurable hRe)
  have h1 : (P.restrict {x | x.1 ∈ T}).map (fun x => R x.1) =
      (P.restrict {x | x.1 ∈ T'}).map fun x => R' x.1 := by
    rw [hQ]; exact Measure.map_congr hRQ
  have h2 : (P.restrict {x | x.1 ∈ T}).map (fun x => (R x.1, x)) =
      (P.restrict {x | x.1 ∈ T'}).map fun x => (R' x.1, x) := by
    rw [hQ]; exact Measure.map_congr (hRQ.mono fun x h => by simp only [h])
  rw [h1, h2] at hK
  rw [h1]
  refine conditional_of_data P _ ?_ R' hR' T' hT'm K hK
  obtain ⟨K₁, hg, hae⟩ := hP.2.2.1
  exact ⟨K₁, hg, hae.mono fun X hX Y hY => support_of_components p hp X (K₁ X) hX Y hY⟩

end IGBlueprint.Lib.N77_5Second
