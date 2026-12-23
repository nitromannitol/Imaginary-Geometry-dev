import IGBlueprint.Lib.S2_N11_4Frames
import IGBlueprint.Lib.S2_N11_4ArrStage
import IGBlueprint.Lib.S2_N11_4Stop
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N13_1FinFrame
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N11_3FinStpB

/-! # 11.4, crossing lift: the redrawn chord is an admissible departure

The chord between two usable shields, seen from the lower end, satisfies `DepChord.OK` at the shape
`redraw` as soon as the active shields fit their labels, the others run along the wall in the window,
and the region meets the box. The last condition holds unless no chord has a front. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.R11w.Crl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-! ### Curves -/

theorem trace_prefix {a b : Curve} (h : a.Prefix b) : b.trace ⊆ a.trace ∪ (b.after a).trace := by
  have hex : ∃ c : Curve, ∃ t ∈ unitInterval, b.part 0 t = a ∧ b.part t 1 = c := by
    obtain ⟨t, ht, e⟩ := h
    exact ⟨_, t, ht, e, rfl⟩
  obtain ⟨t, ht, e1, e2⟩ := Classical.epsilon_spec hex
  change b.part t 1 = b.after a at e2
  have hc := N11_3Fin.run_cont b
  rintro _ ⟨s, hs, rfl⟩
  rcases le_total s t with h1 | h1
  · left
    rw [← e1]
    exact (N11_3Fin.mem_seg hc N11_3Fin.I0 ht ⟨hs.1, h1⟩).1
  · right
    rw [← e2]
    exact (N11_3Fin.mem_seg hc ht N11_3Fin.I1 ⟨h1, hs.2⟩).1

/-- Two paths with the same visits to `Z` have the same trace in `Z`. -/
theorem trace_visits {Z : Region} {a b : Curve} (h : SameEndVisits Z a b) : b.trace ∩ Z ⊆ a.trace := by
  obtain ⟨x, ⟨t, ht, e⟩, hb, -, h2⟩ := h
  rintro p ⟨hp, hZ⟩
  rcases trace_prefix hb hp with h3 | h3
  · rw [← e, show a.part 0 t = N11_3Fin.seg a.run 0 t from rfl,
      N11_3Fin.seg_trace (N11_3Fin.run_cont a) N11_3Fin.I0 ht, uIcc_of_le ht.1] at h3
    obtain ⟨s, hs, rfl⟩ := h3
    exact ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, rfl⟩
  · exact absurd hZ (disjoint_left.1 h2 h3)

theorem near_mono' (e : End) {a b : ℝ} (h : a ≤ b) : e.near b ⊆ e.near a := by
  rintro z (hz | hz)
  · exact Or.inl hz
  · exact Or.inr ⟨hz.1, hz.2.trans_le (neg_le_neg h)⟩

/-! ### The word with one mark on each side -/

theorem adjacent_cum (a b : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (Word.adjacent a b).cum s r = s.select a b := by
  have h0 : ∀ i : Fin ((Word.adjacent a b).atSide s).length, ((Word.adjacent a b).atSide s).get i =
      (0, s.select a b) := by
    intro i
    cases s <;> exact List.mem_singleton.1 (List.get_mem _ i)
  have len : ((Word.adjacent a b).atSide s).length = 1 := by cases s <;> rfl
  unfold Word.cum
  dsimp only
  simp only [h0, abs_zero, ite_eq_left hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, len, one_smul]

/-- The chord between two shields. -/
def between (a b : ℝ) (S : Shields) : ChordData := ⟨.adjacent a b, betweenChart S.1 S.2⟩

theorem between_region {a b : ℝ} {S : Shields} (hS : usable S) :
    IsComp (half \ ⋃ t : Side, (t.select S.1 S.2).trace) (between a b S).region := by
  have B := N13_1Fin.btw_of_usable hS
  obtain ⟨hL, hR, -, -, -⟩ := hS
  set f := betweenChart S.1 S.2 with hf
  have hreg : IsRegion (f '' half) := (B.emb.strip B.zero).1.1.1.2.1
  have h0 : pt 0 ∉ half := N15_1.pt_notMem_half (z := 0) rfl
  have hends : ∀ t : Side, (t.select S.1 S.2).start = pt 0 ∧ (t.select S.1 S.2).finish = pole := by
    intro t; cases t
    exacts [⟨hL.1, hL.2.1⟩, ⟨hR.1, hR.2.1⟩]
  have hbk : ∀ t : Side, bank f t = (t.select S.1 S.2).openTrace := by
    intro t; cases t
    exacts [B.left, B.right]
  have e : half \ ⋃ t : Side, (t.select S.1 S.2).trace = (halfᶜ ∪ ⋃ t : Side, (t.select S.1 S.2).trace)ᶜ := by
    rw [compl_union, compl_compl]; rfl
  rw [e]
  refine N77_3Fin.isComp_of_frontier hreg.1 hreg.2 ?_ ?_
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ (h | h)
    · exact h (B.emb.up hz)
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h
      rcases N9_3Fin.trace_split _ ht with h1 | h1 | h1
      · rw [← hbk t] at h1
        obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := h1
        have := B.emb.inj (N7_3Fin.realPt_mem x) (subset_closure hz) hy
        rw [← this] at hz
        exact N15_1.pt_notMem_half (z := (x : ℂ)) (Complex.ofReal_im x) hz
      · rw [(hends t).1] at h1
        exact h0 (h1 ▸ B.emb.up hz)
      · rw [(hends t).2] at h1
        exact N15_1.pole_notMem_half (h1 ▸ B.emb.up hz)
  · have hcl : closure (f '' half) ⊆ f '' closure half := closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn B.emb.cont).isClosed
    have hray : ∀ t : Side, ∀ q ∈ t.physicalRay, f q ∈ (halfᶜ ∪ ⋃ t : Side, (t.select S.1 S.2).trace) := by
      intro t q hq
      refine Or.inr (mem_iUnion.2 ⟨t, ?_⟩)
      have : f q ∈ (t.select S.1 S.2).openTrace := hbk t ▸ mem_image_of_mem f hq
      obtain ⟨s, hs, h⟩ := this
      exact ⟨s, ⟨hs.1.le, hs.2.le⟩, h⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hcl hp
    rcases N7_3.closure_half_cases .left hq with h | h | ⟨z, hz, h⟩ | h | h
    · right; left
      rw [h, B.emb.inf]
      exact N15_1.pole_notMem_half
    · right; left
      rw [h, B.zero]
      exact h0
    · left
      exact ⟨q, h ▸ ⟨z, hz, rfl⟩, rfl⟩
    · exact Or.inr (hray _ q h)
    · exact Or.inr (hray _ q h)

/-- Two shields which fit the labels of the junction, the inactive one along the wall, are its flanks. -/
theorem flanks_of_fit {J : Junction} (hJ : J.OK) {S : Shields} (hS : usable S) {D : ℝ}
    (hact : ∀ t : Side, J.e.wallValue (J.p.wall t) ≠ 0 →
      (J.A.edge J.h t).fits J.e (J.deep D) false (t.select S.1 S.2))
    (hin : ∀ t : Side, J.e.wallValue (J.p.wall t) = 0 →
      (t.select S.1 S.2).trace ∩ J.e.near (D + J.a * J.L - 20 * J.L) ⊆ closure t.physicalRay) :
    ∀ t : Side, J.flankOK (J.flank .redraw t) t D (D + J.a * J.L) (t.select S.1 S.2) := by
  intro t
  show J.flankOK (if J.e.wallValue (J.p.wall t) ≠ 0 then some (J.edgePiece t) else none) t D _ _
  split_ifs with h
  · have hU : Uses (J.A.edge J.h t) J.e (zoomEnd J.e (J.deep D) (t.select S.1 S.2)) := by
      refine ⟨half_zoom ?_ _ _, simple_zoom ?_ ?_ _ _, hact t h⟩ <;> cases t
      exacts [hS.1, hS.2.1, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1]
    exact ⟨hU, hJ.central.edgeArc J.h t h _ hU⟩
  · exact hin t (not_not.1 h)

/-- **The redrawn chord is an admissible departure** at the lower end. -/
theorem between_ok {J : Junction} (hbot : J.e = .bottom) {S : Shields} (hS : usable S)
    {a b : ℝ} (hgood : (between a b S).good) {D : ℝ}
    (hflank : ∀ t : Side, J.flankOK (J.flank .redraw t) t D (D + J.a * J.L) (t.select S.1 S.2))
    (hmeets : ((zoomData J.e (D + J.a * J.L) (between a b S)).region ∩ (J.box .redraw).F.box.area).Nonempty) :
    DepChord.OK J .redraw ⟨D, between a b S, fun t => t.select S.1 S.2⟩ (fun s => s.select a b) 1
      (|a| + |b|) := by
  have B := N13_1Fin.btw_of_usable hS
  have turn : J.e.turn = id := by rw [hbot]; rfl
  refine
    { good := zoom_good hgood _ _
      bounded := ?_
      launch := ?_
      goal := ?_
      flanks := hflank
      region := between_region hS
      banks := ?_
      meets := hmeets
      readings := ?_
      clean := ?_ }
  · intro s
    refine ⟨by cases s <;> exact le_rfl, fun r hr => ?_⟩
    show |(Word.adjacent a b).cum s r| ≤ _
    rw [adjacent_cum a b s hr]
    cases s
    · exact le_add_of_nonneg_right (abs_nonneg b)
    · exact le_add_of_nonneg_left (abs_nonneg a)
  · rw [turn]
    show dilation _ (betweenChart S.1 S.2 (pt 0)) = pt 0
    rw [B.zero]
    show pt (_ * 0) = pt 0
    rw [mul_zero]
  · rw [turn]
    show dilation _ (betweenChart S.1 S.2 pole) = pole
    rw [B.emb.inf]
    rfl
  · intro s
    have e : departSide J.e s = s := by rw [hbot]; rfl
    show bank (betweenChart S.1 S.2) s ⊆ ((departSide J.e s).select S.1 S.2).trace
    rw [e]
    have h : bank (betweenChart S.1 S.2) s = (s.select S.1 S.2).openTrace := by
      cases s
      exacts [B.left, B.right]
    rw [h]
    exact image_mono Ioo_subset_Icc_self
  · intro s u _ _
    exact adjacent_cum a b s (abs_nonneg u)
  · intro u hu h0
    exfalso
    apply h0
    change u ∈ InteractingSLE.forceJumpSet (Word.adjacent a b).xL (Word.adjacent a b).xR at hu
    unfold InteractingSLE.forceJumpSet at hu
    rcases hu with hu | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact hu
    · rw [← hi]
      exact congrArg Prod.fst (List.mem_singleton.1 (List.get_mem _ i))
    · rw [← hi]
      exact congrArg Prod.fst (List.mem_singleton.1 (List.get_mem _ i))

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] IGBlueprint.curveTopology in
theorem meas_inside {V : Set Sph} (hV : IsClosed V) : MeasurableSet {c : Curve | c.trace ⊆ V} :=
  (N17_2Chart.isClosed_traceIn hV).measurableSet
end

/-- A chord law which charges the fronts of the box has a region which meets the box. -/
theorem meets_of_front {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) {F : BoxData}
    (hI : Inner F) {N : ℕ} {H : ℝ} (hF : N11_4R.boxValid F N H) (h : d.law k F.startEvent ≠ 0) :
    (d.region ∩ F.box.area).Nonempty := by
  have hm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hd.2.1.2 (N11_3Fin.ae_trace_half hk hd.1)
  have hcl : ∀ᵐ c ∂d.law k, c.trace ⊆ closure d.region := by
    have hT := meas_inside (isClosed_closure (s := d.region))
    show ∀ᵐ c ∂(chordal k d.w).map (fun c => c.map d.f), _
    rw [ae_map_iff hm hT]
    filter_upwards [N11_3Fin.ae_trace_half hk hd.1] with c hc
    rw [(N7_3Fin.map_facts hc hd.2.1.2).2.2]
    exact (image_mono hc).trans hd.2.1.2.image_closure
  obtain ⟨c, hc, hs⟩ : ∃ c ∈ F.startEvent, c.trace ⊆ closure d.region := by
    by_contra hn
    push Not at hn
    exact h (measure_mono_null (fun c hc => hn c hc) hcl)
  have hK : F.box.crossing (F.box.toW c) ∈ F.K := hc.2.2.1
  refine meets_of_mem hI hF hK (hs ?_)
  rw [N11_3Fin.crossing_toW hF.1]
  exact crossing_trace_sub F.box c ⟨1, unitInterval.one_mem, rfl⟩

end IGBlueprint.R11w.Crl

#print axioms IGBlueprint.R11w.Crl.flanks_of_fit
#print axioms IGBlueprint.R11w.Crl.between_ok
#print axioms IGBlueprint.R11w.Crl.meets_of_front
