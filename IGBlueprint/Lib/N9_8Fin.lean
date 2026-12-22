import IGBlueprint.Lib.N9_5Fin
import IGBlueprint.Lib.N9_8U
import IGBlueprint.Lib.N6_3FinBox

/-!
# Node 9.8: a critical source detecting the centering term

`IGBlueprint.Lib.N9_8Fin.n9_8` has exactly the type of the frozen `IGBlueprint.n9_8`.

The density identity is node 9.5 (`N9_5Fin.n9_5`); `N9_8.part1` and `N9_8.part2'` do the rest once
the two strip sides are disjoint almost surely (`Fine.spec`) and the assignment event is null
measurable (`null_assigned`). For the latter let `K` be the support of a source. Almost surely `K`
lies in the side `s` iff the chord misses `K` and the jointly measurable version `E` of the field
difference equals `2 s λ'` on a countable dense subset of `K`: a point of `K` off the trace has a
ball off the trace, and the side is a component of the complement of the trace.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N9_5Fin

variable {k a b : ℝ}

/-- The downward shifted law is absolutely continuous with respect to the chordal law. -/
theorem down_ac (hk : flowing k) (ha : lp k ≤ a) (hb : lp k ≤ b) (f : Test Vstrip) :
    shiftedDown k a b f ≪ chordal k (wd k a b) := by
  have hw₂ := N5_2.ready_of_legal (wd_legal hk hb ha)
  obtain ⟨hG₂, hg₂⟩ := N15_6.fieldGraph_graphPath hk.1 hw₂.1
  have hce := N17_2Rev.measurable_changeEnds
  set P₂ : Fld Vstrip → Curve := fun S => changeEnds (graphPath k (wd k b a) (dnF k S)) with hP₂
  have hP₂m : Measurable P₂ := hce.comp (hG₂.comp (meas_dn k))
  set ρ₂ := gffLaw Vstrip (fun z => -verticalMean a b z) with hρ₂
  have hv := cont_vert a b
  have hUac : ρ₂.map (· + greenPotential f) ≪ ρ₂ := by
    have e := N9_5.cm_green_strip (fun z => -verticalMean a b z) hv.neg f (green_spec f)
    have e' : ρ₂.map (· + greenPotential f) = _ := e
    rw [e']
    exact withDensity_absolutelyContinuous _ _
  have hDn : shiftedDown k a b f = (ρ₂.map (· + greenPotential f)).map P₂ :=
    (Measure.map_map hP₂m (N9_5.measurable_add_fld _)).symm
  have hlaw : ρ₂.map P₂ = chordal k (wd k a b) := by
    have e1 : ρ₂.map P₂ = ((ρ₂.map (dnF k)).map (graphPath k (wd k b a))).map changeEnds := by
      refine Eq.trans ?_ (congrArg (Measure.map changeEnds) (Measure.map_map hG₂ (meas_dn k)).symm)
      exact (Measure.map_map hce (hG₂.comp (meas_dn k))).symm
    have e2 : (ρ₂.map (dnF k)).map (graphPath k (wd k b a)) = chordal k (wd k b a) := by
      rw [dn_law hk.1 a b, ← N37_3.paired_snd hk.1 hw₂.1, ← N4_5ZT.paired_fst hk.1 hw₂.1]
      exact (Measure.map_map hG₂ measurable_snd).trans (Measure.map_congr hg₂)
    rw [e1, e2, chord_flip hk hb ha]
  rw [hDn, ← hlaw]
  exact hUac.map hP₂m

/-- A preconnected set off the trace that meets an incident domain lies in it. -/
theorem sub_dom {c : Curve} {x : ℝ} {p : Pocket} (hp : N9_8.ispec c x p) {S : Set ℂ}
    (hS : IsPreconnected S) (hsub : S ⊆ IGBlueprint.H \ c.finiteTrace) {u : ℂ} (hu : u ∈ S)
    (hup : u ∈ points p.dom) : S ⊆ points p.dom := by
  obtain ⟨z0, -, hz0⟩ := hp.1.2.2.2.1
  have h1 := hS.subset_connectedComponentIn hu hsub
  rw [hz0] at hup ⊢
  rwa [connectedComponentIn_eq hup]

theorem cont_toH : Continuous stripToH := by unfold stripToH; fun_prop

/-- A side contains the points off the trace that are limits of points of the side. -/
theorem side_closed {c : Curve} (hc : Fine c) (s : Side) {z : ℂ} (hz : z ∈ points Vstrip)
    (hzt : stripToH z ∉ c.finiteTrace) (hcl : z ∈ closure (N9_8.sSide c s)) :
    z ∈ N9_8.sSide c s := by
  have hO : IsOpen (points Vstrip ∩ stripToH ⁻¹' c.finiteTraceᶜ) :=
    Vstrip.isOpen.inter ((N9_8.isClosed_finiteTrace c).isOpen_compl.preimage cont_toH)
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.1 hO z ⟨hz, hzt⟩
  obtain ⟨u, hu, huz⟩ := Metric.mem_closure_iff.1 hcl r hr0
  have hub : u ∈ Metric.ball z r := by rw [Metric.mem_ball, dist_comm]; exact huz
  have h := sub_dom (hc.spec s)
    ((convex_ball z r).isPreconnected.image stripToH cont_toH.continuousOn)
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨toH_mem (hr hw).1, (hr hw).2⟩)
    (mem_image_of_mem _ hub) hu.2
  exact ⟨hz, h (mem_image_of_mem _ (Metric.mem_ball_self hr0))⟩

theorem disj_sides {c : Curve} (hc : Fine c) :
    Disjoint (N9_8.sSide c .left) (N9_8.sSide c .right) :=
  N9_8.disjoint_sSide ⟨_, hc.spec .left⟩ ⟨_, hc.spec .right⟩

/-- At the critical data the value of the difference determines the side. -/
theorem mem_side_iff (hk : flowing k) {c : Curve} (hc : Fine c) (s : Side) (z : ℂ) :
    z ∈ N9_8.sSide c s ↔ N9_8.fd k (lp k) (lp k) c z = 2 * s.sign * lp k := by
  refine ⟨N9_8.fd_of_mem (disj_sides hc) s, fun h => ?_⟩
  have hl := N9_8.lp_pos hk
  rw [N9_8.fd_crit] at h
  by_cases h1 : z ∈ N9_8.sSide c .left
  · cases s
    · exact h1
    · simp only [h1, ite_true, Side.sign] at h; linarith
  · by_cases h2 : z ∈ N9_8.sSide c .right
    · cases s
      · simp only [h1, h2, ite_true, ite_false, Side.sign] at h; linarith
      · exact h2
    · simp only [h1, h2, ite_false] at h
      cases s <;> simp only [Side.sign] at h <;> linarith

/-- The assignment events are null measurable for the chordal law. -/
theorem null_assigned (hk : flowing k) {n : ℕ} (f : Fin n → Test Vstrip) (s : Fin n → Side) :
    NullMeasurableSet (N9_8.asg f s) (chordal k (wd k (lp k) (lp k))) := by
  obtain ⟨E, hEm, -, hEf, -, -⟩ := coupling hk le_rfl le_rfl
  have hD : ∀ i, ∃ D : Set ℂ, D.Countable ∧ D ⊆ tsupport (f i) ∧ tsupport (f i) ⊆ closure D :=
    fun i => TopologicalSpace.exists_countable_dense_subset (tsupport (f i))
  choose D hDc hDs hDd using hD
  let K : Fin n → Set Sph := fun i => pt '' (stripToH '' tsupport (f i))
  have hK : ∀ i, IsCompact (K i) := fun i =>
    (((f i).hasCompactSupport.isCompact.image cont_toH).image OnePoint.continuous_coe)
  have hB : MeasurableSet {c : Curve | ∀ i, Disjoint c.trace (K i) ∧
      ∀ z ∈ D i, E c (stripToH z) = 2 * (s i).sign * lp k} := by
    simp only [ofPred_forall, ofPred_and]
    refine MeasurableSet.iInter fun i => (N4_1.measurableSet_disjoint_trace (hK i)).inter ?_
    refine MeasurableSet.biInter (hDc i) fun z _ => ?_
    exact (hEm.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton _)
  refine hB.nullMeasurableSet.congr ?_
  filter_upwards [ae_fine hk le_rfl le_rfl, hEf] with c hc hE
  refine propext ?_
  show (∀ i, Disjoint c.trace (K i) ∧ ∀ z ∈ D i, E c (stripToH z) = 2 * (s i).sign * lp k) ↔
    ∀ i, tsupport (f i) ⊆ N9_8.sSide c (s i)
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2⟩ z hz
    have hoff : ∀ w ∈ tsupport (f i), stripToH w ∉ c.finiteTrace := fun w hw ht =>
      disjoint_left.1 h1 ht (mem_image_of_mem _ (mem_image_of_mem _ hw))
    refine side_closed hc (s i) ((f i).tsupport_subset hz) (hoff z hz)
      (closure_mono (fun w hw => ?_) (hDd i hz))
    have hw' := hDs i hw
    rw [mem_side_iff hk hc]
    exact (hE w ((f i).tsupport_subset hw') (hoff w hw')).symm.trans (h2 w hw)
  · intro h
    have hoff : ∀ w ∈ tsupport (f i), stripToH w ∉ c.finiteTrace := fun w hw =>
      (N9_8.dom_subset (hc.spec (s i)).1 (h hw).2).2
    refine ⟨disjoint_left.2 ?_, fun z hz => ?_⟩
    · rintro _ ht ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact hoff w hw ht
    · have hz' := hDs i hz
      exact (hE z ((f i).tsupport_subset hz') (hoff z hz')).trans
        ((mem_side_iff hk hc (s i) z).1 (h hz'))

/-- **9.8. A critical source detecting the centering term.** -/
theorem n9_8 (k : ℝ) (hk : flowing k) :
    let a := lp k
    (∃ f : Test Vstrip, f ≠ 0 ∧ (∀ z, 0 ≤ f z) ∧
      tsupport f ⊆ {z | 0 < z.re ∧ z.re < 1/2} ∧
      shiftedUp k a a f ≠ weight (shiftedDown k a a f)
        (fun c => Real.exp (against (fieldDifference k a a c) f))) ∧
    ∀ (n : ℕ) (f : Fin n → Test Vstrip) (s : Fin n → Side),
      sameConditional (shiftedUp k a a (∑ i, f i)) (shiftedDown k a a (∑ i, f i)) (assigned f s) := by
  intro a
  refine ⟨N9_8.part1 hk (shiftedUp k a a) (shiftedDown k a a)
    fun f => N9_5Fin.n9_5 k a a hk le_rfl le_rfl f, fun n f s => ?_⟩
  have hac := down_ac hk (le_refl (lp k)) (le_refl (lp k)) (∑ i, f i)
  exact N9_8.part2' hk f s (N9_5Fin.n9_5 k a a hk le_rfl le_rfl (∑ i, f i)).2.2
    ((null_assigned hk f s).mono_ac hac)
    (hac.ae_le ((ae_fine hk le_rfl le_rfl).mono fun _ hc => disj_sides hc))

end IGBlueprint.Lib.N9_8Fin
