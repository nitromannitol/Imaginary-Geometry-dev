import IGBlueprint.Lib.N10_9MsFinB
import IGBlueprint.StripChain

/-!
# Node 10.9: the hidden event of a strip chain is null measurable

`end_null`: the event of a simple end of a side run with random data. `exists_uM`: the wall seen from the side
disk is a Borel function of the middle path. `dat_of`: one row of a strip chain. `hidden_null`, `visible_aem`:
the step S2 of node 10.9.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (wallChart measurable_wallChart fillChart BankMap)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-! ### The simple end -/

section End

variable {Ω 𝒴 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒴] {P : Measure Ω} [IsFiniteMeasure P]
  {k : ℝ} {s : Side} {Y : Ω → 𝒴} {u : Wall} {M : Ω → Curve} {H : Ω → HField}

/-- The events of one piece and the two walks. -/
theorem pce_null (D : Dat P k s Y u M H) (i : Leg) {Q : Set (Curve × WalkPair)} (hQ : MeasurableSet Q) :
    NullMeasurableSet {ω | (rn k s u M ω).used (H ω) i ∧
      ((rn k s u M ω).piece (H ω) i, (rn k s u M ω).all (H ω)) ∈ Q} P := by
  obtain ⟨G, hG, h⟩ := piece_meas D i
  refine ((used_null D i).inter ((hG.prodMk (all_meas D)).nullMeasurableSet_preimage hQ)).congr ?_
  filter_upwards [h] with ω hω
  refine propext (and_congr_right fun hu => ?_)
  show (G ω, _) ∈ Q ↔ _
  rw [hω hu]

variable (e : End) (d : ℝ)

theorem measurableSet_dis : MeasurableSet {c : Curve | Disjoint c.trace (e.near d)} := by
  have h := N17_2Chart.isClosed_traceIn (isOpen_near e d).isClosed_compl
  convert h.measurableSet using 1
  ext c
  exact subset_compl_iff_disjoint_right.symm

theorem measurableSet_same : MeasurableSet {z : Curve × Curve | z.1.trace ∩ e.near d = z.2.trace ∩ e.near d} := by
  have h1 := measurableSet_over (isOpen_near e d) isClosed_empty
  convert h1.inter (measurable_swap h1) using 1
  ext z
  show _ ↔ (z.1.trace ∩ e.near d ⊆ z.2.trace ∪ ∅ ∧ z.2.trace ∩ e.near d ⊆ z.1.trace ∪ ∅)
  rw [union_empty, union_empty]
  exact ⟨fun h => ⟨h ▸ inter_subset_left, h ▸ inter_subset_left⟩,
    fun h => Subset.antisymm (subset_inter h.1 inter_subset_right) (subset_inter h.2 inter_subset_right)⟩

theorem measurableSet_ray (s : Side) :
    MeasurableSet {c : Curve | c.trace ∩ e.near d = closure s.physicalRay ∩ e.near d} := by
  have h1 := N17_2Chart.isClosed_traceIn ((isOpen_near e d).isClosed_compl.union (isClosed_closure (s := s.physicalRay)))
  convert h1.measurableSet.inter (measurableSet_covers (closure s.physicalRay ∩ e.near d)) using 1
  ext c
  constructor
  · refine fun h => ⟨fun z hz => ?_, h ▸ inter_subset_left⟩
    by_cases h2 : z ∈ e.near d
    · exact Or.inr (h.subset ⟨hz, h2⟩).1
    · exact Or.inl h2
  · rintro ⟨h2, h3⟩
    refine Subset.antisymm (fun z hz => ⟨(h2 hz.1).resolve_left fun h => h hz.2, hz.2⟩) fun z hz => ⟨h3 hz, hz.2⟩

/-- The conditions of `single` on the piece and the walks. -/
def Sg (s : Side) : Set (Curve × WalkPair) := {z | (shield z.2).trace ∩ e.near d = z.1.trace ∩ e.near d ∧
  e.near d ∩ (z.2.1.trace ∪ z.2.2.trace) ⊆ z.1.trace ∪ closure s.physicalRay}

theorem measurableSet_sg (s : Side) : MeasurableSet (Sg e d s) := by
  have m1 : Measurable fun z : Curve × WalkPair => z.1 := measurable_fst
  have m2 : Measurable fun z : Curve × WalkPair => z.2 := measurable_snd
  have h1 := ((N8_1Fin.measurable_shield.comp m2).prodMk m1) (measurableSet_same e d)
  have h2 := measurableSet_over (isOpen_near e d) (isClosed_closure (s := s.physicalRay))
  have h3 := ((measurable_fst.comp m2).prodMk m1) h2
  have h4 := ((measurable_snd.comp m2).prodMk m1) h2
  convert h1.inter (h3.inter h4) using 1
  ext z
  refine and_congr_right fun _ => ⟨fun h => ⟨fun q hq => h ⟨hq.2, Or.inl hq.1⟩, fun q hq => h ⟨hq.2, Or.inr hq.1⟩⟩, ?_⟩
  rintro ⟨h5, h6⟩ q ⟨hq, hq' | hq'⟩
  · exact h5 ⟨hq', hq⟩
  · exact h6 ⟨hq', hq⟩

/-- A stochastic piece that meets the end. -/
theorem meet_null (D : Dat P k s Y u M H) (j : Leg) : NullMeasurableSet {ω | (rn k s u M ω).stochastic (H ω) j →
    Disjoint ((rn k s u M ω).piece (H ω) j).trace (e.near d)} P := by
  have h1 := pce_null D j (measurable_fst (measurableSet_dis e d))
  convert (stoch_null D j).compl.union h1 using 1
  ext ω
  constructor
  · intro h
    by_cases hs : (rn k s u M ω).stochastic (H ω) j
    · exact Or.inr ⟨hs.1, h hs⟩
    · exact Or.inl hs
  · rintro (h | h) hs
    · exact absurd hs h
    · exact h.2

/-- **The event of a simple end is null measurable.** -/
theorem end_null (D : Dat P k s Y u M H) : NullMeasurableSet {ω | (rn k s u M ω).simpleEnd e d (H ω)} P := by
  have h1 : NullMeasurableSet {ω | (rn k s u M ω).noTransitions e d (H ω)} P := by
    have e1 : {ω | (rn k s u M ω).noTransitions e d (H ω)} = ⋂ i : Leg, {ω | (rn k s u M ω).used (H ω) i ∧
        ((rn k s u M ω).piece (H ω) i, (rn k s u M ω).all (H ω)) ∈
          {z : Curve × WalkPair | 0 < i.2 ∧ z.1.start ∈ e.near d}}ᶜ := by
      ext ω
      simp only [mem_iInter]
      exact forall_congr' fun i => ⟨fun h h' => h h'.1 h'.2.1 h'.2.2, fun h a b c => h ⟨a, b, c⟩⟩
    rw [e1]
    refine NullMeasurableSet.iInter fun i => (pce_null D i ?_).compl
    exact (MeasurableSet.const _).inter ((N4_3Start.continuous_start.measurable.comp measurable_fst)
      (isOpen_near e d).measurableSet)
  refine h1.inter ?_
  by_cases h0 : e.displacement u = 0
  · have e1 : {ω | if e.displacement (rn k s u M ω).u = 0 then (rn k s u M ω).neutral e d (H ω) else
        ∃ i, (rn k s u M ω).single e d (H ω) i} = {ω | (rn k s u M ω).neutral e d (H ω)} := by
      ext ω
      exact iff_of_eq (ite_eq_left h0)
    show NullMeasurableSet {ω | if e.displacement (rn k s u M ω).u = 0 then _ else _} P
    rw [e1]
    have h2 : NullMeasurableSet (⋂ j : Leg, {ω | (rn k s u M ω).stochastic (H ω) j →
        Disjoint ((rn k s u M ω).piece (H ω) j).trace (e.near d)}) P :=
      NullMeasurableSet.iInter fun j => meet_null e d D j
    have h3 := (all_meas D).nullMeasurableSet_preimage ((measurable_fst (measurableSet_ray e d s)).inter
      (measurable_snd (measurableSet_ray e d s)))
    convert h2.inter h3 using 1
    ext ω
    simp only [mem_inter_iff, mem_iInter]
    rfl
  · have e1 : {ω | if e.displacement (rn k s u M ω).u = 0 then (rn k s u M ω).neutral e d (H ω) else
        ∃ i, (rn k s u M ω).single e d (H ω) i} = ⋃ i : Leg, {ω | (rn k s u M ω).single e d (H ω) i} := by
      ext ω
      rw [mem_iUnion]
      exact iff_of_eq (ite_eq_right h0)
    show NullMeasurableSet {ω | if e.displacement (rn k s u M ω).u = 0 then _ else _} P
    rw [e1]
    refine NullMeasurableSet.iUnion fun i => ?_
    have h2 : NullMeasurableSet (⋂ j : Leg, {ω | j ≠ i → (rn k s u M ω).stochastic (H ω) j →
        Disjoint ((rn k s u M ω).piece (H ω) j).trace (e.near d)}) P := by
      refine NullMeasurableSet.iInter fun j => ?_
      by_cases hj : j = i
      · convert MeasurableSet.univ.nullMeasurableSet using 1
        exact eq_univ_of_forall fun ω h => absurd hj h
      · convert meet_null e d D j using 1
        ext ω
        exact ⟨fun h => h hj, fun h _ => h⟩
    have h3 := pce_null D i (measurableSet_sg e d s)
    convert (stoch_null D i).inter (((MeasurableSet.const (i.away e ↔ 0 < e.displacement u)).nullMeasurableSet (μ := P)).inter
      (h2.inter h3)) using 1
    ext ω
    simp only [mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨a1, a2, a3, a4, a5⟩
      exact ⟨a1, a2, fun j hj hs => a3 j hs hj, a1.1, a4, a5⟩
    · rintro ⟨a1, a2, a3, -, a4, a5⟩
      exact ⟨a1, a2, fun j hs hj => a3 j hj hs, a4, a5⟩

end End

/-! ### The wall seen from the side disk -/

/-- The real preimage of a real point under a chart, as a graph. -/
def rvG : Set ((BankMap × ℝ) × ℝ) := {q | Function.Injective q.1.1 ∧
  fillChart q.1.1 (realPt q.2) = realPt q.1.2}

theorem exists_rv : ∃ g : BankMap × ℝ → ℝ, Measurable g ∧ ∀ x y, (x, y) ∈ rvG → y = g x := by
  refine exists_of_graph ?_ fun x y y' h h' => ?_
  · refine ((measurable_fst.comp measurable_fst) N3_2.bankMap_injective).inter (measurableSet_eq_fun ?_ ?_)
    · exact measurable_fillChart.comp ((measurable_fst.comp measurable_fst).prodMk
        (N4_5ZE.continuous_realPt.measurable.comp measurable_snd))
    · exact N4_5ZE.continuous_realPt.measurable.comp (measurable_snd.comp measurable_fst)
  · have h1 := h.2.trans h'.2.symm
    rw [N3_2.fill_at x.1 (realPt_mem y), N3_2.fill_at x.1 (realPt_mem y')] at h1
    exact realPt_inj (congrArg Subtype.val (h.1 h1))

/-- **The wall seen from the side disk is a Borel function of the middle path.** -/
theorem exists_uM (s : Side) {u : Wall} (hu : u.valid) : ∃ U : Curve → Wall, Measurable U ∧
    ∀ c, Middle c → u.inSide (incident c s.sign) = U c := by
  obtain ⟨g, hg, h⟩ := exists_rv
  refine ⟨fun c => ⟨u.bottom, u.steps.map fun m => (|g (wallChart s c, s.sign * m.1)|, m.2)⟩, ?_, fun c hc => ?_⟩
  · refine measurable_wall measurable_const (measurable_map (l := fun _ : Curve => u.steps) measurable_const
      (g := fun q => (|g (wallChart s q.1, s.sign * q.2.1)|, q.2.2)) ?_)
    refine (continuous_abs.measurable.comp (hg.comp (((measurable_wallChart s).comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).const_mul _)))).prodMk (measurable_snd.comp measurable_snd)
  · obtain ⟨h1, h2⟩ := disk_chart hc s
    have h3 := N9_4Fin.middle_opp hc s
    have e : s.opp.opp = s := by cases s <;> rfl
    obtain ⟨Θ, h0, hΘ⟩ := N8_1Fin.exists_theta h3
    rw [e] at hΘ
    have h0' : Θ.symm 0 = 0 := by rw [← h0, Θ.symm_apply_apply, h0]
    unfold Wall.inSide
    congr 1
    refine List.map_congr_left fun m hm => Prod.ext ?_ rfl
    have hm0 : 0 < m.1 := ((valid_iff u).1 hu).2 m hm
    have h4 : 0 ≤ s.sign * (s.sign * m.1) := by rw [← mul_assoc, sign_sq, one_mul]; exact hm0.le
    have h5 : 0 ≤ s.sign * Θ.symm (s.sign * m.1) := (N8_1Fin.sign_mv0 h0' s _).2 h4
    have h6 : (incident c s.sign).chart (realPt (Θ.symm (s.sign * m.1))) = realPt (s.sign * m.1) := by
      rw [hΘ _ h5, Θ.apply_symm_apply]
    have hinj : Function.Injective (wallChart s c) := by
      intro x y hxy
      refine Subtype.ext (h2.inj x.2 y.2 ?_)
      rw [← h1 x.2, ← h1 y.2, N3_2.fill_at _ x.2, N3_2.fill_at _ y.2]
      exact hxy
    have h7 := h (wallChart s c, s.sign * m.1) (Θ.symm (s.sign * m.1)) ⟨hinj, (h1 (realPt_mem _)).trans h6⟩
    show |(incident c s.sign).realInv ((incident c s.sign).side.sign * m.1)| = |g (wallChart s c, s.sign * m.1)|
    rw [h3.side, e, ← h7]
    congr 1
    unfold Pocket.realInv
    rw [← h6, N6_4Fin.inverseOn_eq h2.inj (realPt_mem _)]
    rfl

/-! ### One row of a strip chain -/

variable {p : Profile} {k : ℝ} {P : Measure Chain}

theorem measurable_old (j : ℤ) : Measurable fun X : Chain => X.old j := measurable_fst.comp (measurable_pi_apply j)

/-- **The data of one side of a row.** -/
theorem dat_of (hp : p.valid) (hk : ordinary k) (hP : StripChain p k P) (j : ℤ) (s : Side) :
    Dat P k s (fun X : Chain => X.old j) (p.wall s) (fun X => X.old j)
      (fun X => s.select (X j).2.1 (X j).2.2) := by
  have hPp := hP.1
  obtain ⟨-, hmid, h, -⟩ := hP.2 j
  have hv := hp.1 s
  refine ⟨hk, hv, (measurable_old j).aemeasurable, hmid, ?_⟩
  obtain ⟨U, hU, hUe⟩ := exists_uM s hv
  obtain ⟨K, hKm, hK⟩ := exists_kernel_of_given h
  have c1 := cl_of_given h (ae_of_ae_map h.1 hK)
  have hsel : Measurable fun q : HField × HField => s.select q.1 q.2 := by
    cases s
    · exact measurable_fst
    · exact measurable_snd
  let K1 : Kernel (Curve × (ℕ → StripRow)) HField := (WK k).comap (fun z => passWord k s (U z.1))
    ((measurable_passWord k s).comp (hU.comp measurable_fst))
  have hlaw : ∀ t : Side, ∀ c, Middle c → IsProbabilityMeasure (p.run k t c).law := fun t c _ =>
    N7_1F.isProb_word k _
  have c2 := c1.output (K' := K1) (T := fun q => s.select q.2.1 q.2.2) (hsel.comp measurable_snd) (by
    filter_upwards [ae_of_ae_map h.1 hK, hmid] with X h1 h2
    rw [← h1]
    have := hlaw .left _ h2
    have := hlaw .right _ h2
    have e1 : ((p.freshFields k ∘ Prod.fst) (X.past j)).map (fun q : HField × HField => s.select q.1 q.2) =
        (p.run k s (X.old j)).law := by
      show (((p.run k .left (X.old j)).law.prod (p.run k .right (X.old j)).law)).map _ = _
      cases s
      · exact Measure.fst_prod
      · exact Measure.snd_prod
    refine e1.trans ?_
    show (passWord k s ((p.wall s).inSide (incident (X.old j) s.sign))).field k = WK k (passWord k s (U (X.old j)))
    rw [hUe _ h2, WK_eq hk (passWord_ordered (hUe _ h2 ▸ inSide_valid h2 s hv))])
  have c3 := c2.coarsen (K' := kap0 Curve k s) (g := fun z => (z.1, U z.1))
    (measurable_fst.prodMk (hU.comp measurable_fst)) (Eventually.of_forall fun X => rfl)
  exact c3.congr (hmid.mono fun X h2 => Prod.ext rfl (hUe _ h2).symm) (Eventually.of_forall fun X => rfl)

/-- **S2: the hidden event is null measurable.** -/
theorem hidden_null (p : Profile) (k : ℝ) (hp : p.valid) (hw : p.one = none) (hk : ordinary k)
    {P : Measure Chain} (hP : StripChain p k P) (j : ℤ) (e : End) (d : ℝ) :
    NullMeasurableSet {X : Chain | X.hidden p k j e d} P := by
  have _ := hw
  have hPp := hP.1
  have h1 : {X : Chain | X.hidden p k j e d} = {X : Chain | (p.run k .left (X.old j)).simpleEnd e d (X j).2.1} ∩
      {X : Chain | (p.run k .right (X.old j)).simpleEnd e d (X j).2.2} := by
    ext X
    exact ⟨fun h => ⟨h .left, h .right⟩, fun h s => by
      cases s
      · exact h.1
      · exact h.2⟩
  rw [h1]
  exact (end_null e d (dat_of hp hk hP j .left)).inter (end_null e d (dat_of hp hk hP j .right))

/-- **S2: the visible curves are measurable.** -/
theorem visible_aem (p : Profile) (k : ℝ) (hp : p.valid) (hw : p.one = none) (hk : ordinary k)
    {P : Measure Chain} (hP : StripChain p k P) (j : ℤ) :
    AEMeasurable (fun X : Chain => X.visible p k j) P := by
  have _ := hw
  have hPp := hP.1
  have h1 := (all_meas (dat_of hp hk hP j .left)).prodMk (all_meas (dat_of hp hk hP j .right))
  exact (measurable_old j).aemeasurable.prodMk ((N9_4Fin.measurable_shields.comp_aemeasurable h1).prodMk
    (measurable_old (j + 1)).aemeasurable)

end IGBlueprint.Lib.N10_9Fin
