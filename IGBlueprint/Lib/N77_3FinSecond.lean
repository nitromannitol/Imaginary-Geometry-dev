import IGBlueprint.Lib.N77_3FinTie

/-!
# Node 77.3: the corrected second clause

`second_fix`: for the chord with two boundary weights and two valid stops, the conditional law of the path between the two
stops, given the two retained paths, has the support and the null events of the clause on every ribbon.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real ENNReal

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

namespace Sup

variable {S T : PrefixStop} {l r q : ℝ}

theorem adj_one {b : Curve} (hb : Cut (.adjacent l r) b) (hbh : b.finish ∈ half) :
    (segWord (.adjacent l r) b).atMostOne := by
  obtain ⟨-, -, h⟩ := hb.word hbh
  intro s x hx y hy
  have h1 : ∃ p : ℝ × ℝ, (segWord (.adjacent l r) b).atSide s = [p] := by
    have := congrArg List.length (h s)
    rw [List.length_map, List.length_map] at this
    exact List.length_eq_one_iff.1 (this.trans (by cases s <;> rfl))
  obtain ⟨p, hp⟩ := h1
  obtain ⟨⟨m, hm⟩, -⟩ := hx
  obtain ⟨⟨m', hm'⟩, -⟩ := hy
  have e1 : (x, m) = p := by
    have : (x, m) ∈ (segWord (.adjacent l r) b).atSide s := hm
    rw [hp] at this; exact List.mem_singleton.1 this
  have e2 : (y, m') = p := by
    have : (y, m') ∈ (segWord (.adjacent l r) b).atSide s := hm'
    rw [hp] at this; exact List.mem_singleton.1 this
  exact congrArg Prod.fst (e1.trans e2.symm)

/-- The regular conditional law, for a finite measure. -/
theorem given_dist {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} (hF : AEMeasurable F P) (hG : AEMeasurable G P) :
    Given P F G (condDistrib G F P) := by
  refine ⟨hF, hG, (condDistrib G F P).measurable.aemeasurable, .of_forall fun x => inferInstance, fun A B hA hB => ?_⟩
  have h1 : P {ω | F ω ∈ A ∧ G ω ∈ B} = P.map (fun ω => (F ω, G ω)) (A ×ˢ B) := by
    rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB)]; rfl
  have hLB : Measurable fun x => condDistrib G F P x B := (condDistrib G F P).measurable_coe hB
  rw [h1, ← compProd_map_condDistrib hF hG, Measure.compProd_apply_prod hA hB, ← lintegral_indicator hA,
    lintegral_map' (hLB.indicator hA).aemeasurable hF, ← lintegral_indicator₀ (hF.nullMeasurableSet_preimage hA)]
  rfl

/-- The event of two interior stops in terms of the pieces. -/
theorem cut_event {X : Curve} (hX : N5_3Fin.Good X) :
    X ∈ cutEvent S T ↔ X ∈ S.live ∧ (S.cut X).finish ∈ half ∧ (S.tail X).rev ∈ T.hits ∧
      (T.cut (S.tail X).rev).finish ∈ half := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, fun e => ?_⟩, h3, h2, h4⟩
    have h5 : (S.cut X).finish ∈ half := h3
    rw [e, hX.2.2.1] at h5
    exact N17_2Comp.pole_not_mem_half h5
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1.1, h3, h2, h4⟩

/-- No interior stop if the first stop is met at once. -/
theorem cut_event_none (hS : S.Valid) (h0 : c0 ∈ S.hits) {X : Curve} (hX : N5_3Fin.Good X) : X ∉ cutEvent S T := by
  rintro ⟨-, -, h3, -⟩
  obtain ⟨h4, h5⟩ := hS.2.2 _ h0
  have h6 : (S.cut X).finish ∈ half := h3
  rw [(h5 _ (prefix_trans h4 (c0_prefix hX.2.1))).2] at h6
  have h7 : (S.cut c0).finish ∈ c0.trace := N11_1Rep.prefix_sub h4 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨s, hs, e⟩ := h7
  have h8 : c0.run s = pt 0 := N42_1Fin.const_run (pt 0) s hs
  rw [← e, h8] at h6
  exact absurd (N17_2Chart.mem_half.1 h6) (by simp)

/-- The middle path misses the retained paths. -/
theorem pieces_disjoint (hS : S.Valid) (hT : T.Valid) (h0 : c0 ∉ S.hits) {X : Curve} (hX : N5_3Fin.Good X)
    (hl : X ∈ S.live) (hh : (S.tail X).rev ∈ T.hits) (hne : (S.cut X).finish ≠ (T.cut (S.tail X).rev).finish) :
    Disjoint (middleChord X S T).openTrace (kept (S.cut X, T.cut (S.tail X).rev)) := by
  obtain ⟨a, ha, b, hb, e1, -, e3, -, e5⟩ := pieces hS hT h0 hX hl hh
  rw [e1, e3, N13_1Fin.part_flip, N1_1J.part_finish, N1_1J.part_finish] at hne
  have hab : a < b := lt_of_le_of_ne hb.1 fun e => hne (by rw [e])
  have hb1 : b ∈ unitInterval := ⟨ha.1.le.trans hb.1, hb.2⟩
  rw [e5, N15_1.openTrace_part' hX.1 ha.1.le hab hb.2]
  unfold kept
  rw [e1, e3, N14_1.trace_rev_eq, N15_1.trace_part X le_rfl ha.1.le ha.2.le, N15_1.trace_part X hb1.1 hb.2 le_rfl]
  refine disjoint_left.2 ?_
  rintro _ ⟨s, hs, rfl⟩ (⟨u, hu, e⟩ | ⟨u, hu, e⟩)
  · have := hX.1 ⟨hu.1, hu.2.trans ha.2.le⟩ ⟨ha.1.le.trans hs.1.le, hs.2.le.trans hb.2⟩ e
    linarith [hu.2, hs.1]
  · have := hX.1 ⟨hb1.1.trans hu.1, hu.2⟩ ⟨ha.1.le.trans hs.1.le, hs.2.le.trans hb.2⟩ e
    linarith [hu.1, hs.2]

end Sup

open Sup

/-- **The corrected second clause of 77.3.** -/
theorem second_fix {q l r : ℝ} (hq : q ∈ Ioo 0 4) (hl : -2 < l) (hr : -2 < r) : SecondFix q l r := by
  intro S T hS hT
  have hk4 : flowing q := hq
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  have hw : (Word.adjacent l r).legal := N7_1.legal_adj hl hr
  have hP : IsProbabilityMeasure (chordal q (.adjacent l r)) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hPb : IsProbabilityMeasure (chordal q .bare) := StageLaw.isProbabilityMeasure_chordal hk.1 bare_ok.1
  set μ := chordal q (.adjacent l r) with hμ
  have hgood : ∀ᵐ X ∂μ, N5_3Fin.Good X := N5_3Fin.legal_good hk hw
  by_cases h0 : c0 ∈ S.hits
  · have e : μ.restrict (cutEvent S T) = 0 := by
      rw [Measure.restrict_eq_zero]
      exact measure_eq_zero_iff_ae_notMem.2 (hgood.mono fun X hX => cut_event_none hS h0 hX)
    rw [e]
    refine ⟨_, given_dist aemeasurable_zero_measure aemeasurable_zero_measure, ?_⟩
    rw [Measure.map_zero, ae_zero]
    exact eventually_bot
  have hlm := measurableSet_live hS
  obtain ⟨κ₀, hκ₀, -⟩ := restart_core hk hw hS h0
  have mrev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have hF0 : AEMeasurable (fun X => twoStopped X S T) (μ.restrict S.live) :=
    hκ₀.1.prodMk ((hT.2.1.comp mrev).comp_aemeasurable hκ₀.2.1)
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have hh : MeasurableSet (half : Set Sph) := N17_2Far.isOpen_half.measurableSet
  -- the event
  have r1 : Measurable fun z : Curve × Curve => z.2.rev := mrev.comp measurable_snd
  have f1 : Measurable fun z : Curve × Curve => z.1.finish := (N1_1.measurable_run 1).comp measurable_fst
  have f3 : Measurable fun z : Curve × Curve => z.2.finish := (N1_1.measurable_run 1).comp measurable_snd
  have f2 : Measurable fun z : Curve × Curve => (T.cut z.2.rev).finish := (N1_1.measurable_run 1).comp (hT.2.1.comp r1)
  set R0 : Set (Curve × Curve) := {z | z.1.finish ∈ half ∧ z.2.rev ∈ T.hits ∧ (T.cut z.2.rev).finish ∈ half} with hR0
  have hR0m : MeasurableSet R0 := (f1 hh).inter ((r1 hT.1).inter (f2 hh))
  have hEae : cutEvent S T =ᵐ[μ] ((fun X => (S.cut X, S.tail X)) ⁻¹' R0 ∩ S.live : Set Curve) := by
    filter_upwards [hgood] with X hX
    refine propext ((cut_event hX).trans ?_)
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hE'm : NullMeasurableSet ((fun X => (S.cut X, S.tail X)) ⁻¹' R0 ∩ S.live : Set Curve) μ :=
    (nullMeasurableSet_restrict hlm.nullMeasurableSet).1 ((hκ₀.1.prodMk hκ₀.2.1).nullMeasurableSet_preimage hR0m)
  have hEm : NullMeasurableSet (cutEvent S T) μ := hE'm.congr hEae.symm
  set P := μ.restrict (cutEvent S T) with hPd
  have hPle : P ≤ μ.restrict S.live := by
    rw [hPd, Measure.restrict_congr_set hEae]
    exact Measure.restrict_mono_set _ inter_subset_right
  -- almost surely on the event
  have hPae : ∀ p : Curve → Prop, (∀ᵐ X ∂P, p X) ↔ ∀ᵐ X ∂μ, X ∈ S.live → (S.cut X).finish ∈ half →
      (S.tail X).rev ∈ T.hits → (T.cut (S.tail X).rev).finish ∈ half → p X := fun p => by
    rw [hPd, ae_restrict_iff'₀ hEm]
    refine eventually_congr ?_
    filter_upwards [hgood] with X hX
    rw [cut_event hX]
    exact ⟨fun h a b c d => h ⟨a, b, c, d⟩, fun h ⟨a, b, c, d⟩ => h a b c d⟩
  have hF : AEMeasurable (fun X => twoStopped X S T) P := hF0.mono_measure hPle
  have hmid : ∀ᵐ X ∂P, middleChord X S T = midM T (S.tail X) := by
    rw [hPae]
    filter_upwards [hgood, rest_ae hk hw hS h0] with X hX hs hX1 _ hX3 _
    obtain ⟨a, -, b, -, -, -, -, e4, e5⟩ := pieces hS hT h0 hX hX1 hX3
    rw [midM_eq hT (hs hX1).1 hX3, e4, e5]
  have hM : AEMeasurable (fun X => middleChord X S T) P :=
    ((midM_meas hT).comp_aemeasurable (hκ₀.2.1.mono_measure hPle)).congr (hmid.mono fun X h => h.symm)
  have hgiv := given_dist hF hM
  refine ⟨_, hgiv, ?_⟩
  set κ := condDistrib (fun X => middleChord X S T) (fun X => twoStopped X S T) P with hκ
  set ν := P.map fun X => twoStopped X S T with hν
  have hjoint : ν ⊗ₘ κ = P.map fun X => (twoStopped X S T, middleChord X S T) := compProd_map_condDistrib hF hM
  obtain ⟨G, hG, hchart, htie⟩ := tie hk4 hw (fun b hb hbh => adj_one hb hbh) hS hT h0
  set Λ := drawn (chordal q .bare) hG with hΛ
  set D : Set (Curve × Curve) := {z | z.1.finish ≠ z.2.finish} with hD
  have hDm : MeasurableSet D := (measurableSet_eq_fun f1 f3).compl
  have hO : MeasurableSet {m : Curve | m.openTrace ⊆ half} := meas_open N17_2Far.isOpen_half
  -- transfer to the law of the retained pair
  have hνae : ∀ {p : Curve × Curve → Prop}, MeasurableSet {z | p z} →
      ((∀ᵐ z ∂ν, p z) ↔ ∀ᵐ X ∂P, p (twoStopped X S T)) := fun {p} hp => ae_map_iff hF hp
  have hcD : ∀ᵐ z ∂ν, z ∈ D → (z, G z) ∈ Charts := by
    refine (hνae (p := fun z => z ∈ D → (z, G z) ∈ Charts) (hDm.imp ((measurable_id.prodMk hG) charts_meas))).2 ?_
    rw [hPae]
    filter_upwards [hchart] with X h a1 a2 a3 a4 a5
    exact h a1 ⟨a2, a3, a4, fun e => a5 e.symm⟩
  have hdis : ∀ᵐ z ∂ν, ∀ᵐ m ∂κ z, z ∈ D → Disjoint m.openTrace (kept z) := by
    have h1 : ∀ᵐ X ∂P, twoStopped X S T ∈ D → Disjoint (middleChord X S T).openTrace (kept (twoStopped X S T)) := by
      rw [hPae]
      filter_upwards [hgood] with X hX a1 a2 a3 a4 a5
      exact pieces_disjoint hS hT h0 hX a1 a3 a5
    have hm := hF.prodMk hM
    have h2 : ∀ᵐ y ∂ν ⊗ₘ κ, y.1 ∈ D → Disjoint y.2.openTrace (kept y.1) := by
      rw [hjoint, Measure.map_congr hm.ae_eq_mk]
      refine AeFactor.ae_map_of_ae hm.measurable_mk ?_
      filter_upwards [h1, hm.ae_eq_mk] with X a1 a2
      rw [← a2]; exact a1
    exact Measure.ae_ae_of_ae_compProd h2
  have hiff : ∀ N : Set ((Curve × Curve) × Curve), MeasurableSet N →
      ((∀ᵐ y ∂(ν.restrict D) ⊗ₘ (κ.restrict hO), y ∈ N) ↔ ∀ᵐ y ∂(ν.restrict D) ⊗ₘ Λ, y ∈ N) := fun N hN => by
    have a1 : (∀ᵐ y ∂(ν.restrict D) ⊗ₘ (κ.restrict hO), y ∈ N) ↔
        ∀ᵐ X ∂P, twoStopped X S T ∈ D → (middleChord X S T).openTrace ⊆ half → (twoStopped X S T, middleChord X S T) ∈ N := by
      have hN' : MeasurableSet {y : (Curve × Curve) × Curve | y.1 ∈ D → y.2.openTrace ⊆ half → y ∈ N} :=
        (measurable_fst hDm).imp ((measurable_snd hO).imp hN)
      have b1 : (∀ᵐ X ∂P, twoStopped X S T ∈ D → (middleChord X S T).openTrace ⊆ half → (twoStopped X S T, middleChord X S T) ∈ N) ↔
          ∀ᵐ y ∂ν ⊗ₘ κ, y.1 ∈ D → y.2.openTrace ⊆ half → y ∈ N := by
        rw [hjoint, ae_map_iff (hF.prodMk hM) hN']
      rw [b1, Measure.ae_compProd_iff hN', Measure.ae_compProd_iff (p := fun y => y ∈ N) hN, ae_restrict_iff' hDm]
      refine eventually_congr (.of_forall fun z => ?_)
      rw [Kernel.restrict_apply, ae_restrict_iff' hO]
      by_cases hz : z ∈ D
      · simp only [hz, true_imp_iff]; rfl
      · simp only [hz, false_imp_iff]; simp
    have hsec : MeasurableSet {z : Curve × Curve | ∀ᵐ m ∂chordal q .bare, (z, m.map (ext (G z))) ∈ N} := by
      have e : {z : Curve × Curve | ∀ᵐ m ∂chordal q .bare, (z, m.map (ext (G z))) ∈ N} =
          {z | Λ z (Prod.mk z ⁻¹' Nᶜ) = 0} := by
        ext z
        exact (drawn_ae hG (N := {m | (z, m) ∈ N}) (measurable_prodMk_left hN) z).symm
      rw [e]
      exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hN.compl) measurable_const
    have a2 : (∀ᵐ y ∂(ν.restrict D) ⊗ₘ Λ, y ∈ N) ↔ ∀ᵐ X ∂P, twoStopped X S T ∈ D →
        ∀ᵐ m ∂chordal q .bare, (twoStopped X S T, m.map (ext (G (twoStopped X S T)))) ∈ N := by
      rw [Measure.ae_compProd_iff (p := fun y => y ∈ N) hN, ae_restrict_iff' hDm]
      refine Iff.trans ?_ (hνae (p := fun z => z ∈ D → ∀ᵐ m ∂chordal q .bare, (z, m.map (ext (G z))) ∈ N) (hDm.imp hsec))
      refine eventually_congr (.of_forall fun z => ?_)
      refine forall_congr' fun _ => ?_
      exact drawn_ae hG (N := {m | (z, m) ∈ N}) (measurable_prodMk_left hN) z
    rw [a1, a2, hPae, hPae]
    refine Iff.trans (eventually_congr ?_) ((htie N hN).trans (eventually_congr ?_))
    · filter_upwards [hgood] with X hX
      constructor
      · intro h c1 c2 c3
        obtain ⟨a, -, b, -, -, -, -, e4, e5⟩ := pieces hS hT h0 hX c1 c2.2.1
        have := h c1 c2.1 c2.2.1 c2.2.2.1 (fun e => c2.2.2.2 e.symm)
        rw [e4] at c3 ⊢
        rw [e5] at this
        exact this c3
      · intro h c1 c2 c3 c4 c5 c6
        obtain ⟨a, -, b, -, -, -, -, e4, e5⟩ := pieces hS hT h0 hX c1 c3
        have := h c1 ⟨c2, c3, c4, fun e => c5 e.symm⟩
        rw [e5] at c6 ⊢
        rw [e4] at this
        exact this c6
    · refine .of_forall fun X => ?_
      exact ⟨fun h c1 c2 c3 c4 c5 => h c1 ⟨c2, c3, c4, fun e => c5 e.symm⟩,
        fun h c1 c2 => h c1 c2.1 c2.2.1 c2.2.2.1 fun e => c2.2.2.2 e.symm⟩
  have hac1 : (ν.restrict D) ⊗ₘ (κ.restrict hO) ≪ (ν.restrict D) ⊗ₘ Λ := Measure.AbsolutelyContinuous.mk fun s hs h => by
    have := (hiff sᶜ hs.compl).2 (measure_eq_zero_iff_ae_notMem.1 h)
    exact measure_eq_zero_iff_ae_notMem.2 this
  have hac2 : (ν.restrict D) ⊗ₘ Λ ≪ (ν.restrict D) ⊗ₘ (κ.restrict hO) := Measure.AbsolutelyContinuous.mk fun s hs h => by
    have := (hiff sᶜ hs.compl).1 (measure_eq_zero_iff_ae_notMem.1 h)
    exact measure_eq_zero_iff_ae_notMem.2 this
  filter_upwards [hcD, hdis, (ae_restrict_iff' hDm).1 hac1.kernel_of_compProd, (ae_restrict_iff' hDm).1 hac2.kernel_of_compProd]
    with z c1 c2 c3 c4 B hB ht e0 e1 ho
  have hz : z ∈ D := fun e => by
    obtain ⟨-, -, -, -, d1, d2, d3, -⟩ := hB
    refine zero_ne_one (d1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ?_)
    show B.model.start = B.model.finish
    rw [d2, d3, e0, e1, e]
  have hrel : Rel q z (κ z) := by
    refine ⟨ext (G z), charts_dom (c1 hz), c2.mono fun m h => h hz, ?_, ?_⟩
    · have := c3 hz
      rwa [Kernel.restrict_apply] at this
    · have := c4 hz
      rwa [Kernel.restrict_apply] at this
  exact rel_compares hq hrel hB ht e0 e1 ho

end IGBlueprint.Lib.N77_3Fin
