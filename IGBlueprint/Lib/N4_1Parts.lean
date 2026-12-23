import IGBlueprint.Lib.N4_1PartsCurve
import IGBlueprint.Lib.N4_1BVGeneral
import IGBlueprint.Lib.N4_1Avoid
import IGBlueprint.Lib.N2_1

/-! # Node 4.1 from seven independent facts

`N4_1PartsDefs` states the facts `ImageChain`, `AdaptedImage`, `ImageLaw`, `StopKernel`,
`MeanDiff`, `GapBound`, `FieldAC`. Here:

* `experiment_ac`: they give `B.experiment N q ≪ A.experiment N q` for matching launches. One
  sample of `A` is run to the exit from the inner cap or to its death; its image is a sample of `B`
  under an equivalent law; the two stopped curves agree in the common coordinate; the two
  conditional field laws given the cut are compared for almost every cut.
* **`n4_1_of_parts`**: the frozen type of node 4.1. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Parts

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Cut IGBlueprint.Lib.PathMeasurable

variable {N : Nest} {A B : Launch}

/-- Two real points of the outer flat, outside the middle cap, between which all marks of `A` in
the outer flat lie. -/
theorem exists_ends (hN : N.valid) (hA : A.valid N) :
    ∃ l r : ℝ, Outside N l r ∧
      ∀ x ∈ Ioo N.outer.l N.outer.r, A.wall x ∈ A.word.marks → x ∈ Ioo l r := by
  have hfin : (A.word.marks).Finite :=
    ((finite_range A.word.xL).union (finite_range A.word.xR)).insert 0
  have hinj : InjOn A.wall (Ioo N.outer.l N.outer.r) :=
    (hA.2.2.2.2.2.2.2.2.1.mono Ioo_subset_Icc_self).injOn
  have hF : ({x ∈ Ioo N.outer.l N.outer.r | A.wall x ∈ A.word.marks}).Finite :=
    Set.Finite.of_finite_image (hfin.subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2))
      (hinj.mono fun x hx => hx.1)
  have hml : N.outer.l < N.middle.l := hN.2.2.2.2.1
  have hmr : N.middle.r < N.outer.r := hN.2.2.2.2.2.1
  have hl : ∀ᶠ l in 𝓝[>] N.outer.l, l ∈ Ioo N.outer.l N.middle.l ∧
      ∀ x ∈ {x ∈ Ioo N.outer.l N.outer.r | A.wall x ∈ A.word.marks}, l < x := by
    refine Filter.Eventually.and (Ioo_mem_nhdsGT hml) ?_
    rw [Filter.eventually_all_finite hF]
    exact fun x hx => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.1.1)
  have hr : ∀ᶠ r in 𝓝[<] N.outer.r, r ∈ Ioo N.middle.r N.outer.r ∧
      ∀ x ∈ {x ∈ Ioo N.outer.l N.outer.r | A.wall x ∈ A.word.marks}, x < r := by
    refine Filter.Eventually.and (Ioo_mem_nhdsLT hmr) ?_
    rw [Filter.eventually_all_finite hF]
    exact fun x hx => mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx.1.2)
  obtain ⟨l, hl1, hl2⟩ := hl.exists
  obtain ⟨r, hr1, hr2⟩ := hr.exists
  exact ⟨l, r, ⟨hl1, hr1⟩, fun x hx hm => ⟨hl2 x ⟨hx, hm⟩, hr2 x ⟨hx, hm⟩⟩⟩

/-- A good evolution of an ordered word exists. -/
theorem exists_good {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
      (β : ℝ≥0 → Ω → ℝ), Good q w P F X β := by
  obtain ⟨-, e, X, ⟨hX, ⟨F, β, hE⟩, hr⟩, -⟩ := (n2_3.1 q hq w hw).2.exists
  exact ⟨e.space, e.sigma, e.law, F, X, β, ⟨hX, hE, hr⟩⟩

theorem ae_traced {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ} (h : Good q w P F X β) :
    ∀ᵐ ω ∂P, Traced w (X ω) := by
  filter_upwards [h.reg, N2_1.ae_reciprocal_transports h.evol, h.evol.2.2.2.2.2] with ω h1 h2 h3
  exact ⟨h1.1, h1.2, h3.1, h3.2.1, h3.2.2.1, h2.2⟩

section AC

variable (h1 : ImageChain) (h2 : AdaptedImage) (h3 : ImageLaw) (h4 : StopKernel) (h5 : MeanDiff)
  (h6 : GapBound) (h7 : FieldAC)

/-- The stop on the side of `B` is measurable. -/
theorem measurable_end {Ω : Type} [mΩ : MeasurableSpace Ω] {l r K : ℝ} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {σ : Ω → ℝ≥0} {Y : Ω → Stage}
    {s : Ω → ℝ≥0 → ℝ≥0} {f : Ω → ℝ≥0 → ℂ → ℂ} (h : ImageFamily N A B l r K P F X σ Y s f) :
    Measurable fun ω => s ω (σ ω) := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => s ω (min (n : ℝ≥0) (σ ω)))
    (fun n => (h.clock_meas n).mono ((InteractingSLE.usualAugmentation F P).le _) le_rfl) ?_
  refine tendsto_pi_nhds.2 fun ω => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (σ ω)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [min_eq_right (hn.trans (by exact_mod_cast hm))]

theorem measurable_stop {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} (h : Stops P F σ) : Measurable σ := by
  refine measurable_of_Iic fun t => ?_
  have := (InteractingSLE.usualAugmentation F P).le t _ (h t)
  convert this using 1
  ext ω
  exact ENNReal.coe_le_coe.symm

/-- **A null set of one side**: for a coupling `R` of a good evolution with its field, the
experiment gives no mass to `E` exactly when almost every cut gives none. -/
theorem experiment_null {q : ℝ} (hq : 0 < q) (hN : N.valid) (hA : A.valid N) {Ω : Type}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage}
    {β : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} (hX : Good q A.word P F X β)
    (hS : ∀ᵐ ω ∂P, StopAt N A (X ω) (σ ω))
    (ht : ∀ᵐ ω ∂P, ∀ t ≤ σ ω, pt ((X ω).η t) ∈ A.embed '' closure (onSphere N.inner.inside))
    {R : Measure (Ω × HField)} {Γ : Ω → Measure HField} (hR : R.map Prod.fst = P)
    (hRc : R.map (fun p => (X p.1, p.2)) = coupled q A.word)
    (hnull : ∀ {Y : Type} [MeasurableSpace Y] (g : Stage → Y), Measurable g →
          ∀ E : Set (Y × HField), MeasurableSet E →
            (R {p | (g (cutSt (X p.1) (σ p.1)), p.2) ∈ E} = 0 ↔
              ∀ᵐ ω ∂P, Γ ω {h | (g (cutSt (X ω) (σ ω)), h) ∈ E} = 0))
    {E : Set (Curve × Fld N.middle.inside)} (hE : MeasurableSet E) :
    A.experiment N q E = 0 ↔
      ∀ᵐ ω ∂P, (Γ ω).map (A.localField N q) {k | (A.segment N (X ω).path, k) ∈ E} = 0 := by
  have hL := measurable_localField hN hA q
  have hE' : MeasurableSet {y : Curve × HField | (y.1, A.localField N q y.2) ∈ E} :=
    (measurable_fst.prodMk (hL.comp measurable_snd)) hE
  have hXm : Measurable fun p : Ω × HField => (X p.1, p.2) :=
    (hX.meas.comp measurable_fst).prodMk measurable_snd
  have hgood : ∀ᵐ ω ∂P, readSeg N A (cutSt (X ω) (σ ω)) = A.segment N (X ω).path := by
    filter_upwards [hX.reg, hS, ht] with ω h1 h2 h3
    exact readSeg_cutSt hN hA h1.2 h2 h3
  have hgoodR : ∀ᵐ p ∂R, readSeg N A (cutSt (X p.1) (σ p.1)) = A.segment N (X p.1).path := by
    rw [← hR] at hgood
    exact ae_of_ae_map measurable_fst.aemeasurable hgood
  have e1 : A.experiment N q E = R {p | (A.segment N (X p.1).path, A.localField N q p.2) ∈ E} := by
    have hp : AEMeasurable (fun a : Stage × HField => (a.1.path, a.2))
        (R.map fun p => (X p.1, p.2)) := by
      rw [hRc]; exact aemeasurable_pathPair hq hA.1.1
    have hs : AEMeasurable (fun x : Curve × HField => (A.segment N x.1, A.localField N q x.2))
        ((R.map fun p => (X p.1, p.2)).map fun a : Stage × HField => (a.1.path, a.2)) := by
      rw [hRc]; exact aemeasurable_segField hq hN hA
    unfold Launch.experiment paired
    rw [← hRc, AEMeasurable.map_map_of_aemeasurable hs hp,
      AEMeasurable.map_map_of_aemeasurable (hs.comp_aemeasurable hp) hXm.aemeasurable,
      Measure.map_apply_of_aemeasurable
        ((hs.comp_aemeasurable hp).comp_aemeasurable hXm.aemeasurable) hE]
    rfl
  have e2 : R {p | (A.segment N (X p.1).path, A.localField N q p.2) ∈ E} =
      R {p | (readSeg N A (cutSt (X p.1) (σ p.1)), p.2) ∈
        {y : Curve × HField | (y.1, A.localField N q y.2) ∈ E}} := by
    refine measure_congr ?_
    filter_upwards [hgoodR] with p hp
    show ((A.segment N (X p.1).path, A.localField N q p.2) ∈ E) =
      ((readSeg N A (cutSt (X p.1) (σ p.1)), A.localField N q p.2) ∈ E)
    rw [hp]
  rw [e1, e2, hnull (readSeg N A) (measurable_readSeg hN hA) _ hE']
  refine eventually_congr ?_
  filter_upwards [hgood] with ω hω
  have e : (Γ ω).map (A.localField N q) {k | (A.segment N (X ω).path, k) ∈ E} =
      Γ ω {h | (A.segment N (X ω).path, A.localField N q h) ∈ E} :=
    Measure.map_apply hL (measurable_prodMk_left hE)
  rw [e]
  show Γ ω {h | (readSeg N A (cutSt (X ω) (σ ω)), A.localField N q h) ∈ E} = 0 ↔ _
  rw [hω]

include h1 h2 h3 h4 h5 h6 h7 in
/-- **The experiment of `B` is absolutely continuous with respect to that of `A`.** -/
theorem experiment_ac {q : ℝ} (hq : 0 < q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    (hAB : A.matchesOn N q B) : B.experiment N q ≪ A.experiment N q := by
  obtain ⟨l, r, hlr, hm⟩ := exists_ends hN hA
  obtain ⟨K, hK⟩ := h1 N A B l r hN hA hB hlr
  obtain ⟨Ω, mΩ, P, F, X, β, hX⟩ := exists_good hq hA.1.1
  obtain ⟨σ, Y, s, f, hY⟩ := h2 q N A B l r K hq hN hA hB hlr hK P F X β hX
  obtain ⟨Q, G, Z, γ, hZ⟩ := h3 q N A B l r K hq hN hA hB hAB hlr hm P F X β σ Y s f hX hY
  have hσ' : Measurable fun ω => s ω (σ ω) := measurable_end hY
  have hstop : Stops Q G fun ω => s ω (σ ω) :=
    (hZ.stops σ _ (measurable_stop hY.stop) hσ' (ae_of_all _ fun ω => ⟨le_rfl, rfl⟩)).1 hY.stop
  obtain ⟨R, Γ, M, hR, hRc, hG, hM, hnull⟩ := h4 q A.word hq hA.1.1 P F X β σ hX hY.stop
    (hY.at_stop.mono fun ω h => h.le_life)
  obtain ⟨R', Γ', M', hR', hRc', hG', hM', hnull'⟩ := h4 q B.word hq hB.1.1 Q G Z γ _ hZ.good
    hstop (hZ.at_stop.mono fun ω h => h.le_life)
  have hgap : ∀ᵐ ω ∂Q, GapLinear q N A B (X ω) (Z ω) (σ ω) (s ω) := by
    filter_upwards [hZ.ac.ae_le (ae_traced hX), ae_traced hZ.good, hZ.chart] with ω a1 a2 a3
    exact h6 q N A B l r K hq hN hA hB hAB hlr hm _ _ _ _ _ a1 a2 a3
  have hdiff : ∀ᵐ ω ∂Q, ∀ c : LQGMetric.CoordJ,
      B.localField N q (M' ω) (LQGMetric.comb N.middle.inside c) -
        A.localField N q (M ω) (LQGMetric.comb N.middle.inside c) =
      ∫ z, meanGap q A B (X ω) (Z ω) (σ ω) (s ω (σ ω)) z *
        LQGMetric.comb N.middle.inside c z :=
    ae_all_iff.2 fun c => h5 q N A B l r K hq hN hA hB hlr P F X β σ Y s f Q G Z γ hX hY hZ hgap
      M M' hM hM' _
  have hac : ∀ᵐ ω ∂Q, (Γ' ω).map (B.localField N q) ≪ (Γ ω).map (A.localField N q) := by
    filter_upwards [hZ.ac.ae_le (ae_traced hX), ae_traced hZ.good, hZ.chart, hgap,
      hZ.ac.ae_le hG, hG', hdiff] with ω a1 a2 a3 a4 a5 a6 a7
    exact h7 q N A B l r K hq hN hA hB hlr _ _ _ _ _ a1 a2 a3 a4 _ _ _ _ a5 a6 a7
  have hseg : ∀ᵐ ω ∂Q, A.segment N (X ω).path = B.segment N (Z ω).path := by
    filter_upwards [hZ.ac.ae_le hX.reg, hZ.good.reg, hZ.chart, hZ.ac.ae_le hY.at_stop,
      hZ.at_stop] with ω a1 a2 a3 a4 a5
    exact segment_eq_of_chart hN hA hB a1.2 a2.2 a3 a4 a5
  have htA : ∀ᵐ ω ∂P, ∀ t ≤ σ ω,
      pt ((X ω).η t) ∈ A.embed '' closure (onSphere N.inner.inside) := by
    filter_upwards [hY.chart] with ω h t ht
    obtain ⟨p, hp, e, -⟩ := h.trace t ht
    exact ⟨p, hp, e.symm⟩
  have htB : ∀ᵐ ω ∂Q, ∀ u ≤ s ω (σ ω),
      pt ((Z ω).η u) ∈ B.embed '' closure (onSphere N.inner.inside) := by
    filter_upwards [hZ.chart] with ω h
    exact h.trace_image
  refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
  have hA0 := (experiment_null hq hN hA hX hY.at_stop htA hR hRc hnull hE).1 h0
  refine (experiment_null hq hN hB hZ.good hZ.at_stop htB hR' hRc' hnull' hE).2 ?_
  filter_upwards [hZ.ac.ae_le hA0, hac, hseg] with ω b1 b2 b3
  rw [← b3]
  exact b2 b1

include h1 h2 h3 h4 h5 h6 h7 in
/-- **The common graph** (the part of node 4.1 that was missing). -/
theorem graphShare {q : ℝ} (hq : 0 < q) : GraphShare q :=
  fun _ _ _ hN hA hB hAB _ hGm hG =>
    N4_1.graph_of_ac hq hN hA hB (experiment_ac h1 h2 h3 h4 h5 h6 h7 hq hN hA hB hAB) hGm hG

end AC

/-- **Node 4.1 from the seven facts.** The conclusion is the frozen type of `n4_1`. -/
theorem n4_1_of_parts (h1 : ImageChain) (h2 : AdaptedImage) (h3 : ImageLaw) (h4 : StopKernel)
    (h5 : MeanDiff) (h6 : GapBound) (h7 : FieldAC) (q : ℝ) (hq : 0 < q) :
    (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
      Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m) :=
  n4_1_of_two hq (graphShare h1 h2 h3 h4 h5 h6 h7 hq) N4_1BVGeneral.corridor_BV

end IGBlueprint.Lib.N4_1Parts
