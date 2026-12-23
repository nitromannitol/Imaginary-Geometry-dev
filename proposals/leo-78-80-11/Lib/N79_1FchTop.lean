import IGBlueprint.Lib.N79_1FchMsr
import IGBlueprint.Lib.N79_1FchPlc
import IGBlueprint.Lib.N79_1FchFib

/-!
# Node 79.1, second line: `ForeRunStep` without the random chart

`foreRunStep_of_swap`: `ForeRunStep` follows from parts 1 and 2 (`ForeHeightStep`, `ForeCoverStep`) and from the change of FIXED seeds (`SeedSwapStep`).

The bad samples are those of a Borel set of good samples with a time at which the path does not follow the rays from the fixed points `Z`. This set and its reading `rd`
are analytic. Given the record of the stub the chart is fixed and the field is free (21.2, `N28_4Fin.disk_restart`), so almost no field of the fibre has a bad sample
(`N79_1GivenNull.ae_of_given_analytic`). The rays from the random points appear inside a fibre only, where they are fixed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1FollowedTransfer
open IGBlueprint.Lib.N79_1For
open IGBlueprint.Lib.N79_1Fst (turnF stub)
open IGBlueprint.Lib.N79_1FollowedRestart (Path ClauseQ clause_of_clauseQ clauseQ_of_clause)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N29_1 (ExteriorRecord)
open IGBlueprint.Lib.N28_2Fin (ratC)
open IGBlueprint.Lib.N40_2Rep (redD)

/-- A space with a measurable injective code is standard (`N72_0Fin.Vis.std_of_code`, taken over). -/
theorem std_of_code {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S] {c : Ω → S} {d : S → Ω} (hc : Measurable c) (hd : Measurable d)
    (h : ∀ x, d (c x) = x) : StandardBorelSpace Ω := by
  have h1 : range c = {s | c (d s) = s} := by
    ext s; exact ⟨fun ⟨x, e⟩ => by rw [← e]; show c (d (c x)) = c x; rw [h], fun e => ⟨d s, e⟩⟩
  have h2 : MeasurableSet (range c) := by rw [h1]; exact measurableSet_eq_fun (hc.comp hd) measurable_id
  have h3 : MeasurableEmbedding c := MeasurableEmbedding.of_measurable_inverse hc h2 hd h
  have h4 : StandardBorelSpace (range c) := h2.standardBorel
  let e := h3.equivRange
  let := upgradeStandardBorel (range c)
  let t : TopologicalSpace Ω := TopologicalSpace.induced e inferInstance
  have h5 : @PolishSpace Ω t := e.toEquiv.polishSpace_induced
  have h6 : @BorelSpace Ω t _ := ⟨by rw [borel_comap, ← BorelSpace.measurable_eq]; exact e.measurableEmbedding.comap_eq.symm⟩
  infer_instance

theorem std_plane {r : ℝ} (hr : 0 < r) : StandardBorelSpace (WPField r) := by
  have := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  exact std_of_code (c := fun g : WPField r => (g.rep : PlaneField)) (N21_2.measurable_rep hr) (N21_2.measurable_reduce _) (N21_2.reduce_rep hr)

theorem std_punctured {r : ℝ} (hr : 0 < r) : StandardBorelSpace (ModField punctured r) := by
  have := LQGMetric.standardBorelSpace_distOn punctured
  have : Fact (points punctured).Nonempty := ⟨N40_2Rep.punctured_ne⟩
  exact std_of_code (c := fun g : ModField punctured r => (g.rep : Fld punctured)) (N21_2Fin.measurable_rep hr) (N21_2Fin.measurable_reduce _) (N21_2Fin.reduce_rep hr)

/-- A property which holds almost surely holds on a Borel set of full measure. -/
theorem exists_good {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → Prop} (h : ∀ᵐ x ∂P, Q x) : ∃ S : Set Ω, MeasurableSet S ∧ (∀ x ∈ S, Q x) ∧ ∀ᵐ x ∂P, x ∈ S := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  exact ⟨Nᶜ, h2.compl, fun x hx => by_contra fun hq => hx (h1 hq), measure_eq_zero_iff_ae_notMem.1 h3⟩

/-- A property off an analytic set passes to the law of an image. -/
theorem ae_map_analytic {Ω X Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] {P : Measure Ω}
    [IsFiniteMeasure P] {T : Ω → X} (hT : Measurable T) {c : X → Z} (hc : Measurable c) {A : Set Z} (hA : AnalyticSet A) (h : ∀ᵐ x ∂P, c (T x) ∉ A) :
    ∀ᵐ y ∂P.map T, c y ∉ A := by
  have h1 : NullMeasurableSet (c ⁻¹' A) (P.map T) :=
    (InteractingSLE.analyticSet_nullMeasurableSet hA ((P.map T).map c)).preimage (hc.measurePreserving _).quasiMeasurePreserving
  refine measure_eq_zero_iff_ae_notMem.1 (?_ : P.map T (c ⁻¹' A) = 0)
  rw [Measure.map_apply₀ hT.aemeasurable h1]
  exact measure_eq_zero_iff_ae_notMem.2 h

/-- What is asked of a good sample. -/
structure Ok (p : PairParameters) (v : ℝ) (Y : Smp p → Radial) (φ : Smp p → DiskField) (w : ℕ → ℂ) (k : Smp p) : Prop where
  follow : Moves p.q (ps p).a (chart p v k) (seedPts (chart p v k) w) (φ k) → ∀ t : ℝ≥0, 0 < t → radialTip (Y k).W t ∈ D \ {0} →
    Clause p.q (ps p).a (D \ {0}) (seedPts (chart p v k) w) (Y k).W (φ k) t
  field : Matches p v k (φ k)
  gen : AllGen (Y k).W
  nice : Nice (one p k)

/-- **One fibre**: a good sample which reads as a field of the fibre with `Fine` is not bad. -/
theorem not_bad {p : PairParameters} (hp : p.good) {v : ℝ} {Y : Smp p → Radial} {φ : Smp p → DiskField} {w : ℕ → ℂ} {Ω : Set ℂ} (hΩD : Ω ⊆ D \ {0})
    {Z : ℕ → ℂ} {k : Smp p} (hk : Ok p v Y φ w k) {f : ℂ → ℂ} (hfc : ContinuousOn f (D \ {0})) (hfi : InjOn f (D \ {0}))
    (hrat : (fun j => (D \ {0}).indicator f (ratC j)) = fun j => (D \ {0}).indicator (chart p v k) (ratC j)) {b : DiskField}
    (hb : redD (ps p) b = (one p k).rechart (ps p) 1 k)
    (hF : ∀ m : ℤ, Fine p.q (ps p).a Ω Z (seedPts f w) f (turnF ((ps p).r / (2 * π)) (p.d + m * (ps p).r) (b, rot p v k)))
    {t : ℝ≥0} (ht : 0 < t) (hΩt : radialTip (Y k).W t ∈ Ω) : Clause p.q (ps p).a Ω Z (Y k).W (φ k) t := by
  have hrd : reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1) := (tip_of_nice hk.nice 1).1
  have he : EqOn f (chart p v k) (D \ {0}) := chart_of_rat hfc (chart_diff hrd (v := v)).continuousOn hrat
  have hg : (one p k).generated := fun s => (hk.nice.full.can.2 s).1
  obtain ⟨m, hm⟩ := off_of_matches hp hg hk.field hb
  obtain ⟨h1, h2⟩ := hF m
  have hs := seedPts_congr he hfi w
  have h3 := h1.congr he hm.symm
  rw [hs] at h3
  have h4 := clause_off Subset.rfl hm (hk.follow h3 t ht (hΩD hΩt))
  rw [← hs] at h4
  exact clause_off hΩD hm.symm (h2 _ hk.gen t ht hΩt h4)

/-- **The samples with a time at which the path does not follow the rays from `Z`** (among the good ones). -/
def Bad (p : PairParameters) (Y : Smp p → Radial) (φ : Smp p → DiskField) (Ω : Set ℂ) (Z : ℕ → ℂ) (S : Set (Smp p)) : Set (ℝ≥0 × S) :=
  {x | 0 < x.1 ∧ radialTip (Y x.2).W x.1 ∈ Ω ∧ ¬ClauseQ p.q (ps p).a Ω Z (Y x.2).W (φ x.2) x.1}

theorem measurableSet_bad {p : PairParameters} (hp : p.good) {Y : Smp p → Radial} {φ : Smp p → DiskField} (hYm : Measurable Y) (hφm : Measurable φ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0}) (Z : ℕ → ℂ) {S : Set (Smp p)} (hS : ∀ k ∈ S, AllGen (Y k).W) : MeasurableSet (Bad p Y φ Ω Z S) := by
  let P : S → Path := fun k => ⟨(Y k).W, (hS k k.2).cont⟩
  have hP : Measurable P := ContinuousMap.measurable_iff_eval.2 fun t => (N21_2Fin.measurable_radW t).comp (hYm.comp measurable_subtype_coe)
  have hA : ∀ k, AllGen fun t => P k t := fun k => hS k k.2
  have hpg := (IGBlueprint.n28_3 p.q 0 0 hp.1 (N79_1.flow_zero hp.1)).2.2.1
  have hcl := measurable_clauseF hP hA hp.1 hpg (ps p).a (hΩD.trans sdiff_subset) Z
  have hT : Measurable fun x : ℝ≥0 × S => (x.1, x.2, φ x.2) :=
    measurable_fst.prodMk (measurable_snd.prodMk (hφm.comp (measurable_subtype_coe.comp measurable_snd)))
  have h1 : MeasurableSet {x : ℝ≥0 × S | 0 < x.1} := measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {x : ℝ≥0 × S | radialTip (fun t => P x.2 t) x.1 ∈ Ω} := hΩ.measurableSet.preimage (measurable_tip hP hA)
  have h3 : MeasurableSet {x : ℝ≥0 × S | ¬ClauseQ p.q (ps p).a Ω Z (fun t => P x.2 t) (φ x.2) x.1} := measurableSet_setOfPred.2 ((hcl.comp hT).not)
  exact h1.inter (h2.inter h3)

/-- **`ForeRunStep` from parts 1 and 2 and from the change of fixed seeds.** -/
theorem foreRunStep_of_swap (h1 : ForeHeightStep) (h2 : ForeCoverStep) (hsw : SeedSwapStep) : N79_1Fog.ForeRunStep := by
  intro p hp v Y φ hYm hφm hY hM hJ Ω hΩ hΩD Z hZ
  have hs := ps_good hp
  have hr := N21_2.seed_r_pos hs
  have i0 := prob hp
  have hv := one_version hp
  have hT : Measurable fun k : Smp p => ((one p k, k) : PlanePair (ps p)) := hv.1.prodMk measurable_id
  have i1 : IsProbabilityMeasure (entrance (ps p)) := by
    rw [N29_1.entrance_eq_map hs hv]; exact (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 i0
  set w : ℕ → ℂ := TopologicalSpace.denseSeq ℂ with hw
  have hpl := ae_clause_of_moves h1 h2 hp hYm hφm hY hM hJ (TopologicalSpace.denseRange_denseSeq ℂ)
  obtain ⟨Φ, hΦm, hΦ⟩ := N79_1RecChart.exists_measurable_recChart
  obtain ⟨K, hG, hK⟩ := N28_4Fin.disk_restart hs 1
  -- the reading of the sample
  have hrd := measurable_rd (r := (ps p).r) v hΦm
  have hRm : AEMeasurable (fun k : Smp p => rd v Φ (stub p k, (one p k).rechart (ps p) 1 k)) (wpField (ps p).r) := by
    have h := hrd.comp_aemeasurable (hG.1.prodMk hG.2.1)
    rw [N29_1.entrance_eq_map hs hv] at h
    exact h.comp_measurable hT
  -- the good samples
  have hok : ∀ᵐ k ∂wpField (ps p).r, Ok p v Y φ w k ∧ rd v Φ (stub p k, (one p k).rechart (ps p) 1 k) = hRm.mk _ k := by
    filter_upwards [hpl, hM, ae_allGen hp hYm hφm hY hJ, ae_one hp (N28_4Fin.ae_nice hs hp.1.2), hRm.ae_eq_mk] with k c1 c2 c3 c4 c5
    exact ⟨⟨c1, c2, c3, c4⟩, c5⟩
  obtain ⟨S, hSm, hS, hSa⟩ := exists_good hok
  have t1 := std_plane hr
  have t2 : StandardBorelSpace S := hSm.standardBorel
  obtain ⟨tF, hbF, hpF⟩ := (std_punctured hr).polish
  letI := tF
  haveI := hbF
  haveI := hpF
  have hB := measurableSet_bad hp hYm hφm hΩ hΩD Z (S := S) fun k hk => (hS k hk).1.gen
  have hA : AnalyticSet ((fun x : ℝ≥0 × S => hRm.mk _ x.2) '' Bad p Y φ Ω Z S) :=
    hB.analyticSet_image (hRm.measurable_mk.comp (measurable_subtype_coe.comp measurable_snd))
  have hread : ∀ k ∈ S, hRm.mk _ k = ((fun j => (D \ {0}).indicator (chart p v k) (ratC j)), rot p v k, (one p k).rechart (ps p) 1 k) := fun k hk => by
    rw [← (hS k hk).2, rd_stub (hS k hk).1.nice.full.can hΦ]
  -- the fibres
  have hne : Nonempty (ModField punctured (ps p).r) := ⟨reduceField _ 0⟩
  have hfib : ∀ᵐ z ∂(entrance (ps p)).map (fun x => x.1.record (ps p).ρ 1), ∀ᵐ y ∂K z, rd v Φ (z, y) ∉ (fun x : ℝ≥0 × S => hRm.mk _ x.2) '' Bad p Y φ Ω Z S := by
    filter_upwards [hK] with z ⟨_, _, hz⟩
    rw [hz]
    have i2 := N25_2.isProbabilityMeasure_gffLaw N21_1Pair.diskWin_admissible
      ((N79_1Fst.harm_contOn z.2.2 (ps p).q (ps p).C).locallyIntegrableOn (μ := volume) dWin.isOpen.measurableSet)
    refine ae_map_analytic (N40_2Rep.measurable_redD (ps p)) (c := fun y => rd v Φ (z, y)) (hrd.comp measurable_prodMk_left) hA ?_
    by_cases hex : ∃ k₀ ∈ S, (fun j => (D \ {0}).indicator (chart p v k₀) (ratC j)) = fun j => Φ (z, cis (rv v z) * ratC j)
    swap
    · refine Eventually.of_forall fun b => ?_
      rintro ⟨x, -, hx⟩
      have h3 := (hread x.2 x.2.2).symm.trans hx
      exact hex ⟨x.2, x.2.2, congrArg Prod.fst h3⟩
    obtain ⟨k₀, hk₀, h0⟩ := hex
    have hd0 : reciprocalDisk ((one p k₀).trace 1) 1 ((one p k₀).inv 1) := (tip_of_nice (hS k₀ hk₀).1.nice 1).1
    have hMh : Harmonic (points dWin) (z.2.2.harmonic (ps p).q (ps p).C) := by
      rw [N21_1Pair.points_diskWin]; exact N24_2Fin.harmonic_word _ _ _
    filter_upwards [ae_fine hsw hp.1 (ps p).a (chart_diff hd0 (v := v)) (chart_inj hd0) (fun u hu => chart_ne hd0 hu) (seedPts (chart p v k₀) w) Z hΩ hΩD hZ hMh
      ((ps p).r / (2 * π)) (rv v z) (fun m => p.d + m * (ps p).r)] with b hb
    rintro ⟨⟨t, k⟩, ⟨ht, hΩt, hn⟩, hx⟩
    have h3 := (hread k k.2).symm.trans hx
    have e1 := congrArg Prod.fst h3
    have e2 : rot p v k = rv v z := congrArg (fun q => q.2.1) h3
    have e3 : (one p k).rechart (ps p) 1 k = redD (ps p) b := congrArg (fun q => q.2.2) h3
    refine hn (clauseQ_of_clause (hS k k.2).1.gen (not_bad hp hΩD (hS k k.2).1 (chart_diff hd0 (v := v)).continuousOn (chart_inj hd0) (h0.trans e1.symm) e3.symm ?_ ht hΩt))
    rw [e2]; exact hb
  have hmain := ae_one hp (N79_1GivenNull.ae_of_given_analytic hG hrd hA hfib)
  filter_upwards [hmain, hSa] with k hk hkS t ht hΩt
  rw [fore_strength hp]
  by_contra hn
  refine hk ⟨(t, ⟨k, hkS⟩), ⟨ht, hΩt, fun h => hn (clause_of_clauseQ h)⟩, ?_⟩
  exact (hS k hkS).2.symm

end IGBlueprint.Lib.N79_1Fch
