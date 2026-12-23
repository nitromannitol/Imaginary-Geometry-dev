import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.Lib.N79_1RingVersion
import IGBlueprint.Lib.N79_1PullCode
import IGBlueprint.Lib.N79_1Cover
import IGBlueprint.Lib.N79_1EdgeLog
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_5FinLRRead
import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1FieldCode
import IGBlueprint.Lib.N79_1ImageAe
import IGBlueprint.Lib.N79_1RingMarked
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N79_1GrowthSelect
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N79_1StubPrefix
import IGBlueprint.Lib.N79_1PrefixLine
import IGBlueprint.Lib.N15_3Return
import IGBlueprint.Lib.N79_1StubAfter
import IGBlueprint.Lib.N79_1RingEdge
import IGBlueprint.Lib.N79_1TipTurn
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N26_1FinPast






section
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace IGBlueprint.AnnularCut

end IGBlueprint.AnnularCut
end
end

section
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Root812I
open IGBlueprint IGBlueprint.AnnularCut
attribute [-instance] curveTopology

/-- The cut of modulus `s`, for the trials of countably many experiments: one Borel function of (data cut, crossing)
and one of (observation, paths) which, for almost every successful trial of each experiment, give the growth of the
data cut, agree on the trial, and have the initial part of the first path as stub. -/
def GrowthAlong (p : PairParameters) : Prop :=
  ∀ R : ℕ → Measure OuterTrial, (∀ n, IsFiniteMeasure (R n)) → (∀ n, OuterTrial.observationKernel p (R n)) →
  (∀ n, ∀ᵐ x ∂ R n, x.success → stubGeometry x.full.1) →
  (∀ n, ∀ᵐ x ∂ R n, x.success → Lib.N15_3R.NoReturn x.full.1) →
  ∃ (Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut)
    (cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut),
    (∀ s, Measurable (Ψ s)) ∧ (∀ s, Measurable (cutAt s)) ∧
    ∀ (s : ℝ) (n : ℕ), ∀ᵐ x ∂ R n, x.success → s ∈ Ioo 0 x.data.modulus →
      (∀ᵐ h ∂x.data.gaussian p, x.data.crossing (x.data.experiment p h) →
        x.data.unselectedGrowth p s h = Ψ s (x.data, x.data.experiment p h)) ∧
      Ψ s (x.data, x.crossing) = cutAt s (x.observation, x.full) ∧
      (stubGeometry x.full.1 →
        (cutAt s (x.observation, x.full)).stub =
          orderedPrefix x.full.1 (cutAt s (x.observation, x.full)).time)

end IGBlueprint.Root812I
end
end

/-! ## 79.1 over `GrowthAlong`: one Borel growth for a sequence of experiments (igc-c3) -/

section
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.QMeas
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
attribute [-instance] curveTopology
attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
set_option synthInstance.maxSize 1000 in
/-- Records78Check `outer_standard`. -/
theorem outer_standard : StandardBorelSpace OuterObservation :=
  Lib.N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)


instance : StandardBorelSpace OuterObservation := outer_standard

/-- s4: the line continues the generated ray of the stub. -/
def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t


/-- PIECE D (s4, the lines). -/
def DrivenLines (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A, I.lineBefore p h false A → Driven I A


/-- PIECE G (`growth_det`, tasks/79.1/GrowthDetRoot; its three open pieces are s2's). -/
def Determined (p : PairParameters) : Prop :=
  ∀ (I J J' : AnnularCut) (h : Fld I.window) (u : ℝ) (A A' : Curve), I.marked → I.separated →
    I.lineBefore p h false A → I.lineBefore p h false A' → Driven I A → Driven I A' →
    (A.Prefix A' ∨ A'.Prefix A) → I.growthCut A u J → I.growthCut A' u J' → J = J'


set_option synthInstance.maxSize 1000 in
/-- Records78Check `cut_standard`. -/
theorem cut_standard : StandardBorelSpace AnnularCut :=
  Lib.N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)


instance : StandardBorelSpace AnnularCut := cut_standard

theorem measurable_cut : Measurable (fun J : AnnularCut =>
    (J.outer, J.stub, J.time, J.modulus, J.driver, J.force)) := comap_measurable _


theorem cut_modulus : Measurable (fun J : AnnularCut => J.modulus) := measurable_cut.snd.snd.snd.fst

theorem cut_driver : Measurable (fun J : AnnularCut => J.driver) := measurable_cut.snd.snd.snd.snd.fst

theorem value_pt (w : ℂ) : value (pt w) = w := rfl

theorem pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rfl

/-- The part of `lineBefore` that does not read the field. -/
def basicLine (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base


/-- PIECE: on a marked cut, "`J` is the cut grown along `A` to level `s`" is an analytic relation. -/
def GrowthAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (Q : Set ((((AnnularCut × ℝ) × Curve) × AnnularCut) × Y)), MeasurableSet Q ∧
    ∀ (I J : AnnularCut) (s : ℝ) (A : Curve), I.marked → basicLine I A →
      (I.growthCut A s J ↔ ∃ y, ((((I, s), A), J), y) ∈ Q)


theorem measurableSet_basicLine : ∃ M : Set (AnnularCut × Curve), MeasurableSet M ∧
    ∀ I A, 0 < I.modulus → ((I, A) ∈ M ↔ basicLine I A) := by
  set Z := AnnularCut × Curve
  have hrun : ∀ t : ℝ, Measurable fun q : Z => q.2.run t := fun t =>
    N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_snd)
  have hmod : Measurable fun q : Z => q.1.modulus := cut_modulus.comp measurable_fst
  have hre : ∀ t : ℝ, Measurable fun q : Z => (value (q.2.run t)).re := fun t =>
    Complex.measurable_re.comp (N79_1Cross.measurable_value.comp (hrun t))
  have hstart : Measurable fun q : Z => q.1.start false :=
    OnePoint.continuous_coe.measurable.comp
      ((Complex.measurable_ofReal.comp (cut_driver.comp measurable_fst)).mul_const _)
  have htr : MeasurableSet {q : Z | pole ∈ q.2.trace} :=
    measurable_snd (N15_3.measurableSet_mem_trace' pole)
  obtain ⟨DQ, hDQ, hDQd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  refine ⟨{q | q.2.Simple} ∩ {q | q.2.run 0 = q.1.start false} ∩
    ({q | q.2.run 1 ≠ pole} ∩ {q | 0 < (value (q.2.run 1)).re} ∩ {q | (value (q.2.run 1)).re < q.1.modulus}) ∩
    ({q | pole ∈ q.2.trace}ᶜ ∩ ⋃ r : ℚ, ({q : Z | (r : ℝ) < q.1.modulus} ∩ ⋂ t ∈ DQ,
      {q : Z | 0 ≤ (value (q.2.run (t : ℝ))).re ∧ (value (q.2.run (t : ℝ))).re ≤ r})), ?_, fun I A hm => ?_⟩
  · refine (((measurable_snd N15_6P.measurableSet_simple).inter (measurableSet_eq_fun (hrun 0) hstart)).inter
      ((((hrun 1) (measurableSet_singleton pole)).compl.inter (measurableSet_lt measurable_const (hre 1))).inter
        (measurableSet_lt (hre 1) hmod))).inter (htr.compl.inter (MeasurableSet.iUnion fun r => ?_))
    exact (measurableSet_lt measurable_const hmod).inter (MeasurableSet.biInter hDQ fun t _ =>
      (measurableSet_le measurable_const (hre t)).inter (measurableSet_le (hre t) measurable_const))
  have hfin : A.finish ∈ I.strip ↔
      A.run 1 ≠ pole ∧ 0 < (value (A.run 1)).re ∧ (value (A.run 1)).re < I.modulus := by
    constructor
    · rintro ⟨w, hw, he⟩
      change A.run 1 ≠ pole ∧ 0 < (value A.finish).re ∧ (value A.finish).re < I.modulus
      change A.finish ≠ pole ∧ _
      rw [← he, value_pt]
      exact ⟨OnePoint.coe_ne_infty _, hw.1, hw.2⟩
    · rintro ⟨hn, h0, h1⟩
      exact ⟨value A.finish, ⟨h0, h1⟩, pt_value hn⟩
  have htrace : A.trace ⊆ I.strip ∪ I.base ↔ pole ∉ A.trace ∧ ∃ r : ℚ, (r : ℝ) < I.modulus ∧
      ∀ t ∈ DQ, 0 ≤ (value (A.run (t : ℝ))).re ∧ (value (A.run (t : ℝ))).re ≤ r := by
    have hc : pole ∉ A.trace → Continuous fun t : unitInterval => (value (A.run (t : ℝ))).re := by
      intro hp
      have hn : ∀ t : unitInterval, A.run (t : ℝ) ≠ pole := fun t h' => hp ⟨t, t.2, h'⟩
      refine Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun t => ?_)
      have h1 : ContinuousAt (fun t : unitInterval => A.run (t : ℝ)) t :=
        ((N79_1Cross.continuous_run A).comp continuous_subtype_val).continuousAt
      have h2 : ContinuousAt value (A.run (t : ℝ)) := by
        rw [← pt_value (hn t)]
        exact OnePoint.continuousAt_coe.2 continuousAt_id
      exact ContinuousAt.comp (f := fun t : unitInterval => A.run (t : ℝ)) h2 h1
    constructor
    · intro h
      have hp : pole ∉ A.trace := fun hp => by
        rcases h hp with ⟨w, -, he⟩ | ⟨w, -, he⟩ <;> exact OnePoint.coe_ne_infty _ he
      have hb : ∀ t : unitInterval, 0 ≤ (value (A.run (t : ℝ))).re ∧ (value (A.run (t : ℝ))).re < I.modulus := by
        intro t
        have hmem : A.run (t : ℝ) ∈ A.trace := mem_image_of_mem _ t.2
        rcases h hmem with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
        all_goals rw [← he, value_pt]
        · exact ⟨hw.1.le, hw.2⟩
        · exact ⟨le_of_eq hw.symm, lt_of_eq_of_lt hw hm⟩
      obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hc hp).continuousOn
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (hb t₀).2
      exact ⟨hp, r, hr2, fun t _ => ⟨(hb t).1, (ht₀ (mem_univ t)).trans hr1.le⟩⟩
    · rintro ⟨hp, r, hr, h⟩
      have hcl : IsClosed {t : unitInterval | 0 ≤ (value (A.run (t : ℝ))).re ∧
          (value (A.run (t : ℝ))).re ≤ (r : ℝ)} :=
        (isClosed_le continuous_const (hc hp)).inter (isClosed_le (hc hp) continuous_const)
      rintro _ ⟨t, ht, rfl⟩
      have h3 := (hcl.closure_subset_iff.2 fun d hd => h d hd) (hDQd ⟨t, ht⟩)
      have h4 := pt_value (x := A.run t) (fun h' => hp ⟨t, ht, h'⟩)
      rcases h3.1.eq_or_lt with h0 | h0
      · exact Or.inr ⟨_, h0.symm, h4⟩
      · exact Or.inl ⟨_, ⟨h0, h3.2.trans_lt hr⟩, h4⟩
  unfold basicLine
  rw [hfin, htrace]
  simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7⟩
    exact ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7⟩
  · rintro ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7⟩
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7⟩


/-- PIECE (node 79.1, `n79_1`): what is used of it, at good cuts. -/
def Node79 (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p →
    IsFiniteMeasure (I.gaussian p) ∧ I.twoGraphs p (I.experiment p) ∧ 0 < I.successProbability p ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧ ∀ s ∈ Ioo 0 I.modulus, I.growsAlong p s

/-- PIECE `CrossNull` (closed: FieldCodeRoot3). -/
def CrossNull (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated →
    NullMeasurableSet {h | I.crossing (I.experiment p h)} (I.gaussian p)

/-- A set whose preimage is null measurable is null measurable for the image. -/
theorem nm_map {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] {μ : Measure α} [IsFiniteMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) {s : Set β} (h : NullMeasurableSet (f ⁻¹' s) μ) :
    NullMeasurableSet s (μ.map f) := by
  let _i := upgradeStandardBorel β
  set g := hf.mk f with hg
  have hgm : Measurable g := hf.measurable_mk
  have h' : NullMeasurableSet (g ⁻¹' s) μ := by
    refine h.congr ?_
    filter_upwards [hf.ae_eq_mk] with x hx
    exact congrArg (fun y => y ∈ s) hx
  obtain ⟨B, hBs, hBm, hB⟩ := h'.exists_measurable_subset_ae_eq
  obtain ⟨B', hBs', hBm', hB'⟩ := h'.compl.exists_measurable_subset_ae_eq
  have hd : Disjoint (g '' B) (g '' B') := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    have h1 : g x ∈ s := hBs hx
    have h2 : g x' ∉ s := hBs' hx'
    rw [e] at h2
    exact h2 h1
  obtain ⟨C, hC1, hC2, hCm⟩ :=
    (hBm.analyticSet_image hgm).measurablySeparable (hBm'.analyticSet_image hgm) hd
  refine hCm.nullMeasurableSet.congr ?_
  have hae : ∀ᵐ x ∂μ, (g x ∈ C) = (g x ∈ s) := by
    filter_upwards [hB.mem_iff, hB'.mem_iff] with x a b
    refine propext ?_
    by_cases hx : g x ∈ s
    · exact iff_of_true (hC1 ⟨x, a.2 hx, rfl⟩) hx
    · exact iff_of_false (fun hC => Set.disjoint_left.1 hC2 ⟨x, b.2 hx, rfl⟩ hC) hx
  have := Lib.N79_1Image.ae_map_of_standard (P := fun y => (y ∈ C) = (y ∈ s))
    hgm.aemeasurable hae
  rw [Measure.map_congr hf.ae_eq_mk]
  exact this

/-- PIECE: a crossing first line has initial parts arbitrarily close to the whole which are lines
before the level. -/
def CrossPrefix (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → ∀ᵐ h ∂I.gaussian p,
    I.crossing (I.experiment p h) → ∀ T < (1 : ℝ), ∃ r ∈ Ioo T 1,
      I.lineBefore p h false ((I.experiment p h).1.part 0 r)

/-- `modulus_falls` (s2, tasks/79.1/GrowthEdgeRoot), with `LineData` and `stubAfter` written out. -/
def ModulusFalls : Prop :=
  ∀ (I J J' : AnnularCut) (A : Curve) (T T' : ℝ), I.marked →
    (A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base) →
    Driven I A → 0 < T → T < T' → T' < 1 → J.marked → J'.marked → J.outer = I.outer → J'.outer = I.outer →
    J.stub = I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)) →
    J'.stub = I.stub.join ((A.part 0 T').map (I.logPoint ∘ value)) → J'.modulus < J.modulus

/-- PIECE: the lift of the driver and of the force of the grown cut is fixed by the observation and the paths. -/
def SameLift : Prop :=
  ∀ x x' : OuterTrial, x.success → x'.success → stubGeometry x.full.1 → Lib.N15_3R.NoReturn x.full.1 → pole ∉ x.crossing.1.trace →
    pole ∉ x'.crossing.1.trace → x.observation = x'.observation → x.full = x'.full →
    ∀ (s : ℝ) (J J' : AnnularCut), x.data.growthCut x.crossing.1 s J → x'.data.growthCut x'.crossing.1 s J' →
      J.stub = J'.stub → J.modulus = J'.modulus → J.driver = J'.driver ∧ J.force = J'.force

/-- On successful trials the grown cut is determined by the outer observation and the paths. -/
def SameCut : Prop :=
  ∀ (s : ℝ) (x x' : OuterTrial), x.success → x'.success → stubGeometry x.full.1 → Lib.N15_3R.NoReturn x.full.1 → pole ∉ x.crossing.1.trace →
    pole ∉ x'.crossing.1.trace → x.observation = x'.observation → x.full = x'.full → ∀ J J',
    x.data.growthCut x.crossing.1 s J → x'.data.growthCut x'.crossing.1 s J' → J = J'

/-- PIECE: the grown cut's stub is the initial part of the first path. -/
theorem trial_standard : StandardBorelSpace OuterTrial := by
  have := outer_standard
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  exact Lib.N79_1Std.standard_of_observed
    (fun T : OuterTrial =>
      (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩)
    (fun _ => rfl) (fun _ => rfl)

theorem growth_full (I J : AnnularCut) (A : Curve) (s r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h : I.growthCut (A.part 0 r) s J) : I.growthCut A s J := by
  obtain ⟨ho, hm, hmod, ht, hp, T, hT, hstub, hg⟩ := h
  have hrI : r ∈ unitInterval := Ioo_subset_Icc_self hr
  have e := Lib.N1_1.part_part A hrI (Ioo_subset_Icc_self hT)
  refine ⟨ho, hm, hmod, ht, hp, r * T, ⟨mul_pos hr.1 hT.1, ?_⟩, ?_, ?_⟩
  · exact lt_of_le_of_lt (mul_le_of_le_one_right hr.1.le hT.2.le) hr.2
  · rw [← e]
    exact hstub
  · rw [← e]
    exact hg

/-- Growth along a line is growth along every initial part which is long enough. -/
theorem growth_part (I J : AnnularCut) (A : Curve) (s : ℝ) (h : I.growthCut A s J) :
    ∃ T ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo T 1, I.growthCut (A.part 0 r) s J := by
  obtain ⟨ho, hm, hmod, ht, hp, T, hT, hstub, hg⟩ := h
  refine ⟨T, hT, fun r hr => ?_⟩
  have hr0 : 0 < r := hT.1.trans hr.1
  have hq : T / r ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hT.1 hr0, (div_lt_one hr0).2 hr.1⟩
  have e := Lib.N1_1.part_part A (show r ∈ unitInterval from ⟨hr0.le, hr.2.le⟩)
    (Ioo_subset_Icc_self hq)
  rw [mul_div_cancel₀ T hr0.ne'] at e
  refine ⟨ho, hm, hmod, ht, hp, T / r, hq, ?_, ?_⟩
  · rw [e]
    exact hstub
  · rw [e]
    exact hg

theorem prefix_parts (A : Curve) {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (hr' : r' ≤ 1) :
    (A.part 0 r).Prefix (A.part 0 r') := by
  have hr0 : 0 < r' := hr.trans_le h
  have hq : r / r' ∈ unitInterval := ⟨(div_pos hr hr0).le, (div_le_one hr0).2 h⟩
  refine ⟨r / r', hq, ?_⟩
  have e := Lib.N1_1.part_part A (show r' ∈ unitInterval from ⟨hr0.le, hr'⟩) hq
  rwa [mul_div_cancel₀ r hr0.ne'] at e

/-- The line of a marked cut, or its stopped constant, never passes through the point at infinity. -/
theorem pole_notMem_line {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A : Curve}
    (hA : I.lineOrConst p h s A) : pole ∉ A.trace := by
  have hpt : ∀ S : Set ℂ, pole ∉ pt '' S := by
    rintro S ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  rcases hA with hg | ⟨rfl, -⟩
  · intro hp
    rcases hg.2.2.2.2.1 hp with (h1 | h1) | h1
    · exact hpt _ h1
    · exact hpt _ h1
    · exact hpt _ h1
  · rintro ⟨t, ht, he⟩
    have h1 : (Curve.const (I.start s)).run t = I.start s :=
      Lib.N5_2Fin.run_const (q := I.start s) (F := fun _ => I.start s) (fun _ => rfl) t ht
    rw [h1] at he
    exact OnePoint.coe_ne_infty _ he

theorem crossPrefix_of (p : PairParameters) (h79 : Node79 p) : CrossPrefix p := by
  intro I hm hs hma
  have h := h79 I hm hs hma
  filter_upwards [h.2.1.2] with f hf hcross T hT
  set A := (I.experiment p f).1 with hAdef
  have hmod : (0 : ℝ) < I.modulus := hm.2.2.2.1
  have hfinE : A.finish ∈ I.oneEdge := (hcross.1.1 false).2.2.1
  have hnotbase : ∀ z : ℂ, z.re = I.modulus → (pt z : Sph) ∉ I.base := by
    rintro z hz ⟨w, hw, he⟩
    have : w = z := OnePoint.coe_injective he
    subst this
    have h0 : w.re = 0 := hw
    rw [h0] at hz
    exact hmod.ne hz
  have hg : I.graphAt p f false A := by
    rcases hf.1 with hg | ⟨hc, -⟩
    · exact hg
    exfalso
    have h1 : A.finish = I.start false := by
      rw [hc]
      exact Lib.N5_2Fin.run_const (q := I.start false) (F := fun _ => I.start false) (fun _ => rfl) 1
        (by simp)
    rw [h1] at hfinE
    obtain ⟨z, hz, he⟩ := hfinE
    refine hnotbase z hz ⟨_, ?_, he.symm⟩
    simp [Complex.mul_re]
  obtain ⟨hsimp, hstart, -, hfirst, htr, hfol⟩ := hg
  have hbefore : ∀ u ∈ unitInterval, u < 1 → A.run u ∉ I.oneEdge := by
    intro u hu h1 hmem
    have : A.firstTime I.oneEdge ≤ u := by
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hu, hmem⟩)
      rintro v (rfl | hv)
      · exact zero_le_one
      · exact hv.1.1
    rw [hfirst] at this
    exact h1.not_ge this
  obtain ⟨r, hr, hrb⟩ : ∃ r ∈ Ioo (max T 0) 1, A.run r ∉ I.base := by
    obtain ⟨z, hz, he⟩ := hfinE
    set W : Set Sph := pt '' {w : ℂ | I.modulus / 2 < w.re} with hW
    have hWo : IsOpen W :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re)
    have h1 : A.run 1 ∈ W := by
      refine ⟨z, ?_, he⟩
      show I.modulus / 2 < z.re
      rw [show z.re = I.modulus from hz]
      linarith
    have h2 : ∀ᶠ u in 𝓝[<] (1 : ℝ), A.run u ∈ W :=
      nhdsWithin_le_nhds (((Lib.N17_2Window.continuous_run A).tendsto 1).eventually_mem (hWo.mem_nhds h1))
    have h3 : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Ioo (max T 0) 1 :=
      Ioo_mem_nhdsLT (max_lt hT zero_lt_one)
    obtain ⟨r, hrW, hr⟩ := (h2.and h3).exists
    refine ⟨r, hr, ?_⟩
    obtain ⟨w, hw, hwe⟩ := hrW
    rw [← hwe]
    rintro ⟨v, hv, hve⟩
    have : v = w := OnePoint.coe_injective hve
    subst this
    have h0 : v.re = 0 := hv
    have hw' : I.modulus / 2 < v.re := hw
    linarith
  have hr0 : 0 < r := (le_max_right T 0).trans_lt hr.1
  have hrI : r ∈ unitInterval := ⟨hr0.le, hr.2.le⟩
  have h0I : (0 : ℝ) ∈ unitInterval := by simp
  refine ⟨r, ⟨(le_max_left T 0).trans_lt hr.1, hr.2⟩, ?_⟩
  have hsub : ∀ u ∈ unitInterval, u ≤ r → A.run u ∈ I.strip ∪ I.base := by
    intro u hu hur
    rcases htr ⟨u, hu, rfl⟩ with h1 | h1
    · exact h1
    · exact absurd h1 (hbefore u hu (hur.trans_lt hr.2))
  obtain ⟨φ, hφ0, hφ1, hφm, hφI, hφs, hφr, hφp⟩ := Lib.N79_1PrefixLine.simple_clock hsimp h0I hrI hr0
  simp only [zero_add, sub_zero] at hφr hφp
  set B := A.part 0 r with hB
  have hclock : ∀ (β a : ℝ) (b : ℝ), β ∈ unitInterval → 0 ≤ a → a ≤ r * β → r * β < b → β < 1 →
      b ≤ 1 → ∀ R : Curve, (A.part a b).subarc R →
        ∃ b', r * β < b' ∧ b' ≤ b ∧ b' < r ∧ a / r ∈ unitInterval ∧ b' / r ∈ unitInterval ∧
          φ β < φ (b' / r) ∧ φ (b' / r) < 1 ∧ (B.part (φ (a / r)) (φ (b' / r))).subarc R := by
    intro β a b hβ ha haβ hβb hβ1 hb R hR
    have hrβ : r * β < r := by nlinarith
    set b' := min b ((r * β + r) / 2) with hb'
    have h1 : r * β < b' := lt_min hβb (by linarith)
    have h2 : b' < r := (min_le_right _ _).trans_lt (by linarith)
    have hab' : a < b' := haβ.trans_lt h1
    have hrb0 : 0 ≤ b' := ha.trans hab'.le
    have haI : a / r ∈ unitInterval :=
      ⟨div_nonneg ha hr0.le, (div_le_one hr0).2 (hab'.le.trans h2.le)⟩
    have hbI : b' / r ∈ unitInterval := ⟨div_nonneg hrb0 hr0.le, (div_le_one hr0).2 h2.le⟩
    have hβb' : β < b' / r := (lt_div_iff₀ hr0).2 (by rw [mul_comm]; exact h1)
    have hb'1 : b' / r < 1 := (div_lt_one hr0).2 h2
    refine ⟨b', h1, min_le_left _ _, h2, haI, hbI, hφm hβ hbI hβb', ?_, ?_⟩
    · rw [← hφ1]
      exact hφm hbI (by simp) hb'1
    · rw [hφp _ haI _ hbI (div_le_div_of_nonneg_right hab'.le hr0.le), mul_div_cancel₀ _ hr0.ne',
        mul_div_cancel₀ _ hr0.ne']
      exact Lib.N79_1PrefixLine.subarc_part hsimp ha hb le_rfl hab' (min_le_left _ _) hR
  refine ⟨Lib.N79_1PrefixLine.simple_part hsimp h0I hrI hr0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB, Lib.N1_1J.part_start]
    exact hstart
  · rw [hB, Lib.N1_1J.part_finish]
    rcases hsub r hrI le_rfl with h1 | h1
    · exact h1
    · exact absurd h1 hrb
  · rintro y ⟨t, ht, rfl⟩
    obtain ⟨β, hβ, rfl⟩ := hφs ht
    rw [hφr β hβ]
    exact hsub _ ⟨mul_nonneg hr0.le hβ.1, (mul_le_of_le_one_right hr0.le hβ.2).trans hrI.2⟩
      (mul_le_of_le_one_right hr0.le hβ.2)
  · intro t ht hstrip
    obtain ⟨β, hβ, rfl⟩ := hφs ⟨ht.1.le, ht.2.le⟩
    have hβ0 : β ≠ 0 := fun e => ht.1.ne' (by rw [e, hφ0])
    have hβ1 : β ≠ 1 := fun e => ht.2.ne (by rw [e, hφ1])
    have hβlt : β < 1 := lt_of_le_of_ne hβ.2 hβ1
    have hβpos : 0 < β := lt_of_le_of_ne hβ.1 hβ0.symm
    rw [hφr β hβ] at hstrip
    obtain ⟨c, z, δ, η, ε, a, b, hc, hz, hδ, hη, hε, hzV, hU, ha, hat, htb, hb, hR⟩ :=
      hfol.1 (r * β) ⟨mul_pos hr0 hβpos, (mul_le_of_le_one_right hr0.le hβ.2).trans_lt hr.2⟩ hstrip
    obtain ⟨b', h1, -, h2, haI, hbI, h3, h4, h5⟩ := hclock β a b hβ ha.le hat.le htb hβlt hb.le _ hR
    have hlt : a / r < β := (div_lt_iff₀ hr0).2 (by rw [mul_comm]; exact hat)
    refine ⟨c, z, δ, η, ε, φ (a / r), φ (b' / r), hc, hz, hδ, hη, hε, hzV, hU, ?_,
      hφm haI hβ hlt, h3, h4, h5⟩
    rw [← hφ0]
    exact hφm h0I haI (div_pos ha hr0)
  · intro t ht hbase
    obtain ⟨β, hβ, rfl⟩ := hφs ⟨ht.1, ht.2.le⟩
    have hβ1 : β ≠ 1 := fun e => ht.2.ne (by rw [e, hφ1])
    have hβlt : β < 1 := lt_of_le_of_ne hβ.2 hβ1
    rw [hφr β hβ] at hbase
    obtain ⟨c, ε, y, a, b, hε, hεm, hy, hcase, hready, htb, hb, hR⟩ :=
      hfol.2 (r * β) ⟨mul_nonneg hr0.le hβ.1, (mul_le_of_le_one_right hr0.le hβ.2).trans_lt hr.2⟩ hbase
    have ha : 0 ≤ a ∧ a ≤ r * β := by
      rcases hcase with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩
      · rw [h0, h1]
        exact ⟨le_rfl, le_rfl⟩
      · exact ⟨h0.le, h1.le⟩
    obtain ⟨b', h1, -, h2, haI, hbI, h3, h4, h5⟩ := hclock β a b hβ ha.1 ha.2 htb hβlt hb.le _ hR
    refine ⟨c, ε, y, φ (a / r), φ (b' / r), hε, hεm, hy, ?_, hready, h3, h4, h5⟩
    rcases hcase with ⟨h0, h01, hy0⟩ | ⟨h0, h01, x, hx⟩
    · have hβ0 : β = 0 := (mul_eq_zero.1 h0).resolve_left hr0.ne'
      refine Or.inl ⟨by rw [hβ0, hφ0], by rw [h01, zero_div, hφ0], hy0⟩
    · have hlt : a / r < β := (div_lt_iff₀ hr0).2 (by rw [mul_comm]; exact h01)
      refine Or.inr ⟨?_, hφm haI hβ hlt, x, hx⟩
      rw [← hφ0]
      exact hφm h0I haI (div_pos h0 hr0)

/-- The map of the line into the region is continuous on a line that avoids the pole. -/
theorem line_cont {x : OuterTrial} (hx : x.success) (hpole : pole ∉ x.crossing.1.trace) :
    ContinuousOn (x.data.logPoint ∘ value) x.crossing.1.trace := by
  obtain ⟨-, hm, -, -, -, -, hcr, -, -⟩ := hx
  set I := x.data with hI
  set A := x.crossing.1 with hA
  have hmod : (0 : ℝ) < I.modulus := hm.2.2.2.1
  have hext := hm.2.2.2.2.1
  intro y hy
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : y = pole => hpole (h ▸ hy))
  have hmapsto : ∀ z : ℂ, (pt z : Sph) ∈ A.trace →
      pt (Complex.exp (z - (I.modulus : ℂ))) ∈ closure (pt '' AnnularCut.ring I.modulus) := by
    intro z hz
    have h1 : (pt z : Sph) ∈ closure I.strip := (hcr.1.1 false).2.2.2.1 hz
    have h2 : z ∈ closure {v : ℂ | v.re ∈ Ioo 0 I.modulus} := by
      have := OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage
        (s := I.strip) h1
      rwa [show ((↑) : ℂ → Sph) ⁻¹' I.strip = {v : ℂ | v.re ∈ Ioo 0 I.modulus} from
        preimage_image_eq _ OnePoint.coe_injective] at this
    have h3 : MapsTo (fun v : ℂ => Complex.exp (v - (I.modulus : ℂ)))
        {v : ℂ | v.re ∈ Ioo 0 I.modulus} (AnnularCut.ring I.modulus) := by
      intro v hv
      have hv' : 0 < v.re ∧ v.re < I.modulus := hv
      constructor
      · rw [Complex.norm_exp]
        refine Real.exp_lt_exp.2 ?_
        simp only [Complex.sub_re, Complex.ofReal_re]
        linarith [hv'.1]
      · rw [Complex.norm_exp, Real.exp_lt_one_iff]
        simp only [Complex.sub_re, Complex.ofReal_re]
        linarith [hv'.2]
    have h4 := h3.closure (by fun_prop) h2
    exact map_mem_closure OnePoint.continuous_coe h4 (mapsTo_image _ _)
  have hv : ContinuousAt value (pt w) := by
    show ContinuousAt value ((w : OnePoint ℂ))
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id
  have hE : ContinuousWithinAt (fun y => pt (Complex.exp (value y - (I.modulus : ℂ)))) A.trace (pt w) :=
    (OnePoint.continuous_coe.continuousAt.comp
      (Complex.continuous_exp.continuousAt.comp (hv.sub continuousAt_const))).continuousWithinAt
  have hmt : MapsTo (fun y => pt (Complex.exp (value y - (I.modulus : ℂ)))) A.trace
      (closure (pt '' AnnularCut.ring I.modulus)) := by
    intro y' hy'
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : y' = pole => hpole (h ▸ hy'))
    exact hmapsto z hy'
  have hc2 : ContinuousWithinAt I.map (closure (pt '' AnnularCut.ring I.modulus))
      (pt (Complex.exp (w - (I.modulus : ℂ)))) := hext.2 _ (hmt hy)
  exact ContinuousWithinAt.comp (g := I.map)
    (f := fun y => pt (Complex.exp (value y - (I.modulus : ℂ)))) hc2 hE hmt

/-- The stub of the grown cut is the initial part of the ray of the full path. -/
theorem stubPrefix_of {x : OuterTrial} {s : ℝ} {J : AnnularCut} (hx : x.success)
    (hpole : pole ∉ x.crossing.1.trace) (hsg : stubGeometry x.full.1)
    (hg : x.data.growthCut x.crossing.1 s J) : J.stub = orderedPrefix x.full.1 J.time := by
  have hgc0 := line_cont hx hpole
  obtain ⟨-, hm, -, -, hmp, -, hcr, hlog, -⟩ := hx
  set I := x.data with hI
  set F := x.full.1 with hF
  set A := x.crossing.1 with hA
  obtain ⟨-, hJm, -, htime, -, T, hT, hjoin, -⟩ := hg
  obtain ⟨-, -, -, -, -, -, -, ⟨e', he'g, he', -⟩, -⟩ := hJm
  have hmod : (0 : ℝ) < I.modulus := hm.2.2.2.1
  have hext := hm.2.2.2.2.1
  obtain ⟨hpath, hgen, -, hmono, -, -, htop, -⟩ := hsg
  have hgc : ContinuousOn (I.logPoint ∘ value) A.trace := hgc0
  have h0 : I.stub = (coordinateRay F).prefixTo I.time := hmp.1
  have hlog1 : A.map (I.logPoint ∘ value) =
      F.part (F.firstTime {((coordinateRay F).prefixTo I.time).finish})
        (F.firstTime (frontier I.outer.region)) := by
    rw [← h0]
    exact hlog.1
  have hd : F.firstTime (frontier I.outer.region) ∈ Icc (0 : ℝ) 1 := by
    have hbdd : BddBelow (insert (1 : ℝ) {t | t ∈ unitInterval ∧ F.run t ∈ frontier I.outer.region}) := by
      refine ⟨0, ?_⟩
      rintro v (rfl | hv)
      · exact zero_le_one
      · exact hv.1.1
    refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le hbdd (mem_insert _ _)⟩
    rintro v (rfl | hv)
    · exact zero_le_one
    · exact hv.1.1
  have heq : ((coordinateRay F).prefixTo I.time).join ((A.part 0 T).map (I.logPoint ∘ value)) =
      e'.prefixTo J.time := by
    rw [← h0, ← hjoin]
    exact he'
  have := Lib.N79_1StubPrefix.stub_prefix hpath hgen hmono htop hmp.2 he'g hgc hlog1 hd
    ⟨hT.1.le, hT.2.le⟩ htime heq
  rw [he', this]
  rfl

/-- The stub of a marked cut lies in the outer region. -/
theorem stub_in_region {I : AnnularCut} (hm : I.marked) : I.stub.trace ⊆ I.outer.region :=
  fun _ hy => hm.2.1 fun h => (connectedComponentIn_subset _ _ h) hy

/-- An initial part of the path that stays in the outer region ends before the path leaves it. -/
theorem ray_in {I : AnnularCut} (hm : I.marked) {F : Curve} {e : PlaneRay} {κ : ℝ → ℝ}
    (h : Lib.N77_2Fin.Kap e κ) (hpath : e.path = F) {t : ℝ} (hin : (e.prefixTo t).trace ⊆ I.outer.region) :
    κ t < F.firstTime (frontier I.outer.region) ∧ F.run (κ t) ≠ F.run (F.firstTime (frontier I.outer.region)) := by
  have hk := h.mem t
  have hrun : ∀ u ∈ Icc 0 (κ t), F.run u ∈ I.outer.region := by
    intro u hu
    refine hin ?_
    rw [← h.part_eq t, hpath, Lib.N79_1StubPrefix.trace_part_image]
    refine ⟨u / κ t, ⟨div_nonneg hu.1 hk.1.le, (div_le_one hk.1).2 hu.2⟩, ?_⟩
    show F.run (0 + (κ t - 0) * (u / κ t)) = F.run u
    rw [zero_add, sub_zero, mul_div_cancel₀ _ hk.1.ne']
  have hopen : IsOpen I.outer.region :=
    IsOpen.connectedComponentIn
      ((Lib.N5_4.isCompact_trace _).isClosed.union (Lib.N5_4.isCompact_trace _).isClosed).isOpen_compl
  have hpole : F.run 1 ∉ I.outer.region := by
    intro h1
    rw [← hpath, h.run1] at h1
    refine (connectedComponentIn_subset _ _ h1) (Or.inl ?_)
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, hm.1.1⟩
  set d := F.firstTime (frontier I.outer.region) with hd
  have hmem : d ∈ insert (1 : ℝ) {u | u ∈ unitInterval ∧ F.run u ∈ frontier I.outer.region} := by
    refine IsClosed.csInf_mem ?_ (insert_nonempty _ _) ⟨0, ?_⟩
    · rw [insert_eq]
      exact isClosed_singleton.union
        (isClosed_Icc.inter (isClosed_frontier.preimage (Lib.N17_2Window.continuous_run F)))
    · rintro v (rfl | hv)
      · exact zero_le_one
      · exact hv.1.1
  have hout : F.run d ∉ I.outer.region := by
    rcases hmem with h1 | h1
    · rw [h1]; exact hpole
    · have := h1.2
      rw [hopen.frontier_eq] at this
      exact this.2
  refine ⟨?_, fun heq => hout (heq ▸ hrun _ ⟨hk.1.le, le_rfl⟩)⟩
  by_contra hcon
  push Not at hcon
  rcases hmem with h1 | h1
  · rw [h1] at hcon
    exact (not_le.2 hk.2) hcon
  · exact hout (hrun _ ⟨h1.1.1, hcon⟩)

/-- **The grown cut is determined by the observation and the paths**, from the fall of the modulus and the lift of the
driver and the force. -/
theorem sameCut_of (hMF : ModulusFalls) (hSL : SameLift) : SameCut := by
  intro s
  have main : ∀ x x' : OuterTrial, x.success → x'.success → stubGeometry x.full.1 → Lib.N15_3R.NoReturn x.full.1 → pole ∉ x.crossing.1.trace →
      pole ∉ x'.crossing.1.trace → x.observation = x'.observation → x.full = x'.full → ∀ J J',
      x.data.growthCut x.crossing.1 s J → x'.data.growthCut x'.crossing.1 s J' →
      x.data.time ≤ x'.data.time → J = J' := by
    intro x x' hx hx' hsg hnr hp hp' ho hf J J' hg hg' htime
    have hsg' : stubGeometry x'.full.1 := hf ▸ hsg
    have hJ := stubPrefix_of hx hp hsg hg
    have hJ' := stubPrefix_of hx' hp' hsg' hg'
    rw [← hf] at hJ'
    have hgc := line_cont hx hp
    have hxo : x.data.outer = x'.data.outer := by rw [← hx.1, ← hx'.1, ho]
    have hL := hSL x x' hx hx' hsg hnr hp hp' ho hf s J J' hg hg'
    obtain ⟨-, hm, -, -, hmp, -, hcr, hlog, -⟩ := hx
    obtain ⟨hJo, hJm, hJs, -, -, T1, hT1, hjoin, -⟩ := hg
    obtain ⟨hJo', hJm', hJs', hJt', -⟩ := hg'
    set I := x.data with hI
    set F := x.full.1 with hF
    set A := x.crossing.1 with hA
    set e := coordinateRay F with he
    obtain ⟨hpath, hgen, -, hmono, -, -, htop, -⟩ := hsg
    have hsingle : F.times (pt (e.η I.time)) = {e.capTime F I.time} := hmp.2
    obtain ⟨κ, h, hκ, -, -⟩ := Lib.N79_1StubAfter.stub_data hpath hgen hmono htop hsingle
    have h0 : I.stub = e.prefixTo I.time := hmp.1
    have hlog1 : A.map (I.logPoint ∘ value) =
        F.part (F.firstTime {(e.prefixTo I.time).finish}) (F.firstTime (frontier I.outer.region)) := by
      rw [← h0]
      exact hlog.1
    have hin := fun t => ray_in (t := t) hm h hpath
    have hd1 : F.firstTime (frontier I.outer.region) ≤ 1 := by
      refine csInf_le ⟨0, ?_⟩ (mem_insert _ _)
      rintro v (rfl | hv)
      · exact zero_le_one
      · exact hv.1.1
    have hI0 := hin I.time (h0 ▸ stub_in_region hm)
    have hJ'in : (e.prefixTo J'.time).trace ⊆ I.outer.region := by
      have hh := stub_in_region hJm'
      rw [hJ', hJo', ← hxo] at hh
      exact hh
    have hJ'd := hin _ hJ'in
    have htt : I.time < J'.time := htime.trans_lt hJt'
    obtain ⟨T2, hT2, hstub2⟩ := Lib.N79_1StubAfter.stub_after (g := I.logPoint ∘ value) hpath hgen hmono htop
      hsingle hgc hlog1 htt (by rw [hκ]; exact hJ'd.1) hd1 (by rw [hκ]; exact hJ'd.2)
    have h2 : J'.stub = I.stub.join ((A.part 0 T2).map (I.logPoint ∘ value)) := by
      rw [hJ', h0]
      exact hstub2.symm
    -- a time of the line in the open strip, after both pieces
    have hAs : A.Simple := (hcr.1.1 false).1
    have hAst : A.start = I.start false := (hcr.1.1 false).2.1
    have hAfin : A.finish ∈ I.oneEdge := (hcr.1.1 false).2.2.1
    have hAcl : A.trace ⊆ closure I.strip := (hcr.1.1 false).2.2.2.1
    have hAfirst : A.firstTime I.oneEdge = 1 := (hcr.1.1 false).2.2.2.2.1
    have hmod : (0 : ℝ) < I.modulus := hm.2.2.2.1
    set z : ℝ → ℂ := fun u => value (A.run u) with hz
    have hmemA : ∀ u ∈ unitInterval, A.run u ∈ A.trace := fun u hu => ⟨u, hu, rfl⟩
    have hrz : ∀ u ∈ unitInterval, A.run u = pt (z u) := by
      intro u hu
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : A.run u = pole => hp (h ▸ hmemA u hu))
      rw [hz]
      beta_reduce
      rw [← hw]
      rfl
    have hzc : ContinuousOn (fun u => (z u).re) unitInterval := by
      refine Complex.continuous_re.comp_continuousOn fun u hu => ?_
      have hv : ContinuousAt value (A.run u) := by
        rw [hrz u hu]
        show ContinuousAt value ((z u : OnePoint ℂ))
        rw [OnePoint.continuousAt_coe]
        exact continuousAt_id
      exact (hv.comp (Lib.N17_2Window.continuous_run A).continuousAt).continuousWithinAt
    have hrange : ∀ u ∈ unitInterval, (z u).re ∈ Icc 0 I.modulus := by
      intro u hu
      have h1 : (pt (z u) : Sph) ∈ closure I.strip := by
        rw [← hrz u hu]
        exact hAcl (hmemA u hu)
      have h3 := OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage
        (s := I.strip) h1
      rw [show ((↑) : ℂ → Sph) ⁻¹' I.strip = {v : ℂ | v.re ∈ Ioo 0 I.modulus} from
        preimage_image_eq _ OnePoint.coe_injective] at h3
      have hcl : IsClosed {v : ℂ | v.re ∈ Icc 0 I.modulus} := isClosed_Icc.preimage Complex.continuous_re
      have hsub : {v : ℂ | v.re ∈ Ioo 0 I.modulus} ⊆ {v : ℂ | v.re ∈ Icc 0 I.modulus} :=
        preimage_mono Ioo_subset_Icc_self
      exact closure_minimal hsub hcl h3
    have hlt : ∀ u ∈ unitInterval, u < 1 → (z u).re < I.modulus := by
      intro u hu hu1
      refine lt_of_le_of_ne (hrange u hu).2 fun heq => ?_
      have hmemE : A.run u ∈ I.oneEdge := by
        rw [hrz u hu]
        exact ⟨z u, heq, rfl⟩
      have : A.firstTime I.oneEdge ≤ u := by
        refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hu, hmemE⟩)
        rintro v (rfl | hv)
        · exact zero_le_one
        · exact hv.1.1
      rw [hAfirst] at this
      exact (not_le.2 hu1) this
    have h0I : (0 : ℝ) ∈ unitInterval := by simp
    have h1I : (1 : ℝ) ∈ unitInterval := by simp
    have hz0 : (z 0).re = 0 := by
      have h1 : (pt (z 0) : Sph) = pt ((I.driver : ℂ) * Complex.I) := by
        rw [← hrz 0 h0I]
        exact hAst
      rw [OnePoint.coe_injective h1]
      simp
    have hz1 : (z 1).re = I.modulus := by
      have h1 : (pt (z 1) : Sph) ∈ I.oneEdge := by
        rw [← hrz 1 h1I]
        exact hAfin
      obtain ⟨v, hv, hvz⟩ := h1
      rw [← OnePoint.coe_injective hvz]
      exact hv
    obtain ⟨r, hrpos, hrT⟩ : ∃ r : ℝ, 0 < (z r).re ∧ r ∈ Ioo (max T1 T2) 1 := by
      have hev : ∀ᶠ u in 𝓝[unitInterval] (1 : ℝ), 0 < (z u).re :=
        (hzc 1 h1I).eventually (lt_mem_nhds (show (0 : ℝ) < (z 1).re by rw [hz1]; exact hmod))
      have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[unitInterval] 1 :=
        nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one)
      exact ((hev.filter_mono hle).and (Ioo_mem_nhdsLT (max_lt hT1.2 hT2.2))).exists
    have hT1r : T1 < r := (le_max_left _ _).trans_lt hrT.1
    have hT2r : T2 < r := (le_max_right _ _).trans_lt hrT.1
    have hr0 : 0 < r := hT1.1.trans hT1r
    have hrI : r ∈ unitInterval := ⟨hr0.le, hrT.2.le⟩
    have hstrip : ∀ u ∈ unitInterval, 0 < (z u).re → (z u).re < I.modulus → A.run u ∈ I.strip := by
      intro u hu h1 h2'
      rw [hrz u hu]
      exact ⟨z u, ⟨h1, h2'⟩, rfl⟩
    have hinj : ∀ u ∈ unitInterval, ∀ v ∈ unitInterval, (z u).re ∈ Ioo 0 I.modulus → (z v).re ∈ Ioo 0 I.modulus →
        (I.logPoint ∘ value) (A.run u) = (I.logPoint ∘ value) (A.run v) → (z u).re = (z v).re := by
      intro u _ v _ hu hv heq
      have hring : ∀ w : ℂ, w.re ∈ Ioo 0 I.modulus →
          pt (Complex.exp (w - (I.modulus : ℂ))) ∈ pt '' AnnularCut.ring I.modulus := by
        intro w hw
        refine mem_image_of_mem _ ⟨?_, ?_⟩
        · rw [Complex.norm_exp]
          refine Real.exp_lt_exp.2 ?_
          simp only [Complex.sub_re, Complex.ofReal_re]
          linarith [hw.1]
        · rw [Complex.norm_exp, Real.exp_lt_one_iff]
          simp only [Complex.sub_re, Complex.ofReal_re]
          linarith [hw.2]
      have h1 := hm.2.2.2.2.1.1.2.2.1.injOn (hring _ hu) (hring _ hv) heq
      have h3 := congrArg norm (OnePoint.coe_injective h1)
      rw [Complex.norm_exp, Complex.norm_exp] at h3
      have h4 := Real.exp_injective h3
      simp only [Complex.sub_re, Complex.ofReal_re] at h4
      linarith
    have har : (z r).re < I.modulus := hlt r hrI hrT.2
    have hnc0 : ∃ u ∈ Icc 0 r, (I.logPoint ∘ value) (A.run u) ≠ (I.logPoint ∘ value) (A.run 0) := by
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hr0.le (hzc.mono (Icc_subset_Icc le_rfl hrT.2.le))
        (show (z r).re / 2 ∈ Icc ((z 0).re) ((z r).re) by
          rw [hz0]; exact ⟨by linarith, by linarith⟩)
      beta_reduce at hue
      have huI : u ∈ unitInterval := ⟨hu.1, hu.2.trans hrT.2.le⟩
      by_contra hcon
      push Not at hcon
      have h1 := hinj u huI r hrI (by rw [hue]; exact ⟨by linarith, by linarith⟩) ⟨hrpos, har⟩
        ((hcon u hu).trans (hcon r ⟨hr0.le, le_rfl⟩).symm)
      linarith
    have hnc1 : ∃ u ∈ Icc r 1, (I.logPoint ∘ value) (A.run u) ≠ (I.logPoint ∘ value) (A.run r) := by
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hrT.2.le (hzc.mono (Icc_subset_Icc hr0.le le_rfl))
        (show ((z r).re + I.modulus) / 2 ∈ Icc ((z r).re) ((z 1).re) by
          rw [hz1]; exact ⟨by linarith, by linarith⟩)
      beta_reduce at hue
      have huI : u ∈ unitInterval := ⟨hr0.le.trans hu.1, hu.2⟩
      refine ⟨u, hu, fun heq => ?_⟩
      have h1 := hinj u huI r hrI (by rw [hue]; exact ⟨by linarith, by linarith⟩) ⟨hrpos, har⟩ heq
      linarith
    obtain ⟨t, htlt, -, hjr⟩ := Lib.N79_1StubAfter.stub_continue (g := I.logPoint ∘ value) (T := r) hpath hgen
      hmono htop hsingle hgc hlog1 (by rw [hκ]; exact hI0.1) hd1 hrI hnc0 hnc1
    have hD : Driven I (A.part 0 r) := ⟨e, hgen, h0, t, htlt, by rw [h0]; exact hjr⟩
    have hLD : (A.part 0 r).Simple ∧ (A.part 0 r).start = I.start false ∧ (A.part 0 r).finish ∈ I.strip ∧
        (A.part 0 r).trace ⊆ I.strip ∪ I.base := by
      refine ⟨Lib.N79_1PrefixLine.simple_part hAs h0I hrI hr0, ?_, ?_, ?_⟩
      · rw [Lib.N1_1J.part_start]
        exact hAst
      · rw [Lib.N1_1J.part_finish]
        exact hstrip r hrI hrpos har
      · rw [Lib.N79_1StubPrefix.trace_part_image]
        rintro y ⟨v, hv, rfl⟩
        have hm' : 0 + (r - 0) * v ∈ Icc 0 r := by
          rw [zero_add, sub_zero]
          exact ⟨mul_nonneg hr0.le hv.1, mul_le_of_le_one_right hr0.le hv.2⟩
        have hmI : 0 + (r - 0) * v ∈ unitInterval := ⟨hm'.1, hm'.2.trans hrT.2.le⟩
        rcases (hrange _ hmI).1.lt_or_eq with h1 | h1
        · exact Or.inl (hstrip _ hmI h1 (hlt _ hmI (hm'.2.trans_lt hrT.2)))
        · refine Or.inr ?_
          show A.run (0 + (r - 0) * v) ∈ I.base
          rw [hrz _ hmI]
          exact ⟨_, h1.symm, rfl⟩
    have hpp : ∀ U ∈ Icc 0 r, (A.part 0 r).part 0 (U / r) = A.part 0 U := by
      intro U hU
      rw [Lib.N79_1StubPrefix.part_part_initial A hrI h0I ⟨div_nonneg hU.1 hr0.le, (div_le_one hr0).2 hU.2⟩,
        mul_zero, mul_div_cancel₀ _ hr0.ne']
    have fall : ∀ (K K' : AnnularCut) (U V : ℝ), 0 < U → U < V → V < r → K.marked → K'.marked →
        K.outer = I.outer → K'.outer = I.outer → K.stub = I.stub.join ((A.part 0 U).map (I.logPoint ∘ value)) →
        K'.stub = I.stub.join ((A.part 0 V).map (I.logPoint ∘ value)) → K'.modulus < K.modulus := by
      intro K K' U V hU hUV hV hK hK' hKo hKo' hKs hKs'
      refine hMF I K K' (A.part 0 r) (U / r) (V / r) hm hLD hD (div_pos hU hr0)
        (div_lt_div_of_pos_right hUV hr0) ((div_lt_one hr0).2 hV) hK hK' hKo hKo' ?_ ?_
      · rw [hpp U ⟨hU.le, (hUV.trans hV).le⟩]; exact hKs
      · rw [hpp V ⟨(hU.trans hUV).le, hV.le⟩]; exact hKs'
    have hJo'' : J'.outer = I.outer := hJo'.trans hxo.symm
    have hTT : T1 = T2 := by
      rcases lt_trichotomy T1 T2 with hh | hh | hh
      · have := fall J J' T1 T2 hT1.1 hh hT2r hJm hJm' hJo hJo'' hjoin h2
        rw [hJs, hJs'] at this
        exact absurd this (lt_irrefl _)
      · exact hh
      · have := fall J' J T2 T1 hT2.1 hh hT1r hJm' hJm hJo'' hJo h2 hjoin
        rw [hJs, hJs'] at this
        exact absurd this (lt_irrefl _)
    have hstubeq : J.stub = J'.stub := by rw [hjoin, h2, hTT]
    have htimeq : J.time = J'.time := by
      refine Lib.N79_1StubPrefix.time_of_trace hgen hgen ?_
      show (orderedPrefix F J.time).trace = (orderedPrefix F J'.time).trace
      rw [← hJ, ← hJ', hstubeq]
    obtain ⟨hdr, hfo⟩ := hL hstubeq (hJs.trans hJs'.symm)
    have hout : J.outer = J'.outer := hJo.trans hJo''.symm
    have hmo : J.modulus = J'.modulus := hJs.trans hJs'.symm
    clear hL fall hJ hJ'
    obtain ⟨o1, st1, ti1, mo1, dr1, fo1⟩ := J
    obtain ⟨o2, st2, ti2, mo2, dr2, fo2⟩ := J'
    simp only at hout hstubeq htimeq hmo hdr hfo
    subst hout hstubeq htimeq hmo hdr hfo
    rfl
  intro x x' hx hx' hsg hnr hp hp' ho hf J J' hg hg'
  rcases le_total x.data.time x'.data.time with h | h
  · exact main x x' hx hx' hsg hnr hp hp' ho hf J J' hg hg' h
  · exact (main x' x hx' hx (hf ▸ hsg) (hf ▸ hnr) hp' hp ho.symm hf.symm J' J hg' hg h).symm

/-- **`GrowthAlong` from the pieces.** -/
theorem growthAlong_of (p : PairParameters) (h79 : Node79 p) (hCN0 : CrossNull p) (hDL : DrivenLines p) (hDet : Determined p)
    (hGA : GrowthAnalytic) (hSC : SameCut) :
    IGBlueprint.Root812I.GrowthAlong p := by
  classical
  have hCP : CrossPrefix p := crossPrefix_of p h79
  intro R hfin hker hSG hNR
  have := outer_standard
  have := trial_standard
  have := hfin
  obtain ⟨Y, mY, sY, QY, hQY, hiffY⟩ := hGA
  obtain ⟨emb, hemb⟩ := MeasureTheory.exists_measurableEmbedding_real Y
  set QA := Prod.map id emb '' QY with hQAdef
  have hQA : MeasurableSet QA := (MeasurableEmbedding.id.prodMap hemb).measurableSet_image.2 hQY
  have hiff : ∀ (I J : AnnularCut) (s : ℝ) (A : Curve), I.marked → basicLine I A →
      (I.growthCut A s J ↔ ∃ y : ℝ, ((((I, s), A), J), y) ∈ QA) := by
    intro I J s A hm hb
    rw [hiffY I J s A hm hb]
    refine ⟨fun ⟨y, hy⟩ => ⟨emb y, _, hy, rfl⟩, ?_⟩
    rintro ⟨_, ⟨z, y⟩, hy, he⟩
    obtain rfl : z = (((I, s), A), J) := (Prod.mk.inj he).1
    exact ⟨y, hy⟩
  clear_value QA
  obtain ⟨M, hM, hMiff⟩ := measurableSet_basicLine
  have : Nonempty Curve := ⟨Curve.const (pt 0)⟩
  have : Nonempty OuterObservation :=
    ⟨{ paths := (Curve.const (pt 0), Curve.const (pt 0)), receiverEnds := fun _ => 0,
       jumps := Classical.choice inferInstance, offsets := fun _ => 0, seeds := fun _ => 0,
       spots := fun _ => 0 }⟩
  have : Nonempty AnnularCut :=
    ⟨{ outer := Classical.choice inferInstance, stub := Curve.const (pt 0), time := 0,
       modulus := 0, driver := 0, force := 0 }⟩
  set y0 : AnnularCut := Classical.arbitrary AnnularCut
  set S : ℕ → Measure OuterTrial := fun n => (R n).restrict {x | x.test = true} with hS
  set P : ℕ → Measure OuterTrial := fun n => normalize (S n) with hP
  have htm : MeasurableSet {x : OuterTrial | x.test = true} := by
    have h : Measurable fun x : OuterTrial => x.test :=
      (comap_measurable (fun T : OuterTrial =>
        (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test))).snd.snd.snd.snd.snd.snd
    exact h (measurableSet_singleton true)
  have hco : Measurable fun T : OuterTrial =>
      (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test) :=
    comap_measurable _
  have hobsm : Measurable fun x : OuterTrial => x.observation := hco.fst
  have hdata : Measurable fun x : OuterTrial => x.data := hco.snd.fst
  have hcross : Measurable fun x : OuterTrial => x.crossing := hco.snd.snd.snd.fst
  have hfull : Measurable fun x : OuterTrial => x.full := hco.snd.snd.snd.snd.fst
  have hPfin : ∀ n, IsFiniteMeasure (P n) := fun n => by
    refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    change (S n univ)⁻¹ * S n univ ≤ 1
    exact ENNReal.inv_mul_le_one _
  -- from the normalized success laws to the experiments
  have back : ∀ (n : ℕ) (Φ : OuterTrial → Prop), (∀ᵐ x ∂P n, Φ x) →
      ∀ᵐ x ∂ R n, x.success → Φ x := by
    intro n Φ h
    have h1 : ∀ᵐ x ∂S n, Φ x := by
      by_cases h0 : S n = 0
      · rw [h0]
        simp
      · have : IsFiniteMeasure (S n) := by
          have := hfin n
          exact inferInstanceAs (IsFiniteMeasure ((R n).restrict _))
        exact Lib.N79_1Select.ae_of_ae_smul
          (ENNReal.inv_ne_zero.2 (measure_ne_top (S n) univ)) h
    have h2 := (ae_restrict_iff' htm).1 h1
    filter_upwards [h2, (hker n).2.1] with x hx ht hs
    exact hx (ht.2 hs)
  have fwd : ∀ (n : ℕ) (Φ : OuterTrial → Prop), (∀ᵐ x ∂ R n, Φ x) → ∀ᵐ x ∂P n, Φ x := by
    intro n Φ h
    exact Measure.ae_smul_measure (ae_restrict_of_ae h) _
  have htest : ∀ n, ∀ᵐ x ∂P n, x.success ∧ x.observation.matched p := by
    intro n
    refine Measure.ae_smul_measure ?_ _
    have h1 := (hker n).2.2.1
    have h2 : ∀ᵐ x ∂S n, x.success :=
      (ae_restrict_iff' htm).2 (((hker n).2.1).mono fun x hx ht => hx.1 ht)
    exact h2.and h1
  have hK : ∀ n, ∃ K : AnnularCut → Measure DirectedPair,
      Given (P n) OuterTrial.data OuterTrial.crossing K ∧
        ∀ᵐ I ∂(P n).map OuterTrial.data, I.twoRules p (K I) := fun n => (hker n).2.2.2.1
  choose K hGiven hRules using hK
  have hCN : ∀ c : AnnularCut, c.marked ∧ c.separated ∧ c.outer.matched p →
      NullMeasurableSet {A | c.crossing A} ((c.gaussian p).map (c.experiment p)) := by
    intro c hc
    have h := h79 c hc.1 hc.2.1 hc.2.2
    have := h.1
    have : StandardBorelSpace (Fld c.window) := LQGMetric.standardBorelSpace_distOn c.window
    exact nm_map h.2.1.1 (hCN0 c hc.1 hc.2.1)
  have hgood : ∀ n, ∀ᵐ c ∂(P n).map (fun x : OuterTrial => x.data),
      c.marked ∧ c.separated ∧ c.outer.matched p := by
    intro n
    have := hPfin n
    refine Lib.N79_1Image.ae_map_of_standard hdata.aemeasurable ?_
    filter_upwards [htest n] with x hx
    have hs := hx.1
    refine ⟨hs.2.1, hs.2.2.1, ?_⟩
    rw [← hs.1]
    exact hx.2
  have hKsel : ∀ n, ∀ᵐ c ∂(P n).map (fun x : OuterTrial => x.data),
      K n c = ((c.gaussian p).map (c.experiment p) {A | c.crossing A})⁻¹ •
        ((c.gaussian p).map (c.experiment p)).restrict {A | c.crossing A} := by
    intro n
    filter_upwards [hgood n, hRules n] with c hc hr
    rw [(h79 c hc.1 hc.2.1 hc.2.2).2.2.2.1 _ hr]
    change (((c.gaussian p).map (c.experiment p)).restrict {A | c.crossing A} univ)⁻¹ • _ = _
    rw [Measure.restrict_apply_univ]
  have hpole : ∀ n, ∀ᵐ x ∂P n, pole ∉ x.crossing.1.trace := by
    intro n
    have := hPfin n
    have hm0 : MeasurableSet {A : DirectedPair | pole ∉ A.1.trace} :=
      (measurable_fst (Lib.N15_3.measurableSet_mem_trace' pole)).compl
    have hE : MeasurableSet {z : AnnularCut × DirectedPair | pole ∉ z.2.1.trace} :=
      measurable_snd hm0
    obtain ⟨κ, hκm, hκ, hpair⟩ := Lib.N79_1Select.map_pair_of_given hdata hcross (hGiven n)
    have h1 : ∀ᵐ z ∂(P n).map (fun x : OuterTrial => (x.data, x.crossing)), pole ∉ z.2.1.trace := by
      rw [hpair]
      refine (Measure.ae_compProd_iff hE).2 ?_
      filter_upwards [hκ, hKsel n, hgood n] with c h1 h2 hc
      rw [h1, h2]
      refine Measure.ae_smul_measure (ae_restrict_of_ae ?_) _
      have h := h79 c hc.1 hc.2.1 hc.2.2
      refine (ae_map_iff h.2.1.1 hm0).2 ?_
      filter_upwards [h.2.1.2] with f hf
      exact pole_notMem_line hf.1
    exact (ae_map_iff (hdata.prodMk hcross).aemeasurable hE).1 h1
  have per : ∀ s : ℝ, ∃ (Ψ : AnnularCut × DirectedPair → AnnularCut)
      (F : OuterObservation × DirectedPair → AnnularCut), Measurable Ψ ∧ Measurable F ∧ ∀ n,
        ∀ᵐ x ∂ R n, x.success → s ∈ Ioo 0 x.data.modulus →
          (∀ᵐ h ∂x.data.gaussian p, x.data.crossing (x.data.experiment p h) →
            x.data.unselectedGrowth p s h = Ψ (x.data, x.data.experiment p h)) ∧
          Ψ (x.data, x.crossing) = F (x.observation, x.full) ∧
          (stubGeometry x.full.1 →
            (F (x.observation, x.full)).stub =
              orderedPrefix x.full.1 (F (x.observation, x.full)).time) := by
    intro s
    set good : OuterTrial → Prop := fun x => x.success ∧ stubGeometry x.full.1 ∧ pole ∉ x.crossing.1.trace ∧
        Lib.N15_3R.NoReturn x.full.1
      with hgood_def
    have hgoodae : ∀ n, ∀ᵐ x ∂ R n, x.success → s ∈ Ioo 0 x.data.modulus → good x := fun n => by
      have := hfin n
      filter_upwards [hSG n, hNR n, back n _ (hpole n)] with x h1 h3 h2 hx _
      exact ⟨hx, h1 hx, h2 hx, h3 hx⟩
    have hsame : ∀ x x', good x → good x' → x.observation = x'.observation → x.full = x'.full → ∀ J J',
        x.data.growthCut x.crossing.1 s J → x'.data.growthCut x'.crossing.1 s J' → J = J' :=
      fun x x' h h' ho hf J J' hg hg' =>
        hSC s x x' h.1 h'.1 h.2.1 h.2.2.2 h.2.2.1 h'.2.2.1 ho hf J J' hg hg'
    set D : Set AnnularCut := {c | s ∈ Ioo 0 c.modulus} with hD
    have hDm : MeasurableSet D :=
      (MeasurableSet.const (0 < s)).inter
        (measurableSet_lt measurable_const cut_modulus)
    let Q : Set (((AnnularCut × DirectedPair) × AnnularCut) × (ℝ × ℝ)) :=
      {z | z.1.1.1 ∈ D ∧ z.2.1 ∈ Ioo (0 : ℝ) 1 ∧
          (z.1.1.1, z.1.1.2.1.part 0 z.2.1) ∈ M ∧
          ((((z.1.1.1, s), z.1.1.2.1.part 0 z.2.1), z.1.2), z.2.2) ∈ QA} ∪
        {z | z.1.1.1 ∉ D ∧ z.1.2 = y0}
    have hQ : MeasurableSet Q := by
      have hc : Measurable fun z : ((AnnularCut × DirectedPair) × AnnularCut) × (ℝ × ℝ) =>
          z.1.1.1 := measurable_fst.fst.fst
      have hpart : Measurable fun z : ((AnnularCut × DirectedPair) × AnnularCut) × (ℝ × ℝ) =>
          z.1.1.2.1.part 0 z.2.1 :=
        Lib.CurveMeas.measurable_part.comp
          (measurable_fst.fst.snd.fst.prodMk (measurable_const.prodMk measurable_snd.fst))
      refine MeasurableSet.union ?_ ?_
      · refine (hc hDm).inter ((measurable_snd.fst measurableSet_Ioo).inter
          (((hc.prodMk hpart) hM).inter ?_))
        exact ((((hc.prodMk measurable_const).prodMk hpart).prodMk measurable_fst.snd).prodMk
          measurable_snd.snd) hQA
      · exact (hc hDm).compl.inter (measurable_fst.snd (measurableSet_singleton y0))
    -- membership in `Q` at a good cut inside the range
    have sound : ∀ (c : AnnularCut) (A : DirectedPair) (J : AnnularCut) (w : ℝ × ℝ), c.marked →
        c ∈ D → (((c, A), J), w) ∈ Q → c.growthCut A.1 s J := by
      intro c A J w hm hcD h
      rcases h with ⟨-, hr, hb, hq⟩ | ⟨hn, -⟩
      · have hb' := (hMiff c _ hm.2.2.2.1).1 hb
        exact growth_full c J A.1 s w.1 hr ((hiff c J s _ hm hb').2 ⟨_, hq⟩)
      · exact absurd hcD hn
    set U : ∀ c : AnnularCut, Fld c.window → AnnularCut :=
      fun c h => if c ∈ D then c.unselectedGrowth p s h else y0 with hU
    have complete : ∀ c : AnnularCut, c.marked ∧ c.separated ∧ c.outer.matched p →
        ∀ᵐ h ∂c.gaussian p, c.crossing (c.experiment p h) →
          ∃ w, (((c, c.experiment p h), U c h), w) ∈ Q := by
      intro c hc
      by_cases hcD : c ∈ D
      · have hg := (h79 c hc.1 hc.2.1 hc.2.2).2.2.2.2 s hcD
        filter_upwards [hg, hCP c hc.1 hc.2.1 hc.2.2] with h hgr hpre hx
        have hUc : U c h = c.unselectedGrowth p s h := if_pos hcD
        obtain ⟨T, hT, hall⟩ := growth_part c _ _ s (hgr hx)
        obtain ⟨r, hr, hline⟩ := hpre hx T hT.2
        have hb : basicLine c ((c.experiment p h).1.part 0 r) :=
          ⟨hline.1, hline.2.1, hline.2.2.1, hline.2.2.2.1⟩
        obtain ⟨y, hy⟩ := (hiff c _ s _ hc.1 hb).1 (hall r hr)
        refine ⟨(r, y), Or.inl ⟨hcD, ⟨hT.1.trans hr.1, hr.2⟩, ?_, ?_⟩⟩
        · exact (hMiff c _ hc.1.2.2.2.1).2 hb
        · rw [hUc]
          exact hy
      · refine Eventually.of_forall fun h _ => ?_
        have hUc : U c h = y0 := if_neg hcD
        exact ⟨(0, 0), Or.inr ⟨hcD, hUc⟩⟩
    have unique : ∀ c : AnnularCut, c.marked ∧ c.separated ∧ c.outer.matched p →
        ∀ᵐ h ∂c.gaussian p, c.crossing (c.experiment p h) →
          ∀ J w, (((c, c.experiment p h), J), w) ∈ Q → J = U c h := by
      intro c hc
      by_cases hcD : c ∈ D
      · have hg := (h79 c hc.1 hc.2.1 hc.2.2).2.2.2.2 s hcD
        filter_upwards [hg, hCP c hc.1 hc.2.1 hc.2.2, hDL c hc.1 hc.2.1] with h hgr hpre hdr hx J w hw
        have hUc : U c h = c.unselectedGrowth p s h := if_pos hcD
        obtain ⟨T, hT, hall⟩ := growth_part c _ _ s (sound c _ J w hc.1 hcD hw)
        obtain ⟨T', hT', hall'⟩ := growth_part c _ _ s (hgr hx)
        obtain ⟨r, hr, hline⟩ := hpre hx (max T T') (max_lt hT.2 hT'.2)
        have hr0 : 0 < r := hT.1.trans (lt_of_le_of_lt (le_max_left _ _) hr.1)
        rw [hUc]
        exact hDet c J _ h s _ _ hc.1 hc.2.1 hline hline (hdr _ hline) (hdr _ hline)
          (Or.inl (prefix_parts _ hr0 le_rfl hr.2.le))
          (hall r ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, hr.2⟩)
          (hall' r ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, hr.2⟩)
      · refine Eventually.of_forall fun h _ J w hw => ?_
        have hUc : U c h = y0 := if_neg hcD
        rcases hw with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd h1 hcD
        · rw [hUc]
          exact h2
    obtain ⟨Ψ, F, hΨ, hF, hres⟩ := Lib.N79_1Select.growth_select
      (H := fun c : AnnularCut => Fld c.window) (fun c => c.gaussian p) (fun c => c.experiment p)
      U (fun c A => c.crossing A) (fun c => c.marked ∧ c.separated ∧ c.outer.matched p) hQ
      (fun c hc => ⟨(h79 c hc.1 hc.2.1 hc.2.2).1, (h79 c hc.1 hc.2.1 hc.2.2).2.1.1⟩)
      hCN
      (fun c hc => by
        have h := h79 c hc.1 hc.2.1 hc.2.2
        rw [Measure.map_apply₀ h.2.1.1 (hCN c hc)]
        exact h.2.2.1.ne')
      complete unique P OuterTrial.data OuterTrial.crossing
      (fun x => (x.observation, x.full)) hdata hcross (hobsm.prodMk hfull) hgood K hGiven hKsel
      (fun x => x.data ∈ D) (fun x => x.data ∈ D ∧ x.success ∧ good x) (hdata hDm)
      (fun n => by
        filter_upwards [htest n, fwd n _ (hgoodae n)] with x hx hg hxD
        exact ⟨hxD, hx.1, hg hx.1 hxD⟩)
      (fun x x' hx hx' ho J J' w w' hw hw' => by
        obtain ⟨hxD, hxs, hxg⟩ := hx
        obtain ⟨hxD', hxs', hxg'⟩ := hx'
        have ho1 : x.observation = x'.observation := congrArg Prod.fst ho
        have ho2 : x.full = x'.full := congrArg Prod.snd ho
        exact hsame x x' hxg hxg' ho1 ho2 J J' (sound _ _ J w hxs.2.1 hxD hw)
          (sound _ _ J' w' hxs'.2.1 hxD' hw'))
    refine ⟨Ψ, F, hΨ, hF, fun n => ?_⟩
    have := hfin n
    filter_upwards [back n _ (hres n).1, back n _ (hres n).2, back n _ (hpole n)]
      with x h1 h2 h3 hs hxD
    have hxD' : x.data ∈ D := hxD
    refine ⟨?_, (h2 hs hxD').1, fun hsg => ?_⟩
    · filter_upwards [h1 hs] with h hh hx
      have hUc : U x.data h = x.data.unselectedGrowth p s h := if_pos hxD'
      rw [← hUc]
      exact hh hx
    · obtain ⟨he, w, hw⟩ := h2 hs hxD'
      have hg := sound _ _ _ w hs.2.1 hxD' hw
      rw [← he]
      exact stubPrefix_of hs (h3 hs) hsg hg
  choose Ψ F hΨ hF hres using per
  exact ⟨Ψ, F, hΨ, hF, hres⟩


/-! ## The lift of driver and force -/

/-- PIECE (x2, proved: `grown_cut_stubMark`). The grown cut has a stub mark. -/
def GrownMark : Prop := ∀ (I J : AnnularCut) (A : DirectedPair) (s : ℝ), I.marked → I.stubMark → I.separated →
  I.ordered A → pole ∉ A.1.trace → I.growthCut A.1 s J → J.stubMark

/-- PIECE (x2, proved: `cut_lift`). One turn of the ring is one turn of the disk lift. -/
def LiftTurn : Prop := ∀ I : AnnularCut, I.marked → ∀ w ∈ I.openStrip,
  I.diskLift (w + fullTurn*Complex.I) = I.diskLift w + fullTurn*Complex.I

/-- PIECE. The tip determines the driver up to whole turns. -/
def DriverTurn : Prop := ∀ J J' : AnnularCut, J.marked → J'.marked → J'.outer = J.outer → J'.stub = J.stub →
  J'.time = J.time → J'.modulus = J.modulus → ∃ k : ℤ, J'.driver = J.driver + k*fullTurn

/-- PIECE. With the stub mark the force is determined by the stub and the driver. -/
def ForceUnique : Prop := ∀ J J' : AnnularCut, J.marked → J'.marked → J.stubMark → J'.stubMark →
  J'.outer = J.outer → J'.stub = J.stub → J'.time = J.time → J'.modulus = J.modulus → J'.driver = J.driver →
    J'.force = J.force

/-- PIECE. Both drivers read the same value of the disk lift, the one that comes from the receivers along the line. -/
def TipLimit : Prop :=
  ∀ x x' : OuterTrial, x.success → x'.success → stubGeometry x.full.1 → Lib.N15_3R.NoReturn x.full.1 → pole ∉ x.crossing.1.trace →
    pole ∉ x'.crossing.1.trace → x.observation = x'.observation → x.full = x'.full →
    ∀ (s : ℝ) (J J' : AnnularCut), x.data.growthCut x.crossing.1 s J → x'.data.growthCut x'.crossing.1 s J' →
      J.stub = J'.stub → J.modulus = J'.modulus →
        ∃ L : ℂ, Tendsto J.diskLift (𝓝[J.openStrip] (J.driver*Complex.I)) (𝓝 L) ∧
          Tendsto J.diskLift (𝓝[J.openStrip] (J'.driver*Complex.I)) (𝓝 L)

theorem lift_turns (hLT : LiftTurn) {I : AnnularCut} (hI : I.marked) (k : ℤ) :
    ∀ w ∈ I.openStrip, I.diskLift (w + k*(fullTurn*Complex.I)) = I.diskLift w + k*(fullTurn*Complex.I) := by
  have hmem : ∀ (w : ℂ) (j : ℤ), w ∈ I.openStrip → w + j*(fullTurn*Complex.I) ∈ I.openStrip := by
    intro w j hw
    show (w + j*(fullTurn*Complex.I)).re ∈ Ioo 0 I.modulus
    rw [Complex.add_re, show ((j : ℂ)*((fullTurn : ℂ)*Complex.I)).re = 0 by simp, add_zero]
    exact hw
  induction k using Int.induction_on with
  | zero => intro w _; simp
  | succ n ih =>
      intro w hw
      have h1 := hLT I hI _ (hmem w n hw)
      rw [show w + ((n : ℤ)+1 : ℤ)*(fullTurn*Complex.I) = w + (n : ℤ)*(fullTurn*Complex.I) + fullTurn*Complex.I by
        push_cast; ring, h1, ih w hw]
      push_cast; ring
  | pred n ih =>
      intro w hw
      have hw' := hmem w (-(n : ℤ)-1) hw
      have h1 := hLT I hI _ hw'
      rw [show w + ((-(n : ℤ)-1 : ℤ) : ℂ)*(fullTurn*Complex.I) + fullTurn*Complex.I
          = w + ((-(n : ℤ) : ℤ) : ℂ)*(fullTurn*Complex.I) by push_cast; ring, ih w hw] at h1
      apply add_right_cancel (b := (fullTurn : ℂ)*Complex.I)
      rw [← h1]
      push_cast; ring

theorem sameLift_of (hGM : GrownMark) (hLT : LiftTurn) (hDT : DriverTurn) (hFU : ForceUnique) (hTL : TipLimit) :
    SameLift := by
  intro x x' hx hx' hsg hnr hp hp' ho hf s J J' hg hg' hstub hmod
  obtain ⟨L, hL, hL'⟩ := hTL x x' hx hx' hsg hnr hp hp' ho hf s J J' hg hg' hstub hmod
  have hm : J.marked := hg.2.1
  have hm' : J'.marked := hg'.2.1
  have hout : J'.outer = J.outer := by rw [hg'.1, hg.1, ← hx'.1, ← hx.1, ho]
  have htime : J'.time = J.time := by
    obtain ⟨e, hge, hse, -⟩ := hm.2.2.2.2.2.2.2.1
    obtain ⟨e', hge', hse', -⟩ := hm'.2.2.2.2.2.2.2.1
    exact Lib.N79_1StubPrefix.time_of_trace hge' hge (congrArg Curve.trace (by rw [← hse', ← hse, hstub]))
  obtain ⟨k, hk⟩ := hDT J J' hm hm' hout hstub.symm htime hmod.symm
  have hmpos : 0 < J.modulus := hm.2.2.2.1
  have hne : (𝓝[J.openStrip] (J'.driver*Complex.I)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [this, Complex.closure_preimage_re, closure_Ioo hmpos.ne]
    show ((J'.driver : ℂ)*Complex.I).re ∈ Icc 0 J.modulus
    simp [hmpos.le]
  have hshift : Tendsto (fun w : ℂ => w - k*(fullTurn*Complex.I)) (𝓝[J.openStrip] (J'.driver*Complex.I))
      (𝓝[J.openStrip] (J.driver*Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have he : (J'.driver : ℂ)*Complex.I - k*(fullTurn*Complex.I) = J.driver*Complex.I := by
        rw [hk]; push_cast; ring
      rw [← he]
      exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      show (w - k*(fullTurn*Complex.I)).re ∈ Ioo 0 J.modulus
      rw [Complex.sub_re, show ((k : ℂ)*((fullTurn : ℂ)*Complex.I)).re = 0 by simp, sub_zero]
      exact hw
  have h2 : Tendsto J.diskLift (𝓝[J.openStrip] (J'.driver*Complex.I)) (𝓝 (L + k*(fullTurn*Complex.I))) := by
    refine ((hL.comp hshift).add_const (k*(fullTurn*Complex.I))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - k*(fullTurn*Complex.I) ∈ J.openStrip := by
      show (w - k*(fullTurn*Complex.I)).re ∈ Ioo 0 J.modulus
      rw [Complex.sub_re, show ((k : ℂ)*((fullTurn : ℂ)*Complex.I)).re = 0 by simp, sub_zero]
      exact hw
    have := lift_turns hLT hm k _ hw'
    rw [sub_add_cancel] at this
    exact this.symm
  have huniq := tendsto_nhds_unique hL' h2
  have hk0 : k = 0 := by
    have h3 : (k : ℂ)*((fullTurn : ℂ)*Complex.I) = 0 := left_eq_add.1 huniq
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact_mod_cast h4
    · exact absurd h4 (mul_ne_zero (by
        have : (0 : ℝ) < fullTurn := Real.two_pi_pos
        exact_mod_cast this.ne') Complex.I_ne_zero)
  have hdr : J'.driver = J.driver := by rw [hk, hk0]; simp
  have hmk : J.stubMark := by
    obtain ⟨-, hmI, hsep, hmark, -, -, hcr, -⟩ := hx
    exact hGM _ _ _ _ hmI hmark hsep hcr.1 hp hg
  have hmk' : J'.stubMark := by
    obtain ⟨-, hmI, hsep, hmark, -, -, hcr, -⟩ := hx'
    exact hGM _ _ _ _ hmI hmark hsep hcr.1 hp' hg'
  exact ⟨hdr.symm, (hFU J J' hm hm' hmk hmk' hout hstub.symm htime hmod.symm hdr).symm⟩


/-! ## The strip of a marked cut (`stub_facts` to `strip_facts` of s2's `tasks/79.1/GrowthEdgeRoot.lean`) -/

section Strip

open Metric Complex IGBlueprint.Lib.N79_1RingEdge

/-- The trace of the stub of a marked cut. -/
theorem stub_facts (I : AnnularCut) (hI : I.marked) : ∃ S : Set ℂ, I.stub.trace = pt '' S ∧ (0 : ℂ) ∈ S := by
  obtain ⟨e, hg, he, -⟩ := hI.2.2.2.2.2.2.2.1
  have hgeo := hg I.time
  refine ⟨e.trace I.time, ?_, mem_insert _ _⟩
  rw [he, IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hgeo, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
    IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
  rfl

theorem pole_notin_outer (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 := connectedComponentIn_subset _ _ h
  apply h1
  left
  have hf := hI.1.1
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hf⟩

/-- The disk chart of the outer region in coordinates. -/
theorem chart_facts (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) ∧ InjOn (localCoord I.outer.diskChart) (ball 0 1) ∧
      localCoord I.outer.diskChart 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z)) ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region ∧
      (∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (localCoord I.outer.diskChart '' s)) := by
  have hg := hI.1
  have hu : IsUniformization I.outer.diskChart disc I.outer.region := hg.2.2.2.1.1
  have h0 : I.outer.diskChart (pt 0) = pt 0 := hg.2.2.1
  have hd : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hm : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ hu.2.2.1.mapsTo (hd z hz))
  have hv : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hm z hz)
    show _ = pt (value (I.outer.diskChart (pt z)))
    rw [← hw]
    rfl
  have hdiff : DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) := fun z hz =>
    (hu.2.2.2.2 z (hd z hz) (hm z hz)).differentiableWithinAt
  have hinj : InjOn (localCoord I.outer.diskChart) (ball 0 1) := by
    intro a ha b hb e
    have h1 : I.outer.diskChart (pt a) = I.outer.diskChart (pt b) := by rw [hv a ha, hv b hb, e]
    exact OnePoint.coe_injective (hu.2.2.1.injOn (hd a ha) (hd b hb) h1)
  have himg : pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region := by
    rw [image_image, ← hu.2.2.1.image_eq]
    show _ = I.outer.diskChart '' (pt '' ball 0 1)
    rw [image_image]
    exact image_congr fun z hz => (hv z hz).symm
  refine ⟨hdiff, hinj, ?_, hv, himg, ?_⟩
  · show value (I.outer.diskChart (pt 0)) = 0
    rw [h0]
    rfl
  · intro s hs hso
    have han : AnalyticOnNhd ℂ (localCoord I.outer.diskChart) (ball 0 1) := hdiff.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have a : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have b : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      exact absurd (hinj a b ((hc 0 a).trans (hc _ b).symm)) (by norm_num)
    · exact h s hs hso

/-- The hole of a marked cut. -/
theorem hole_facts (I : AnnularCut) (hI : I.marked) :
    IsCompact (pt ⁻¹' I.fill) ∧ pt ⁻¹' I.fill ⊆ localCoord I.outer.diskChart '' ball 0 1 ∧ (pt ⁻¹' I.fill).Nonempty ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) = I.region := by
  obtain ⟨-, -, -, -, himg, -⟩ := chart_facts I hI
  have hfill := hI.2.1
  have hfc := hI.2.2.1
  have hpole : pole ∉ I.fill := fun h => pole_notin_outer I hI (hfill h)
  obtain ⟨S, hS, h0S⟩ := stub_facts I hI
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  refine ⟨?_, ?_, ⟨0, hsub (hS ▸ mem_image_of_mem _ h0S)⟩, ?_⟩
  · refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun p hp => ?_
    exact OnePoint.ne_infty_iff_exists.1 fun h => hpole ((show p = pole from h) ▸ hp)
  · intro z hz
    have := hfill hz
    rw [← himg] at this
    obtain ⟨w, hw, e⟩ := this
    exact OnePoint.coe_injective e ▸ hw
  · show _ = I.outer.region \ I.fill
    rw [← himg]
    ext p
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨mem_image_of_mem _ h1, h2⟩
    · rintro ⟨⟨z, hz, rfl⟩, h2⟩
      exact ⟨z, ⟨hz, h2⟩, rfl⟩

/-- A point of the fill in the closure of the region lies on the stub. -/
theorem fill_closure (I : AnnularCut) (hI : I.marked) {x : ℂ} (hx : pt x ∈ I.fill)
    (hc : x ∈ closure (pt ⁻¹' I.region)) : pt x ∈ I.stub.trace := by
  by_contra h
  have hcl : IsClosed (pt ⁻¹' I.stub.trace) := ((IGBlueprint.Lib.N5_4.isCompact_trace I.stub).isClosed).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x h
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hc ε hε
  have hyb : y ∈ ball x ε := by rwa [mem_ball, dist_comm]
  have hy2 : pt y ∈ connectedComponentIn I.stub.traceᶜ pole := by
    by_contra h'
    exact hy.2 h'
  have hsub : pt '' ball x ε ⊆ I.stub.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hb hw
  have h1 : pt '' ball x ε ⊆ connectedComponentIn I.stub.traceᶜ (pt y) :=
    (((convex_ball x ε).isPreconnected).image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hyb) hsub
  rw [← connectedComponentIn_eq hy2] at h1
  exact hx (h1 (mem_image_of_mem _ (mem_ball_self hε)))

/-- The map of the strip coordinate of a marked cut. -/
structure StripFacts (I : AnnularCut) : Prop where
  cont : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus}
  mem : ∀ w ∈ strip I.modulus, I.logPoint w ∈ I.region
  edge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace
  fin : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.logPoint w ≠ pole
  diff : DifferentiableOn ℂ (fun w => value (I.logPoint w)) (strip I.modulus)
  inj : ∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus,
    (value (I.logPoint w) = value (I.logPoint w') ↔ ∃ n : ℤ, w' = w + n * τ)
  per : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w
  surj : ∀ p ∈ I.region, ∃ w ∈ strip I.modulus, I.logPoint w = p

theorem strip_facts (I : AnnularCut) (hI : I.marked) : StripFacts I := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hfit := hI.2.2.2.2.2.2.2.2
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  set m := I.modulus with hmdef
  set g : ℂ → Sph := fun z => I.map (pt z) with hgdef
  have hring : AnnularCut.ring m = IGBlueprint.Lib.N79_1RingEdge.ring m := rfl
  have hrm : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hreg : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo (hrm z hz)
  have hnp : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hreg z hz).1)
  have hgc : ContinuousOn g (closure (IGBlueprint.Lib.N79_1RingEdge.ring m)) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hgi : InjOn g (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro a ha b hb e
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) e)
  have hgim : g '' IGBlueprint.Lib.N79_1RingEdge.ring m
      = pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, hring, image_image]
  set G : ℂ → ℂ := fun z => value (g z) with hGdef
  have hgG : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hro : IsOpen (IGBlueprint.Lib.N79_1RingEdge.ring m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hGd : DifferentiableOn ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hrne : ∃ a ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, ∃ b ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, a ≠ b := by
    set r : ℝ := Real.exp (-(m / 2)) with hr
    have h1 : Real.exp (-m) < r := Real.exp_lt_exp.2 (by linarith)
    have h2 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h0 : 0 < r := Real.exp_pos _
    have hn : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg h0.le]
    refine ⟨r, ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, -r,
      ⟨by rw [norm_neg, hn]; exact h1, by rw [norm_neg, hn]; exact h2⟩, fun e => ?_⟩
    have := congrArg re e
    simp at this
    linarith
  have hgo : ∀ s ⊆ IGBlueprint.Lib.N79_1RingEdge.ring m, IsOpen s → IsOpen (g '' s) := by
    intro s hs hso
    have e : g '' s = pt '' (G '' s) := by
      rw [image_image]; exact image_congr fun z hz => hgG z (hs hz)
    rw [e]
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    have han : AnalyticOnNhd ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := hGd.analyticOnNhd hro
    rcases han.is_constant_or_isOpen (isPreconnected_annulus (Real.exp_pos _).le) with ⟨c, hc⟩ | h
    · obtain ⟨a, ha, b, hb, hab⟩ := hrne
      exact absurd (hgi ha hb (by rw [hgG a ha, hgG b hb, hc a ha, hc b hb])) hab
    · exact h s hs hso
  -- the outer edge
  have hcl : ∀ w : ℂ, w.re ∈ Icc 0 m → w ∈ closure (strip m) := by
    intro w hw
    have e : strip m = re ⁻¹' Ioo 0 m := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact hw
  have hexp : ∀ w ∈ strip m, exp (w - m) ∈ IGBlueprint.Lib.N79_1RingEdge.ring m := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hexpc : ∀ w : ℂ, w.re ∈ Icc 0 m → exp (w - m) ∈ closure (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro w hw
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) (hcl w hw))
    exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hexp w hw) h1
  have hout : ∀ ρ < (1 : ℝ), ∀ r < (1 : ℝ), ∃ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, r < ‖z‖ ∧
      g z ∈ pt '' (localCoord I.outer.diskChart '' {ζ : ℂ | ρ < ‖ζ‖ ∧ ‖ζ‖ < 1}) := by
    intro ρ hρ r hr
    have hne : (𝓝[strip m] (m : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact hcl _ (by simp [hm.le])
    have h1 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), ρ < ‖I.diskLog w‖ :=
      (hfit.1.norm).eventually (lt_mem_nhds (by rwa [norm_one]))
    have h2 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), r < ‖exp (w - m)‖ := by
      have hc : Continuous fun w : ℂ => ‖exp (w - m)‖ :=
        (continuous_exp.comp (continuous_id.sub continuous_const)).norm
      refine nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds ?_))
      simpa using hr
    obtain ⟨w, ⟨a, b⟩, hw⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have hz := hexp w hw
    refine ⟨_, hz, b, ?_⟩
    have hp : g (exp (w - m)) ∈ I.outer.region := (hreg _ hz).1
    rw [← hDimg] at hp
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := hp
    have hch : I.outer.diskChart (pt ζ) = g (exp (w - m)) := (hDv ζ hζ).trans e
    have hinv : InverseOn I.outer.diskChart disc (g (exp (w - m))) = pt ζ := by
      have hex : ∃ x, x ∈ disc ∧ I.outer.diskChart x = g (exp (w - m)) := ⟨pt ζ, ⟨ζ, hζ, rfl⟩, hch⟩
      have h3 := Classical.epsilon_spec hex
      exact (hI.1.2.2.2.1.1.2.2.1).injOn h3.1 ⟨ζ, hζ, rfl⟩ (h3.2.trans hch.symm)
    have hlog : I.diskLog w = ζ := by
      have e1 : pt (value (I.logPoint w)) = g (exp (w - m)) := (hgG _ hz).symm
      show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = ζ
      rw [e1, hinv]
      rfl
    rw [hlog] at a
    exact ⟨_, ⟨ζ, ⟨a, by simpa using hζ⟩, rfl⟩, e⟩
  have hinner : ∀ z : ℂ, ‖z‖ = Real.exp (-m) → g z ∈ I.stub.trace := by
    intro z hz
    obtain ⟨x, hx, e, hc⟩ := inner_to_hole hm (g := g) (D := localCoord I.outer.diskChart) (K := pt ⁻¹' I.fill)
      hDd.continuousOn hDi hDo hKc hKs hKn hgc hgi hgim hgo hout hz
    rw [e]
    refine fill_closure I hI hx (closure_mono ?_ hc)
    intro y hy
    show pt y ∈ I.region
    rw [← hKimg]
    exact mem_image_of_mem _ hy
  have hlp : ∀ w, I.logPoint w = g (exp (w - m)) := fun w => rfl
  have hedge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace := by
    intro w hw
    rw [hlp]
    refine hinner _ ?_
    rw [norm_exp]
    simp [hw]
  have hfin : ∀ w : ℂ, w.re ∈ Ico 0 m → I.logPoint w ≠ pole := by
    intro w hw h
    rcases hw.1.lt_or_eq with h0 | h0
    · exact hnp _ (hexp w ⟨h0, hw.2⟩) h
    · obtain ⟨S, hS, -⟩ := stub_facts I hI
      have := hedge w h0.symm
      rw [h, hS] at this
      obtain ⟨z, -, e⟩ := this
      exact OnePoint.coe_ne_infty z e
  have htau : ∀ n : ℤ, exp ((n : ℂ) * τ) = 1 := fun n => by
    rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]; exact exp_int_mul_two_pi_mul_I n
  have hper : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w := by
    intro w n
    rw [hlp, hlp, show w + n * τ - m = (w - m) + n * τ by ring, exp_add, htau, mul_one]
  refine ⟨?_, fun w hw => hreg _ (hexp w hw), hedge, hfin, ?_, ?_, hper, ?_⟩
  · have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    exact hgc.comp hc.continuousOn hexpc
  · have hc : Differentiable ℂ fun w : ℂ => exp (w - m) := (differentiable_id.sub_const _).cexp
    exact hGd.comp hc.differentiableOn hexp
  · intro w hw w' hw'
    constructor
    · intro e
      have h1 : g (exp (w - m)) = g (exp (w' - m)) := by
        rw [hgG _ (hexp w hw), hgG _ (hexp w' hw')]
        exact congrArg pt e
      have h2 := hgi (hexp w hw) (hexp w' hw') h1
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2.symm
      refine ⟨n, ?_⟩
      rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]
      linear_combination hn
    · rintro ⟨n, rfl⟩
      rw [hper]
  · intro p hp
    have : p ∈ g '' IGBlueprint.Lib.N79_1RingEdge.ring m := by
      rw [hgim, hKimg]; exact hp
    obtain ⟨z, hz, rfl⟩ := this
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    refine ⟨log z + m, ⟨?_, ?_⟩, ?_⟩
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_lt_log (Real.exp_pos _) hz.1
      rw [Real.log_exp] at this
      linarith
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_neg ((Real.exp_pos _).trans hz.1) hz.2
      linarith
    · rw [hlp, add_sub_cancel_right, exp_log hz0]

theorem logPoint_eq {J J' : AnnularCut} (ho : J'.outer = J.outer) (hs : J'.stub = J.stub) (hm : J'.modulus = J.modulus) :
    J'.logPoint = J.logPoint := by
  funext z
  unfold AnnularCut.logPoint AnnularCut.map AnnularCut.region AnnularCut.fill AnnularCut.openStrip
  rw [ho, hs, hm]

/-- The point of the strip coordinate is continuous up to the inner edge. -/
theorem contQ (I : AnnularCut) (hI : I.marked) :
    ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
  have sI := strip_facts I hI
  intro w hw
  have h2 : ContinuousAt value (I.logPoint w) := by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
    rw [← hz]
    exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
  exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)

/-- The inner edge is not read as one point along an interval. -/
theorem inner_not_const (I : AnnularCut) (hI : I.marked) {c d : ℝ} (hcd : c < d)
    (h : ∀ y ∈ Icc c d, I.logPoint (y*Complex.I) = I.logPoint (c*Complex.I)) : False := by
  have sI := strip_facts I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  set Q : ℂ → ℂ := fun w => value (I.logPoint w) with hQ
  set y0 : ℝ := (c+d)/2 with hy0
  set δ : ℝ := min ((d-c)/2) (I.modulus/2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδd : δ ≤ (d-c)/2 := min_le_left _ _
  have hδm : δ < I.modulus := (min_le_right _ _).trans_lt (by linarith)
  set U : Set ℂ := Ioo 0 δ ×ℂ Ioo (y0-δ) (y0+δ) with hU
  have hUS : U ⊆ {w : ℂ | w.re ∈ Ioo 0 I.modulus} := fun w hw => ⟨hw.1.1, hw.1.2.trans hδm⟩
  set K : Set ℂ := Icc 0 δ ×ℂ Icc (y0-δ) (y0+δ) with hK
  have hKS : K ⊆ {w : ℂ | w.re ∈ Ico 0 I.modulus} := fun w hw => ⟨hw.1.1, hw.1.2.trans_lt hδm⟩
  have hUK : U ⊆ K := fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  obtain ⟨M, hM⟩ := (show IsCompact K from isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    ((contQ I hI).mono hKS)
  have hedge : ∀ y ∈ Ioo (y0-δ) (y0+δ), Tendsto Q (𝓝[U] (y*Complex.I)) (𝓝 (Q (c*Complex.I))) := by
    intro y hy
    have hyI : y ∈ Icc c d := ⟨by have := hy.1; rw [hy0] at this; linarith,
      by have := hy.2; rw [hy0] at this; linarith⟩
    have hmem : (y : ℂ)*Complex.I ∈ {w : ℂ | w.re ∈ Ico 0 I.modulus} := ⟨by simp, by simpa using hm⟩
    have h1 := ((contQ I hI) _ hmem).mono_left (nhdsWithin_mono _ (hUK.trans hKS))
    have e : Q (y*Complex.I) = Q (c*Complex.I) := by
      show value _ = value _
      rw [h y hyI]
    exact e ▸ h1
  obtain ⟨p, hp, hev⟩ := IGBlueprint.Lib.N79_1RingEdge.const_of_edge (Φ := Q) (a := Q (c*Complex.I))
    (y0 := y0) (δ0 := δ) (M := M) hδ0 (sI.diff.mono hUS) (fun w hw => hM w (hUK hw)) hedge
  have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (hev.and (hUo.mem_nhds hp))
  set s : ℝ := ρ/2 with hs
  have hs0 : 0 < s := by positivity
  have h1 := hb (y := p) (by simpa using hρ)
  have h2 := hb (y := p + (s : ℂ)) (by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hs0.le, hs]
    linarith)
  obtain ⟨n, hn⟩ := (sI.inj p (hUS h1.2) _ (hUS h2.2)).1 (h1.1.trans h2.1.symm)
  have h3 := congrArg Complex.re hn
  have h4 : ((n : ℂ)*IGBlueprint.Lib.N79_1RingEdge.τ).re = 0 := by
    simp [IGBlueprint.Lib.N79_1RingEdge.τ]
  rw [Complex.add_re, Complex.add_re, h4, Complex.ofReal_re] at h3
  linarith

/-- Two force marks would make the two banks read one interval of the inner edge forwards and backwards. -/
theorem no_two_marks (J : AnnularCut) (hJ : J.marked) {F F' : ℝ} (hF : F < F') {m n : ℝ → ℝ}
    (mc : ContinuousOn m (Icc F F')) (mm : MonotoneOn m (Icc F F'))
    (nc : ContinuousOn n (Icc F F')) (na : AntitoneOn n (Icc F F'))
    (hm : ∀ y ∈ Icc F F', m y ∈ Icc (0 : ℝ) 1 ∧ J.logPoint (y*Complex.I) = J.stub.run (m y))
    (hn : ∀ y ∈ Icc F F', n y ∈ Icc (0 : ℝ) 1 ∧ J.logPoint (y*Complex.I) = J.stub.run (n y)) : False := by
  obtain ⟨e, hg, hse, -⟩ := hJ.2.2.2.2.2.2.2.1
  set r := J.stub.rep with hr
  have hofr : Curve.ofRaw r = e.prefixTo J.time := by
    rw [← hse]
    exact (Classical.epsilon_spec (IGBlueprint.Lib.N4_3Rep.hasRep J.stub)).1
  have hrun : ∀ u : ℝ, ∀ hu : u ∈ Icc (0 : ℝ) 1, J.stub.run u = r ⟨u, hu⟩ := by
    intro u hu
    unfold Curve.run
    rw [dif_pos (show u ∈ unitInterval from hu)]
  -- a part of the later range that the other bank reads earlier does not move
  have back : ∀ a b : unitInterval, a ≤ b → (∀ u : unitInterval, a ≤ u → u ≤ b → ∃ v ≤ a, r u = r v) →
      r a = r b := by
    intro a b hab h
    refine IGBlueprint.Lib.N79_1RingEdge.no_retrace hg hofr (s1 := a) (s2 := b) ?_
    refine Subset.antisymm ?_ (image_mono (Iic_subset_Iic.2 hab))
    rintro _ ⟨u, hu, rfl⟩
    by_cases hua : u ≤ a
    · exact ⟨u, hua, rfl⟩
    · obtain ⟨v, hv, he⟩ := h u (le_of_lt (not_le.1 hua)) hu
      exact ⟨v, hv, he.symm⟩
  have flat : ∀ q : ℝ → ℝ, (∀ y ∈ Icc F F', q y ∈ Icc (0 : ℝ) 1 ∧ J.logPoint (y*Complex.I) = J.stub.run (q y)) →
      ∀ c d : ℝ, c < d → Icc c d ⊆ Icc F F' → (∀ y ∈ Icc c d, q y = q c) → False := by
    intro q hq c d hcd hsub h
    refine inner_not_const J hJ hcd fun y hy => ?_
    rw [(hq y (hsub hy)).2, (hq c (hsub (left_mem_Icc.2 hcd.le))).2, h y hy]
  obtain ⟨y0, hy0, hne⟩ : ∃ y0 ∈ Icc F F', m y0 ≠ n y0 := by
    by_contra h
    push Not at h
    refine flat m hm F F' hF Subset.rfl fun y hy => ?_
    have hl : F ∈ Icc F F' := left_mem_Icc.2 hF.le
    refine le_antisymm ?_ (mm hl hy hy.1)
    rw [h y hy, h F hl]
    exact na hl hy hy.1
  -- an interval around `y0` on which the two readings stay apart
  have sep : ∀ q q' : ℝ → ℝ, ContinuousOn q (Icc F F') → ContinuousOn q' (Icc F F') → q' y0 < q y0 →
      ∃ c d mid : ℝ, c < d ∧ Icc c d ⊆ Icc F F' ∧ ∀ y ∈ Icc c d, q' y < mid ∧ mid < q y := by
    intro q q' hq hq' hlt
    set mid := (q y0 + q' y0)/2 with hmid
    have h1 : ∀ᶠ y in 𝓝[Icc F F'] y0, q' y < mid ∧ mid < q y :=
      ((hq' y0 hy0).eventually (eventually_lt_nhds (by rw [hmid]; linarith))).and
        ((hq y0 hy0).eventually (eventually_gt_nhds (by rw [hmid]; linarith)))
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have hsub : Icc (max F (y0-δ/2)) (min F' (y0+δ/2)) ⊆ Icc F F' :=
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    refine ⟨max F (y0-δ/2), min F' (y0+δ/2), mid, ?_, hsub, fun y hy => hb ⟨?_, hsub hy⟩⟩
    · refine max_lt (lt_min hF (by linarith [hy0.1])) (lt_min (by linarith [hy0.2]) (by linarith))
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h2 := (le_max_right F (y0-δ/2)).trans hy.1
      have h3 := hy.2.trans (min_le_right F' (y0+δ/2))
      exact ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨c, d, mid, hcd, hsub, hs⟩ := sep n m nc mc hlt
    have hd : d ∈ Icc c d := right_mem_Icc.2 hcd.le
    have hconst : ∀ y ∈ Icc c d, J.logPoint (y*Complex.I) = J.logPoint (d*Complex.I) := by
      intro y hy
      have hnd := hn d (hsub hd)
      have hny := hn y (hsub hy)
      have hle : n d ≤ n y := na (hsub hy) (hsub hd) hy.2
      have h := back ⟨n d, hnd.1⟩ ⟨n y, hny.1⟩ hle (fun u hu1 hu2 => by
        have hyd : Icc y d ⊆ Icc F F' := (Icc_subset_Icc hy.1 le_rfl).trans hsub
        obtain ⟨y', hy', he⟩ := intermediate_value_Icc' hy.2 (nc.mono hyd)
          (show (u : ℝ) ∈ Icc (n d) (n y) from ⟨hu1, hu2⟩)
        have hy'c : y' ∈ Icc c d := ⟨hy.1.trans hy'.1, hy'.2⟩
        have hm' := hm y' (hsub hy'c)
        refine ⟨⟨m y', hm'.1⟩, show m y' ≤ n d from ((hs y' hy'c).1.trans (hs d hd).2).le, ?_⟩
        have e1 : J.stub.run (n y') = J.stub.run (m y') := ((hn y' (hsub hy'c)).2.symm).trans hm'.2
        have e2 : (⟨n y', (hn y' (hsub hy'c)).1⟩ : unitInterval) = u := Subtype.ext he
        rw [hrun _ (hn y' (hsub hy'c)).1, hrun _ hm'.1, e2] at e1
        exact e1)
      rw [hny.2, hnd.2, hrun _ hny.1, hrun _ hnd.1]
      exact h.symm
    refine inner_not_const J hJ hcd fun y hy => ?_
    rw [hconst y hy, hconst c (left_mem_Icc.2 hcd.le)]
  · obtain ⟨c, d, mid, hcd, hsub, hs⟩ := sep m n mc nc hlt
    have hc : c ∈ Icc c d := left_mem_Icc.2 hcd.le
    refine inner_not_const J hJ hcd fun y hy => ?_
    have hmc := hm c (hsub hc)
    have hmy := hm y (hsub hy)
    have hle : m c ≤ m y := mm (hsub hc) (hsub hy) hy.1
    have h := back ⟨m c, hmc.1⟩ ⟨m y, hmy.1⟩ hle (fun u hu1 hu2 => by
      have hcy : Icc c y ⊆ Icc F F' := (Icc_subset_Icc le_rfl hy.2).trans hsub
      obtain ⟨y', hy', he⟩ := intermediate_value_Icc hy.1 (mc.mono hcy)
        (show (u : ℝ) ∈ Icc (m c) (m y) from ⟨hu1, hu2⟩)
      have hy'c : y' ∈ Icc c d := ⟨hy'.1, hy'.2.trans hy.2⟩
      have hn' := hn y' (hsub hy'c)
      refine ⟨⟨n y', hn'.1⟩, show n y' ≤ m c from ((hs y' hy'c).1.trans (hs c hc).2).le, ?_⟩
      have e1 : J.stub.run (m y') = J.stub.run (n y') := ((hm y' (hsub hy'c)).2.symm).trans hn'.2
      have e2 : (⟨m y', (hm y' (hsub hy'c)).1⟩ : unitInterval) = u := Subtype.ext he
      rw [hrun _ (hm y' (hsub hy'c)).1, hrun _ hn'.1, e2] at e1
      exact e1)
    rw [hmy.2, hmc.2, hrun _ hmy.1, hrun _ hmc.1]
    exact h.symm

theorem forceUnique : ForceUnique := by
  intro J J' hJ hJ' hk hk' ho hs ht hm hd
  have hlp : J'.logPoint = J.logPoint := logPoint_eq ho hs hm
  obtain ⟨m1, m2, ⟨m1c, m1a, -, h1⟩, ⟨m2c, m2m, -, h2⟩, -⟩ := hk
  obtain ⟨n1, n2, ⟨n1c, n1a, -, g1⟩, ⟨n2c, n2m, -, g2⟩, -⟩ := hk'
  rw [hd] at n1c n1a g1 n2c n2m g2
  simp only [hlp, hs] at g1 g2
  have hF := hJ.2.2.2.2.2.2.1
  have hF' := hJ'.2.2.2.2.2.2.1
  rw [hd] at hF'
  have a1 : J.driver ≤ J.force := by have := hF.1; linarith
  have a2 : J.force ≤ J.driver + fullTurn := by have := hF.2; linarith
  have b1 : J.driver ≤ J'.force := by have := hF'.1; linarith
  have b2 : J'.force ≤ J.driver + fullTurn := by have := hF'.2; linarith
  rcases lt_trichotomy J.force J'.force with h | h | h
  · have s2 : Icc J.force J'.force ⊆ Icc J.force (J.driver+fullTurn) := Icc_subset_Icc le_rfl b2
    have s1 : Icc J.force J'.force ⊆ Icc J.driver J'.force := Icc_subset_Icc a1 le_rfl
    exact (no_two_marks J hJ h (m2c.mono s2) (m2m.mono s2) (n1c.mono s1) (n1a.mono s1)
      (fun y hy => h2 y (s2 hy)) (fun y hy => g1 y (s1 hy))).elim
  · exact h.symm
  · have s2 : Icc J'.force J.force ⊆ Icc J'.force (J.driver+fullTurn) := Icc_subset_Icc le_rfl a2
    have s1 : Icc J'.force J.force ⊆ Icc J.driver J.force := Icc_subset_Icc b1 le_rfl
    exact (no_two_marks J hJ h (n2c.mono s2) (n2m.mono s2) (m1c.mono s1) (m1a.mono s1)
      (fun y hy => g2 y (s2 hy)) (fun y hy => h1 y (s1 hy))).elim

theorem driverTurn : DriverTurn := by
  intro J J' hJ hJ' ho hs ht hm
  have hlp : J'.logPoint = J.logPoint := logPoint_eq ho hs hm
  have sJ := strip_facts J hJ
  have hm0 : 0 < J.modulus := hJ.2.2.2.1
  have hext : Extended J.map (pt '' AnnularCut.ring J.modulus) J.region := hJ.2.2.2.2.1
  obtain ⟨e, hg, hse, hr⟩ := hJ.2.2.2.2.2.2.2.1
  obtain ⟨e', hg', hse', hr'⟩ := hJ'.2.2.2.2.2.2.2.1
  set t := J.time with htdef
  have hpre : e.prefixTo t = e'.prefixTo t := by rw [← hse, ← hs, hse', ht]
  have hη : EqOn e.η e'.η (Iic t) := fun u hu =>
    (IGBlueprint.Lib.N26_1Fin.match_time (hg t) (hg' t) hpre hu).2
  have hj : e'.j t = e.j t := by
    unfold PlaneRay.j
    rw [IGBlueprint.Lib.N26_1Fin.inv_congr' hη le_rfl]
  have hU : ∀ a : PlaneRay, a.generated → Continuous a.U := fun a ha =>
    continuous_iff_continuousAt.2 fun u => (ha (u+1)).2.1.continuousAt (Iic_mem_nhds (lt_add_one u))
  have hw : e'.w t = e.w t := by
    unfold PlaneRay.w fracTurn
    rw [IGBlueprint.Lib.N26_1Fin.cis_U_le (hg t) (hg' t) hη (hU e hg) (hU e' hg') le_rfl]
  have hrec : reciprocalDisk (e.trace t) t (e.inv t) := ((hg t).2.2.2 t le_rfl).2.1.1
  have hinvE : Extended (e.inv t) disc (unboundedComp (e.trace t)) := hrec.1
  have h0p : e.inv t (pt 0) = pole := hrec.2.1
  have htrace : J.stub.trace = pt '' e.trace t := by
    rw [hse, IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo (hg t), IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
      IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
    rfl
  have hdom : ∀ p ∈ J.region, p ∈ unboundedComp (e.trace t) := by
    intro p hp
    have h : p ∉ J.fill := hp.2
    unfold AnnularCut.fill at h
    rw [htrace] at h
    exact not_not.1 h
  set W : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0} with hWdef
  have hWo : IsOpen W := Metric.isOpen_ball.sdiff isClosed_singleton
  set g : ℂ → ℂ := localCoord (e.inv t) with hgdef
  have hmemD : ∀ a ∈ Metric.ball (0 : ℂ) 1, (pt a : Sph) ∈ disc := fun a ha => ⟨a, ha, rfl⟩
  have hfin : ∀ a ∈ W, e.inv t (pt a) ≠ pole := by
    intro a ha h
    have := hinvE.1.2.2.1.injOn (hmemD a ha.1) (hmemD 0 (Metric.mem_ball_self one_pos)) (h.trans h0p.symm)
    exact ha.2 (OnePoint.coe_injective this)
  have hval : ∀ p q : Sph, p ≠ pole → q ≠ pole → value p = value q → p = q := by
    intro p q hp hq h
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hp
    obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 hq
    rw [← ha, ← hb] at h ⊢
    exact congrArg _ h
  have hgd : DifferentiableOn ℂ g W := fun a ha =>
    (hinvE.1.2.2.2.2 a (hmemD a ha.1) (hfin a ha)).differentiableWithinAt
  have hgi : InjOn g W := by
    intro a ha b hb hab
    have h1 := hval _ _ (hfin a ha) (hfin b hb) hab
    exact OnePoint.coe_injective (hinvE.1.2.2.1.injOn (hmemD a ha.1) (hmemD b hb.1) h1)
  have hinvd : DifferentiableOn ℂ (Function.invFunOn g W) (g '' W) :=
    IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn hWo hgd hgi
  set H : ℂ → ℂ := fun z => Function.invFunOn g W (value (J.map (pt z))) with hH
  set R : Set ℂ := {z : ℂ | Real.exp (-J.modulus) < ‖z‖ ∧ ‖z‖ < 1} with hR
  have hRo : IsOpen R := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hreg : ∀ z ∈ R, J.map (pt z) ∈ J.region := fun z hz => hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hnp : ∀ z ∈ R, J.map (pt z) ≠ pole := fun z hz h =>
    pole_notin_outer J hJ (h ▸ (hreg z hz).1)
  have key : ∀ z ∈ R, value (J.map (pt z)) ∈ g '' W ∧ H z ∈ W ∧ e.inv t (pt (H z)) = J.map (pt z) := by
    intro z hz
    obtain ⟨q, ⟨a, ha, rfl⟩, hq⟩ := hinvE.1.2.2.1.surjOn (hdom _ (hreg z hz))
    have haW : a ∈ W := by
      refine ⟨ha, fun h0 => hnp z hz ?_⟩
      rw [← hq, show a = 0 from h0]
      exact h0p
    have hga : g a = value (J.map (pt z)) := congrArg value hq
    have hHa : H z = a := by
      show Function.invFunOn g W (value (J.map (pt z))) = a
      rw [← hga]
      exact hgi.leftInvOn_invFunOn haW
    exact ⟨⟨a, haW, hga⟩, hHa ▸ haW, hHa ▸ hq⟩
  have hjH : ∀ z ∈ R, value (e.j t (J.map (pt z))) = H z := by
    intro z hz
    obtain ⟨-, hW, he⟩ := key z hz
    have hex : ∃ x, x ∈ disc ∧ e.inv t x = J.map (pt z) := ⟨_, hmemD _ hW.1, he⟩
    have h := Classical.epsilon_spec hex
    have : e.j t (J.map (pt z)) = pt (H z) :=
      hinvE.1.2.2.1.injOn h.1 (hmemD _ hW.1) (h.2.trans he.symm)
    rw [this]
    rfl
  have hHd : DifferentiableOn ℂ H R := by
    have hmd : DifferentiableOn ℂ (fun z => value (J.map (pt z))) R := fun z hz =>
      (hext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hnp z hz)).differentiableWithinAt
    exact hinvd.comp hmd fun z hz => (key z hz).1
  have hHi : InjOn H R := by
    intro a ha b hb hab
    have h1 : J.map (pt a) = J.map (pt b) := by
      rw [← (key a ha).2.2, ← (key b hb).2.2, hab]
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h1)
  have hlim : ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, Real.exp (-J.modulus) < ‖z‖ → ‖z‖ < 1 →
      ‖z‖ < Real.exp (-J.modulus) + δ → 1 - ε < ‖H z‖ := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    choose z hz1 hz2 hz3 hz4 using fun n : ℕ => hcon (1/((n : ℝ)+1)) (by positivity)
    have hzR : ∀ n, z n ∈ R := fun n => ⟨hz1 n, hz2 n⟩
    have hcp : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) (1-ε)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨⟨zs, a⟩, hmem, φ, hφ, hlimit⟩ := hcp.tendsto_subseq (x := fun n => (z n, H (z n))) (fun n =>
      ⟨by rw [mem_closedBall_zero_iff]; exact (hz2 n).le, by rw [mem_closedBall_zero_iff]; exact hz4 n⟩)
    have hzs : Tendsto (fun n => z (φ n)) atTop (𝓝 zs) := (continuous_fst.tendsto _).comp hlimit
    have has : Tendsto (fun n => H (z (φ n))) atTop (𝓝 a) := (continuous_snd.tendsto _).comp hlimit
    have ha1 : ‖a‖ ≤ 1-ε := mem_closedBall_zero_iff.1 hmem.2
    have haD : a ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; linarith
    have hnorm : ‖zs‖ = Real.exp (-J.modulus) := by
      refine tendsto_nhds_unique hzs.norm ?_
      have h1 : Tendsto (fun n : ℕ => Real.exp (-J.modulus) + 1/((φ n : ℝ)+1)) atTop
          (𝓝 (Real.exp (-J.modulus))) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
        simpa using this.const_add (Real.exp (-J.modulus))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => (hz1 _).le)
        (fun n => (hz3 _).le)
    have hptR : ∀ n, (pt (z (φ n)) : Sph) ∈ closure (pt '' AnnularCut.ring J.modulus) := fun n =>
      subset_closure ⟨_, hzR _, rfl⟩
    have hpt : Tendsto (fun n => (pt (z (φ n)) : Sph)) atTop (𝓝 (pt zs)) :=
      (OnePoint.continuous_coe.tendsto _).comp hzs
    have hzsc : (pt zs : Sph) ∈ closure (pt '' AnnularCut.ring J.modulus) :=
      isClosed_closure.mem_of_tendsto hpt (Eventually.of_forall hptR)
    have h1 : Tendsto (fun n => J.map (pt (z (φ n)))) atTop (𝓝 (J.map (pt zs))) :=
      (hext.2 _ hzsc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpt, Eventually.of_forall hptR⟩)
    have hac : (pt a : Sph) ∈ closure disc := subset_closure (hmemD a haD)
    have h2 : Tendsto (fun n => e.inv t (pt (H (z (φ n))))) atTop (𝓝 (e.inv t (pt a))) :=
      (hinvE.2 _ hac).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp has,
        Eventually.of_forall fun n => subset_closure (hmemD _ (key _ (hzR _)).2.1.1)⟩)
    have heq : J.map (pt zs) = e.inv t (pt a) :=
      tendsto_nhds_unique h1 (h2.congr fun n => (key _ (hzR _)).2.2)
    have hin : J.map (pt zs) ∈ unboundedComp (e.trace t) := heq ▸ hinvE.1.2.2.1.mapsTo (hmemD a haD)
    have hzs0 : zs ≠ 0 := by
      intro h
      rw [h, norm_zero] at hnorm
      exact (Real.exp_pos _).ne hnorm
    have hedge : J.map (pt zs) ∈ J.stub.trace := by
      have h := sJ.edge (Complex.log zs + J.modulus) (by
        rw [Complex.add_re, Complex.log_re, hnorm, Real.log_exp, Complex.ofReal_re]
        ring)
      unfold AnnularCut.logPoint at h
      rwa [add_sub_cancel_right, Complex.exp_log hzs0] at h
    rw [htrace] at hedge
    exact connectedComponentIn_subset _ _ hin hedge
  have hstrip : ∀ w ∈ J.openStrip, Complex.exp (w - (J.modulus : ℂ)) ∈ R := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_exp, Real.exp_lt_exp, Complex.sub_re, Complex.ofReal_re]
      linarith [hw.1]
    · rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.sub_re, Complex.ofReal_re]
      linarith [hw.2]
  have h1 : Tendsto (fun w : ℂ => H (Complex.exp (w - (J.modulus : ℂ))))
      (𝓝[J.openStrip] (J.driver*Complex.I)) (𝓝 (cis (e.w t))) := by
    refine Tendsto.congr' ?_ hr
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hjH _ (hstrip w hw)
  have h2 : Tendsto (fun w : ℂ => H (Complex.exp (w - (J.modulus : ℂ))))
      (𝓝[J.openStrip] (J'.driver*Complex.I)) (𝓝 (cis (e.w t))) := by
    have h := hr'
    unfold AnnularCut.readsTip at h
    have hos : J'.openStrip = J.openStrip := by unfold AnnularCut.openStrip; rw [hm]
    rw [ht, hos, hj, hw, hlp] at h
    refine Tendsto.congr' ?_ h
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hjH _ (hstrip w hw)
  have hc : cis (e.w t) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨k, hk⟩ := IGBlueprint.Lib.N79_1TipTurn.same_turn hm0 hHd hHi
    (fun z a b h => (key z ⟨a, b⟩).2.1.2 h)
    (fun z a b => mem_ball_zero_iff.1 (key z ⟨a, b⟩).2.1.1) hlim hc h1 h2
  exact ⟨k, hk⟩

end Strip

section Tip
open Complex Metric

/-- PIECE (x2, proved: `cut_lift`). The disk lift is a logarithm of the disk coordinate, 0 at the outer edge at
height 0. -/
def LiftData : Prop := ∀ I : AnnularCut, I.marked →
  DifferentiableOn ℂ I.diskLift I.openStrip ∧ (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
  Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)

theorem openStrip_convex (I : AnnularCut) : Convex ℝ I.openStrip :=
  (convex_Ioo (0 : ℝ) I.modulus).linear_preimage Complex.reLm

theorem openStrip_closure {I : AnnularCut} (hm : 0 < I.modulus) {w : ℂ} (hw : w.re ∈ Icc 0 I.modulus) :
    w ∈ closure I.openStrip := by
  have : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
  rw [this, Complex.closure_preimage_re, closure_Ioo hm.ne]
  exact hw

/-- A continuous map with exponential 1 is constant on a connected set. -/
theorem exp_one_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {δ : X → ℂ}
    (hδ : ContinuousOn δ S) (h1 : ∀ x ∈ S, Complex.exp (δ x) = 1) {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    δ a = δ b := by
  have hint : ∀ x ∈ S, ∃ n : ℤ, δ x = n * (2 * Real.pi * Complex.I) := fun x hx => Complex.exp_eq_one_iff.1 (h1 x hx)
  set f : X → ℝ := fun x => (δ x).im / (2 * Real.pi) with hf
  have hfc : ContinuousOn f S := (Complex.continuous_im.comp_continuousOn hδ).div_const _
  have hfn : ∀ x (n : ℤ), δ x = n * (2 * Real.pi * Complex.I) → f x = n := by
    intro x n hn
    have : (δ x).im = n * (2 * Real.pi) := by
      rw [hn]
      simp
    show (δ x).im / (2 * Real.pi) = n
    rw [this, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  have key : ∀ x ∈ S, ∀ y ∈ S, ∀ n m : ℤ, f x = n → f y = m → ¬ n < m := by
    intro x hx y hy n m hn hm hlt
    have h2 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    have hmem : (n : ℝ) + 1 / 2 ∈ Icc (f x) (f y) := by
      rw [hn, hm]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hfz⟩ := hS.intermediate_value hx hy hfc hmem
    obtain ⟨k, hk⟩ := hint z hz
    rw [hfn z k hk] at hfz
    have h3 : ((2 * k : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h4 : 2 * k = 2 * n + 1 := by exact_mod_cast h3
    omega
  obtain ⟨n, hn⟩ := hint a ha
  obtain ⟨m, hm⟩ := hint b hb
  have e : n = m := le_antisymm (not_lt.1 (key b hb a ha m n (hfn b m hm) (hfn a n hn)))
    (not_lt.1 (key a ha b hb n m (hfn a n hn) (hfn b m hm)))
  rw [hn, hm, e]

/-- A logarithm on a convex set has a limit wherever its exponential has a limit other than 0. -/
theorem log_lim {S : Set ℂ} (hS : Convex ℝ S) {ζ D : ℂ → ℂ} {w0 L : ℂ} (hw0 : w0 ∈ closure S)
    (hζ : ContinuousOn ζ S) (hexp : ∀ w ∈ S, Complex.exp (ζ w) = D w) (hD : Tendsto D (𝓝[S] w0) (𝓝 L))
    (hL : L ≠ 0) : ∃ l, Tendsto ζ (𝓝[S] w0) (𝓝 l) ∧ Complex.exp l = L := by
  have hq : Tendsto (fun w => D w / L) (𝓝[S] w0) (𝓝 1) := by
    have := hD.div_const L
    rwa [div_self hL] at this
  have hev : ∀ᶠ w in 𝓝[S] w0, D w / L ∈ ball (1 : ℂ) (1 / 2) := hq.eventually (ball_mem_nhds _ (by norm_num))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set T := ball w0 r ∩ S with hT
  have hTc : Convex ℝ T := (convex_ball _ _).inter hS
  have hTS : T ⊆ S := inter_subset_right
  have hslit : ∀ w ∈ T, D w / L ∈ Complex.slitPlane := by
    intro w hw
    have h : ‖D w / L - 1‖ < 1 / 2 := by
      have := hsub hw
      rwa [mem_setOf_eq, mem_ball, dist_eq_norm] at this
    refine Or.inl ?_
    have h2 := (abs_le.1 (Complex.abs_re_le_norm (D w / L - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith
  have hDc : ContinuousOn (fun w => D w / L) T :=
    ((Complex.continuous_exp.comp_continuousOn (hζ.mono hTS)).congr fun w hw => (hexp w (hTS hw)).symm).div_const _
  set φ : ℂ → ℂ := fun w => ζ w - Complex.log (D w / L) with hφ
  have hφc : ContinuousOn φ T := (hζ.mono hTS).sub (hDc.clog hslit)
  have hφe : ∀ w ∈ T, Complex.exp (φ w) = L := by
    intro w hw
    have h0 : D w / L ≠ 0 := Complex.slitPlane_ne_zero (hslit w hw)
    have hD0 : D w ≠ 0 := fun h => h0 (by rw [h, zero_div])
    rw [hφ]
    beta_reduce
    rw [Complex.exp_sub, Complex.exp_log h0, hexp w (hTS hw), div_div_cancel₀ hD0]
  obtain ⟨w1, hw1S, hw1d⟩ := Metric.mem_closure_iff.1 hw0 r hr
  have hw1 : w1 ∈ T := ⟨mem_ball'.2 hw1d, hw1S⟩
  have hconst : ∀ w ∈ T, φ w = φ w1 := by
    intro w hw
    have h := exp_one_const (δ := fun w => φ w - φ w1) hTc.isPreconnected (hφc.sub continuousOn_const)
      (fun v hv => by rw [Complex.exp_sub, hφe v hv, hφe w1 hw1, div_self hL]) hw hw1
    rwa [sub_self, sub_eq_zero] at h
  refine ⟨φ w1, ?_, hφe w1 hw1⟩
  have hlog : Tendsto (fun w => φ w1 + Complex.log (D w / L)) (𝓝[S] w0) (𝓝 (φ w1)) := by
    have := (hq.clog Complex.one_mem_slitPlane).const_add (φ w1)
    rwa [Complex.log_one, add_zero] at this
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds w0 hr)] with w hwS hwr
  rw [← hconst w ⟨hwr, hwS⟩, hφ]
  exact sub_add_cancel _ _

/-- The chart coordinate of a point of the outer region, continuous there. -/
theorem chart_inv (I : AnnularCut) (hI : I.marked) : ∃ H : ℂ → ℂ,
    ContinuousOn H (localCoord I.outer.diskChart '' ball 0 1) ∧
    (∀ v ∈ localCoord I.outer.diskChart '' ball 0 1, (v ≠ 0 → H v ≠ 0) ∧
      localCoord (InverseOn I.outer.diskChart disc) v = H v) := by
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  set D := localCoord I.outer.diskChart with hD
  refine ⟨Function.invFunOn D (ball 0 1), (Lib.N79_1Ring.differentiableOn_invFunOn isOpen_ball hDd hDi).continuousOn,
    fun v hv => ?_⟩
  obtain ⟨ζ, hζ, hζv⟩ := hv
  have hH : Function.invFunOn D (ball 0 1) v = ζ := by
    rw [← hζv]
    exact hDi.leftInvOn_invFunOn hζ
  refine ⟨fun h0 h => h0 ?_, ?_⟩
  · rw [← hζv, ← hH, h, hD0]
  · have hch : I.outer.diskChart (pt ζ) = pt v := by rw [hDv ζ hζ, hζv]
    have hex : ∃ y, y ∈ disc ∧ I.outer.diskChart y = pt v := ⟨pt ζ, ⟨ζ, hζ, rfl⟩, hch⟩
    have h3 := Classical.epsilon_spec hex
    have hinv : InverseOn I.outer.diskChart disc (pt v) = pt ζ :=
      (hI.1.2.2.2.1.1.2.2.1).injOn h3.1 ⟨ζ, hζ, rfl⟩ (h3.2.trans hch.symm)
    show value (InverseOn I.outer.diskChart disc (pt v)) = _
    rw [hinv, hH]
    rfl

/-- Left of the outer edge the strip maps into the outer region. -/
theorem logPoint_outer (I : AnnularCut) (hI : I.marked) {w : ℂ} (hw : w.re ∈ Ico 0 I.modulus) :
    I.logPoint w ∈ I.outer.region ∧ I.logPoint w = pt (value (I.logPoint w)) ∧
      value (I.logPoint w) ∈ localCoord I.outer.diskChart '' ball 0 1 := by
  have sI := strip_facts I hI
  have hreg : I.logPoint w ∈ I.outer.region := by
    rcases hw.1.lt_or_eq with h | h
    · exact (sI.mem w ⟨h, hw.2⟩).1
    · exact stub_in_region hI (sI.edge w h.symm)
  have hpt : I.logPoint w = pt (value (I.logPoint w)) := by
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
    rw [← hv]
    rfl
  refine ⟨hreg, hpt, ?_⟩
  obtain ⟨-, -, -, -, himg, -⟩ := chart_facts I hI
  rw [← himg, hpt] at hreg
  obtain ⟨v, hv, e⟩ := hreg
  rwa [← OnePoint.coe_injective e]

/-- The disk coordinate is continuous up to the inner edge. -/
theorem diskLog_cont (I : AnnularCut) (hI : I.marked) :
    ContinuousOn I.diskLog {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
  obtain ⟨H, hH, hH2⟩ := chart_inv I hI
  refine (hH.comp (contQ I hI) fun w hw => (logPoint_outer I hI hw).2.2).congr fun w hw => ?_
  exact (hH2 _ (logPoint_outer I hI hw).2.2).2

theorem diskLog_ne (I : AnnularCut) (hI : I.marked) {w : ℂ} (hw : w.re ∈ Ico 0 I.modulus)
    (h0 : I.logPoint w ≠ pt 0) : I.diskLog w ≠ 0 := by
  obtain ⟨H, -, hH2⟩ := chart_inv I hI
  have h := hH2 _ (logPoint_outer I hI hw).2.2
  show localCoord (InverseOn I.outer.diskChart disc) (value (I.logPoint w)) ≠ 0
  rw [h.2]
  refine h.1 fun hv => h0 ?_
  rw [(logPoint_outer I hI hw).2.1, hv]

/-- Every point of the outer edge of the strip reads a disk angle. -/
theorem edge_lim (I : AnnularCut) (hI : I.marked) (y : ℝ) : ∃ a : ℝ,
    Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (Complex.exp (a * Complex.I))) := by
  have sI := strip_facts I hI
  have hfit := hI.2.2.2.2.2.2.2.2
  have base : ∀ y0 ∈ Ico (0 : ℝ) fullTurn, ∃ a : ℝ,
      Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + y0 * Complex.I)) (𝓝 (Complex.exp (a * Complex.I))) := by
    intro y0 hy0
    rcases hy0.1.lt_or_eq with h | h
    · obtain ⟨a, -, ha⟩ := hfit.2.2 y0 ⟨h, hy0.2⟩
      exact ⟨a, ha⟩
    · refine ⟨0, ?_⟩
      rw [← h]
      simpa using hfit.1
  have htp : (0 : ℝ) < fullTurn := Real.two_pi_pos
  set n : ℤ := toIcoDiv htp 0 y with hn
  set y0 : ℝ := toIcoMod htp 0 y with hy0
  have hy : y = y0 + n * fullTurn := by
    have := toIcoMod_add_toIcoDiv_zsmul htp 0 y
    rw [zsmul_eq_mul] at this
    exact this.symm
  obtain ⟨a, ha⟩ := base y0 (by
    have := toIcoMod_mem_Ico htp 0 y
    rwa [zero_add] at this)
  refine ⟨a, ?_⟩
  set τ : ℂ := (n : ℂ) * ((fullTurn : ℂ) * Complex.I) with hτ
  have hτre : τ.re = 0 := by simp [hτ]
  have hsh : Tendsto (fun w : ℂ => w - τ) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y0 * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have he : (I.modulus : ℂ) + y * Complex.I - τ = (I.modulus : ℂ) + y0 * Complex.I := by
        rw [hy, hτ]
        push_cast
        ring
      rw [← he]
      exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      show (w - τ).re ∈ Ioo 0 I.modulus
      rw [Complex.sub_re, hτre, sub_zero]
      exact hw
  refine (ha.comp hsh).congr fun w => ?_
  have := sI.per (w - τ) n
  have hτn : (IGBlueprint.Lib.N79_1RingEdge.τ : ℂ) = (fullTurn : ℂ) * Complex.I := by
    unfold IGBlueprint.Lib.N79_1RingEdge.τ fullTurn
    push_cast
    ring
  rw [hτn, show w - τ + (n : ℂ) * ((fullTurn : ℂ) * Complex.I) = w by rw [hτ]; ring] at this
  show localCoord (InverseOn I.outer.diskChart disc) (value (I.logPoint (w - τ))) =
    localCoord (InverseOn I.outer.diskChart disc) (value (I.logPoint w))
  rw [this]

/-- The disk lift extends continuously up to the inner edge off the origin, and to the outer edge. -/
theorem lift_ext (hLD : LiftData) (I : AnnularCut) (hI : I.marked) : ∃ Z : ℂ → ℂ,
    ContinuousOn Z {w : ℂ | w.re ∈ Icc 0 I.modulus ∧ (w.re < I.modulus → I.diskLog w ≠ 0)} ∧
    (∀ w : ℂ, w.re ∈ Icc 0 I.modulus → (w.re < I.modulus → I.diskLog w ≠ 0) →
      Tendsto I.diskLift (𝓝[I.openStrip] w) (𝓝 (Z w))) ∧
    (∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.diskLog w ≠ 0 → Complex.exp (Z w) = I.diskLog w) ∧
    (∀ w : ℂ, w.re = I.modulus → Z w = I.edgeAngle w.im * Complex.I) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hd, hex, -⟩ := hLD I hI
  have hS := openStrip_convex I
  have inner : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.diskLog w ≠ 0 →
      ∃ l, Tendsto I.diskLift (𝓝[I.openStrip] w) (𝓝 l) ∧ Complex.exp l = I.diskLog w := by
    intro w hw h0
    refine log_lim hS (openStrip_closure hm ⟨hw.1, hw.2.le⟩) hd.continuousOn hex ?_ h0
    refine ((diskLog_cont I hI) w hw).tendsto.mono_left (nhdsWithin_mono _ fun v hv => ?_)
    exact ⟨hv.1.le, hv.2⟩
  have outer : ∀ w : ℂ, w.re = I.modulus →
      Tendsto I.diskLift (𝓝[I.openStrip] w) (𝓝 (I.edgeAngle w.im * Complex.I)) := by
    intro w hw
    have hwe : (I.modulus : ℂ) + w.im * Complex.I = w := by
      rw [← hw]
      exact Complex.re_add_im w
    obtain ⟨a, ha⟩ := edge_lim I hI w.im
    rw [hwe] at ha
    have hcl : w ∈ closure I.openStrip := openStrip_closure hm ⟨hw ▸ hm.le, hw.le⟩
    have : (𝓝[I.openStrip] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    obtain ⟨l, hl, hle⟩ := log_lim hS hcl hd.continuousOn hex ha (Complex.exp_ne_zero _)
    have hre : l.re = 0 := by
      have h := congrArg (‖·‖) hle
      simp only [Complex.norm_exp_ofReal_mul_I] at h
      rw [Complex.norm_exp] at h
      exact Real.exp_eq_one_iff _ |>.1 h
    have hang : I.edgeAngle w.im = l.im := by
      show (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + w.im * Complex.I)) I.diskLift).im = l.im
      rw [hwe, hl.limUnder_eq]
    have hle2 : (I.edgeAngle w.im : ℂ) * Complex.I = l := by
      rw [hang]
      apply Complex.ext <;> simp [hre]
    rwa [hle2]
  have all : ∀ w : ℂ, w.re ∈ Icc 0 I.modulus → (w.re < I.modulus → I.diskLog w ≠ 0) →
      ∃ l, Tendsto I.diskLift (𝓝[I.openStrip] w) (𝓝 l) := by
    intro w hw h0
    rcases hw.2.lt_or_eq with h | h
    · obtain ⟨l, hl, -⟩ := inner w ⟨hw.1, h⟩ (h0 h)
      exact ⟨l, hl⟩
    · exact ⟨_, outer w h⟩
  refine ⟨extendFrom I.openStrip I.diskLift, ?_, fun w hw h0 => tendsto_extendFrom (all w hw h0), ?_, ?_⟩
  · exact continuousOn_extendFrom (fun w hw => openStrip_closure hm hw.1) fun w hw => all w hw.1 hw.2
  · intro w hw h0
    obtain ⟨l, hl, hle⟩ := inner w hw h0
    rw [extendFrom_eq (openStrip_closure hm ⟨hw.1, hw.2.le⟩) hl, hle]
  · intro w hw
    exact extendFrom_eq (openStrip_closure hm ⟨hw ▸ hm.le, hw.le⟩) (outer w hw)

/-- The disk lift of a grown cut at its driver is the lift of the old cut at the tip of the grown piece. -/
theorem grown_limit (hLD : LiftData) {I J : AnnularCut} {A : Curve} (hI : I.marked) (hJ : J.marked)
    (hout : J.outer = I.outer) (hg : I.grownAlong A J) {l : ℂ}
    (hl : Tendsto I.diskLift (𝓝[I.openStrip] (value A.finish)) (𝓝 l)) :
    Tendsto J.diskLift (𝓝[J.openStrip] (J.driver * Complex.I)) (𝓝 l) := by
  obtain ⟨Φ, hΦc, hΦ, hΦm, hΦd, -⟩ := hg
  obtain ⟨hd, hex, h0⟩ := hLD I hI
  obtain ⟨hd', hex', h0'⟩ := hLD J hJ
  have hm : 0 < J.modulus := hJ.2.2.2.1
  have hmaps : MapsTo Φ J.openStrip I.openStrip := fun w hw => (hΦ w hw).1
  have hδ1 : ∀ w ∈ J.openStrip, Complex.exp (J.diskLift w - I.diskLift (Φ w)) = 1 := by
    intro w hw
    have e : J.diskLog w = I.diskLog (Φ w) := by
      show localCoord (InverseOn J.outer.diskChart disc) (value (J.logPoint w)) =
        localCoord (InverseOn I.outer.diskChart disc) (value (I.logPoint (Φ w)))
      rw [hout, (hΦ w hw).2]
    rw [Complex.exp_sub, hex' w hw, hex _ (hmaps hw), e, div_self]
    rw [← hex _ (hmaps hw)]
    exact Complex.exp_ne_zero _
  have hδc : ContinuousOn (fun w => J.diskLift w - I.diskLift (Φ w)) J.openStrip :=
    hd'.continuousOn.sub (hd.continuousOn.comp hΦc hmaps)
  have hm0 : ((J.modulus : ℂ)) ∈ closure J.openStrip := openStrip_closure hm (by simp [hm.le])
  have : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hm0
  have hΦm' : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝[I.openStrip] (I.modulus : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hΦm, eventually_mem_nhdsWithin.mono fun w hw => hmaps hw⟩
  have hzero : ∀ w ∈ J.openStrip, J.diskLift w = I.diskLift (Φ w) := by
    intro w hw
    have h1 : Tendsto (fun w => J.diskLift w - I.diskLift (Φ w)) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
      have := h0'.sub (h0.comp hΦm')
      rwa [sub_zero] at this
    have h2 : Tendsto (fun w => J.diskLift w - I.diskLift (Φ w)) (𝓝[J.openStrip] (J.modulus : ℂ))
        (𝓝 (J.diskLift w - I.diskLift (Φ w))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact exp_one_const (openStrip_convex J).isPreconnected hδc hδ1 hw hv
    exact sub_eq_zero.1 (tendsto_nhds_unique h2 h1)
  have hΦd' : Tendsto Φ (𝓝[J.openStrip] (J.driver * Complex.I)) (𝓝[I.openStrip] (value A.finish)) :=
    tendsto_nhdsWithin_iff.2 ⟨hΦd, eventually_mem_nhdsWithin.mono fun w hw => hmaps hw⟩
  refine (hl.comp hΦd').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (hzero w hw).symm

/-- The path leaves the outer region at its first hit of the frontier. -/
theorem exit_out {I : AnnularCut} (hm : I.marked) {F : Curve} {e : PlaneRay} {κ : ℝ → ℝ}
    (h : Lib.N77_2Fin.Kap e κ) (hpath : e.path = F) :
    F.run (F.firstTime (frontier I.outer.region)) ∉ I.outer.region ∧
      F.firstTime (frontier I.outer.region) ∈ Icc (0 : ℝ) 1 ∧
      ∀ u ∈ Ico 0 (F.firstTime (frontier I.outer.region)), F.run u ∉ frontier I.outer.region := by
  have hopen : IsOpen I.outer.region :=
    IsOpen.connectedComponentIn
      ((Lib.N5_4.isCompact_trace _).isClosed.union (Lib.N5_4.isCompact_trace _).isClosed).isOpen_compl
  have hpole : F.run 1 ∉ I.outer.region := by
    intro h1
    rw [← hpath, h.run1] at h1
    refine (connectedComponentIn_subset _ _ h1) (Or.inl ?_)
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, hm.1.1⟩
  have hbdd : BddBelow (insert (1 : ℝ) {u | u ∈ unitInterval ∧ F.run u ∈ frontier I.outer.region}) := by
    refine ⟨0, ?_⟩
    rintro v (rfl | hv)
    · exact zero_le_one
    · exact hv.1.1
  set d := F.firstTime (frontier I.outer.region) with hd
  have hmem : d ∈ insert (1 : ℝ) {u | u ∈ unitInterval ∧ F.run u ∈ frontier I.outer.region} := by
    refine IsClosed.csInf_mem ?_ (insert_nonempty _ _) hbdd
    rw [insert_eq]
    exact isClosed_singleton.union
      (isClosed_Icc.inter (isClosed_frontier.preimage (Lib.N17_2Window.continuous_run F)))
  have hd1 : d ≤ 1 := csInf_le hbdd (mem_insert _ _)
  refine ⟨?_, ⟨le_csInf (insert_nonempty _ _) ?_, hd1⟩, fun u hu hfr => ?_⟩
  · rcases hmem with h1 | h1
    · rw [h1]; exact hpole
    · have := h1.2
      rw [hopen.frontier_eq] at this
      exact this.2
  · rintro v (rfl | hv)
    · exact zero_le_one
    · exact hv.1.1
  · have : d ≤ u := csInf_le hbdd (mem_insert_of_mem _ ⟨⟨hu.1, hu.2.le.trans hd1⟩, hfr⟩)
    exact (not_le.2 hu.2) this

/-- The first line read in the parameter of the path: a continuous path in the closed strip which maps to the path
and has, at the time of every initial piece of the line, the end of that piece. -/
theorem line_param {x : OuterTrial} (hx : x.success) (hp : pole ∉ x.crossing.1.trace) {κ : ℝ → ℝ}
    (h : Lib.N77_2Fin.Kap (coordinateRay x.full.1) κ) (hpath : (coordinateRay x.full.1).path = x.full.1) :
    κ x.data.time < x.full.1.firstTime (frontier x.data.outer.region) ∧
    x.full.1.firstTime (frontier x.data.outer.region) ≤ 1 ∧
    x.data.stub = x.full.1.part 0 (κ x.data.time) ∧
    ∃ z : ℝ → ℂ,
      ContinuousOn z (Icc (κ x.data.time) (x.full.1.firstTime (frontier x.data.outer.region))) ∧
      (∀ u ∈ Icc (κ x.data.time) (x.full.1.firstTime (frontier x.data.outer.region)),
        x.data.logPoint (z u) = x.full.1.run u ∧ (z u).re ∈ Icc 0 x.data.modulus ∧
        (u < x.full.1.firstTime (frontier x.data.outer.region) → (z u).re < x.data.modulus)) ∧
      z (x.full.1.firstTime (frontier x.data.outer.region)) = value x.crossing.1.finish ∧
      ∀ T ∈ Ioc (0 : ℝ) 1, ∃ u ∈ Ioc (κ x.data.time) (x.full.1.firstTime (frontier x.data.outer.region)),
        (x.crossing.1.part 0 T).map (x.data.logPoint ∘ value) = x.full.1.part (κ x.data.time) u ∧
        z u = value (x.crossing.1.run T) := by
  have hgc := line_cont hx hp
  obtain ⟨-, hm, -, -, hmp, -, hcr, hlog, -⟩ := hx
  set I := x.data with hI
  set F := x.full.1 with hF
  set A := x.crossing.1 with hA
  set e := coordinateRay F with he
  set d := F.firstTime (frontier I.outer.region) with hd
  set c := κ I.time with hc
  set g : Sph → Sph := I.logPoint ∘ value with hg
  have hmod : (0 : ℝ) < I.modulus := hm.2.2.2.1
  have hsingle : F.times (pt (e.η I.time)) = {e.capTime F I.time} := hmp.2
  have h0 : I.stub = e.prefixTo I.time := hmp.1
  have hstubF : I.stub = F.part 0 c := by
    rw [h0, ← hpath]
    exact (h.part_eq I.time).symm
  have hfirst : F.firstTime {I.stub.finish} = c := by
    have hfin : I.stub.finish = pt (e.η I.time) := by
      rw [hstubF, Lib.N1_1J.part_finish, ← hpath, hc, h.run]
    have hκ : e.capTime F I.time = c := by
      rw [← hpath]
      exact h.capTime_eq I.time
    have hs : {t ∈ unitInterval | F.run t ∈ ({I.stub.finish} : Set Sph)} = {c} := by
      rw [← hκ, ← hsingle, hfin]
      rfl
    unfold Curve.firstTime
    rw [hs, csInf_pair]
    exact min_eq_right (h.mem I.time).2.le
  have hlog1 : A.map g = F.part c d := by
    rw [← hfirst]
    exact hlog.1
  have hin := ray_in (t := I.time) hm h hpath (h0 ▸ stub_in_region hm)
  have hex := exit_out hm h hpath
  have hcI := h.mem I.time
  have hcd : c < d := hin.1
  have hd1 : d ≤ 1 := hex.2.1.2
  refine ⟨hcd, hd1, hstubF, ?_⟩
  have hcu : c ∈ unitInterval := ⟨hcI.1.le, hcI.2.le⟩
  have hdu : d ∈ unitInterval := hex.2.1
  have hnot : F.run d ≠ F.run c := fun h => hin.2 h.symm
  obtain ⟨p, -, hL, hpG, hpart, -⟩ := Lib.N79_1StubAfter.read (A := A) (g := g) hcu hdu hnot hgc hlog1
  obtain ⟨φ, hφ0, hφ1, hφmono, hφm, hφs, hφrun, hφp⟩ := Lib.N79_1PrefixLine.part_clock F hcu hdu hnot
  set ρ : ℝ → ℝ := Lib.StrongMarkov.phr p with hρ
  have hAs : A.Simple := (hcr.1.1 false).1
  have hAst : A.start = I.start false := (hcr.1.1 false).2.1
  have hAfin : A.finish ∈ I.oneEdge := (hcr.1.1 false).2.2.1
  have hAcl : A.trace ⊆ closure I.strip := (hcr.1.1 false).2.2.2.1
  have hAfirst : A.firstTime I.oneEdge = 1 := (hcr.1.1 false).2.2.2.2.1
  set w : ℝ → ℂ := fun s => value (A.run s) with hw
  have hmemA : ∀ s ∈ unitInterval, A.run s ∈ A.trace := fun s hs => ⟨s, hs, rfl⟩
  have hrz : ∀ s ∈ unitInterval, A.run s = pt (w s) := by
    intro s hs
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : A.run s = pole => hp (h ▸ hmemA s hs))
    rw [hw]
    beta_reduce
    rw [← hv]
    rfl
  have hwc : ContinuousOn w unitInterval := by
    intro s hs
    have hv : ContinuousAt value (A.run s) := by
      rw [hrz s hs]
      show ContinuousAt value ((w s : OnePoint ℂ))
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_id
    exact (hv.comp (Lib.N17_2Window.continuous_run A).continuousAt).continuousWithinAt
  have hrange : ∀ s ∈ unitInterval, (w s).re ∈ Icc 0 I.modulus := by
    intro s hs
    have h1 : (pt (w s) : Sph) ∈ closure I.strip := by
      rw [← hrz s hs]
      exact hAcl (hmemA s hs)
    have h3 := OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage (s := I.strip) h1
    rw [show ((↑) : ℂ → Sph) ⁻¹' I.strip = {v : ℂ | v.re ∈ Ioo 0 I.modulus} from
      preimage_image_eq _ OnePoint.coe_injective] at h3
    have hcl : IsClosed {v : ℂ | v.re ∈ Icc 0 I.modulus} := isClosed_Icc.preimage Complex.continuous_re
    have hsub : {v : ℂ | v.re ∈ Ioo 0 I.modulus} ⊆ {v : ℂ | v.re ∈ Icc 0 I.modulus} :=
      preimage_mono Ioo_subset_Icc_self
    exact closure_minimal hsub hcl h3
  have hwm : w 1 ∈ {v : ℂ | v.re = I.modulus} := by
    have h1 : A.run 1 ∈ I.oneEdge := hAfin
    rw [hrz 1 (by simp)] at h1
    obtain ⟨v, hv, e1⟩ := h1
    rwa [OnePoint.coe_injective e1] at hv
  have hlt : ∀ s ∈ unitInterval, s < 1 → (w s).re < I.modulus := by
    intro s hs hs1
    refine lt_of_le_of_ne (hrange s hs).2 fun heq => ?_
    have hmemE : A.run s ∈ I.oneEdge := by
      rw [hrz s hs]
      exact ⟨w s, heq, rfl⟩
    have : A.firstTime I.oneEdge ≤ s := by
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hs, hmemE⟩)
      rintro v (rfl | hv)
      · exact zero_le_one
      · exact hv.1.1
    rw [hAfirst] at this
    exact (not_le.2 hs1) this
  have hgw : ∀ s ∈ unitInterval, p (projIcc 0 1 zero_le_one s) = I.logPoint (w s) := fun s hs => hpG s hs
  -- the clock of the image of the line is strictly increasing
  have hρne : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, a < b → ρ a ≠ ρ b := by
    intro a ha b hb hab heq
    have hconst := Lib.N79_1StubAfter.const_of_phr_eq hL ha hb hab.le heq
    set b' := (a + b) / 2 with hb'
    have hab' : a < b' := by rw [hb']; linarith
    have hb'b : b' < b := by rw [hb']; linarith
    have hJ : ∀ s ∈ Icc a b', s ∈ unitInterval ∧ s < 1 ∧ I.logPoint (w s) = I.logPoint (w a) := by
      intro s hs
      have hsI : s ∈ unitInterval := ⟨ha.1.trans hs.1, (hs.2.trans hb'b.le).trans hb.2⟩
      refine ⟨hsI, (hs.2.trans_lt hb'b).trans_le hb.2, ?_⟩
      rw [← hgw s hsI, ← hgw a ha]
      exact hconst s ⟨hs.1, hs.2.trans hb'b.le⟩
    have nsimple : ∀ s t, s ∈ unitInterval → t ∈ unitInterval → s ≠ t → w s = w t → False := by
      intro s t hs ht hst he
      exact hst (hAs hs ht (by rw [hrz s hs, hrz t ht, he]))
    have hwcJ : ContinuousOn w (Icc a b') := hwc.mono fun s hs => (hJ s hs).1
    by_cases hz : ∀ s ∈ Icc a b', (w s).re = 0
    · set v : ℝ → ℝ := fun s => (w s).im with hv
      have hwv : ∀ s ∈ Icc a b', w s = (v s : ℂ) * Complex.I := by
        intro s hs
        apply Complex.ext <;> simp [hv, hz s hs]
      have haa : a ∈ Icc a b' := ⟨le_rfl, hab'.le⟩
      have hbb : b' ∈ Icc a b' := ⟨hab'.le, le_rfl⟩
      have hvc : ContinuousOn v (Icc a b') := Complex.continuous_im.comp_continuousOn hwcJ
      by_cases hconstv : ∀ s ∈ Icc a b', v s = v a
      · refine nsimple a b' (hJ a haa).1 (hJ b' hbb).1 hab'.ne ?_
        rw [hwv a haa, hwv b' hbb, hconstv b' hbb]
      · push Not at hconstv
        obtain ⟨s1, hs1, hne⟩ := hconstv
        have hIm : uIcc (v a) (v s1) ⊆ v '' Icc a b' := by
          have hsub : uIcc a s1 ⊆ Icc a b' := uIcc_subset_Icc haa hs1
          exact (intermediate_value_uIcc (hvc.mono hsub)).trans (image_mono hsub)
        refine inner_not_const I hm (c := min (v a) (v s1)) (d := max (v a) (v s1))
          (min_lt_max.2 hne.symm) fun y hy => ?_
        have key : ∀ y ∈ uIcc (v a) (v s1), I.logPoint (y * Complex.I) = I.logPoint (w a) := by
          intro y hy
          obtain ⟨s, hs, rfl⟩ := hIm hy
          rw [← hwv s hs]
          exact (hJ s hs).2.2
        rw [key y hy, key (min (v a) (v s1)) ⟨le_rfl, min_le_max⟩]
    · push Not at hz
      obtain ⟨s1, hs1, hne⟩ := hz
      have hs1I := (hJ s1 hs1).1
      have hpos : 0 < (w s1).re := lt_of_le_of_ne (hrange s1 hs1I).1 (Ne.symm hne)
      have hstripw : w s1 ∈ I.openStrip := ⟨hpos, hlt s1 hs1I (hJ s1 hs1).2.1⟩
      have htp : (0 : ℝ) < fullTurn := Real.two_pi_pos
      have hev : ∀ᶠ s in 𝓝[Icc a b'] s1, 0 < (w s).re ∧ dist (w s) (w s1) < fullTurn := by
        have hcw := (hwcJ s1 hs1).tendsto
        exact ((Complex.continuous_re.tendsto _).comp hcw |>.eventually (lt_mem_nhds hpos)).and
          (hcw.eventually (ball_mem_nhds _ htp))
      have hne' : (𝓝[Icc a b' \ {s1}] s1).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        have : Icc a b' ⊆ closure (Icc a b' \ {s1}) := by
          have hIoo : Ioo a b' \ {s1} ⊆ Icc a b' \ {s1} := diff_subset_diff_left Ioo_subset_Icc_self
          have hdense : Ioo a b' ⊆ closure (Ioo a b' \ {s1}) := by
            rw [diff_eq]
            exact (dense_compl_singleton s1).open_subset_closure_inter isOpen_Ioo
          calc Icc a b' = closure (Ioo a b') := (closure_Ioo hab'.ne).symm
            _ ⊆ closure (Ioo a b' \ {s1}) := closure_minimal hdense isClosed_closure
            _ ⊆ _ := closure_mono hIoo
        exact this hs1
      obtain ⟨s, ⟨hsre, hsd⟩, hsm⟩ :=
        ((hev.filter_mono (nhdsWithin_mono s1 (diff_subset : Icc a b' \ {s1} ⊆ Icc a b'))).and
          self_mem_nhdsWithin).exists
      have hsI := (hJ s hsm.1).1
      have hstrips : w s ∈ I.openStrip := ⟨hsre, hlt s hsI (hJ s hsm.1).2.1⟩
      have sI := strip_facts I hm
      have hval : value (I.logPoint (w s1)) = value (I.logPoint (w s)) := by
        rw [(hJ s1 hs1).2.2, (hJ s hsm.1).2.2]
      obtain ⟨n, hn⟩ := (sI.inj (w s1) hstripw (w s) hstrips).1 hval
      rw [show (IGBlueprint.Lib.N79_1RingEdge.τ : ℂ) = (fullTurn : ℂ) * Complex.I by
        unfold IGBlueprint.Lib.N79_1RingEdge.τ fullTurn
        push_cast
        ring] at hn
      have hn0 : n = 0 := by
        by_contra hn0
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        have h2 : dist (w s) (w s1) = |(n : ℝ)| * fullTurn := by
          rw [dist_eq_norm, hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast, norm_mul,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg htp.le]
        rw [h2] at hsd
        nlinarith
      refine nsimple s s1 hsI hs1I (fun h => hsm.2 h) ?_
      rw [hn, hn0]
      simp
  -- the parametrization
  have hρmem : ∀ s, ρ s ∈ unitInterval := Lib.StrongMarkov.phr_mem p
  have hρ0 : ρ 0 = 0 := Lib.StrongMarkov.phr_zero hL
  have hρ1 : ρ 1 = 1 := Lib.StrongMarkov.phr_one hL
  set R : unitInterval → unitInterval := fun s => ⟨ρ s, hρmem s⟩ with hR
  have hRc : Continuous R := ((Lib.StrongMarkov.continuous_phr p).comp continuous_subtype_val).subtype_mk _
  have hRi : Function.Injective R := by
    intro a b hab
    have e1 : ρ a = ρ b := congrArg Subtype.val hab
    rcases lt_trichotomy (a : ℝ) b with h | h | h
    · exact absurd e1 (hρne a a.2 b b.2 h)
    · exact Subtype.ext h
    · exact absurd e1.symm (hρne b b.2 a a.2 h)
  have hRs : Function.Surjective R := by
    intro y
    have hy : (y : ℝ) ∈ Icc (ρ 0) (ρ 1) := by rw [hρ0, hρ1]; exact y.2
    obtain ⟨s, hs, e1⟩ := intermediate_value_Icc zero_le_one (Lib.StrongMarkov.continuous_phr p).continuousOn hy
    exact ⟨⟨s, hs⟩, Subtype.ext e1⟩
  set E : unitInterval ≃ unitInterval := Equiv.ofBijective R ⟨hRi, hRs⟩ with hE
  set H := Continuous.homeoOfEquivCompactToT2 (f := E) hRc with hH
  set Φ : unitInterval → unitInterval := fun α => ⟨φ α, hφm α⟩ with hΦ
  have hΦc : Continuous Φ := by
    refine Monotone.continuous_of_surjective (fun a b hab => hφmono hab) fun y => ?_
    obtain ⟨a, ha, e1⟩ := hφs y.2
    exact ⟨⟨a, ha⟩, Subtype.ext e1⟩
  set α : ℝ → ℝ := fun u => (u - c) / (d - c) with hα
  set z : ℝ → ℂ := fun u => w (H.symm (Φ (projIcc 0 1 zero_le_one (α u)))) with hz
  have hdc : 0 < d - c := sub_pos.2 hcd
  have hαm : ∀ u ∈ Icc c d, α u ∈ unitInterval := fun u hu =>
    ⟨div_nonneg (sub_nonneg.2 hu.1) hdc.le, (div_le_one hdc).2 (by linarith [hu.2])⟩
  have hzc : Continuous z := by
    have h1 : Continuous fun u => ((H.symm (Φ (projIcc 0 1 zero_le_one (α u))) : unitInterval) : ℝ) :=
      continuous_subtype_val.comp (H.symm.continuous.comp (hΦc.comp (continuous_projIcc.comp
        ((continuous_id.sub continuous_const).div_const _))))
    exact hwc.comp_continuous h1 fun u => Subtype.coe_prop _
  have hHs : ∀ (y : unitInterval), ρ (H.symm y) = y := fun y => congrArg Subtype.val (H.apply_symm_apply y)
  have hHinv : ∀ (s y : unitInterval), (y : ℝ) = ρ s → H.symm y = s := by
    intro s y hy
    apply H.injective
    rw [H.apply_symm_apply]
    exact Subtype.ext hy
  have hraw : F.part c d = Curve.ofRaw p := by
    rw [← hlog1]
    refine Lib.N1_2.ofFun_eq_ofRaw fun s => ?_
    have := hpG s s.2
    rw [projIcc_val] at this
    exact this
  have hzu : ∀ u ∈ Icc c d, ∀ s : unitInterval, (s : ℝ) = H.symm (Φ (projIcc 0 1 zero_le_one (α u))) →
      I.logPoint (z u) = F.run u ∧ z u = w s := by
    intro u hu s hs
    have hzs : z u = w s := by rw [hz]; beta_reduce; rw [← hs]
    refine ⟨?_, hzs⟩
    have hρs : ρ s = φ (α u) := by
      rw [hs, hHs]
      show φ (projIcc 0 1 zero_le_one (α u) : ℝ) = φ (α u)
      rw [projIcc_of_mem zero_le_one (hαm u hu)]
    rw [hzs, ← hgw s s.2, ← Lib.StrongMarkov.run_phr hL, ← hraw]
    show (F.part c d).run (ρ s) = F.run u
    rw [hρs, hφrun _ (hαm u hu)]
    congr 1
    rw [hα]
    beta_reduce
    rw [mul_div_cancel₀ _ hdc.ne', add_sub_cancel]
  have hzd : z d = w 1 := by
    refine (hzu d ⟨hcd.le, le_rfl⟩ ⟨1, by simp⟩ ?_).2
    have e1 : α d = 1 := by rw [hα]; exact div_self hdc.ne'
    have e2 : H.symm (Φ (projIcc 0 1 zero_le_one (α d))) = ⟨1, by simp⟩ := by
      refine hHinv _ _ ?_
      show φ (projIcc 0 1 zero_le_one (α d) : ℝ) = ρ 1
      rw [e1, projIcc_right, hρ1]
      exact hφ1
    rw [e2]
  refine ⟨z, hzc.continuousOn, fun u hu => ?_, ?_, fun T hT => ?_⟩
  · set s : unitInterval := H.symm (Φ (projIcc 0 1 zero_le_one (α u))) with hs
    obtain ⟨h1, h2⟩ := hzu u hu s rfl
    refine ⟨h1, h2 ▸ hrange s s.2, fun hud => ?_⟩
    rcases lt_or_eq_of_le s.2.2 with h3 | h3
    · exact h2 ▸ hlt s s.2 h3
    · exfalso
      have heq : F.run u = F.run d := by
        have h4 := (hzu d ⟨hcd.le, le_rfl⟩ ⟨1, by simp⟩ (by
          have := (hzu d ⟨hcd.le, le_rfl⟩ _ rfl).2
          have e1 : α d = 1 := by rw [hα]; exact div_self hdc.ne'
          have e2 : H.symm (Φ (projIcc 0 1 zero_le_one (α d))) = ⟨1, by simp⟩ := by
            refine hHinv _ _ ?_
            show φ (projIcc 0 1 zero_le_one (α d) : ℝ) = ρ 1
            rw [e1, projIcc_right, hρ1]
            exact hφ1
          rw [e2])).1
        rw [← h1, h2, h3, ← hzd, h4]
      have hu0 : 0 < u := hcI.1.trans_le hu.1
      have hu1 : u < 1 := hud.trans_le hd1
      have hfr : F.run d ∈ frontier I.outer.region ∨ F.run d = pole := by
        by_cases hd1' : d = 1
        · right
          rw [hd1', ← hpath, h.run1]
        · left
          have hmem : d ∈ insert (1 : ℝ) {u | u ∈ unitInterval ∧ F.run u ∈ frontier I.outer.region} := by
            refine IsClosed.csInf_mem ?_ (insert_nonempty _ _) ⟨0, ?_⟩
            · rw [insert_eq]
              exact isClosed_singleton.union
                (isClosed_Icc.inter (isClosed_frontier.preimage (Lib.N17_2Window.continuous_run F)))
            · rintro v (rfl | hv)
              · exact zero_le_one
              · exact hv.1.1
          rcases hmem with h5 | h5
          · exact absurd h5 hd1'
          · exact h5.2
      rcases hfr with h5 | h5
      · exact hex.2.2 u ⟨hu0.le, hud⟩ (heq ▸ h5)
      · obtain ⟨t, ht⟩ := h.onto u ⟨hu0, hu1⟩
        have h6 : F.run u = pt (e.η t) := by rw [← hpath, ← ht, h.run]
        rw [heq, h5] at h6
        exact (OnePoint.coe_ne_infty _) h6.symm
  · have e1 : value A.finish = w 1 := rfl
    rw [e1, ← hzd]
  · have hTu : T ∈ unitInterval := ⟨hT.1.le, hT.2⟩
    obtain ⟨a, ha, haT⟩ := hφs (hρmem T)
    have ha0 : 0 < a := by
      refine lt_of_le_of_ne ha.1 fun h0a => ?_
      rw [← h0a, hφ0, ← hρ0] at haT
      exact hρne 0 (by simp) T hTu hT.1 haT
    set u := c + (d - c) * a with hu
    have hαu : α u = a := by
      rw [hα, hu]
      beta_reduce
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hdc.ne']
    have huc : c < u := by rw [hu]; nlinarith
    have hud : u ≤ d := by rw [hu]; nlinarith [ha.2]
    refine ⟨u, ⟨huc, hud⟩, ?_, ?_⟩
    · rw [hpart T hTu]
      show (F.part c d).part 0 (ρ T) = F.part c u
      have h1 := hφp 0 (by simp) a ha ha.1
      rw [hφ0, haT, mul_zero, add_zero] at h1
      exact h1
    · refine (hzu u ⟨huc.le, hud⟩ ⟨T, hTu⟩ ?_).2
      have e2 : H.symm (Φ (projIcc 0 1 zero_le_one (α u))) = ⟨T, hTu⟩ := by
        refine hHinv _ _ ?_
        show φ (projIcc 0 1 zero_le_one (α u) : ℝ) = ρ T
        rw [hαu, projIcc_of_mem zero_le_one ha]
        exact haT
      rw [e2]

/-- A receiver is shorter than one turn. -/
theorem receiver_close {I : AnnularCut} (hm : I.marked) {a b : ℝ} (ha : a ∈ I.outer.receivers false)
    (hb : b ∈ I.outer.receivers false) : |a - b| < fullTurn := by
  have hg := hm.1
  have hlt := hg.2.2.2.2.2.2.2.1
  have hdis := hg.2.2.2.2.2.2.2.2.1
  have htp : (0 : ℝ) < fullTurn := Real.two_pi_pos
  set lo := (I.outer.receiverEnds false).1 with hlo
  set hi := (I.outer.receiverEnds false).2 with hhi
  have hlen : hi - lo ≤ fullTurn := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr⟩ : (I.outer.receivers true).Nonempty := nonempty_Ioo.2 (hlt true)
    have hs := toIocMod_mem_Ioc htp lo r
    set s := toIocMod htp lo r with hsdef
    have hsm : s ∈ I.outer.receivers false := ⟨hs.1, hs.2.trans_lt (by rw [← hhi]; linarith)⟩
    have hcis : cis s = cis r := by
      have h1 := toIocMod_add_toIocDiv_zsmul htp lo r
      rw [zsmul_eq_mul, ← hsdef] at h1
      unfold cis
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(toIocDiv htp lo r), ?_⟩
      have h2 : s = r - (toIocDiv htp lo r : ℝ) * fullTurn := by linarith
      rw [h2]
      unfold fullTurn
      push_cast
      ring
    exact Set.disjoint_left.1 hdis ⟨s, hsm, rfl⟩ ⟨r, hr, hcis.symm⟩
  rw [abs_sub_lt_iff]
  have h1 : lo < a ∧ a < hi := ha
  have h2 : lo < b ∧ b < hi := hb
  exact ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩

theorem tipLimit_of (hLD : LiftData) : TipLimit := by
  intro x x' hx hx' hsg hnr hp hp' ho hf s J J' hg hg' hstub hmod
  have hsg' : stubGeometry x'.full.1 := hf ▸ hsg
  have hJ := stubPrefix_of hx hp hsg hg
  have hJ' := stubPrefix_of hx' hp' hsg' hg'
  rw [← hf] at hJ'
  have hxo : x.data.outer = x'.data.outer := by rw [← hx.1, ← hx'.1, ho]
  obtain ⟨hJo, hJm, -, -, -, T, hT, hjoin, hgrown⟩ := hg
  obtain ⟨hJo', hJm', -, -, -, T', hT', hjoin', hgrown'⟩ := hg'
  set F := x.full.1 with hF
  set e := coordinateRay F with he
  obtain ⟨hpath, hgen, -, hmono, -, -, htop, -⟩ := hsg
  have hm : x.data.marked := hx.2.1
  have hm' : x'.data.marked := hx'.2.1
  have hsingle : F.times (pt (e.η x.data.time)) = {e.capTime F x.data.time} := hx.2.2.2.2.1.2
  have hsingle' : F.times (pt (e.η x'.data.time)) = {e.capTime F x'.data.time} := by
    have := hx'.2.2.2.2.1.2
    rwa [← hf] at this
  obtain ⟨κ, h, hκ, -, -⟩ := Lib.N79_1StubAfter.stub_data hpath hgen hmono htop hsingle
  have P := line_param hx hp h hpath
  have P' : κ x'.data.time < F.firstTime (frontier x'.data.outer.region) ∧
      F.firstTime (frontier x'.data.outer.region) ≤ 1 ∧ x'.data.stub = F.part 0 (κ x'.data.time) ∧
      ∃ z : ℝ → ℂ, ContinuousOn z (Icc (κ x'.data.time) (F.firstTime (frontier x'.data.outer.region))) ∧
        (∀ u ∈ Icc (κ x'.data.time) (F.firstTime (frontier x'.data.outer.region)),
          x'.data.logPoint (z u) = F.run u ∧ (z u).re ∈ Icc 0 x'.data.modulus ∧
          (u < F.firstTime (frontier x'.data.outer.region) → (z u).re < x'.data.modulus)) ∧
        z (F.firstTime (frontier x'.data.outer.region)) = value x'.crossing.1.finish ∧
        ∀ T ∈ Ioc (0 : ℝ) 1, ∃ u ∈ Ioc (κ x'.data.time) (F.firstTime (frontier x'.data.outer.region)),
          (x'.crossing.1.part 0 T).map (x'.data.logPoint ∘ value) = F.part (κ x'.data.time) u ∧
          z u = value (x'.crossing.1.run T) := by
    have Q := line_param (κ := κ) hx' hp'
    rw [← hf] at Q
    exact Q h hpath
  rw [← hxo] at P'
  obtain ⟨hcd, hd1, hIstub, z, hzc, hz, hzd, hzT⟩ := P
  obtain ⟨hcd', -, hIstub', z', hzc', hz', hzd', hzT'⟩ := P'
  set I := x.data with hI
  set I' := x'.data with hI'
  set d := F.firstTime (frontier I.outer.region) with hd
  set c := κ I.time with hc
  set c' := κ I'.time with hc'
  -- the common time of the grown tip
  have hstubJ : J.stub = e.prefixTo J.time := hJ
  have hstubJ' : J'.stub = e.prefixTo J'.time := hJ'
  have htime : J.time = J'.time :=
    Lib.N79_1StubPrefix.time_of_trace hgen hgen (congrArg Curve.trace (by rw [← hstubJ, ← hstubJ', hstub]))
  set x1 := κ J.time with hx1
  have hJx : J.stub = F.part 0 x1 := by
    rw [hstubJ, ← hpath]
    exact (h.part_eq J.time).symm
  have hex := exit_out hm h hpath
  rw [← hd] at hex
  have tipu : ∀ u ∈ Ioc (0 : ℝ) d, F.part 0 u = J.stub → u = x1 := by
    intro u hu hus
    have hu1 : u ≤ 1 := hu.2.trans hd1
    have hmemu : F.run u ∈ J.stub.trace := by
      rw [← hus, Lib.N79_1StubPrefix.trace_part_image]
      refine ⟨1, by simp, ?_⟩
      show F.run (0 + (u - 0) * 1) = F.run u
      rw [zero_add, sub_zero, mul_one]
    have hud : u < d := by
      refine lt_of_le_of_ne hu.2 fun h1 => ?_
      have h2 := stub_in_region hJm hmemu
      rw [hJo, h1] at h2
      exact hex.1 h2
    obtain ⟨t2, ht2⟩ := h.onto u ⟨hu.1, hud.trans_le hd1⟩
    have h3 : e.prefixTo t2 = J.stub := by
      rw [← hus, ← ht2, ← hpath]
      exact (h.part_eq t2).symm
    have h4 : t2 = J.time :=
      Lib.N79_1StubPrefix.time_of_trace hgen hgen (congrArg Curve.trace (by rw [h3, ← hstubJ]))
    rw [← ht2, h4]
  obtain ⟨u, hu, hmapu, hzu⟩ := hzT T ⟨hT.1, hT.2.le⟩
  obtain ⟨u', hu', hmapu', hzu'⟩ := hzT' T' ⟨hT'.1, hT'.2.le⟩
  have hc0 : 0 < c := (h.mem I.time).1
  have hc0' : 0 < c' := (h.mem I'.time).1
  have hsj : ∀ t0 v : ℝ, F.times (pt (e.η t0)) = {e.capTime F t0} → κ t0 < v → v ≤ 1 →
      (F.part 0 (κ t0)).join (F.part (κ t0) v) = F.part 0 v := by
    intro t0 v hs hv hv1
    have h9 := h.capTime_eq t0
    rw [hpath] at h9
    exact Lib.N79_1StubAfter.stub_join h hpath (hs.trans (congrArg (fun r : ℝ => ({r} : Set ℝ)) h9)) hv hv1
  have hux : u = x1 := by
    refine tipu u ⟨hc0.trans hu.1, hu.2⟩ ?_
    have h1 := hsj I.time u hsingle hu.1 (hu.2.trans hd1)
    rw [← hc, ← hIstub, ← hmapu, ← hjoin] at h1
    exact h1.symm
  have hux' : u' = x1 := by
    refine tipu u' ⟨hc0'.trans hu'.1, hu'.2⟩ ?_
    have h1 := hsj I'.time u' hsingle' hu'.1 (hu'.2.trans hd1)
    rw [← hc', ← hIstub', ← hmapu', ← hjoin', ← hstub] at h1
    exact h1.symm
  have hzx : z x1 = value (x.crossing.1.run T) := hux ▸ hzu
  have hzx' : z' x1 = value (x'.crossing.1.run T') := hux' ▸ hzu'
  have hx1c : c < x1 := hux ▸ hu.1
  have hx1c' : c' < x1 := hux' ▸ hu'.1
  have hx1d : x1 < d := by
    have h1 := ray_in (t := J.time) hm h hpath (by
      rw [← hstubJ, ← hJo]
      exact stub_in_region hJm)
    exact h1.1
  -- the two lifts along the path
  obtain ⟨Z, hZc, hZt, hZe, hZo⟩ := lift_ext hLD I hm
  obtain ⟨Z', hZc', hZt', hZe', hZo'⟩ := lift_ext hLD I' hm'
  have into : ∀ (I0 : AnnularCut), I0.marked → ∀ (c0 : ℝ) (z0 : ℝ → ℂ), 0 < c0 →
      (∀ u ∈ Icc c0 d, I0.logPoint (z0 u) = F.run u ∧ (z0 u).re ∈ Icc 0 I0.modulus ∧
        (u < d → (z0 u).re < I0.modulus)) → ∀ u ∈ Icc c0 d,
      (z0 u).re < I0.modulus → I0.diskLog (z0 u) ≠ 0 := by
    intro I0 hI0 c0 z0 hc00 h0 u hu hlt
    refine diskLog_ne I0 hI0 ⟨(h0 u hu).2.1.1, hlt⟩ ?_
    rw [(h0 u hu).1]
    exact hnr u ⟨(hc00.trans_le hu.1).le, hu.2.trans hd1⟩ (hc00.trans_le hu.1)
  set m0 := max c c' with hm0
  have hsub : Icc m0 d ⊆ Icc c d := Icc_subset_Icc_left (le_max_left _ _)
  have hsub' : Icc m0 d ⊆ Icc c' d := Icc_subset_Icc_left (le_max_right _ _)
  have hm0d : m0 < d := max_lt hcd hcd'
  set δ : ℝ → ℂ := fun u => Z (z u) - Z' (z' u) with hδ
  have hδc : ContinuousOn δ (Icc m0 d) := by
    refine (hZc.comp (hzc.mono hsub) fun u hu => ?_).sub (hZc'.comp (hzc'.mono hsub') fun u hu => ?_)
    · exact ⟨(hz u (hsub hu)).2.1, into I hm c z hc0 hz u (hsub hu)⟩
    · exact ⟨(hz' u (hsub' hu)).2.1, into I' hm' c' z' hc0' hz' u (hsub' hu)⟩
  have h1 : ∀ u ∈ Ico m0 d, Complex.exp (δ u) = 1 := by
    intro u hu
    have huc := hsub (Ico_subset_Icc_self hu)
    have huc' := hsub' (Ico_subset_Icc_self hu)
    have l1 := (hz u huc).2.2 hu.2
    have l2 := (hz' u huc').2.2 hu.2
    have n1 := into I hm c z hc0 hz u huc l1
    have n2 := into I' hm' c' z' hc0' hz' u huc' l2
    have e1 : I.diskLog (z u) = I'.diskLog (z' u) := by
      show localCoord (InverseOn I.outer.diskChart disc) (value (I.logPoint (z u))) =
        localCoord (InverseOn I'.outer.diskChart disc) (value (I'.logPoint (z' u)))
      rw [(hz u huc).1, (hz' u huc').1, hxo]
    rw [hδ]
    beta_reduce
    rw [Complex.exp_sub, hZe _ ⟨(hz u huc).2.1.1, l1⟩ n1, hZe' _ ⟨(hz' u huc').2.1.1, l2⟩ n2, e1, div_self n2]
  have h1' : ∀ u ∈ Icc m0 d, Complex.exp (δ u) = 1 := by
    have hE : EqOn (fun u => Complex.exp (δ u)) (fun _ => (1 : ℂ)) (Icc m0 d) :=
      EqOn.of_subset_closure h1 (Complex.continuous_exp.comp_continuousOn hδc) continuousOn_const
        Ico_subset_Icc_self (by rw [closure_Ico hm0d.ne])
    exact fun u hu => hE hu
  have hdd : δ d = 0 := by
    have hrec := hx.2.2.2.2.2.2.1.2.1
    have hrec' := hx'.2.2.2.2.2.2.1.2.1
    have r1 := hrec.2
    have r2 := hrec'.2
    rw [← hI] at r1
    rw [← hI', ← hxo] at r2
    have e1 : (z d).re = I.modulus := by
      rw [hzd]
      obtain ⟨v, hv, e2⟩ := hrec.1
      rw [show value x.crossing.1.finish = v by rw [← e2]; rfl]
      exact hv
    have e1' : (z' d).re = I'.modulus := by
      rw [hzd']
      obtain ⟨v, hv, e2⟩ := hrec'.1
      rw [show value x'.crossing.1.finish = v by rw [← e2]; rfl]
      exact hv
    rw [← hzd] at r1
    rw [← hzd'] at r2
    have hclose := receiver_close hm r1 r2
    rw [sub_sub_sub_cancel_right] at hclose
    have h2 := h1' d ⟨hm0d.le, le_rfl⟩
    have h3 : δ d = ((I.edgeAngle (z d).im - I'.edgeAngle (z' d).im : ℝ) : ℂ) * Complex.I := by
      rw [hδ]
      beta_reduce
      rw [hZo _ e1, hZo' _ e1']
      push_cast
      ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
    rw [h3] at hn
    have h4 : I.edgeAngle (z d).im - I'.edgeAngle (z' d).im = n * fullTurn := by
      have := congrArg Complex.im hn
      simpa [fullTurn] using this
    have htp : (0 : ℝ) < fullTurn := Real.two_pi_pos
    have hn0 : n = 0 := by
      by_contra hn0
      have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      rw [h4, abs_mul, abs_of_pos htp] at hclose
      nlinarith
    rw [h3, h4, hn0]
    simp
  have hx1m : x1 ∈ Icc m0 d := ⟨max_le hx1c.le hx1c'.le, hx1d.le⟩
  have hδx : δ x1 = 0 := by
    rw [exp_one_const isPreconnected_Icc hδc h1' hx1m ⟨hm0d.le, le_rfl⟩, hdd]
  have hZZ : Z (z x1) = Z' (z' x1) := sub_eq_zero.1 hδx
  -- the limits at the two drivers
  have tip : ∀ (I0 J0 : AnnularCut) (B : Curve) (Z0 : ℂ → ℂ) (b : ℂ) (T0 : ℝ), I0.marked → J0.marked →
      J0.outer = I0.outer → I0.grownAlong (B.part 0 T0) J0 → value (B.run T0) = b →
      b.re ∈ Icc 0 I0.modulus → (b.re < I0.modulus → I0.diskLog b ≠ 0) →
      (∀ w : ℂ, w.re ∈ Icc 0 I0.modulus → (w.re < I0.modulus → I0.diskLog w ≠ 0) →
        Tendsto I0.diskLift (𝓝[I0.openStrip] w) (𝓝 (Z0 w))) →
      Tendsto J0.diskLift (𝓝[J0.openStrip] (J0.driver * Complex.I)) (𝓝 (Z0 b)) := by
    intro I0 J0 B Z0 b T0 hI0 hJ0 ho0 hgr hb hbr hbn hZ0
    refine grown_limit hLD hI0 hJ0 ho0 hgr ?_
    rw [Lib.N1_1J.part_finish, hb]
    exact hZ0 b hbr hbn
  have hx1I : x1 ∈ Icc c d := ⟨hx1c.le, hx1d.le⟩
  have hx1I' : x1 ∈ Icc c' d := ⟨hx1c'.le, hx1d.le⟩
  have L1 := tip I J x.crossing.1 Z (z x1) T hm hJm hJo hgrown hzx.symm (hz x1 hx1I).2.1
    (into I hm c z hc0 hz x1 hx1I) hZt
  have L2 := tip I' J' x'.crossing.1 Z' (z' x1) T' hm' hJm' hJo' hgrown' hzx'.symm (hz' x1 hx1I').2.1
    (into I' hm' c' z' hc0' hz' x1 hx1I') hZt'
  have hout : J'.outer = J.outer := by rw [hJo', hJo, ← hxo]
  have hlp : J'.logPoint = J.logPoint := logPoint_eq hout hstub.symm hmod.symm
  have hos : J'.openStrip = J.openStrip := by
    unfold AnnularCut.openStrip
    rw [← hmod]
  have hdl : J'.diskLift = J.diskLift := by
    have e1 : J'.diskLog = J.diskLog := by
      funext w
      unfold AnnularCut.diskLog
      rw [hlp, hout]
    unfold AnnularCut.diskLift
    rw [e1, hos, ← hmod]
  rw [hdl, hos, ← hZZ] at L2
  exact ⟨_, L1, L2⟩

end Tip

/-- **The lift of driver and force is fixed**, from the two proved facts on the disk lift and the stub mark. -/
theorem sameLift_of' (hGM : GrownMark) (hLT : LiftTurn) (hLD : LiftData) : SameLift :=
  sameLift_of hGM hLT driverTurn forceUnique (tipLimit_of hLD)

end IGBlueprint.QMeas

end
end

#print axioms IGBlueprint.QMeas.growthAlong_of
#print axioms IGBlueprint.QMeas.sameCut_of
#print axioms IGBlueprint.QMeas.sameLift_of
#print axioms IGBlueprint.QMeas.sameLift_of'
