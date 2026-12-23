import IGBlueprint.Lib.N80_5FinGrwRay
import IGBlueprint.Lib.N79_1CrossMeas

/-! # Taken over from `80.5/GrowRoot.lean` of the other group, part 3 (lines 1324 to 1505), text unchanged

`basicLine`, `GrowthAnalytic`, `measurableSet_basicLine`, `growNull_of`. ONE NAME IS CHANGED: `GrowNull` of `GrowRoot` (the Borel description under
the law of the field) is `GrowNullAt` here, since `Lib/GaMeasurable79.lean` has an older and stronger `GrowNull` under the same name. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.QMeas

open MeasureTheory ProbabilityTheory Set IGBlueprint.Lib
open scoped ENNReal

/-- PIECE `GrowNull` of `GrowRoot` (the Borel description of `grownIn`), under the law of the field. -/
def GrowNullAt (p : PairParameters) : Prop :=
  ∀ (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R]
    (κ : Kernel (AnnularCut × ℝ) N79_1Field.Code) [IsFiniteKernel κ],
    (∀ᵐ z ∂ R, GoodCut p z.1 ∧ κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window)) →
    ∀ B : Set AnnularCut, MeasurableSet B →
      ∃ T : Set ((AnnularCut × ℝ) × N79_1Field.Code), MeasurableSet T ∧
        ∀ᵐ z ∂ R, ∀ᵐ x ∂κ z, ((z, x) ∈ T ↔
          ∃ J ∈ B, z.1.grownIn p (N79_1Field.decode z.1.window x) z.2 J)


end IGBlueprint.QMeas

/-! ## `GrowNull`: from the edge clause and the analytic description of the grown cut -/

namespace IGBlueprint.QMeas

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Real

attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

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

/-- `GrowNull` from the four pieces. -/
theorem growNull_of (p : PairParameters) (hR : RayExists p) (hTS : TurnSpec p) (hE : EdgeBorel p)
    (hGA : GrowthAnalytic) : GrowNullAt p := by
  intro R _ κ _ hκ B hB
  obtain ⟨S, hSm, hSg, hSR⟩ : ∃ S : Set (AnnularCut × ℝ), MeasurableSet S ∧ (∀ z ∈ S, GoodCut p z.1) ∧
      ∀ᵐ z ∂ R, z ∈ S := by
    refine ⟨(toMeasurable R {z | ¬ GoodCut p z.1})ᶜ, (measurableSet_toMeasurable _ _).compl,
      fun z hz => not_not.1 fun h => hz (subset_toMeasurable _ _ h), ?_⟩
    rw [ae_iff]
    simp only [mem_compl_iff, not_not, setOf_mem_eq, measure_toMeasurable]
    exact ae_iff.1 (hκ.mono fun _ h => h.1)
  have := cut_standard
  have : StandardBorelSpace S := hSm.standardBorel
  obtain ⟨W, hWm, hW⟩ := interior_borel p hR hTS (X := S) (fun x => x.1.1)
    (measurable_fst.comp measurable_subtype_coe) (fun x => hSg x.1 x.2) false
  set μ := R.map Prod.fst with hμ
  have hμg : ∀ᵐ I ∂μ, GoodCut p I :=
    N79_1Image.ae_map_of_standard measurable_fst.aemeasurable (hκ.mono fun _ h => h.1)
  obtain ⟨TE, hTEm, hTE⟩ := hE μ inferInstance hμg false
  have hTE' : ∀ᵐ z ∂ R, ∀ᵐ h ∂z.1.gaussian p, ∀ A,
      (((z.1, N79_1Field.code z.1.window h), A) ∈ TE ↔ EdgeClause p z.1 h false A) :=
    ae_of_ae_map measurable_fst.aemeasurable hTE
  obtain ⟨M, hMm, hM⟩ := measurableSet_basicLine
  obtain ⟨Y, _, _, Q, hQm, hQ⟩ := hGA
  set U := (AnnularCut × ℝ) × N79_1Field.Code
  set V := Curve × AnnularCut × Y
  set W' : Set (U × Curve) := (fun q : (S × N79_1Field.Code) × Curve => ((q.1.1.1, q.1.2), q.2)) '' W with hW'
  have hemb : MeasurableEmbedding fun q : (S × N79_1Field.Code) × Curve => ((q.1.1.1, q.1.2), q.2) :=
    ((MeasurableEmbedding.subtype_coe hSm).prodMap MeasurableEmbedding.id).prodMap MeasurableEmbedding.id
  have hW'm : MeasurableSet W' := hemb.measurableSet_image.2 hWm
  set Z : Set (U × V) := {q | q.2.2.1 ∈ B} ∩ {q | (((q.1.1, q.2.1), q.2.2.1), q.2.2.2) ∈ Q} ∩
    {q | (q.1.1.1, q.2.1) ∈ M} ∩ {q | (q.1, q.2.1) ∈ W'} ∩ {q | ((q.1.1.1, q.1.2), q.2.1) ∈ TE} with hZ
  have hA : Measurable fun q : U × V => q.2.1 := measurable_fst.comp measurable_snd
  have hJ : Measurable fun q : U × V => q.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hy : Measurable fun q : U × V => q.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hz : Measurable fun q : U × V => q.1.1 := measurable_fst.comp measurable_fst
  have hx : Measurable fun q : U × V => q.1.2 := measurable_snd.comp measurable_fst
  have hZm : MeasurableSet Z :=
    ((((hJ hB).inter ((((hz.prodMk hA).prodMk hJ).prodMk hy) hQm)).inter
      (((measurable_fst.comp hz).prodMk hA) hMm)).inter ((measurable_fst.prodMk hA) hW'm)).inter
      ((((measurable_fst.comp hz).prodMk hx).prodMk hA) hTEm)
  set P : Set U := Prod.fst '' Z with hP
  have hPn : NullMeasurableSet P (R ⊗ₘ κ) := by
    have : StandardBorelSpace V := inferInstance
    letI := upgradeStandardBorel U
    exact InteractingSLE.analyticSet_nullMeasurableSet (hZm.analyticSet_image measurable_fst) _
  refine ⟨toMeasurable (R ⊗ₘ κ) P, measurableSet_toMeasurable _ _, ?_⟩
  have hTP : ∀ᵐ u ∂(R ⊗ₘ κ), (u ∈ toMeasurable (R ⊗ₘ κ) P ↔ u ∈ P) :=
    hPn.toMeasurable_ae_eq.mem_iff
  filter_upwards [Measure.ae_ae_of_ae_compProd hTP, hSR, hκ, hTE'] with z h1 hzS hzκ hzE
  have h2 : ∀ᵐ x ∂κ z, ((z, x) ∈ P ↔ ∃ J ∈ B, z.1.grownIn p (N79_1Field.decode z.1.window x) z.2 J) := by
    rw [hzκ.2, (N79_1Field.embedding_code _).ae_map_iff]
    filter_upwards [hzE] with h hh
    rw [N79_1Field.decode_code]
    have hm : z.1.marked := hzκ.1.1
    have hm0 : 0 < z.1.modulus := hm.2.2.2.1
    have hWc : ∀ A, (((z, N79_1Field.code z.1.window h), A) ∈ W' ↔
        (((⟨z, hzS⟩ : S), N79_1Field.code z.1.window h), A) ∈ W) := fun A =>
      hemb.injective.mem_set_image (a := (((⟨z, hzS⟩ : S), N79_1Field.code z.1.window h), A))
    have hline : ∀ A, z.1.lineBefore p h false A ↔ basicLine z.1 A ∧
        (((z, N79_1Field.code z.1.window h), A) ∈ W') ∧
        (((z.1, N79_1Field.code z.1.window h), A) ∈ TE) := by
      intro A
      rw [hWc A, hW ⟨z, hzS⟩ h A, hh A]
      unfold AnnularCut.lineBefore basicLine AnnularCut.follows
      constructor
      · rintro ⟨a, b, c, d, e, f⟩
        exact ⟨⟨a, b, c, d⟩, e, f⟩
      · rintro ⟨⟨a, b, c, d⟩, e, f⟩
        exact ⟨a, b, c, d, e, f⟩
    constructor
    · rintro ⟨⟨u, A, J, y⟩, ⟨⟨⟨⟨hJB, hq⟩, hb⟩, hi⟩, he⟩, rfl⟩
      have hb' : basicLine z.1 A := (hM z.1 A hm0).1 hb
      exact ⟨J, hJB, A, (hline A).2 ⟨hb', hi, he⟩, (hQ z.1 J z.2 A hm hb').2 ⟨y, hq⟩⟩
    · rintro ⟨J, hJB, A, hl, hg⟩
      obtain ⟨hb, hi, he⟩ := (hline A).1 hl
      obtain ⟨y, hq⟩ := (hQ z.1 J z.2 A hm hb).1 hg
      exact ⟨((z, N79_1Field.code z.1.window h), A, J, y),
        ⟨⟨⟨⟨hJB, hq⟩, (hM z.1 A hm0).2 hb⟩, hi⟩, he⟩, rfl⟩
  filter_upwards [h1, h2] with x hx1 hx2
  exact hx1.trans hx2

end IGBlueprint.QMeas
