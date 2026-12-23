import IGBlueprint.Lib.N81_2FinGroB
import IGBlueprint.Lib.N81_2FinGroD
import IGBlueprint.Lib.N81_2FinCrs
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79

/-!
# Node 81.2, `GrowthAlong` without the statement on driven lines

`trial_driven`: on a successful trial the initial parts of the first crossing line continue the ray of the stub.
`growthAlong`: the proof of `growthAlong_of` (`81.2/GrowthAlong.lean` of the other group), changed in one place: `DrivenLines` (a statement on all lines of
almost every field) is replaced by `trial_driven`, carried from the trials to the experiment field of their data cut. `CrossNull` is replaced by `crossingBorel`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.QMeas
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
attribute [-instance] curveTopology
attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric

/-- The initial parts of `A` which end in the strip continue the ray of the stub. -/
def DrivenParts (I : AnnularCut) (A : Curve) : Prop :=
  ∀ r ∈ Ioo (0 : ℝ) 1, (A.part 0 r).finish ∈ I.strip → Driven I (A.part 0 r)

/-- On a successful trial the initial parts of the first crossing line continue the ray of the stub. -/
theorem trial_driven {x : OuterTrial} (hx : x.success) (hsg : stubGeometry x.full.1) (hp : pole ∉ x.crossing.1.trace) :
    DrivenParts x.data x.crossing.1 := by
  intro r hrT hfin
  have hgc := line_cont hx hp
  obtain ⟨-, hm, -, -, hmp, -, hcr, hlog, -⟩ := hx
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
  have hr0 : 0 < r := hrT.1
  have hrI : r ∈ unitInterval := ⟨hr0.le, hrT.2.le⟩
  have hrpos : 0 < (z r).re := by
    rw [Lib.N1_1J.part_finish, hrz r hrI] at hfin
    obtain ⟨v, hv, hvz⟩ := hfin
    rw [← OnePoint.coe_injective hvz]
    exact hv.1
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
  exact ⟨e, hgen, h0, t, htlt, by rw [h0]; exact hjr⟩

/-- **`GrowthAlong`** from 79.1, `GrowthAnalytic` and `SameCut`. -/
theorem growthAlong (p : PairParameters) (h79 : Node79 p) (hDet : Determined p) (hGA : GrowthAnalytic) (hSC : SameCut) :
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
    exact (CrossBorel.crossingBorel c hc.1).nullMeasurableSet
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
  set DP : AnnularCut → Prop := fun c => ∀ᵐ h ∂c.gaussian p, c.crossing (c.experiment p h) → DrivenParts c (c.experiment p h).1
    with hDP
  have hdriven : ∀ n, ∀ᵐ c ∂(P n).map (fun x : OuterTrial => x.data), DP c := by
    intro n
    have := hPfin n
    obtain ⟨κ, hκm, hκ, hpair⟩ := Lib.N79_1Select.map_pair_of_given hdata hcross (hGiven n)
    have h1 : ∀ᵐ z ∂(P n).map (fun x : OuterTrial => (x.data, x.crossing)), DrivenParts z.1 z.2.1 := by
      refine Lib.N79_1Image.ae_map_of_standard (hdata.prodMk hcross).aemeasurable ?_
      filter_upwards [htest n, fwd n _ (hSG n), hpole n] with x h1 h2 h3
      exact trial_driven h1.1 (h2 h1.1) h3
    rw [hpair] at h1
    filter_upwards [Measure.ae_ae_of_ae_compProd h1, hκ, hKsel n, hgood n] with c h2 h3 h4 hc
    have h := h79 c hc.1 hc.2.1 hc.2.2
    have := h.1
    rw [h3, h4] at h2
    have h5 := Lib.N79_1Select.ae_of_ae_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) h2
    rw [ae_restrict_iff'₀ (hCN c hc)] at h5
    exact ae_of_ae_map h.2.1.1 h5
  have hgoodD : ∀ n, ∀ᵐ c ∂(P n).map (fun x : OuterTrial => x.data),
      (c.marked ∧ c.separated ∧ c.outer.matched p) ∧ DP c := fun n => (hgood n).and (hdriven n)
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
        have hUc : U c h = c.unselectedGrowth p s h := ite_eq_left hcD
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
        have hUc : U c h = y0 := ite_eq_right hcD
        exact ⟨(0, 0), Or.inr ⟨hcD, hUc⟩⟩
    have unique : ∀ c : AnnularCut, (c.marked ∧ c.separated ∧ c.outer.matched p) ∧ DP c →
        ∀ᵐ h ∂c.gaussian p, c.crossing (c.experiment p h) →
          ∀ J w, (((c, c.experiment p h), J), w) ∈ Q → J = U c h := by
      rintro c ⟨hc, hdc⟩
      by_cases hcD : c ∈ D
      · have hg := (h79 c hc.1 hc.2.1 hc.2.2).2.2.2.2 s hcD
        filter_upwards [hg, hCP c hc.1 hc.2.1 hc.2.2, hdc] with h hgr hpre hdr hx J w hw
        have hUc : U c h = c.unselectedGrowth p s h := ite_eq_left hcD
        obtain ⟨T, hT, hall⟩ := growth_part c _ _ s (sound c _ J w hc.1 hcD hw)
        obtain ⟨T', hT', hall'⟩ := growth_part c _ _ s (hgr hx)
        obtain ⟨r, hr, hline⟩ := hpre hx (max T T') (max_lt hT.2 hT'.2)
        have hr0 : 0 < r := hT.1.trans (lt_of_le_of_lt (le_max_left _ _) hr.1)
        have hdrr := hdr hx r ⟨hr0, hr.2⟩ hline.2.2.1
        rw [hUc]
        exact hDet c J _ h s _ _ hc.1 hc.2.1 hline hline hdrr hdrr
          (Or.inl (prefix_parts _ hr0 le_rfl hr.2.le))
          (hall r ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, hr.2⟩)
          (hall' r ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, hr.2⟩)
      · refine Eventually.of_forall fun h _ J w hw => ?_
        have hUc : U c h = y0 := ite_eq_right hcD
        rcases hw with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd h1 hcD
        · rw [hUc]
          exact h2
    obtain ⟨Ψ, F, hΨ, hF, hres⟩ := Lib.N79_1Select.growth_select
      (H := fun c : AnnularCut => Fld c.window) (fun c => c.gaussian p) (fun c => c.experiment p)
      U (fun c A => c.crossing A) (fun c => (c.marked ∧ c.separated ∧ c.outer.matched p) ∧ DP c) hQ
      (fun c hc => ⟨(h79 c hc.1.1 hc.1.2.1 hc.1.2.2).1, (h79 c hc.1.1 hc.1.2.1 hc.1.2.2).2.1.1⟩)
      (fun c hc => hCN c hc.1)
      (fun c hc => by
        have h := h79 c hc.1.1 hc.1.2.1 hc.1.2.2
        rw [Measure.map_apply₀ h.2.1.1 (hCN c hc.1)]
        exact h.2.2.1.ne')
      (fun c hc => complete c hc.1) unique P OuterTrial.data OuterTrial.crossing
      (fun x => (x.observation, x.full)) hdata hcross (hobsm.prodMk hfull) hgoodD K hGiven hKsel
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
      have hUc : U x.data h = x.data.unselectedGrowth p s h := ite_eq_left hxD'
      rw [← hUc]
      exact hh hx
    · obtain ⟨he, w, hw⟩ := h2 hs hxD'
      have hg := sound _ _ _ w hs.2.1 hxD' hw
      rw [← he]
      exact stubPrefix_of hs (h3 hs) hsg hg
  choose Ψ F hΨ hF hres using per
  exact ⟨Ψ, F, hΨ, hF, hres⟩

/-- The words of 79.1 used here. -/
theorem node79_of (p : PairParameters) (hp : p.good) (h : SelSupplier3.T791) : Node79 p := by
  intro I hI hs hm
  have := QLines.gaussian_prob p I hI
  obtain ⟨h1, -, h2, -, h3, -, -, h4⟩ := h p I hp hI hs hm
  exact ⟨inferInstance, h1, h2, h3, fun s hr => (h4 s hr).2.2⟩

/-- `LiftTurn` and `LiftData` from the lift of a marked cut. -/
theorem liftTurn : LiftTurn := fun _ hI => (QLines.cut_lift hI).2.1

theorem liftData : LiftData := fun _ hI => (QLines.cut_lift hI).1

/-- `SameCut` from the marks of the grown cut. -/
theorem sameCut (hGM : GrownMark) : SameCut :=
  sameCut_of (fun I J J' A T T' hI hA hD h0 hTT h1 hJ hJ' ho ho' hs hs' => QGrow.modulus_falls I J J' A T T' hI hA hD h0 hTT h1 hJ hJ' ho ho' hs hs')
    (sameLift_of' hGM liftTurn liftData)

/-- **`GrowthAlong`** from 79.1 and the two open texts of its proof, `GrownMark` and `GrowthAnalytic`. -/
theorem growthAlong_of_marks (h791 : SelSupplier3.T791) (hGM : GrownMark) (hGA : GrowthAnalytic) (p : PairParameters) (hp : p.good) :
    Root812I.GrowthAlong p :=
  growthAlong p (node79_of p hp h791) (fun I J J' h u A A' hI hs hA hA' hD hD' hc hJ hJ' => QGrow.growth_det p I J J' h u A A' hI hs hA hA' hD hD' hc hJ hJ')
    hGA (sameCut hGM)

end IGBlueprint.QMeas

#print axioms IGBlueprint.QMeas.growthAlong_of_marks
