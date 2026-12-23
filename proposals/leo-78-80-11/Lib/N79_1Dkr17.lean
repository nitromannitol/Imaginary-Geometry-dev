import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr16

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 17898 to 18601. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_CutStub
set_option autoImplicit false

/-! ## The reference coupling route to `Remainder` of 79.1: the words shared by `CutStop` and `CutJ` (x2) -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### new words -/
namespace IGBlueprint.CutRoute
open IGBlueprint IGBlueprint.QLines

def CutStubMeas (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∃ S : StateRec → Curve, Measurable S ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ J : AnnularCut, CutAt I s r (τ r) J →
        J.stub = S (r.record (refWord p I) (τ r))

/-- The capacity of a prefix of a generated ray is a measurable function of the prefix. -/
def CapTimeMeas : Prop :=
  ∃ T : Curve → ℝ, Measurable T ∧ ∀ e : PlaneRay, e.generated → ∀ t : ℝ, T (e.prefixTo t) = t

/-- The driver and the force mark of a grown cut are measurable functions of the stopped record. -/
def CutMarksMeas (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∃ D F : StateRec → ℝ, Measurable D ∧ Measurable F ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), ∃ J : AnnularCut, CutAt I s r (τ r) J ∧
        J.driver = D (r.record (refWord p I) (τ r)) ∧ J.force = F (r.record (refWord p I) (τ r))

/-- The reference word of the grown cut is, up to whole turns, a measurable function of the cut. -/
def CutWordMeas (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∃ W : AnnularCut → CircleWord, Measurable W ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ J : AnnularCut, CutAt I s r (τ r) J → J.separated →
        ∃ n : ℤ, refWord p J = shiftWord n (W J)

theorem cutJ_of_parts (p : PairParameters) (hStub : CutStubMeas p) (hCap : CapTimeMeas)
    (hMarks : CutMarksMeas p) (hWord : CutWordMeas p) : CutJ p := by
  intro I hI hsep s hs τ hτ
  obtain ⟨S, hS, hSa⟩ := hStub I hI hsep s hs τ hτ
  obtain ⟨T, hT, hTe⟩ := hCap
  obtain ⟨D, F, hD, hF, hMa⟩ := hMarks I hI hsep s hs τ hτ
  obtain ⟨W, hW, hWa⟩ := hWord I hI hsep s hs τ hτ
  refine ⟨fun z => ⟨I.outer, S z, T (S z), s, D z, F z⟩, W, ?_, hW, ?_⟩
  · exact measurable_comap_iff.2 (measurable_const.prodMk (hS.prodMk ((hT.comp hS).prodMk
      (measurable_const.prodMk (hD.prodMk hF)))))
  · filter_upwards [hSa, hMa, hWa] with r h1 h2 h3
    obtain ⟨J, hJ, hd, hf⟩ := h2
    have hstub := h1 J hJ
    have key : J = ⟨I.outer, S (r.record (refWord p I) (τ r)), T (S (r.record (refWord p I) (τ r))), s,
        D (r.record (refWord p I) (τ r)), F (r.record (refWord p I) (τ r))⟩ := by
      obtain ⟨A, -, ho, hm, hmod, -⟩ := hJ
      obtain ⟨e, he, hse, -⟩ := hm.2.2.2.2.2.2.2.1
      have htime : J.time = T J.stub := by rw [hse, hTe e he]
      rw [hstub] at htime
      cases J
      simp only at ho hmod htime hstub hd hf
      subst ho hmod htime hstub hd hf
      rfl
    have hJ' := hJ
    have hw := h3 J hJ
    rw [key] at hJ' hw
    exact ⟨hJ', hw⟩

end IGBlueprint.CutRoute

/-! ### The stub of the grown cut is a measurable function of the stopped record -/
namespace IGBlueprint.Cut79
open IGBlueprint IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.Lib
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
attribute [-instance] IGBlueprint.curveTopology

theorem measurable_ofRaw79 : Measurable Curve.ofRaw := CurveBorel.continuous_ofRaw.measurable
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [local instance] N24_5.sph_borel'

/-- `ofFun` of a function continuous on the unit interval, as `ofRaw`. -/
theorem ofFun_eq_ofRaw {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) :
    Curve.ofFun F = Curve.ofRaw ⟨fun u => F u, continuousOn_iff_continuous_domRestrict.1 hF⟩ := by
  unfold Curve.ofFun
  have hex : ∃ p : RawCurve, ∀ u : unitInterval, p u = F u :=
    ⟨⟨fun u => F u, continuousOn_iff_continuous_domRestrict.1 hF⟩, fun _ => rfl⟩
  have h := Classical.epsilon_spec hex
  congr 1
  exact ContinuousMap.ext h

theorem ofFun_congrI {F G : ℝ → Sph} (h : ∀ u : unitInterval, F u = G u) : Curve.ofFun F = Curve.ofFun G := by
  unfold Curve.ofFun
  have e : (fun p : RawCurve => ∀ u : unitInterval, p u = F u) = (fun p : RawCurve => ∀ u : unitInterval, p u = G u) := by
    funext p
    exact propext (forall_congr' fun u => by rw [h u])
  rw [e]

/-- the rational points of the unit interval -/
abbrev Qpt : Type := {u : unitInterval // ∃ x : ℚ, (x : ℝ) = (u : ℝ)}

instance : Countable Qpt := by
  have h : ∀ u : Qpt, ∃ x : ℚ, (x : ℝ) = (u.1 : ℝ) := fun u => u.2
  choose f hf using h
  refine Function.Injective.countable (f := f) fun a b hab => ?_
  refine Subtype.ext (Subtype.ext ?_)
  rw [← hf a, ← hf b, hab]

theorem dense_qpt : Dense {u : unitInterval | ∃ x : ℚ, (x : ℝ) = (u : ℝ)} := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h01 : (0 : ℝ) < 1 := one_pos
  have key : ∃ x : ℚ, (x : ℝ) ∈ Ioo 0 1 ∧ |(x : ℝ) - u| < ε := by
    have hlt : max 0 ((u : ℝ) - ε) < min 1 ((u : ℝ) + ε) := by
      refine max_lt (lt_min h01 ?_) (lt_min ?_ ?_)
      · linarith [u.2.1]
      · linarith [u.2.2]
      · linarith
    obtain ⟨x, h1, h2⟩ := exists_rat_btwn hlt
    refine ⟨x, ⟨lt_of_le_of_lt (le_max_left _ _) h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩, ?_⟩
    rw [abs_sub_lt_iff]
    constructor
    · linarith [lt_of_lt_of_le h2 (min_le_right _ _)]
    · linarith [lt_of_le_of_lt (le_max_right _ _) h1]
  obtain ⟨x, hx, hxu⟩ := key
  refine ⟨⟨x, hx.1.le, hx.2.le⟩, ⟨x, rfl⟩, ?_⟩
  rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
  exact hxu

/-- a curve can be read measurably from the values of a path at the rational times -/
theorem exists_curveOfSamples : ∃ c : (Qpt → Sph) → Curve, Measurable c ∧
    ∀ F : ℝ → Sph, ContinuousOn F unitInterval → c (fun q => F (q.1 : ℝ)) = Curve.ofFun F := by
  letI : MeasurableSpace RawCurve := borel RawCurve
  haveI : BorelSpace RawCurve := ⟨rfl⟩
  set smp : RawCurve → (Qpt → Sph) := fun f q => f q.1 with hsmp
  have hc : Continuous smp := continuous_pi fun q => continuous_eval_const q.1
  have hinj : Function.Injective smp := by
    intro f g h
    refine ContinuousMap.coe_injective (Continuous.ext_on dense_qpt f.continuous g.continuous fun u hu => ?_)
    exact congrFun h ⟨u, hu⟩
  have hemb : MeasurableEmbedding smp := hc.measurable.measurableEmbedding hinj
  obtain ⟨c, hcm, hce⟩ := hemb.exists_measurable_extend (g := Curve.ofRaw)
    measurable_ofRaw79 (fun _ => inferInstance)
  refine ⟨c, hcm, fun F hF => ?_⟩
  rw [ofFun_eq_ofRaw hF]
  exact congrFun hce ⟨fun u => F u, continuousOn_iff_continuous_domRestrict.1 hF⟩

/-- the dyadic point below `s` -/
def dyad (k : ℕ) (s : ℝ) : ℝ := (⌊s * 2 ^ k⌋ : ℝ) / 2 ^ k

theorem dyad_le (k : ℕ) (s : ℝ) : dyad k s ≤ s := by
  unfold dyad
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem tendsto_dyad (s : ℝ) : Tendsto (fun k => dyad k s) atTop (𝓝 s) := by
  have hlow : ∀ k, s - (1 / 2) ^ k ≤ dyad k s := by
    intro k
    unfold dyad
    rw [le_div_iff₀ (by positivity)]
    have h := Int.sub_one_lt_floor (s * 2 ^ k)
    have e : (s - (1 / 2) ^ k) * 2 ^ k = s * 2 ^ k - 1 := by
      rw [sub_mul, ← mul_pow]
      norm_num
    rw [e]
    exact h.le
  have h0 : Tendsto (fun k : ℕ => s - (1 / 2 : ℝ) ^ k) atTop (𝓝 s) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub s
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hlow fun k => dyad_le k s

/-- a jointly measurable version of the tip -/
def tipJ (U : ℝ → ℝ) (s : ℝ) : ℂ := limUnder atTop fun k => IGBlueprint.Lib.N20_0.exteriorTipM U (dyad k s)

theorem measurable_tipJ {α : Type*} [MeasurableSpace α] {U : α → ℝ → ℝ} {s : α → ℝ} (hU : Measurable U)
    (hs : Measurable s) : Measurable fun a => tipJ (U a) (s a) := by
  unfold tipJ
  refine (StronglyMeasurable.limUnder (l := atTop) (fun k => ?_)).measurable
  have h2 : Measurable fun x : (ℝ → ℝ) × ℤ => IGBlueprint.Lib.N20_0.exteriorTipM x.1 ((x.2 : ℝ) / 2 ^ k) :=
    measurable_from_prod_countable_left fun m => IGBlueprint.Lib.N20_0.measurable_exteriorTipM ((m : ℝ) / 2 ^ k)
  have hfl : Measurable fun a => ⌊s a * 2 ^ k⌋ := Int.measurable_floor.comp (hs.mul_const _)
  exact (h2.comp (hU.prodMk hfl)).stronglyMeasurable

/-- the tip read through `tipJ`, on times where `exteriorTipM` is a known continuous function -/
theorem tipJ_eq {U : ℝ → ℝ} {η : ℝ → ℂ} (hη : Continuous η) {s : ℝ}
    (h : ∀ t ≤ s, IGBlueprint.Lib.N20_0.exteriorTipM U t = η t) : tipJ U s = η s := by
  unfold tipJ
  refine Tendsto.limUnder_eq ?_
  have e : (fun k => IGBlueprint.Lib.N20_0.exteriorTipM U (dyad k s)) = fun k => η (dyad k s) :=
    funext fun k => h _ (dyad_le k s)
  rw [e]
  exact (hη.tendsto s).comp (tendsto_dyad s)

/-- the tip reads the driver only up to the time -/
theorem exteriorTipM_congr {U U' : ℝ → ℝ} (hU : Continuous U) (hU' : Continuous U') {s : ℝ}
    (h : EqOn U U' (Iic s)) : IGBlueprint.Lib.N20_0.exteriorTipM U s = IGBlueprint.Lib.N20_0.exteriorTipM U' s := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-s)
  have key : (fun n : ℕ => (Real.exp (-(n : ℝ)) : ℂ) *
        (IGBlueprint.Lib.N20_1T.tipM (s + (n : ℝ)).toNNReal (IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ))))⁻¹)
      =ᶠ[atTop] fun n : ℕ => (Real.exp (-(n : ℝ)) : ℂ) *
        (IGBlueprint.Lib.N20_1T.tipM (s + (n : ℝ)).toNNReal (IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ))))⁻¹ := by
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hsn : 0 ≤ s + (n : ℝ) := by
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith
    set t := (s + (n : ℝ)).toNNReal with ht
    have hg : Continuous (IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ))) :=
      (hU.comp (continuous_const.add NNReal.continuous_coe)).neg
    have hg' : Continuous (IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ))) :=
      (hU'.comp (continuous_const.add NNReal.continuous_coe)).neg
    have heq : EqOn (IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ)))
        (IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ))) (Iic t) := by
      intro u hu
      have hu' : (u : ℝ) ≤ s + n := by
        have h1 : (u : ℝ) ≤ t := NNReal.coe_le_coe.2 hu
        rwa [ht, Real.coe_toNNReal _ hsn] at h1
      exact congrArg Neg.neg (h (show -(n : ℝ) + (u : ℝ) ∈ Iic s from by
        show -(n : ℝ) + (u : ℝ) ≤ s
        linarith))
    have htip : IGBlueprint.Lib.N20_1T.tipM t (IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ))) =
        IGBlueprint.Lib.N20_1T.tipM t (IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ))) := by
      unfold IGBlueprint.Lib.N20_1T.tipM
      congr 1
      funext m
      rw [IGBlueprint.Lib.N20_1T.toC_of_continuous hg, IGBlueprint.Lib.N20_1T.toC_of_continuous hg']
      unfold IGBlueprint.Lib.N20_1T.psi
      have hinv := IGBlueprint.Lib.N27_1.DiskCongr.radialInv_congr
        (W := IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ)))
        (W' := IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ))) (t := t) heq
      have hval : IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ)) t =
          IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ)) t := heq (mem_Iic.2 le_rfl)
      change radialInv (IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ))) t _ =
        radialInv (IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ))) t _
      rw [hinv]
      change radialInv _ t ((IGBlueprint.Lib.N20_1T.rho m : ℂ) *
          cis (IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ)) t)) =
        radialInv _ t ((IGBlueprint.Lib.N20_1T.rho m : ℂ) *
          cis (IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ)) t))
      rw [hval]
    change _ * (IGBlueprint.Lib.N20_1T.tipM t _)⁻¹ = _ * (IGBlueprint.Lib.N20_1T.tipM t _)⁻¹
    rw [htip]
  unfold IGBlueprint.Lib.N20_0.exteriorTipM limUnder
  rw [Filter.map_congr key]

/-- the stopped driver, as a radial path -/
def stopR (z : StateRec) : Radial := ⟨z.2.1.1, z.2.1.2.1, ⊤⟩

theorem measurable_glued_stop (I : AnnularCut) : Measurable fun z : StateRec => glued I (stopR z) := by
  refine measurable_pi_iff.2 fun t => ?_
  unfold glued stopR
  by_cases ht : t ≤ I.time
  · simp only [if_pos ht]
    exact measurable_const
  · simp only [if_neg ht]
    have h1 : ∀ s : ℝ≥0, Measurable fun z : StateRec => z.2.1.1 s := fun s =>
      (measurable_pi_apply s).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
    exact measurable_const.sub ((h1 _).sub (h1 0))

/-- the stub read off the record -/
def stubPath (I : AnnularCut) (z : StateRec) (t : ℝ) : Sph :=
  if t ≤ 0 then pt 0 else pt (tipJ (glued I (stopR z)) (I.time + (z.1 : ℝ) + Real.log t))

theorem measurable_stubPath (I : AnnularCut) (t : ℝ) : Measurable fun z => stubPath I z t := by
  unfold stubPath
  by_cases ht : t ≤ 0
  · simp only [if_pos ht]
    exact measurable_const
  · simp only [if_neg ht]
    refine (OnePoint.continuous_coe (X := ℂ)).measurable.comp
      (measurable_tipJ (measurable_glued_stop I) ?_)
    exact (measurable_const.add (measurable_coe_nnreal_real.comp measurable_fst)).add measurable_const

/-- For a continuous driver, the record reads the stub of the glued ray. -/
theorem stubPath_record (I : AnnularCut) (r : Radial) (a : CircleWord) (t : ℝ≥0) (hW : Continuous r.W)
    (hU : Continuous (glued I r)) (hg : (gluedRay I r).generated) (hUa : Continuous (refRay I).U)
    {q : ℝ} (hq : q ∈ unitInterval) :
    stubPath I (r.record a t) q =
      (if q ≤ 0 then pt 0 else pt ((gluedRay I r).η (I.time + (t : ℝ) + Real.log q))) := by
  unfold stubPath
  by_cases h0 : q ≤ 0
  · rw [if_pos h0, if_pos h0]
  rw [if_neg h0, if_neg h0]
  have hz : (r.record a t).1 = t := rfl
  rw [hz]
  refine congrArg pt ?_
  have hW' : (stopR (r.record a t)).W = fun s => r.W (min t s) := rfl
  have hUs : Continuous (glued I (stopR (r.record a t))) := by
    unfold glued
    rw [hW']
    refine Continuous.if_le hUa (continuous_const.sub (((hW.comp (continuous_const.min
      continuous_id)).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).sub
      continuous_const)) continuous_id continuous_const ?_
    rintro x rfl
    simp
  have heq : EqOn (glued I (stopR (r.record a t))) (glued I r) (Iic (I.time + (t : ℝ))) := by
    intro x hx
    have hx' : x ≤ I.time + (t : ℝ) := hx
    unfold glued
    rw [hW']
    by_cases h : x ≤ I.time
    · rw [if_pos h, if_pos h]
    rw [if_neg h, if_neg h]
    have hle : (x - I.time).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 (by linarith)
    have e1 : min t (x - I.time).toNNReal = (x - I.time).toNNReal := min_eq_right hle
    have e0 : min t (0 : ℝ≥0) = 0 := min_eq_right (zero_le)
    simp only [e1, e0]
  have hη : Continuous (gluedRay I r).η := (IGBlueprint.Lib.N20_0.continuous_of_generated hg).2
  have hlog : Real.log q ≤ 0 := Real.log_nonpos hq.1 hq.2
  refine tipJ_eq hη fun x hx => ?_
  have hxt : x ≤ I.time + (t : ℝ) := by linarith
  rw [exteriorTipM_congr hUs hU (heq.mono (Iic_subset_Iic.2 hxt))]
  rfl

/-- `marked` gives the reading of the tip. -/
theorem tipRead_of_marked {I : AnnularCut} (hI : I.marked) : IGBlueprint.QLines.TipRead I :=
  hI.2.2.2.2.2.2.2.1

/-- A curve on the circle cannot fill a capacity interval. -/
theorem exists_tip_inside {W : Angle} (hW : Continuous W) (hgen : ∀ t, diskGenerated W t)
    (htip : Continuous (radialTip W)) {a b : ℝ≥0} (hab : a < b) :
    ∃ u ∈ Ioo a b, ‖radialTip W u‖ < 1 := by
  by_contra h
  have h' : ∀ u ∈ Ioo a b, 1 ≤ ‖radialTip W u‖ := fun u hu => not_lt.1 fun hl => h ⟨u, hu, hl⟩
  have hcl : ∀ u ∈ Icc a b, 1 ≤ ‖radialTip W u‖ := by
    have hsub : closure (Ioo a b) ⊆ {u | 1 ≤ ‖radialTip W u‖} :=
      closure_minimal h' (isClosed_le continuous_const htip.norm)
    rw [closure_Ioo hab.ne] at hsub
    exact hsub
  have hset : D \ radialTip W '' Icc 0 b = D \ radialTip W '' Icc 0 a := by
    refine Subset.antisymm (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hab.le))) ?_
    rintro z ⟨hz, hza⟩
    refine ⟨hz, ?_⟩
    rintro ⟨u, hu, rfl⟩
    rcases le_or_gt u a with hua | hua
    · exact hza ⟨u, ⟨hu.1, hua⟩, rfl⟩
    · have h1 := hcl u ⟨hua.le, hu.2⟩
      have h2 : ‖radialTip W u‖ < 1 := by
        have : radialTip W u ∈ ball (0 : ℂ) 1 := hz
        rwa [mem_ball_zero_iff] at this
      exact absurd h2 (not_lt.2 h1)
  have ha := hgen a
  have hb := hgen b
  simp only [diskGenerated] at ha hb
  obtain ⟨-, -, haB, haI, hag, haU⟩ := ha
  obtain ⟨-, -, hbB, -, hbg, hbU⟩ := hb
  have hdom : radialDomain W b = radialDomain W a := by rw [hbU, haU, hset]
  have hwa := IGBlueprint.Lib.RadSew.contW hW a
  have hwb := IGBlueprint.Lib.RadSew.contW hW b
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have h0U : (0 : ℂ) ∈ radialDomain W a := by
    have hne : (radialDomain W a).Nonempty := ⟨_, haB.mapsTo h0D⟩
    rw [haU] at hne ⊢
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hne)
  have hga0 : radialMap W a 0 = 0 := IGBlueprint.Lib.RadGen.radialMap_zero hwa
  have hfa0 : radialInv W a 0 = 0 := by
    have := haI.2 h0U
    rwa [hga0] at this
  have hDo : IsOpen D := isOpen_ball
  have hfd : DifferentiableOn ℂ (radialInv W a) D := IGBlueprint.Lib.radialInv_differentiableOn hwa
  have hgad := IGBlueprint.Lib.N36_3.differentiableOn_radialMap hwa
  have hgbd := IGBlueprint.Lib.N36_3.differentiableOn_radialMap hwb
  have hfdat : DifferentiableAt ℂ (radialInv W a) 0 := hfd.differentiableAt (hDo.mem_nhds h0D)
  have hUo := IGBlueprint.Lib.RadGen.isOpen_radialDomain hwa
  have hgaat : DifferentiableAt ℂ (radialMap W a) (radialInv W a 0) := by
    rw [hfa0]; exact hgad.differentiableAt (hUo.mem_nhds h0U)
  have hgbat : DifferentiableAt ℂ (radialMap W b) (radialInv W a 0) := by
    rw [hfa0]
    exact hgbd.differentiableAt ((IGBlueprint.Lib.RadGen.isOpen_radialDomain hwb).mem_nhds (hdom ▸ h0U))
  have h1 : deriv (radialMap W a ∘ radialInv W a) 0 = 1 := by
    have e : radialMap W a ∘ radialInv W a =ᶠ[𝓝 0] id := by
      filter_upwards [hDo.mem_nhds h0D] with z hz
      exact haI.1 hz
    rw [e.deriv_eq, deriv_id]
  rw [deriv_comp _ hgaat hfdat, hfa0, IGBlueprint.Lib.RadGen.deriv_radialMap_zero hwa] at h1
  have h2 : deriv (radialMap W b ∘ radialInv W a) 0 = (Real.exp b : ℂ) * deriv (radialInv W a) 0 := by
    rw [deriv_comp _ hgbat hfdat, hfa0, IGBlueprint.Lib.RadGen.deriv_radialMap_zero hwb]
  have hmaps : MapsTo (radialInv W a) D (radialDomain W b) := by
    rw [hdom]; exact haB.mapsTo
  have hFd : DifferentiableOn ℂ (radialMap W b ∘ radialInv W a) (ball 0 1) := hgbd.comp hfd hmaps
  have hF0 : (radialMap W b ∘ radialInv W a) 0 = 0 := by
    rw [Function.comp_apply, hfa0, IGBlueprint.Lib.RadGen.radialMap_zero hwb]
  have hFm : MapsTo (radialMap W b ∘ radialInv W a) (ball 0 1)
      (closedBall ((radialMap W b ∘ radialInv W a) 0) 1) := by
    rw [hF0]
    intro z hz
    exact ball_subset_closedBall (IGBlueprint.Lib.radialMap_mem (hmaps hz))
  have hbound := Complex.norm_deriv_le_one_of_mapsTo_ball hFd hFm one_pos
  have h3 : deriv (radialInv W a) 0 = ((Real.exp a : ℂ))⁻¹ := eq_inv_of_mul_eq_one_right h1
  rw [h2, h3, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hbound
  exact absurd (Real.exp_le_exp.1 hbound) (not_le.2 (NNReal.coe_lt_coe.2 hab))

/-- what a path in the strip has to do with the radial path `r` up to the time `T` -/
def Traces (I : AnnularCut) (r : Radial) (T : ℝ≥0) (Pt : ℝ≥0 → ℂ) : Prop :=
  ContinuousOn Pt (Icc 0 T) ∧
    (∀ u ≤ T, 0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re) ∧
    ∀ u ≤ T, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re

/-- there is only one such path -/
theorem traces_unique {I : AnnularCut} (hI : I.marked) {r : Radial} {T : ℝ≥0} (hT : 0 < T)
    (hW : Continuous r.W) (hgen : ∀ t, diskGenerated r.W t) (htip : Continuous (radialTip r.W))
    {Pt Pt' : ℝ≥0 → ℂ} (h : Traces I r T Pt) (h' : Traces I r T Pt') : EqOn Pt Pt' (Icc 0 T) := by
  have ht := tipRead_of_marked hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨α, -, ha, hper, -, -, hlim⟩ := ref_edge I hI ht
  obtain ⟨-, -, hsper, hsinj, -, -, -, hac, harg⟩ := ref_read I hI ht
  have hopen : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
  have hconv : Convex ℝ I.openStrip := by
    rw [hopen]
    exact (convex_Ioo 0 I.modulus).linear_preimage Complex.reLm
  have hne : (𝓝[I.openStrip] (0 : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, hopen, Complex.closure_preimage_re, closure_Ioo hm.ne]
    simpa using hm.le
  -- a turn of the strip turns the argument back
  have hturn : ∀ j : ℤ, ∀ w ∈ I.openStrip,
      refArg I (w + ((j * (2 * π) : ℝ) : ℂ) * Complex.I) = refArg I w - j * (2 * π) := by
    intro j
    set c : ℂ := ((j * (2 * π) : ℝ) : ℂ) * Complex.I with hc
    have hcre : c.re = 0 := by simp [hc]
    have hmem : ∀ w ∈ I.openStrip, w + c ∈ I.openStrip := by
      intro w hw
      have : (w + c).re = w.re := by rw [Complex.add_re, hcre, add_zero]
      show (w + c).re ∈ Ioo 0 I.modulus
      rw [this]; exact hw
    have hper2 : Function.Periodic (stubMap I ·) 0 := fun w => by simp
    have hsp : ∀ w ∈ I.openStrip, stubMap I (w + c) = stubMap I w := by
      have h1 : ∀ n : ℕ, ∀ w ∈ I.openStrip,
          stubMap I (w + ((n * (2 * π) : ℝ) : ℂ) * Complex.I) = stubMap I w ∧
          w + ((n * (2 * π) : ℝ) : ℂ) * Complex.I ∈ I.openStrip := by
        intro n
        induction n with
        | zero => intro w hw; simp [hw]
        | succ n ih =>
          intro w hw
          obtain ⟨e1, m1⟩ := ih w hw
          have e : w + (((n + 1 : ℕ) * (2 * π) : ℝ) : ℂ) * Complex.I =
              (w + ((n * (2 * π) : ℝ) : ℂ) * Complex.I) + ((2 * π : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [e]
          refine ⟨(hsper _ m1).trans e1, ?_⟩
          show _ ∈ Ioo 0 I.modulus
          have : ((w + ((n * (2 * π) : ℝ) : ℂ) * Complex.I) + ((2 * π : ℝ) : ℂ) * Complex.I).re = w.re := by simp
          rw [this]; exact hw
      intro w hw
      rcases Int.eq_nat_or_neg j with ⟨n, hn | hn⟩
      · have : c = ((n * (2 * π) : ℝ) : ℂ) * Complex.I := by rw [hc, hn]; push_cast; ring
        rw [this]; exact (h1 n w hw).1
      · have e : c = -(((n * (2 * π) : ℝ) : ℂ) * Complex.I) := by rw [hc, hn]; push_cast; ring
        have m : w + c ∈ I.openStrip := hmem w hw
        have h2 := (h1 n _ m).1
        have e2 : w + c + ((n * (2 * π) : ℝ) : ℂ) * Complex.I = w := by rw [e]; ring
        rw [e2] at h2
        exact h2.symm
    set g : ℂ → ℝ := fun w => (refArg I (w + c) - refArg I w) / (2 * π) with hg
    have hgc : ContinuousOn g I.openStrip :=
      ((hac.comp (continuousOn_id.add continuousOn_const) hmem).sub hac).div_const _
    have hgint : ∀ w ∈ I.openStrip, ∃ n : ℤ, g w = n := by
      intro w hw
      have h1 := (harg _ (hmem w hw)).2
      have h2 := (harg w hw).2
      rw [hsp w hw] at h1
      have h3 : cis (refArg I (w + c)) = cis (refArg I w) := by
        have hn : (‖stubMap I w‖ : ℂ) ≠ 0 := by
          exact_mod_cast (norm_ne_zero_iff.2 (harg w hw).1)
        exact mul_left_cancel₀ hn (h1.symm.trans h2)
      unfold cis at h3
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
      refine ⟨n, ?_⟩
      have h4 := congrArg Complex.im hn
      simp at h4
      rw [hg]
      dsimp only
      rw [div_eq_iff (by positivity), h4]
      ring
    have hgconst : ∀ x ∈ I.openStrip, ∀ y ∈ I.openStrip, g x = g y := by
      intro x hx y hy
      by_contra hxy
      have hconn := (hconv.isPreconnected.image g hgc)
      have key : ∀ x y, x ∈ I.openStrip → y ∈ I.openStrip → g x < g y → False := by
        intro x y hx hy hlt
        obtain ⟨m, hm'⟩ := hgint x hx
        obtain ⟨n, hn'⟩ := hgint y hy
        have hmn : m < n := by exact_mod_cast (hm' ▸ hn' ▸ hlt)
        have hmid : (m : ℝ) + 1 / 2 ∈ Icc (g x) (g y) := by
          have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
          rw [hm', hn']
          constructor <;> linarith
        obtain ⟨z, hz, hzz⟩ := hconn.Icc_subset (mem_image_of_mem g hx) (mem_image_of_mem g hy) hmid
        obtain ⟨k, hk⟩ := hgint z hz
        rw [hk] at hzz
        have h2 : (2 : ℤ) * k = 2 * m + 1 := by
          have : (2 : ℝ) * k = 2 * m + 1 := by rw [hzz]; ring
          exact_mod_cast this
        omega
      rcases lt_or_gt_of_ne hxy with hl | hl
      · exact key x y hx hy hl
      · exact key y x hy hx hl
    intro w hw
    have hlim0 : Tendsto (refArg I) (𝓝[I.openStrip] (0 : ℂ)) (𝓝 (α 0)) := by simpa using hlim 0
    have hlimc : Tendsto (refArg I) (𝓝[I.openStrip] c) (𝓝 (α (j * (2 * π)))) := hlim _
    have htr : Tendsto (fun x => x + c) (𝓝[I.openStrip] (0 : ℂ)) (𝓝[I.openStrip] c) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun x => x + c) (𝓝 (0 : ℂ)) (𝓝 (0 + c)) := (continuous_add_const c).tendsto 0
        rw [zero_add] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using hmem x hx
    have hg0 : Tendsto g (𝓝[I.openStrip] (0 : ℂ)) (𝓝 ((α (j * (2 * π)) - α 0) / (2 * π))) :=
      ((hlimc.comp htr).sub hlim0).div_const _
    have hgw : Tendsto g (𝓝[I.openStrip] (0 : ℂ)) (𝓝 (g w)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using hgconst w hw x hx
    have hval := tendsto_nhds_unique hgw hg0
    have hα : α (j * (2 * π)) = α 0 - j * (2 * π) := by
      have h1 : ∀ n : ℕ, α (n * (2 * π)) = α 0 - n * (2 * π) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have e : ((n + 1 : ℕ) : ℝ) * (2 * π) = n * (2 * π) + 2 * π := by push_cast; ring
          rw [e, hper, ih]
          ring
      have h2 : ∀ n : ℕ, α (-(n * (2 * π))) = α 0 + n * (2 * π) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have h3 := hper (-(((n + 1 : ℕ) : ℝ) * (2 * π)))
          have e : -(((n + 1 : ℕ) : ℝ) * (2 * π)) + 2 * π = -(n * (2 * π)) := by push_cast; ring
          rw [e, ih] at h3
          push_cast at h3 ⊢
          linarith
      rcases Int.eq_nat_or_neg j with ⟨n, hn | hn⟩
      · rw [hn]; push_cast; exact h1 n
      · rw [hn]; push_cast
        rw [neg_mul, h2 n]; ring
    have hgv : g w = -j := by
      rw [hval, hα]
      field_simp
      ring
    have : (refArg I (w + c) - refArg I w) / (2 * π) = -j := hgv
    rw [div_eq_iff (by positivity)] at this
    linarith
  -- the two paths agree where the tip is inside the disk
  set E : Set ℝ≥0 := {u | u ∈ Icc 0 T ∧ ‖radialTip r.W u‖ < 1} with hE
  have hEq : EqOn Pt Pt' E := by
    rintro u ⟨hu, hin⟩
    obtain ⟨m1, s1, a1⟩ := h.2.1 u hu.2 (h.2.2 u hu.2 hin)
    obtain ⟨m2, s2, a2⟩ := h'.2.1 u hu.2 (h'.2.2 u hu.2 hin)
    obtain ⟨j, hj⟩ := hsinj _ m1 _ m2 (s1.trans s2.symm)
    have h1 := hturn j _ m1
    rw [← hj, a1, a2] at h1
    have hj0 : (j : ℝ) * (2 * π) = 0 := by linarith
    rw [hj, hj0]
    simp
  have hdense : Icc 0 T ⊆ closure E := by
    have hsub : Ioo 0 T ⊆ closure E := by
      intro u hu
      rw [mem_closure_iff_nhds]
      intro V hV
      obtain ⟨b, hub, hb⟩ := exists_Ico_subset_of_mem_nhds hV ⟨T, hu.2⟩
      obtain ⟨v, hv, hin⟩ := exists_tip_inside hW hgen htip (lt_min hub hu.2)
      refine ⟨v, hb ⟨hv.1.le, lt_of_lt_of_le hv.2 (min_le_left _ _)⟩, ?_, hin⟩
      exact ⟨zero_le, (lt_of_lt_of_le hv.2 (min_le_right _ _)).le⟩
    have h2 := closure_minimal hsub isClosed_closure
    rwa [closure_Ioo hT.ne] at h2
  exact hEq.of_subset_closure h.1 h'.1 (fun u hu => hu.1) hdense

/-- **The stub of the grown cut is a measurable function of the stopped record.** -/
theorem cutStubMeas (p : PairParameters) (hp : p.good) : CutStubMeas p := by
  intro I hI hsep s hs τ hτ
  have ht := tipRead_of_marked hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨c, hc, hce⟩ := exists_curveOfSamples
  refine ⟨fun z => c fun q => stubPath I z (q.1 : ℝ), hc.comp (measurable_pi_iff.2 fun q => measurable_stubPath I _), ?_⟩
  set x : ℕ → ℝ := fun n => I.modulus * (1 - 1 / ((n : ℝ) + 2)) with hx
  have hxm : ∀ n, x n ∈ Ioo 0 I.modulus := by
    intro n
    have h1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    refine ⟨mul_pos hm (by linarith), ?_⟩
    calc x n < I.modulus * 1 := mul_lt_mul_of_pos_left (by linarith) hm
      _ = I.modulus := mul_one _
  have hruns : ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ n, ∃ A : Curve, A.finish ∈ IGBlueprint.QLines.level (x n) ∧ RefRuns I (x n) r A := by
    rw [ae_all_iff]
    intro n
    obtain ⟨G, -, hG⟩ := ref_curve_runs p I hp hI hsep ht (x n) (hxm n)
    filter_upwards [hG] with r hr
    exact ⟨G r, hr.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr0 hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hxf : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (ref_ordered p I hp hI hsep ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  have hgen := IGBlueprint.Lib.N79_1RefTail.ae_allGen_reciprocal (μ := 0) (w := (refRay I).w I.time)
    (v := refForce I) hp.1.1 hρ hxf
  obtain ⟨hg0, -, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  have hUa := (IGBlueprint.Lib.N20_0.continuous_of_generated hg0).1
  filter_upwards [hruns, show ∀ᵐ r ∂radial p.q 0 (refWord p I), IGBlueprint.Lib.N23_1Fin.AllGen r.W from hgen,
    ref_glue p I hp hI hsep ht] with r hr hAll hglue J hJ
  have hW : Continuous r.W := hAll.cont
  have hgW : ∀ t, diskGenerated r.W t := fun t => by
    have h := hAll.gen 0 t
    have e : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := funext fun u => by
      unfold IGBlueprint.Lib.RadSew.shiftW; rw [zero_add]
    rwa [e] at h
  have htip : Continuous (radialTip r.W) := by
    have h := hAll.tip 0
    have e : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := funext fun u => by
      unfold IGBlueprint.Lib.RadSew.shiftW; rw [zero_add]
    rwa [e] at h
  have hU : Continuous (glued I r) := by
    unfold glued
    refine Continuous.if_le hUa (continuous_const.sub ((hW.comp (continuous_real_toNNReal.comp
      (continuous_id.sub continuous_const))).sub continuous_const)) continuous_id continuous_const ?_
    rintro t rfl
    simp
  -- the record reads the stub of the glued ray up to the time `τ r`
  have hS : c (fun q => stubPath I (r.record (refWord p I) (τ r)) (q.1 : ℝ)) =
      (gluedRay I r).prefixTo (I.time + (τ r : ℝ)) := by
    set F : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else
      pt ((gluedRay I r).η (I.time + (τ r : ℝ) + Real.log t)) with hF
    have hFc : ContinuousOn F unitInterval := IGBlueprint.Lib.N79_1RefCurve.prefix_cont hglue.1 _
    have e : (fun q : Qpt => stubPath I (r.record (refWord p I) (τ r)) (q.1 : ℝ)) = fun q : Qpt => F (q.1 : ℝ) :=
      funext fun q => stubPath_record I r _ _ hW hU hglue.1 hUa q.1.2
    rw [e, hce F hFc]
    rfl
  -- the arc of `J` is the arc of the reference lines
  obtain ⟨A, hA, -, -, -, -, -, hjoin, -⟩ := hJ
  obtain ⟨hτ0, Pt, hPc, -, hPp, hPin, -, hAe⟩ := hA
  have hmax : ∃ u0 ∈ Icc 0 (τ r), ∀ u ∈ Icc 0 (τ r), (Pt u).re ≤ (Pt u0).re := by
    obtain ⟨u0, hu0, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : (0 : ℝ≥0) ≤ τ r))
      (Complex.continuous_re.comp_continuousOn hPc)
    exact ⟨u0, hu0, fun u hu => h hu⟩
  obtain ⟨u0, hu0, hu0max⟩ := hmax
  have hu0m : (Pt u0).re < I.modulus := (hPp u0 hu0.2).1.2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (Pt u0).re < x n := by
    have hd : 0 < I.modulus - (Pt u0).re := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (I.modulus / (I.modulus - (Pt u0).re))
    refine ⟨n, ?_⟩
    have h1 : I.modulus < n * (I.modulus - (Pt u0).re) := by
      rwa [div_lt_iff₀ hd] at hn
    have h2 : I.modulus * (1 / ((n : ℝ) + 2)) < I.modulus - (Pt u0).re := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have e : x n = I.modulus - I.modulus * (1 / ((n : ℝ) + 2)) := by rw [hx]; ring
    rw [e]; linarith
  obtain ⟨G, hfin, σ, hσ, Qt, hQc, -, hQp, hQin, -, hGe, hjoinQ⟩ := hr n
  have htr1 : ∀ T, T ≤ τ r → Traces I r T Pt := fun T hT =>
    ⟨hPc.mono (Icc_subset_Icc_right hT), fun u hu h0 => (hPp u (hu.trans hT)).2 h0,
      fun u hu => hPin u (hu.trans hT)⟩
  have htr2 : ∀ T, T ≤ σ → Traces I r T Qt := fun T hT =>
    ⟨hQc.mono (Icc_subset_Icc_right hT), fun u hu h0 => (hQp u (hu.trans hT)).2 h0,
      fun u hu => hQin u (hu.trans hT)⟩
  have hle : τ r ≤ σ := by
    by_contra hlt
    have hlt' : σ < τ r := not_le.1 hlt
    have heq := traces_unique hI hσ hW hgW htip (htr1 σ hlt'.le) (htr2 σ le_rfl) ⟨zero_le, le_rfl⟩
    have hQs : (Qt σ).re = x n := by
      have hcont : ContinuousOn (fun v : ℝ => pt (Qt (v.toNNReal * σ))) unitInterval := by
        refine (OnePoint.continuous_coe (X := ℂ)).comp_continuousOn (hQc.comp
          ((continuous_real_toNNReal.mul continuous_const).continuousOn) fun v hv => ?_)
        refine ⟨zero_le, ?_⟩
        have : v.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by simpa using hv.2)
        calc v.toNNReal * σ ≤ 1 * σ := mul_le_mul_left this σ
          _ = σ := one_mul _
      have hf : G.finish = pt (Qt σ) := by
        rw [hGe, IGBlueprint.Lib.N27_5.finish_ofFun' hcont]
        simp
      rw [hf] at hfin
      obtain ⟨z, hz, hze⟩ := hfin
      have : z = Qt σ := OnePoint.coe_injective hze
      rw [← this]; exact hz
    have h2 := hu0max σ ⟨zero_le, hlt'.le⟩
    rw [heq, hQs] at h2
    linarith
  have heq := traces_unique hI hτ0 hW hgW htip (htr1 (τ r) le_rfl) (htr2 (τ r) hle)
  have hAQ : A = Curve.ofFun fun v => pt (Qt (v.toNNReal * τ r)) := by
    rw [hAe]
    refine ofFun_congrI fun v => ?_
    have h1 : (v : ℝ).toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by simpa using v.2.2)
    have h2 : (v : ℝ).toNNReal * τ r ≤ τ r := by
      calc (v : ℝ).toNNReal * τ r ≤ 1 * τ r := mul_le_mul_left h1 _
        _ = τ r := one_mul _
    exact congrArg pt (heq ⟨zero_le, h2⟩)
  rw [hjoin, hAQ, hjoinQ (τ r) ⟨hτ0, hle⟩]
  exact hS.symm

end IGBlueprint.Cut79

end

end Part_CutStub

end
