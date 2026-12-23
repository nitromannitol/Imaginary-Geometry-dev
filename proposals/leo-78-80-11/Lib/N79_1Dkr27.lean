import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaMeasurable79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N80_5FinGrwNul
import IGBlueprint.Lib.N80_5FinJnDrf2
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr12
import IGBlueprint.Lib.N79_1Dkr17
import IGBlueprint.Lib.N79_1Dkr19
import IGBlueprint.Lib.N79_1Dkr20
import IGBlueprint.Lib.N79_1Dkr21
import IGBlueprint.Lib.N79_1Dkr22
import IGBlueprint.Lib.N79_1Dkr24
import IGBlueprint.Lib.N79_1Dkr26

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 23332 to 29337. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_P31_rayAnalytic

section Piece

namespace IGBlueprint.PieceRay

theorem rayAnalytic : RayAnalytic := rayAnalytic_of_parts driverBorel tracedFromGen cutBorel

end IGBlueprint.PieceRay

end Piece

end Part_P31_rayAnalytic

section Part_Final
set_option autoImplicit false

noncomputable section

namespace IGBlueprint.QMeas
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Real
attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric

theorem measurable_value79 : Measurable (value : Sph → ℂ) := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have e : (value : Sph → ℂ) ⁻¹' U = OnePoint.some '' U ∪ ({OnePoint.infty} ∩ {_p | (0:ℂ) ∈ U}) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [value]
    | coe z => simp [value]
  rw [e]
  refine ((OnePoint.isOpen_image_coe.2 hU).measurableSet).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  exact isClosed_singleton.measurableSet

theorem cut_stub : Measurable (fun J : AnnularCut => J.stub) := measurable_cut.snd.fst

instance : StandardBorelSpace OuterObservation := outer_standard

instance : StandardBorelSpace AnnularCut := cut_standard

end IGBlueprint.QMeas

namespace IGBlueprint.Cut79
open IGBlueprint IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.QMeas IGBlueprint.Lib
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [local instance] N24_5.sph_borel'

/-- a function that is fixed by a measurable map on a Borel set factors through it, measurably -/
theorem exists_measurable_of_analytic79 {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] {B : Set β} (hB : MeasurableSet B) (pr : β → α) (hpr : Measurable pr) (f : β → ℝ)
    (hf : Measurable f) (huniq : ∀ b ∈ B, ∀ b' ∈ B, pr b = pr b' → f b = f b') :
    ∃ g : α → ℝ, Measurable g ∧ ∀ b ∈ B, g (pr b) = f b := by
  classical
  letI := upgradeStandardBorel α
  have hsep : ∀ q : ℚ, ∃ U : Set α, pr '' (B ∩ {b | f b < q}) ⊆ U ∧
      Disjoint (pr '' (B ∩ {b | (q : ℝ) ≤ f b})) U ∧ MeasurableSet U := by
    intro q
    have h1 : AnalyticSet (pr '' (B ∩ {b | f b < q})) :=
      (hB.inter (measurableSet_lt hf measurable_const)).analyticSet_image hpr
    have h2 : AnalyticSet (pr '' (B ∩ {b | (q : ℝ) ≤ f b})) :=
      (hB.inter (measurableSet_le measurable_const hf)).analyticSet_image hpr
    refine h1.measurablySeparable h2 ?_
    rw [disjoint_left]
    rintro a ⟨b, ⟨hb, hq⟩, rfl⟩ ⟨b', ⟨hb', hq'⟩, e⟩
    rw [mem_setOf_eq, huniq b' hb' b hb e] at hq'
    exact absurd (lt_of_lt_of_le hq hq') (lt_irrefl _)
  choose U h1 h2 h3 using hsep
  set g : α → EReal := fun c => ⨅ q : ℚ, if c ∈ U q then ((q : ℝ) : EReal) else ⊤ with hg
  refine ⟨fun c => (g c).toReal, ?_, fun b hb => ?_⟩
  · exact (Measurable.iInf fun q => Measurable.ite (h3 q) measurable_const measurable_const).ereal_toReal
  have : g (pr b) = (f b : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy => ?_) (le_iInf fun q => ?_)
    · obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt hy
      refine le_trans (iInf_le _ q) ?_
      have : pr b ∈ U q := h1 q (mem_image_of_mem _ ⟨hb, EReal.coe_lt_coe_iff.1 hq1⟩)
      simp only [this, if_true]
      exact hq2.le
    · split_ifs with h
      · refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun hlt => ?_)
        exact disjoint_left.1 (h2 q) (mem_image_of_mem _ ⟨hb, hlt.le⟩) h
      · exact le_top
  show (g (pr b)).toReal = f b
  rw [this, EReal.toReal_coe]

theorem measurableSet_inner79 : MeasurableSet {A : Curve | Inner A} := by
  have hre : ∀ t : ℝ, Measurable fun A : Curve => (value (A.run t)).re := fun t =>
    Complex.measurable_re.comp (measurable_value79.comp
      (N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_id)))
  have e : {A : Curve | Inner A} = ⋂ a : ℚ, ⋂ b : ℚ, ⋂ (_ : 0 ≤ a), ⋂ (_ : a < b), ⋂ (_ : b ≤ 1),
      ⋃ c : ℚ, {A : Curve | a < c ∧ c < b ∧ 0 < (value (A.run c)).re} := by
    ext A
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    rfl
  rw [e]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun c =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (hre _)))

/-- the inner times of a part of a line are dense if those of the line are -/
theorem dense_part79 {A : Curve} (h : Inner A) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) :
    ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ c, u < c ∧ c < v ∧ 0 < (value ((A.part 0 T).run c)).re := by
  intro u v hu huv hv
  have hT' : T ∈ unitInterval := ⟨hT.1.le, hT.2.le⟩
  obtain ⟨c, h1, h2, h3⟩ := h.real (u := T * u) (v := T * v) (mul_nonneg hT.1.le hu)
    (mul_lt_mul_of_pos_left huv hT.1) (by nlinarith [hT.2, hT.1])
  refine ⟨c / T, (lt_div_iff₀ hT.1).2 (by linarith), (div_lt_iff₀ hT.1).2 (by linarith), ?_⟩
  have hc : c / T ∈ unitInterval := ⟨div_nonneg (le_trans (mul_nonneg hT.1.le hu) h1.le) hT.1.le,
    (div_le_one hT.1).2 (le_trans h2.le (by nlinarith [hT.1]))⟩
  have e : (A.part 0 T).run (c / T) = A.run c := by
    have a := N17_2Chart.run_coe (A.part 0 T) ⟨c / T, hc⟩
    have b := N17_2Chart.run_coe A (N1_1.scaleI ⟨T, hT'⟩ ⟨c / T, hc⟩)
    have e' : (N1_1.scaleI ⟨T, hT'⟩ ⟨c / T, hc⟩ : ℝ) = c := mul_div_cancel₀ c hT.1.ne'
    rw [e'] at b
    rw [b]
    refine a.trans ?_
    rw [N1_1.rep_part A hT']
    rfl
  rw [e]; exact h3

/-- on a marked cut, a grown cut is fixed by its stub -/
theorem same_growth79 (I : AnnularCut) (hI : I.marked) (hsep : I.separated) (s : ℝ) (A A' : Curve) (J J' : AnnularCut)
    (hA : basicLine I A) (hA' : basicLine I A') (hN : Inner A) (hN' : Inner A')
    (hg : I.growthCut A s J) (hg' : I.growthCut A' s J') (hst : J.stub = J'.stub) : J = J' := by
  obtain ⟨ho, hm, hmod, -, -, T, hT, hstub, hg⟩ := hg
  obtain ⟨ho', hm', hmod', -, -, T', hT', hstub', hg'⟩ := hg'
  obtain ⟨l1, l2, l3, -, l5, -, l7, -, l9, l10⟩ := IGBlueprint.QGrow.line_facts_g I J A T hI hA hT hstub
  obtain ⟨r1, -, r3, -, r5, -, r7, -, r9, r10⟩ := IGBlueprint.QGrow.line_facts_g I J' A' T' hI hA' hT' hstub'
  have r2 := (IGBlueprint.QGrow.line_facts_g I J' A' T' hI hA' hT' hstub').2.1
  have sI := IGBlueprint.QGrow.strip_facts I hI
  have hM : I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)) =
      I.stub.join ((A'.part 0 T').map (I.logPoint ∘ value)) := hstub.symm.trans (hst.trans hstub')
  have hL : 0 < N1_1.Lc (I.stub.join ((A.part 0 T).map (I.logPoint ∘ value))) := by
    rw [← hstub]
    obtain ⟨e, he1, he2⟩ := hm.2.2.2.2.2.2.2.1
    rw [he2.1]
    exact Lc_pos79 (prefix_nontrivial79 he1 _)
  have hMM := join_left_cancel79 l10 r10 hL hM
  have hB : (A.part 0 T).Simple := fun a ha b hb e => l2 ha hb (congrArg value e)
  have hB' : (A'.part 0 T').Simple := fun a ha b hb e => r2 ha hb (congrArg value e)
  have hinj : ∀ w ∈ IGBlueprint.Lib.N79_1RingEdge.strip I.modulus, ∀ w' : ℂ, w'.re ∈ Ico 0 I.modulus →
      I.logPoint w' = I.logPoint w → ∃ n : ℤ, w' = w + n * IGBlueprint.Lib.N79_1RingEdge.τ := by
    intro w hw w' hw' e
    by_cases h0 : w'.re = 0
    · have h1 : I.logPoint w' ∈ I.stub.trace := sI.edge w' h0
      rw [e] at h1
      have h2 : I.stub.trace ⊆ I.fill := fun q hq h => connectedComponentIn_subset _ _ h hq
      exact absurd (h2 h1) (sI.mem w hw).2
    · exact (sI.inj w hw w' ⟨lt_of_le_of_ne hw'.1 (Ne.symm h0), hw'.2⟩).1 (congrArg value e.symm)
  have hBB : A.part 0 T = A'.part 0 T' :=
    lift_unique79 (g := I.logPoint) hB hB' l1 r1 l3 r3 l5 r5 (l7.trans r7.symm) l9 r9 hinj
      (dense_part79 hN hT) (dense_part79 hN' hT') hMM
  rw [← hBB] at hg' hstub'
  have htime : J.time = J'.time := by
    obtain ⟨e, he1, he2⟩ := hm.2.2.2.2.2.2.2.1
    obtain ⟨e', he1', he2'⟩ := hm'.2.2.2.2.2.2.2.1
    exact IGBlueprint.QGrow.time_det e e' _ _ he1 he1' (he2.1.symm.trans (hst.trans he2'.1))
  have hf := hm.2.2.2.2.2.2.1
  have hf' := hm'.2.2.2.2.2.2.1
  have hJm : 0 < J.modulus := hm.2.2.2.1
  have houter : J.outer = J'.outer := ho.trans ho'.symm
  have hmods : J.modulus = J'.modulus := hmod.trans hmod'.symm
  obtain ⟨o, st, t, md, d, f⟩ := J
  obtain ⟨o', st', t', md', d', f'⟩ := J'
  dsimp only at houter hst htime hmods
  subst houter hst htime hmods
  obtain ⟨Φ, c1, v1, m1, d1, a1, b1⟩ := hg
  obtain ⟨Φ', c2, v2, m2, d2, a2, b2⟩ := hg'
  have hEq := IGBlueprint.QGrow.phi_unique I ⟨o, st, t, md, d, f⟩ hI hJm Φ Φ' c1 c2 v1 v2 m1 m2
  have tr : ∀ (x : ℂ) (l : Filter ℂ), Tendsto Φ' (𝓝[AnnularCut.openStrip ⟨o, st, t, md, d, f⟩] x) l →
      Tendsto Φ (𝓝[AnnularCut.openStrip ⟨o, st, t, md, d, f⟩] x) l := fun x l h =>
    h.congr' (eventually_nhdsWithin_of_forall fun z hz => (hEq hz).symm)
  have hdd : d = d' := IGBlueprint.QGrow.tip_one_g I ⟨o, st, t, md, d, f⟩ A T Φ d d' hI hA hT hm ho hstub c1 v1 m1 d1
    (tr _ _ d2)
  subst hdd
  have hff : f = f' := by
    refine IGBlueprint.QGrow.force_one_g I ⟨o, st, t, md, d, f⟩ A T Φ f f' hI hsep hA hT hm ho hstub c1 v1 m1 d1
      ⟨by show d ≤ f; linarith [hf.1], by show f ≤ d + fullTurn; linarith [hf.2]⟩
      ⟨by show d ≤ f'; linarith [hf'.1], by show f' ≤ d + fullTurn; linarith [hf'.2]⟩ ⟨a1, b1⟩ ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨z, hz, h⟩ := a2 y hy
      exact ⟨z, hz, tr _ _ h⟩
    · intro y hy
      obtain ⟨z, hz, h⟩ := b2 y hy
      exact ⟨z, hz, tr _ _ h⟩
  subst hff
  rfl

theorem prefix_trace79 {e : PlaneRay} (hg : e.generated) (s : ℝ) : (e.prefixTo s).trace = pt '' e.trace s := by
  rw [N26_1.prefixTo_eq_ofRaw_of_geometricTo (hg s), N15_3G1Cut.trace_ofRaw, N30_1PrefixParts.range_prefixRaw]
  rfl

/-- the driver and the force of the grown cut are measurable functions of the record -/
theorem cutMarksMeas (p : PairParameters) (hp : p.good) (hGA : IGBlueprint.QMeas.GrowthAnalytic) : CutMarksMeas p := by
  intro I hI hsep s hs τ hτ
  have ht := tipRead_of_marked hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨S, hS, hSe⟩ := cutStubMeas p hp I hI hsep s hs τ hτ
  obtain ⟨Y, mY, sY, Q, hQm, hQ⟩ := hGA
  obtain ⟨M, hMm, hM⟩ := measurableSet_basicLine
  set B : Set ((AnnularCut × Curve) × Y) :=
    {b | (I, b.1.2) ∈ M ∧ Inner b.1.2 ∧ ((((I, s), b.1.2), b.1.1), b.2) ∈ Q} with hB
  have h2 : Measurable fun b : (AnnularCut × Curve) × Y => b.1.2 := measurable_snd.comp measurable_fst
  have h1 : Measurable fun b : (AnnularCut × Curve) × Y => b.1.1 := measurable_fst.comp measurable_fst
  have hBm : MeasurableSet B :=
    ((measurable_const.prodMk h2) hMm).inter ((h2 measurableSet_inner79).inter
      ((((measurable_const.prodMk h2).prodMk h1).prodMk measurable_snd) hQm))
  have huniq : ∀ b ∈ B, ∀ b' ∈ B, b.1.1.stub = b'.1.1.stub → b.1.1 = b'.1.1 := by
    intro b hb b' hb' e
    have l1 : basicLine I b.1.2 := (hM I _ hm).1 hb.1
    have l1' : basicLine I b'.1.2 := (hM I _ hm).1 hb'.1
    exact same_growth79 I hI hsep s _ _ _ _ l1 l1' hb.2.1 hb'.2.1 ((hQ I _ s _ hI l1).2 ⟨_, hb.2.2⟩)
      ((hQ I _ s _ hI l1').2 ⟨_, hb'.2.2⟩) e
  have hstubm : Measurable fun b : (AnnularCut × Curve) × Y => b.1.1.stub := cut_stub.comp h1
  obtain ⟨D0, hD0, hD⟩ := exists_measurable_of_analytic79 hBm _ hstubm (fun b => b.1.1.driver)
    (cut_driver.comp h1) fun b hb b' hb' e => congrArg (fun J : AnnularCut => J.driver) (huniq b hb b' hb' e)
  obtain ⟨F0, hF0, hF⟩ := exists_measurable_of_analytic79 hBm _ hstubm (fun b => b.1.1.force)
    (cut_force.comp h1) fun b hb b' hb' e => congrArg (fun J : AnnularCut => J.force) (huniq b hb b' hb' e)
  refine ⟨D0 ∘ S, F0 ∘ S, hD0.comp hS, hF0.comp hS, ?_⟩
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
  have hruns : ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ n, ∃ G : Curve, basicLine I G ∧
      G.finish ∈ IGBlueprint.QLines.level (x n) ∧ RefRuns I (x n) r G := by
    rw [ae_all_iff]
    intro n
    obtain ⟨G, -, hG⟩ := ref_curve_runs p I hp hI hsep ht (x n) (hxm n)
    filter_upwards [hG] with r hr
    exact ⟨G r, ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩, hr.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩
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
  filter_upwards [hSe, hτ.2, hruns, show ∀ᵐ r ∂radial p.q 0 (refWord p I), IGBlueprint.Lib.N23_1Fin.AllGen r.W from hgen,
    ref_glue p I hp hI hsep ht] with r hSr hτr hr hAll hglue
  obtain ⟨-, J, hJ⟩ := hτr
  refine ⟨J, hJ, ?_⟩
  have hstub := hSr J hJ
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
  obtain ⟨A, hA, ho, hJm, hmod, htime, hpre, hjoin, hgr⟩ := hJ
  obtain ⟨hτ0, Pt, hPc, -, hPp, hPin, -, hAe⟩ := hA
  obtain ⟨u0, hu0, hu0max⟩ : ∃ u0 ∈ Icc 0 (τ r), ∀ u ∈ Icc 0 (τ r), (Pt u).re ≤ (Pt u0).re := by
    obtain ⟨u0, hu0, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : (0 : ℝ≥0) ≤ τ r))
      (Complex.continuous_re.comp_continuousOn hPc)
    exact ⟨u0, hu0, fun u hu => h hu⟩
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
  obtain ⟨G, hGb, hfin, σ, hσ, Qt, hQc, hQi, hQp, hQin, -, hGe, hjoinQ⟩ := hr n
  have htr1 : ∀ T, T ≤ τ r → Traces I r T Pt := fun T hT =>
    ⟨hPc.mono (Icc_subset_Icc_right hT), fun u hu h0 => (hPp u (hu.trans hT)).2 h0,
      fun u hu => hPin u (hu.trans hT)⟩
  have htr2 : ∀ T, T ≤ σ → Traces I r T Qt := fun T hT =>
    ⟨hQc.mono (Icc_subset_Icc_right hT), fun u hu h0 => (hQp u (hu.trans hT)).2 h0,
      fun u hu => hQin u (hu.trans hT)⟩
  have hlt : τ r < σ := by
    refine lt_of_not_ge fun hle => ?_
    have heq := traces_unique hI hσ hW hgW htip (htr1 σ hle) (htr2 σ le_rfl) ⟨zero_le, le_rfl⟩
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
    have h2 := hu0max σ ⟨zero_le, hle⟩
    rw [heq, hQs] at h2
    linarith
  have heq := traces_unique hI hτ0 hW hgW htip (htr1 (τ r) le_rfl) (htr2 (τ r) hlt.le)
  have hAQ : A = Curve.ofFun fun v => pt (Qt (v.toNNReal * τ r)) := by
    rw [hAe]
    refine ofFun_congrI fun v => ?_
    have h1 : (v : ℝ).toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by simpa using v.2.2)
    have h2 : (v : ℝ).toNNReal * τ r ≤ τ r := by
      calc (v : ℝ).toNNReal * τ r ≤ 1 * τ r := mul_le_mul_left h1 _
        _ = τ r := one_mul _
    exact congrArg pt (heq ⟨zero_le, h2⟩)
  -- the reference line `G` and the piece of it that is `A`
  set g : ℝ → Sph := fun v => pt (Qt (v.toNNReal * σ)) with hg
  have hmem : ∀ v ∈ unitInterval, v.toNNReal * σ ∈ Icc 0 σ := by
    intro v hv
    refine ⟨zero_le, ?_⟩
    have : v.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by simpa using hv.2)
    calc v.toNNReal * σ ≤ 1 * σ := mul_le_mul_left this σ
      _ = σ := one_mul _
  have hgc : ContinuousOn g unitInterval :=
    (OnePoint.continuous_coe (X := ℂ)).comp_continuousOn
      (hQc.comp ((continuous_real_toNNReal.mul continuous_const).continuousOn) hmem)
  have hgi : InjOn g unitInterval := by
    intro a ha b hb e
    have h1 := hQi (hmem a ha) (hmem b hb) (OnePoint.coe_injective e)
    exact (Real.toNNReal_eq_toNNReal_iff ha.1 hb.1).1 (mul_right_cancel₀ hσ.ne' h1)
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_5.run_param hgc hgi
  have hGrun : ∀ c : unitInterval, G.run c = pt (Qt ((φ c : ℝ).toNNReal * σ)) := fun c => by
    rw [hGe]; exact hφ c
  have hφ0 : φ 0 = 0 := φ.map_bot
  have hσr : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hτr0 : (0 : ℝ) < τ r := by exact_mod_cast hτ0
  have hτσ : (τ r : ℝ) < σ := by exact_mod_cast hlt
  have hρm : (τ r : ℝ) / σ ∈ unitInterval := ⟨by positivity, (div_le_one hσr).2 hτσ.le⟩
  set w0 : unitInterval := ⟨(τ r : ℝ) / σ, hρm⟩ with hw0
  have hw00 : (0 : unitInterval) < w0 := by
    show (0 : ℝ) < (τ r : ℝ) / σ
    positivity
  have hw01 : w0 < 1 := by
    show (τ r : ℝ) / σ < 1
    exact (div_lt_one hσr).2 hτσ
  have hT0 : (0 : unitInterval) < φ.symm w0 := by
    have := φ.symm.strictMono hw00
    rwa [show φ.symm 0 = 0 from φ.symm.map_bot] at this
  have hT1 : φ.symm w0 < 1 := by
    have := φ.symm.strictMono hw01
    rwa [show φ.symm 1 = 1 from φ.symm.map_top] at this
  set T : ℝ := (φ.symm w0 : ℝ) with hTdef
  have hT : T ∈ Ioo (0 : ℝ) 1 := ⟨hT0, hT1⟩
  have hpart : G.part 0 T = A := by
    have h := IGBlueprint.Lib.N27_5.part_ofFun_param hgc hφ (r := 0) (s := φ.symm w0) hT0
    rw [hφ0, φ.apply_symm_apply] at h
    rw [hGe, hAQ]
    refine h.trans (ofFun_congrI fun v => ?_)
    show pt (Qt ((((0 : unitInterval) : ℝ) + ((w0 : ℝ) - ((0 : unitInterval) : ℝ)) * v).toNNReal * σ)) =
      pt (Qt ((v : ℝ).toNNReal * τ r))
    have e : (((0 : unitInterval) : ℝ) + ((w0 : ℝ) - ((0 : unitInterval) : ℝ)) * v).toNNReal * σ =
        (v : ℝ).toNNReal * τ r := by
      have h0 : (((0 : unitInterval) : ℝ)) = 0 := rfl
      rw [h0, zero_add, sub_zero]
      apply NNReal.eq
      have hv : (0 : ℝ) ≤ v := v.2.1
      have hp : (0 : ℝ) ≤ (w0 : ℝ) * v := mul_nonneg w0.2.1 hv
      rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ hp, Real.coe_toNNReal _ hv]
      show (τ r : ℝ) / σ * v * σ = v * τ r
      field_simp
    rw [e]
  have hgrow : I.growthCut G s J :=
    ⟨ho, hJm, hmod, htime, hpre, T, hT, by rw [hpart]; exact hjoin, by rw [hpart]; exact hgr⟩
  have sI := IGBlueprint.QGrow.strip_facts I hI
  have hG0 : Qt 0 = I.driver * Complex.I := by
    have e1 : G.run 0 = pt (Qt 0) := by
      have := hGrun 0
      rw [hφ0] at this
      simpa using this
    have e2 : G.run 0 = pt (I.driver * Complex.I) := hGb.2.1.trans rfl
    exact OnePoint.coe_injective (e1.symm.trans e2)
  have hin : Inner G := by
    intro a b ha hab hb
    by_contra hcon
    set f : unitInterval → ℝ := fun c => (Qt ((φ c : ℝ).toNNReal * σ)).re with hf
    have hGre : ∀ c : unitInterval, (value (G.run c)).re = f c := fun c => by rw [hGrun]; rfl
    have hfc : Continuous f := Complex.continuous_re.comp (hQc.comp_continuous
      ((continuous_real_toNNReal.comp (continuous_subtype_val.comp φ.continuous)).mul continuous_const)
      fun c => hmem _ (φ c).2)
    have hnn : ∀ c : unitInterval, 0 ≤ f c := fun c => (hQp _ (hmem _ (φ c).2).2).1.1
    set H : ℝ → ℝ := Set.IccExtend (zero_le_one' ℝ) f with hH
    have hHc : Continuous H := hfc.Icc_extend'
    have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hzero : ∀ c : unitInterval, (a : ℝ) < c → (c : ℝ) < b → f c = 0 := by
      intro c hc1 hc2
      refine le_antisymm (le_of_not_gt fun hpos => ?_) (hnn c)
      have hO : IsOpen (Ioo (a : ℝ) b ∩ H ⁻¹' Ioi 0) := isOpen_Ioo.inter (isOpen_Ioi.preimage hHc)
      have hcO : (c : ℝ) ∈ Ioo (a : ℝ) b ∩ H ⁻¹' Ioi 0 := by
        refine ⟨⟨hc1, hc2⟩, ?_⟩
        rw [mem_preimage, hH, Set.IccExtend_of_mem _ _ c.2]
        exact hpos
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hO ⟨_, hcO⟩
      have hqI : (q : ℝ) ∈ unitInterval := ⟨ha0.trans hq.1.1.le, hq.1.2.le.trans hb1⟩
      refine hcon ⟨q, by exact_mod_cast hq.1.1, by exact_mod_cast hq.1.2, ?_⟩
      rw [hGre ⟨q, hqI⟩]
      have := hq.2
      rwa [mem_preimage, hH, Set.IccExtend_of_mem _ _ hqI] at this
    set m1 : ℝ := a + (b - a) / 3 with hm1
    set m2 : ℝ := a + 2 * (b - a) / 3 with hm2
    have hm1I : m1 ∈ unitInterval := ⟨by rw [hm1]; linarith, by rw [hm1]; linarith⟩
    have hm2I : m2 ∈ unitInterval := ⟨by rw [hm2]; linarith, by rw [hm2]; linarith⟩
    set c1 : unitInterval := ⟨m1, hm1I⟩ with hc1
    set c2 : unitInterval := ⟨m2, hm2I⟩ with hc2
    set u1 : ℝ≥0 := (φ c1 : ℝ).toNNReal * σ with hu1
    set u2 : ℝ≥0 := (φ c2 : ℝ).toNNReal * σ with hu2
    have hu1r : (u1 : ℝ) = (φ c1 : ℝ) * σ := by rw [hu1, NNReal.coe_mul, Real.coe_toNNReal _ (φ c1).2.1]
    have hu2r : (u2 : ℝ) = (φ c2 : ℝ) * σ := by rw [hu2, NNReal.coe_mul, Real.coe_toNNReal _ (φ c2).2.1]
    have h12c : c1 < c2 := by
      show m1 < m2
      rw [hm1, hm2]; linarith
    have h01c : (0 : unitInterval) < c1 := by
      show (0 : ℝ) < m1
      rw [hm1]; linarith
    have h12 : u1 < u2 := by
      rw [← NNReal.coe_lt_coe, hu1r, hu2r]
      exact mul_lt_mul_of_pos_right (φ.strictMono h12c) hσr
    have hu10 : 0 < u1 := by
      rw [← NNReal.coe_lt_coe, hu1r]
      have h : (0 : ℝ) < φ c1 := by
        have := φ.strictMono h01c
        rwa [hφ0] at this
      exact mul_pos h hσr
    have hu2σ : u2 ≤ σ := (hmem _ (φ c2).2).2
    have hz : ∀ v ∈ Icc u1 u2, (Qt v).re = 0 := by
      intro v hv
      have hv1 : (u1 : ℝ) ≤ v := by exact_mod_cast hv.1
      have hv2 : (v : ℝ) ≤ u2 := by exact_mod_cast hv.2
      have hvI : (v : ℝ) / σ ∈ unitInterval :=
        ⟨by positivity, (div_le_one hσr).2 (hv2.trans (by exact_mod_cast hu2σ))⟩
      set w : unitInterval := ⟨(v : ℝ) / σ, hvI⟩ with hw
      have h1 : c1 ≤ φ.symm w := by
        rw [OrderIso.le_symm_apply]
        show (φ c1 : ℝ) ≤ (v : ℝ) / σ
        rw [le_div_iff₀ hσr, ← hu1r]; exact hv1
      have h2 : φ.symm w ≤ c2 := by
        rw [OrderIso.symm_apply_le]
        show (v : ℝ) / σ ≤ (φ c2 : ℝ)
        rw [div_le_iff₀ hσr, ← hu2r]; exact hv2
      have h3 : (a : ℝ) < (φ.symm w : ℝ) := lt_of_lt_of_le (show (a : ℝ) < m1 by rw [hm1]; linarith) h1
      have h4 : (φ.symm w : ℝ) < b := lt_of_le_of_lt h2 (show m2 < (b : ℝ) by rw [hm2]; linarith)
      have h5 := hzero _ h3 h4
      have e : (φ (φ.symm w) : ℝ).toNNReal * σ = v := by
        rw [φ.apply_symm_apply]
        apply NNReal.eq
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hvI.1]
        exact div_mul_cancel₀ _ hσr.ne'
      rw [hf] at h5
      simpa only [e] using h5
    have htrace : ∀ u : ℝ≥0, 0 < u → u ≤ σ →
        (I.stub.join ((Curve.ofFun fun s => pt (Qt (s.toNNReal * u))).map (I.logPoint ∘ value))).trace
          = I.stub.trace ∪ (fun v => I.logPoint (Qt v)) '' Icc 0 u := by
      intro u hu huσ
      set C := Curve.ofFun fun s => pt (Qt (s.toNNReal * u)) with hC
      have hmemu : ∀ v ∈ unitInterval, v.toNNReal * u ∈ Icc 0 u := by
        intro v hv
        refine ⟨zero_le, ?_⟩
        have : v.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by simpa using hv.2)
        calc v.toNNReal * u ≤ 1 * u := mul_le_mul_left this u
          _ = u := one_mul _
      have hCc : ContinuousOn (fun s : ℝ => pt (Qt (s.toNNReal * u))) unitInterval :=
        (OnePoint.continuous_coe (X := ℂ)).comp_continuousOn
          (hQc.comp ((continuous_real_toNNReal.mul continuous_const).continuousOn)
            fun v hv => ⟨zero_le, (hmemu v hv).2.trans huσ⟩)
      have hCt : C.trace = (fun v => pt (Qt v)) '' Icc 0 u := by
        rw [hC, IGBlueprint.Lib.N5_2.trace_ofFun hCc]
        apply Subset.antisymm
        · rintro _ ⟨s, hs, rfl⟩
          exact ⟨_, hmemu s hs, rfl⟩
        · rintro _ ⟨v, hv, rfl⟩
          have hur : (0 : ℝ) < u := by exact_mod_cast hu
          refine ⟨(v : ℝ) / u, ⟨by positivity, (div_le_one hur).2 (by exact_mod_cast hv.2)⟩, ?_⟩
          have e : ((v : ℝ) / u).toNNReal * u = v := by
            apply NNReal.eq
            rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
            exact div_mul_cancel₀ _ hur.ne'
          show pt (Qt (((v : ℝ) / u).toNNReal * u)) = pt (Qt v)
          rw [e]
      have hre : ∀ v ∈ Icc 0 u, (Qt v).re ∈ Icc 0 I.modulus := fun v hv =>
        ⟨(hQp v (hv.2.trans huσ)).1.1, (hQp v (hv.2.trans huσ)).1.2.trans (hxm n).2.le⟩
      have hfc : ContinuousOn (I.logPoint ∘ value) C.trace := by
        rw [hCt]
        refine sI.cont.comp (fun q hq => ?_) (fun q hq => ?_)
        · obtain ⟨v, -, rfl⟩ := hq
          exact (OnePoint.continuousAt_coe.2 (by exact continuousAt_id)).continuousWithinAt
        · obtain ⟨v, hv, rfl⟩ := hq
          exact hre v hv
      have hK : IsCompact C.trace := IGBlueprint.QGrow.isCompact_trace79 C
      have hjs : I.stub.finish = (C.map (I.logPoint ∘ value)).start := by
        have hCs : C.start = pt (Qt 0) := by
          have h := IGBlueprint.Lib.N27_5.run_param hCc ?_
          · obtain ⟨ψ, hψ⟩ := h
            have h0 := hψ 0
            rw [show ψ 0 = 0 from ψ.map_bot] at h0
            have h1 : C.start = C.run ((0 : unitInterval) : ℝ) := rfl
            rw [h1, hC, h0]
            simp
          · intro a ha b hb e
            have h1 := hQi ⟨zero_le, (hmemu a ha).2.trans huσ⟩ ⟨zero_le, (hmemu b hb).2.trans huσ⟩
              (OnePoint.coe_injective e)
            exact (Real.toNNReal_eq_toNNReal_iff ha.1 hb.1).1 (mul_right_cancel₀ hu.ne' h1)
        rw [IGBlueprint.Lib.N27_4.start_map_eq hK subset_rfl hfc, hCs, hG0]
        exact hI.2.2.2.2.2.1.symm
      rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join hjs, IGBlueprint.QGrow.trace_map'_g C _ hfc, hCt, image_image]
      rfl
    have hpre12 : ((gluedRay I r).prefixTo (I.time + u1)).trace = ((gluedRay I r).prefixTo (I.time + u2)).trace := by
      have hu20 : 0 < u2 := hu10.trans h12
      rw [← hjoinQ u1 ⟨hu10, h12.le.trans hu2σ⟩, ← hjoinQ u2 ⟨hu20, hu2σ⟩, htrace u1 hu10 (h12.le.trans hu2σ),
        htrace u2 hu20 hu2σ]
      refine Subset.antisymm (union_subset_union_right _ (image_mono (Icc_subset_Icc_right h12.le)))
        (union_subset subset_union_left ?_)
      rintro _ ⟨v, hv, rfl⟩
      rcases le_total v u1 with h | h
      · exact Or.inr ⟨v, ⟨hv.1, h⟩, rfl⟩
      · exact Or.inl (sI.edge _ (hz v ⟨h, hv.2⟩))
    rw [prefix_trace79 hglue.1, prefix_trace79 hglue.1] at hpre12
    have h3 := (image_eq_image OnePoint.coe_injective).1 hpre12
    have h4 := N27_1.PrefixPath.time_eq_of_trace_eq hglue.1 hglue.1 h3
    have h5 : (u1 : ℝ) = u2 := by linarith
    exact h12.ne (NNReal.coe_injective h5)
  obtain ⟨y, hy⟩ := (hQ I J s G hI hGb).1 hgrow
  have hbB : ((J, G), y) ∈ B := ⟨(hM I G hm).2 hGb, hin, hy⟩
  have hD' : D0 J.stub = J.driver := hD _ hbB
  have hF' : F0 J.stub = J.force := hF _ hbB
  exact ⟨by rw [Function.comp_apply, ← hstub, hD'], by rw [Function.comp_apply, ← hstub, hF']⟩

end IGBlueprint.Cut79

end

end Part_Final

end
