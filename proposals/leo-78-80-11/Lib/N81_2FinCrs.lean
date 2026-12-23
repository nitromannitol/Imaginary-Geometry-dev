import IGBlueprint.Lib.N81_2FinCrsA

/-!
# Node 81.2: the crossing event of a marked cut is a Borel set of pairs of curves, part 2

`crossingBorel`.

Taken over from `81.2/Root81_2Initial4.lean` of the other group (lines 1683 to 2325), text and names unchanged; what the library has already is left out.
-/

set_option autoImplicit false

noncomputable section CrossingEvent

namespace IGBlueprint.CrossBorel

open MeasureTheory Set Filter Topology Metric Function IGBlueprint IGBlueprint.Lib
open scoped Real

-- curves are compared in the metric of `CurveBorel`
attribute [-instance] IGBlueprint.curveTopology

/-! #### 5. Conditions on one curve -/

lemma meas_hit {X : Type*} [MeasurableSpace X] {c : X → Curve} (hc : Measurable c) (a b : ℝ)
    {S : Set Sph} (hS : IsClosed S) : MeasurableSet {x | ∃ t ∈ Icc a b, (c x).run t ∈ S} := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have h := meas_exists_zero (Y := X) (K := Icc a b) (fun x k => infDist ((c x).run k) S)
    (fun x => (continuous_infDist_pt S).comp ((run_cont (c x)).comp continuous_subtype_val))
    (fun _ _ => infDist_nonneg)
    (fun k => (continuous_infDist_pt S).measurable.comp (meas_run hc _))
  have e : {x | ∃ t ∈ Icc a b, (c x).run t ∈ S} =
      {x | ∃ k : Icc a b, infDist ((c x).run k) S = 0} := by
    ext x
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨⟨t, ht⟩, infDist_zero_of_mem h⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, k.2, (hS.mem_iff_infDist_zero hne).2 hk⟩
  rw [e]; exact h

lemma meas_within {X : Type*} [MeasurableSpace X] {c : X → Curve} (hc : Measurable c)
    {S : Set Sph} (hS : IsClosed S) : MeasurableSet {x | (c x).trace ⊆ S} := by
  have e : {x | (c x).trace ⊆ S} = {x | ∃ t ∈ Icc (0:ℝ) 1, (c x).run t ∈ interior Sᶜ}ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_setOf_eq, hS.isOpen_compl.interior_eq, not_exists, not_and,
      not_not]
    exact ⟨fun h t ht => h ⟨t, ht, rfl⟩, fun h _ ⟨t, ht, e⟩ => e ▸ h t ht⟩
  rw [e]
  refine MeasurableSet.compl ?_
  have e2 : {x | ∃ t ∈ Icc (0:ℝ) 1, (c x).run t ∈ interior Sᶜ} =
      ⋃ r : ℚ, ⋃ _ : (r:ℝ) ∈ Icc (0:ℝ) 1, {x | (c x).run r ∈ Sᶜ} := by
    rw [hS.isOpen_compl.interior_eq]
    ext x
    simp only [mem_setOf_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht, h⟩
      have ho : IsOpen ((c x).run ⁻¹' Sᶜ) := hS.isOpen_compl.preimage (run_cont _)
      have h1 : t ∈ closure (Ioo (0:ℝ) 1) := by rwa [closure_Ioo (zero_ne_one' ℝ)]
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h1 _ ho h
      obtain ⟨r, hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open (ho.inter isOpen_Ioo)
        ⟨y, hy1, hy2⟩
      exact ⟨r, Ioo_subset_Icc_self hr.2, hr.1⟩
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, h⟩
  rw [e2]
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
    meas_run hc r hS.isOpen_compl.measurableSet

/-! #### 6. The disk lift of a marked cut (proof of igx-s1, team/s1 `Lib/N78_DiskLift`) -/

section Lift

variable (I : AnnularCut)

lemma isOpen_openStrip : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re

lemma convex_openStrip : Convex ℝ I.openStrip :=
  (convex_Ioo 0 I.modulus).linear_preimage Complex.reLm

lemma exp_sub_mem_ring {w : ℂ} (hw : w ∈ I.openStrip) :
    Complex.exp (w - (I.modulus : ℂ)) ∈ AnnularCut.ring I.modulus := by
  show Real.exp (-I.modulus) < ‖_‖ ∧ ‖_‖ < 1
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  constructor
  · rw [Real.exp_lt_exp]
    linarith [hw.1]
  · rw [← Real.exp_zero, Real.exp_lt_exp]
    linarith [hw.2]

lemma pole_notMem_region (h : I.marked) : pole ∉ I.outer.region := by
  intro hp
  have h1 : pole ∈ I.outer.paths.1.trace := ⟨1, right_mem_Icc.2 zero_le_one, h.1.1⟩
  exact connectedComponentIn_subset _ _ hp (Or.inl h1)

lemma zero_mem_fill (h : I.marked) : pt 0 ∈ I.fill := by
  obtain ⟨e, he, hs, -⟩ := h.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ I.stub.trace := by
    obtain ⟨f, h1, h2⟩ := N23_1.prefix_trace_raw he I.time
    rw [hs, h1, N4_7Dim.trace_ofRaw, h2]
    exact mem_image_of_mem _ (mem_insert _ _)
  intro h1
  exact connectedComponentIn_subset _ _ h1 h0

lemma diskLog_diff (h : I.marked) :
    DifferentiableOn ℂ I.diskLog I.openStrip ∧ ∀ w ∈ I.openStrip, I.diskLog w ≠ 0 := by
  have hg := h.1
  have hfill := h.2.1
  have hmap := h.2.2.2.2.1
  obtain ⟨-, -, h0, hext, -⟩ := hg
  have hp := pole_notMem_region I h
  set c := I.outer.diskChart with hc
  set F := localCoord c with hF
  have hcb : BijOn c disc I.outer.region := hext.1.2.2.1
  have hcp : ∀ z ∈ ball (0:ℂ) 1, c (pt z) ≠ pole := fun z hz e =>
    hp (e ▸ hcb.mapsTo (mem_image_of_mem _ hz))
  have hFd : DifferentiableOn ℂ F (ball 0 1) := fun z hz =>
    (hext.1.2.2.2.2 z (mem_image_of_mem _ hz) (hcp z hz)).differentiableWithinAt
  have hFpt : ∀ z ∈ ball (0:ℂ) 1, pt (F z) = c (pt z) := fun z hz => pt_value (hcp z hz)
  have hFi : InjOn F (ball 0 1) := fun a ha b hb e => by
    have h1 : c (pt a) = c (pt b) := by rw [← hFpt a ha, ← hFpt b hb, e]
    exact OnePoint.coe_injective (hcb.injOn (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) h1)
  have hn : (ball (0:ℂ) 1).Nontrivial :=
    (infinite_of_mem_nhds 0 (isOpen_ball.mem_nhds (mem_ball_self one_pos))).nontrivial
  have hopen : IsOpen (F '' ball 0 1) := by
    rcases (hFd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball (0:ℂ) 1).isPreconnected with
      ⟨w, hw⟩ | h
    · obtain ⟨a, ha, b, hb, hab⟩ := hn
      exact absurd (hFi ha hb ((hw a ha).trans (hw b hb).symm)) hab
    · exact h _ Subset.rfl isOpen_ball
  have hinv := And.intro hopen (N11_1FinGeo.inv_diff isOpen_ball hFd hFi)
  have hR : ∀ w ∈ I.openStrip, I.logPoint w ∈ I.region := fun w hw =>
    hmap.1.2.2.1.mapsTo (mem_image_of_mem _ (exp_sub_mem_ring I hw))
  have hRp : ∀ w ∈ I.openStrip, I.logPoint w ≠ pole := fun w hw e =>
    hp (e ▸ (hR w hw).1)
  have hpre : ∀ w ∈ I.openStrip, ∃ z ∈ ball (0:ℂ) 1, c (pt z) = I.logPoint w ∧
      F z = value (I.logPoint w) := fun w hw => by
    obtain ⟨x, ⟨z, hz, rfl⟩, e⟩ := hcb.surjOn (hR w hw).1
    exact ⟨z, hz, e, congrArg value e⟩
  have hlog : ∀ w ∈ I.openStrip, I.diskLog w ∈ ball (0:ℂ) 1 ∧
      c (pt (I.diskLog w)) = I.logPoint w ∧
      I.diskLog w = invFunOn F (ball 0 1) (value (I.logPoint w)) := by
    intro w hw
    obtain ⟨z, hz, e1, e2⟩ := hpre w hw
    have h1 : ∃ x, x ∈ disc ∧ c x = pt (value (I.logPoint w)) :=
      ⟨pt z, mem_image_of_mem _ hz, by rw [pt_value (hRp w hw), e1]⟩
    have h2 := Classical.epsilon_spec h1
    obtain ⟨u, hu, e3⟩ := h2.1
    have h4 : I.diskLog w = u := by
      show value (InverseOn c disc (pt (value (I.logPoint w)))) = u
      unfold InverseOn
      rw [← e3]
      rfl
    have h5 : c (pt u) = I.logPoint w := by
      rw [e3]
      exact h2.2.trans (pt_value (hRp w hw))
    rw [h4]
    refine ⟨hu, h5, ?_⟩
    have h6 : F u = value (I.logPoint w) := congrArg value h5
    rw [← h6, hFi.leftInvOn_invFunOn hu]
  constructor
  · intro w hw
    have h1 : DifferentiableAt ℂ (fun w => value (I.logPoint w)) w := by
      have h2 : DifferentiableAt ℂ (localCoord I.map) (Complex.exp (w - (I.modulus : ℂ))) :=
        hmap.1.2.2.2.2 _ (mem_image_of_mem _ (exp_sub_mem_ring I hw)) (hRp w hw)
      exact h2.comp w ((differentiableAt_id.sub_const _).cexp)
    have h3 : DifferentiableAt ℂ (invFunOn F (ball 0 1)) (value (I.logPoint w)) := by
      obtain ⟨z, hz, -, e2⟩ := hpre w hw
      rw [← e2]
      exact hinv.2.differentiableAt (hinv.1.mem_nhds (mem_image_of_mem _ hz))
    refine ((h3.comp w h1).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_openStrip I).mem_nhds hw] with v hv
    exact (hlog v hv).2.2
  · intro w hw e
    have h1 := (hlog w hw).2.1
    rw [e, h0] at h1
    refine (hR w hw).2 (h1 ▸ zero_mem_fill I h)

lemma const_of_exp_eq_one {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) {φ : ℂ → ℂ}
    (hc : ContinuousOn φ V) (h1 : ∀ z ∈ V, Complex.exp (φ z) = 1) {x y : ℂ} (hx : x ∈ V)
    (hy : y ∈ V) : φ x = φ y := by
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hVc
  have hl : IsLocallyConstant (V.restrict φ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    have h2 : ∀ᶠ b in 𝓝 a, ‖V.restrict φ b - V.restrict φ a‖ < 1 := by
      have h3 := (continuousOn_iff_continuous_restrict.1 hc).tendsto a
      exact (Metric.tendsto_nhds.1 h3 1 one_pos).mono fun b hb => by rwa [← dist_eq_norm]
    refine h2.mono fun b hb => ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1
      (show Complex.exp (φ b - φ a) = 1 by rw [Complex.exp_sub, h1 _ b.2, h1 _ a.2, div_one])
    have h4 : n = 0 := by
      have h5 : ‖(n:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)‖ < 1 := by rwa [← hn]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat] at h5
      have h6 : |(n:ℝ)| < 1 := by
        nlinarith [abs_nonneg (n:ℝ), Real.pi_gt_three]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    rw [h4, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact hn
  exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

lemma exists_holo_log {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U) (hUn : U.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hn : ∀ z ∈ U, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L U ∧ ∀ z ∈ U, Complex.exp (L z) = g z := by
  have : ContractibleSpace U := hUc.contractibleSpace hUn
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨a0, ha0⟩ := hUn
  let F : C(U, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨g t, hn t t.2⟩,
    (continuousOn_iff_continuous_restrict.1 hg.continuousOn).subtype_mk _⟩
  have h₀ : (⟨Complex.exp (Complex.log (g a0)), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0})
      = F ⟨a0, ha0⟩ := Subtype.ext (Complex.exp_log (hn a0 ha0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F
    ⟨a0, ha0⟩ (Complex.log (g a0)) h₀
  classical
  set L : ℂ → ℂ := fun z => if hz : z ∈ U then G ⟨z, hz⟩ else 0 with hL
  have hLe : ∀ z ∈ U, Complex.exp (L z) = g z := fun z hz => by
    have h1 := congrArg Subtype.val (congrFun hG ⟨z, hz⟩)
    change Complex.exp (G ⟨z, hz⟩) = g z at h1
    simpa only [hL, dif_pos hz] using h1
  have hLc : ContinuousOn L U := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous fun z : U => L z
    have : (fun z : U => L z) = G := by
      funext z
      simp only [hL, dif_pos z.2, Subtype.coe_eta]
    rw [this]
    exact G.continuous
  refine ⟨L, fun w hw => ?_, hLe⟩
  have hLw : ContinuousAt L w := hLc.continuousAt (hU.mem_nhds hw)
  have hgw : DifferentiableAt ℂ g w := hg.differentiableAt (hU.mem_nhds hw)
  have h1 : DifferentiableAt ℂ (fun z => L w + Complex.log (g z / g w)) w := by
    refine (DifferentiableAt.clog (hgw.div_const _) ?_).const_add _
    rw [div_self (hn w hw)]
    exact Complex.one_mem_slitPlane
  refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
  have h2 : ∀ᶠ z in 𝓝 w, ‖L z - L w‖ < 1 :=
    (Metric.tendsto_nhds.1 hLw 1 one_pos).mono fun z hz => by rwa [← dist_eq_norm]
  filter_upwards [h2, hU.mem_nhds hw] with z hz hzU
  have h3 := abs_lt.1 ((Complex.abs_im_le_norm (L z - L w)).trans_lt hz)
  have h4 : Complex.log (Complex.exp (L z - L w)) = L z - L w :=
    Complex.log_exp (by linarith [h3.1, Real.pi_gt_three]) (by linarith [h3.2, Real.pi_gt_three])
  rw [Complex.exp_sub, hLe z hzU, hLe w hw] at h4
  rw [h4]; ring

lemma nonempty_openStrip (h : I.marked) : I.openStrip.Nonempty := by
  have hm : 0 < I.modulus := h.2.2.2.1
  refine ⟨((I.modulus/2 : ℝ) : ℂ), ?_⟩
  show (((I.modulus/2 : ℝ) : ℂ)).re ∈ Ioo 0 I.modulus
  rw [Complex.ofReal_re]
  exact ⟨by linarith, by linarith⟩

theorem exists_diskLift (h : I.marked) : ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ I.openStrip ∧
    (∀ w ∈ I.openStrip, Complex.exp (ζ w) = I.diskLog w) ∧
    Tendsto ζ (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) := by
  obtain ⟨hd, hn⟩ := diskLog_diff I h
  obtain ⟨L, hLd, hLe⟩ := exists_holo_log (isOpen_openStrip I) (convex_openStrip I)
    (nonempty_openStrip I h) hd hn
  have h1 : Tendsto I.diskLog (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 1) := h.2.2.2.2.2.2.2.2.1
  have h2 : ∀ᶠ w in 𝓝[I.openStrip] (I.modulus : ℂ), I.diskLog w ∈ Complex.slitPlane :=
    h1 (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h2
  set V := ball (I.modulus : ℂ) δ ∩ I.openStrip with hV
  have hVo : IsOpen V := isOpen_ball.inter (isOpen_openStrip I)
  have hVc : IsPreconnected V :=
    ((convex_ball _ _).inter (convex_openStrip I)).isPreconnected
  have hVn : V.Nonempty := by
    have hm : 0 < I.modulus := h.2.2.2.1
    set t := min (δ/2) (I.modulus/2) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by linarith)
    have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
    have htm : t < I.modulus := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨((I.modulus - t : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg ht0.le]
      exact htδ
    · show (((I.modulus - t : ℝ) : ℂ)).re ∈ Ioo 0 I.modulus
      rw [Complex.ofReal_re]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨v, hv⟩ := hVn
  set φ := fun w => L w - Complex.log (I.diskLog w) with hφ
  have hφc : ContinuousOn φ V := by
    refine (hLd.continuousOn.mono inter_subset_right).sub ?_
    refine ContinuousOn.clog (hd.continuousOn.mono inter_subset_right) fun w hw => hsub hw
  have hφ1 : ∀ w ∈ V, Complex.exp (φ w) = 1 := fun w hw => by
    rw [hφ]
    simp only
    rw [Complex.exp_sub, hLe w hw.2, Complex.exp_log (hn w hw.2), div_self (hn w hw.2)]
  set k := φ v with hk
  have hek : Complex.exp k = 1 := hφ1 v hv
  refine ⟨fun w => L w - k, hLd.sub_const _, fun w hw => ?_, ?_⟩
  · rw [Complex.exp_sub, hek, div_one, hLe w hw]
  · have h3 : Tendsto (fun w => Complex.log (I.diskLog w)) (𝓝[I.openStrip] (I.modulus : ℂ))
        (𝓝 0) := by
      have h4 := h1.clog Complex.one_mem_slitPlane
      rwa [Complex.log_one] at h4
    refine h3.congr' ?_
    have h5 : V ∈ 𝓝[I.openStrip] (I.modulus : ℂ) :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin
    filter_upwards [h5] with w hw
    have h6 := const_of_exp_eq_one hVo hVc hφc hφ1 hw hv
    rw [← hk] at h6
    rw [← h6, hφ]
    ring

lemma diskLift_diff (h : I.marked) : DifferentiableOn ℂ I.diskLift I.openStrip :=
  (Classical.epsilon_spec (p := fun ζ : ℂ → ℂ => DifferentiableOn ℂ ζ I.openStrip ∧
    (∀ w ∈ I.openStrip, Complex.exp (ζ w) = I.diskLog w) ∧
    Tendsto ζ (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)) (exists_diskLift I h)).1

/-- The edge angle of a marked cut is a Borel function of the height. -/
theorem meas_edgeAngle (h : I.marked) : Measurable I.edgeAngle := by
  have hm : 0 < I.modulus := h.2.2.2.1
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense I.openStrip
  have : Countable D := hDc.to_subtype
  have hc := (diskLift_diff I h).continuousOn
  set ι : D → ℂ := fun w => ((w : I.openStrip) : ℂ) with hι
  set l : Filter D := comap ι (𝓝 (I.modulus : ℂ)) with hl
  set f : D → ℝ → ℂ := fun w y => I.diskLift (ι w + y*Complex.I) with hf
  have shift : ∀ (w : ℂ) (y : ℝ), w ∈ I.openStrip → w + y*Complex.I ∈ I.openStrip :=
    fun w y hw => by
      show (w + y*Complex.I).re ∈ Ioo 0 I.modulus
      have e : (w + y*Complex.I).re = w.re := by simp
      rw [e]; exact hw
  have hfm : ∀ w, StronglyMeasurable (f w) := fun w => by
    have h1 : Continuous fun y : ℝ => ι w + y*Complex.I := by fun_prop
    exact (hc.comp_continuous h1 fun y => shift _ y (w : I.openStrip).2).stronglyMeasurable
  have hmcl : (I.modulus : ℂ) ∈ closure I.openStrip := by
    have h1 : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [h1, Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact ⟨by simpa using hm.le, by simp⟩
  have hne : l.NeBot := by
    refine comap_neBot fun t ht => ?_
    obtain ⟨V, hV, hVo, hmV⟩ := _root_.mem_nhds_iff.1 ht
    obtain ⟨w, hwV, hwS⟩ := mem_closure_iff.1 hmcl V hVo hmV
    obtain ⟨d, hdV, hdD⟩ := hDd.inter_open_nonempty (Subtype.val ⁻¹' V)
      (hVo.preimage continuous_subtype_val) ⟨⟨w, hwS⟩, hwV⟩
    exact ⟨⟨d, hdD⟩, hV hdV⟩
  have key : ∀ y : ℝ, limUnder (𝓝[I.openStrip] ((I.modulus : ℂ)+y*Complex.I)) I.diskLift =
      limUnder l (fun w => f w y) := by
    intro y
    set z : ℂ := (I.modulus : ℂ)+y*Complex.I with hz
    have hzcl : z ∈ closure I.openStrip := by
      have h1 : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
      rw [h1, Complex.closure_preimage_re, closure_Ioo hm.ne]
      have e : z.re = I.modulus := by simp [hz]
      show z.re ∈ Icc 0 I.modulus
      rw [e]; exact ⟨hm.le, le_rfl⟩
    have : (𝓝[I.openStrip] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzcl
    have htr : Tendsto (fun w => ι w + y*Complex.I) l (𝓝[I.openStrip] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun w => shift _ y (w : I.openStrip).2⟩
      exact (tendsto_comap).add_const _
    have iff : ∀ L, Tendsto I.diskLift (𝓝[I.openStrip] z) (𝓝 L) ↔
        Tendsto (fun w => f w y) l (𝓝 L) := by
      intro L
      refine ⟨fun h => h.comp htr, fun h => ?_⟩
      refine (closed_nhds_basis L).tendsto_right_iff.2 fun V hV => ?_
      have h1 := h hV.1
      rw [mem_map, hl, mem_comap] at h1
      obtain ⟨t, ht, hsub⟩ := h1
      obtain ⟨U, hU, hUo, hmU⟩ := _root_.mem_nhds_iff.1 ht
      have hW : (fun w : ℂ => w - y*Complex.I) ⁻¹' U ∈ 𝓝 z := by
        refine (hUo.preimage (by fun_prop)).mem_nhds ?_
        show z - y*Complex.I ∈ U
        rw [hz, add_sub_cancel_right]; exact hmU
      filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hW), self_mem_nhdsWithin]
        with w hw hwS
      have hw' : w ∈ (fun w : ℂ => w - y*Complex.I) ⁻¹' U := interior_subset hw
      have hws : w - y*Complex.I ∈ I.openStrip := by
        have h2 := shift w (-y) hwS
        rwa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h2
      -- `w` is a limit of points of the dense set, shifted back by `y`
      have hcl : w - y*Complex.I ∈ closure (ι '' {d : D | ι d ∈ U}) := by
        refine mem_closure_iff.2 fun O hO hwO => ?_
        obtain ⟨d, hd1, hd2⟩ := hDd.inter_open_nonempty (Subtype.val ⁻¹' (O ∩ U))
          ((hO.inter hUo).preimage continuous_subtype_val) ⟨⟨_, hws⟩, hwO, hw'⟩
        exact ⟨ι ⟨d, hd2⟩, hd1.1, ⟨d, hd2⟩, hd1.2, rfl⟩
      have hcont : ContinuousAt (fun v => I.diskLift (v + y*Complex.I)) (w - y*Complex.I) := by
        have h3 : ContinuousAt I.diskLift (w - y*Complex.I + y*Complex.I) := by
          rw [sub_add_cancel]
          exact hc.continuousAt ((isOpen_openStrip I).mem_nhds hwS)
        exact h3.comp (f := fun v : ℂ => v + y*Complex.I) (by fun_prop)
      have h4 := mem_closure_image hcont hcl
      rw [sub_add_cancel] at h4
      refine closure_minimal ?_ hV.2 h4
      rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact hsub (hU hd)
    by_cases hex : ∃ L, Tendsto I.diskLift (𝓝[I.openStrip] z) (𝓝 L)
    · obtain ⟨L, hL⟩ := hex
      rw [hL.limUnder_eq, ((iff L).1 hL).limUnder_eq]
    · have hex' : ¬ ∃ L, Tendsto (fun w => f w y) l (𝓝 L) := fun ⟨L, hL⟩ => hex ⟨L, (iff L).2 hL⟩
      have e1 : ∀ {β γ : Type} (F : Filter β) (g : β → ℂ) (F' : Filter γ) (g' : γ → ℂ),
          ¬ (∃ L, Tendsto g F (𝓝 L)) → ¬ (∃ L, Tendsto g' F' (𝓝 L)) →
            limUnder F g = limUnder F' g' := by
        intro β γ F g F' g' hg hg'
        have h0 : (fun x => map g F ≤ 𝓝 x) = fun x => map g' F' ≤ 𝓝 x :=
          funext fun x => propext ⟨fun h => (hg ⟨x, h⟩).elim, fun h => (hg' ⟨x, h⟩).elim⟩
        show Classical.epsilon (fun x => map g F ≤ 𝓝 x) =
          Classical.epsilon (fun x => map g' F' ≤ 𝓝 x)
        rw [h0]
      exact e1 _ _ _ _ hex hex'
  have e2 : I.edgeAngle = fun y => (limUnder l (fun w => f w y)).im :=
    funext fun y => congrArg Complex.im (key y)
  rw [e2]
  have : l.IsCountablyGenerated := by rw [hl]; infer_instance
  exact Complex.measurable_im.comp (StronglyMeasurable.limUnder hfm).measurable

end Lift

/-! #### 7. The crossing event -/

lemma crossingBorel (I : AnnularCut) (hI : I.marked) :
    MeasurableSet {x : DirectedPair | I.crossing x} := by
  have c1 : Measurable (Prod.fst : DirectedPair → Curve) := measurable_fst
  have c2 : Measurable (Prod.snd : DirectedPair → Curve) := measurable_snd
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : BorelSpace (OnePoint ℂ) := PathMeasurable.sph_borel
  have emb : MeasurableEmbedding pt := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hEc : ∀ n : ℕ, IsClosed (pt '' ({z : ℂ | z.re = I.modulus} ∩ {z | |z.im| ≤ n})) := by
    intro n
    have h1 : IsCompact ({z : ℂ | z.re = I.modulus} ∩ {z | |z.im| ≤ (n:ℝ)}) := by
      refine (isCompact_closedBall (0:ℂ) (|I.modulus| + n)).of_isClosed_subset
        ((isClosed_eq Complex.continuous_re continuous_const).inter
          (isClosed_le (Complex.continuous_im.abs) continuous_const)) ?_
      rintro z ⟨h1, h2⟩
      rw [mem_closedBall_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [h1]
      exact add_le_add le_rfl h2
    exact (h1.image OnePoint.continuous_coe).isClosed
  have hEu : I.oneEdge = ⋃ n : ℕ, pt '' ({z : ℂ | z.re = I.modulus} ∩ {z | |z.im| ≤ n}) := by
    rw [← image_iUnion, ← inter_iUnion]
    have h1 : (⋃ n : ℕ, {z : ℂ | |z.im| ≤ (n:ℝ)}) = univ :=
      eq_univ_of_forall fun z => mem_iUnion.2 (exists_nat_ge |z.im|)
    rw [h1, inter_univ]
    rfl
  have hEm : MeasurableSet I.oneEdge :=
    emb.measurableSet_image.2 (isClosed_eq Complex.continuous_re continuous_const).measurableSet
  -- conditions on one of the two curves
  have one : ∀ (c : DirectedPair → Curve), Measurable c → ∀ p : Sph,
      MeasurableSet {x | (c x).Simple ∧ (c x).start = p ∧ (c x).finish ∈ I.oneEdge ∧
        (c x).trace ⊆ closure I.strip ∧ (c x).firstTime I.oneEdge = 1 ∧
        ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ (c x).openTrace} := by
    intro c hc p
    refine (hc N15_6P.measurableSet_simple).inter
      (((N1_1.measurable_start.comp hc) (measurableSet_singleton p)).inter
        (((N1_1.measurable_finish.comp hc) hEm).inter
          ((meas_within hc isClosed_closure).inter (MeasurableSet.inter ?_ ?_))))
    · have e : {x | (c x).firstTime I.oneEdge = 1} =
          ⋂ (n : ℕ) (m : ℕ), {x | ∃ t ∈ Icc (0:ℝ) (1 - 1/((m:ℝ)+1)),
            (c x).run t ∈ pt '' ({z : ℂ | z.re = I.modulus} ∩ {z | |z.im| ≤ n})}ᶜ := by
        ext x
        simp only [mem_setOf_eq, mem_iInter, mem_compl_iff, not_exists, not_and]
        unfold Curve.firstTime
        have hb : BddBelow (insert 1 {t | t ∈ unitInterval ∧ (c x).run t ∈ I.oneEdge}) :=
          ⟨0, by
            rintro t (rfl | ⟨ht, -⟩)
            exacts [zero_le_one, ht.1]⟩
        constructor
        · intro h n m t ht hm
          have h1 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
          have h2 : t ∈ insert 1 {t | t ∈ unitInterval ∧ (c x).run t ∈ I.oneEdge} :=
            Or.inr ⟨⟨ht.1, by linarith [ht.2]⟩, hEu ▸ mem_iUnion.2 ⟨n, hm⟩⟩
          have h3 := csInf_le hb h2
          rw [h] at h3
          linarith [ht.2]
        · intro h
          refine le_antisymm (csInf_le hb (mem_insert _ _)) (le_csInf ⟨1, mem_insert _ _⟩ ?_)
          rintro t (rfl | ⟨ht, hm⟩)
          · exact le_rfl
          refine le_of_not_gt fun h1 => ?_
          rw [hEu, mem_iUnion] at hm
          obtain ⟨n, hn⟩ := hm
          obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
          exact h n m t ⟨ht.1, by linarith⟩ hn
      exact (congrArg MeasurableSet e).mpr (MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
        (meas_hit hc _ _ (hEc n)).compl)
    · have e : {x | ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ (c x).openTrace} =
          ⋂ (j : ℤ) (e : Bool) (m : ℕ), {x | ∃ t ∈ Icc (1/((m:ℝ)+1)) (1 - 1/((m:ℝ)+1)),
            (c x).run t ∈ ({pt (deck j (value (I.start e)))} : Set Sph)}ᶜ := by
        ext x
        simp only [mem_setOf_eq, mem_iInter, mem_compl_iff, mem_singleton_iff, not_exists, not_and]
        refine forall_congr' fun j => forall_congr' fun e => ?_
        constructor
        · intro h m t ht he
          have h1 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
          exact h ⟨t, ⟨h1.trans_le ht.1, by linarith [ht.2]⟩, he⟩
        · rintro h ⟨t, ht, he⟩
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
          exact h m t ⟨(hm.trans_le (min_le_left _ _)).le,
            by linarith [min_le_right t (1-t)]⟩ he
      exact (congrArg MeasurableSet e).mpr (MeasurableSet.iInter fun j => MeasurableSet.iInter fun e =>
        MeasurableSet.iInter fun m => (meas_hit hc _ _ isClosed_singleton).compl)
  set G : Set DirectedPair := {x | ∀ s : Bool, let B := if s then x.2 else x.1
    B.Simple ∧ B.start = I.start s ∧ B.finish ∈ I.oneEdge ∧
      B.trace ⊆ closure I.strip ∧ B.firstTime I.oneEdge = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ B.openTrace} with hGdef
  have hG : MeasurableSet G := by
    have e : G = {x | x.1.Simple ∧ x.1.start = I.start false ∧ x.1.finish ∈ I.oneEdge ∧
          x.1.trace ⊆ closure I.strip ∧ x.1.firstTime I.oneEdge = 1 ∧
          ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ x.1.openTrace} ∩
        {x | x.2.Simple ∧ x.2.start = I.start true ∧ x.2.finish ∈ I.oneEdge ∧
          x.2.trace ⊆ closure I.strip ∧ x.2.firstTime I.oneEdge = 1 ∧
          ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ x.2.openTrace} := by
      ext x
      exact ⟨fun h => ⟨h false, h true⟩, fun h s => by cases s; exacts [h.1, h.2]⟩
    rw [e]
    exact (one _ c1 _).inter (one _ c2 _)
  have hfin : ∀ b : Curve, b.finish ∈ I.oneEdge → ∀ p : ℂ, b.start = pt p → Fin2 b := by
    intro b hb p hp
    refine ⟨hp ▸ OnePoint.coe_ne_infty _, ?_⟩
    obtain ⟨z, -, e⟩ := hb
    exact e ▸ OnePoint.coe_ne_infty _
  have hG1 : ∀ x ∈ G, Fin2 x.1 ∧ x.1.Simple := fun x hx =>
    ⟨hfin _ (hx false).2.2.1 _ (hx false).2.1, (hx false).1⟩
  have hG2 : ∀ x ∈ G, Fin2 x.2 ∧ x.2.Simple := fun x hx =>
    ⟨hfin _ (hx true).2.2.1 _ (hx true).2.1, (hx true).1⟩
  -- the forbidden segment of the left edge
  set T : Set Sph := pt '' (fun y : ℝ => y*Complex.I) '' Icc (I.force-fullTurn) I.force with hT
  have hdisj : MeasurableSet (G ∩ {x | Disjoint (x.1.trace \ {x.1.start}) T}) := by
    letI : MetricSpace Sph := CurveBorel.sphMetric
    have hTc : IsClosed T := by
      have h1 : IsCompact T := by
        rw [hT]
        first
          | exact (isCompact_Icc.image (by fun_prop)).image OnePoint.continuous_coe
          | exact isCompact_Icc.image (OnePoint.continuous_coe.comp (by fun_prop))
      exact h1.isClosed
    set p0 := I.start false with hp0
    have e : G ∩ {x | Disjoint (x.1.trace \ {x.1.start}) T} =
        G ∩ ⋂ n : ℕ, {x | ∃ t ∈ Icc (0:ℝ) 1, x.1.run t ∈ T ∩ {y | 1/((n:ℝ)+1) ≤ dist y p0}}ᶜ := by
      ext x
      refine and_congr_right fun hx => ?_
      have hs : x.1.start = p0 := (hx false).2.1
      simp only [mem_setOf_eq, mem_iInter, mem_compl_iff, not_exists, not_and, hs]
      constructor
      · intro h n t ht hm
        refine disjoint_left.1 h ⟨⟨t, ht, rfl⟩, fun he => ?_⟩ hm.1
        have h1 : 1/((n:ℝ)+1) ≤ dist (x.1.run t) p0 := hm.2
        rw [mem_singleton_iff.1 he, dist_self] at h1
        exact absurd h1 (not_le.2 (by positivity))
      · intro h
        refine disjoint_left.2 ?_
        rintro y ⟨⟨t, ht, rfl⟩, hne⟩ hm
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 (show x.1.run t ≠ p0 from hne))
        exact h n t ht ⟨hm, hn.le⟩
    rw [e]
    exact hG.inter (MeasurableSet.iInter fun n => (meas_hit c1 _ _
      (hTc.inter (isClosed_le continuous_const (continuous_id.dist continuous_const)))).compl)
  -- the ordering of the lifts
  set ea : ℤ → Option ℚ → DirectedPair → ℂ := fun j => tpts Prod.fst j with hea
  set eb : ℤ → Option ℚ → DirectedPair → ℂ := fun j => tpts Prod.snd j with heb
  have ma : ∀ j i, Measurable (ea j i) := fun j i => meas_tpts c1 j i
  have mb : ∀ j i, Measurable (eb j i) := fun j i => meas_tpts c2 j i
  have low : ∀ (e e' : Option ℚ → DirectedPair → ℂ), (∀ i, Measurable (e i)) →
      (∀ i, Measurable (e' i)) → MeasurableSet {x |
        tail (F e x) (-1) ⊆ tail (F e' x) (-1) ∧ tail (F e' x) 1 ⊆ tail (F e x) 1 ∧
        F e x ⊆ closure (tail (F e' x) (-1)) ∧ F e' x ⊆ closure (tail (F e x) 1)} := by
    intro e e' he he'
    exact (meas_incl he he' (-1)).inter ((meas_incl he' he 1).inter
      ((meas_range_closure he' he (-1)).inter (meas_range_closure he he' 1)))
  have lower_eq : ∀ (a b : Passage),
      a.lower b ↔ (tail (range a.pos) (-1) ⊆ tail (range b.pos) (-1) ∧
        tail (range b.pos) 1 ⊆ tail (range a.pos) 1 ∧
        range a.pos ⊆ closure (tail (range b.pos) (-1)) ∧
        range b.pos ⊆ closure (tail (range a.pos) 1)) := by
    intro a b
    have up : ∀ a : Passage, a.above = tail (range a.pos) 1 := fun a => by
      ext z
      show (∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (y*Complex.I)) ↔
        ∀ᶠ t : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (((1*t : ℝ) : ℂ)*Complex.I)
      simp only [one_mul]
    have dn : ∀ a : Passage, a.below = tail (range a.pos) (-1) := fun a => by
      ext z
      show (∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range a.pos)ᶜ (y*Complex.I)) ↔
        ∀ᶠ t : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (((-1*t : ℝ) : ℂ)*Complex.I)
      rw [← map_neg_atTop, eventually_map]
      simp only [neg_one_mul]
    unfold Passage.lower
    rw [up, up, dn, dn]
  set a : DirectedPair → Passage := fun x => I.extendedLine x.1 with ha
  set b : DirectedPair → Passage := fun x => I.extendedLine x.2 with hb
  have hFa : ∀ x ∈ G, ∀ j, F (ea j) x = range ((a x).translate j).pos := fun x hx j =>
    F_tpts Prod.fst j x (hG1 x hx).1
  have hFb : ∀ x ∈ G, ∀ j, F (eb j) x = range ((b x).translate j).pos := fun x hx j =>
    F_tpts Prod.snd j x (hG2 x hx).1
  have shab : ∀ x j k, ((a x).translate j).sharedAny ((b x).translate k) ↔ Shared x.1 j x.2 k := by
    intro x j k
    constructor
    · rintro ⟨s, -, u, -, t, -, v, -, h1, h2, h3⟩
      exact ⟨s, u, t, v, h1, h2, h3⟩
    · rintro ⟨s, u, t, v, h1, h2, h3⟩
      exact ⟨s, mem_univ _, u, mem_univ _, t, mem_univ _, v, mem_univ _, h1, h2, h3⟩
  have shba : ∀ x j k, ((b x).translate j).sharedAny ((a x).translate k) ↔ Shared x.2 j x.1 k := by
    intro x j k
    constructor
    · rintro ⟨s, -, u, -, t, -, v, -, h1, h2, h3⟩
      exact ⟨s, u, t, v, h1, h2, h3⟩
    · rintro ⟨s, u, t, v, h1, h2, h3⟩
      exact ⟨s, mem_univ _, u, mem_univ _, t, mem_univ _, v, mem_univ _, h1, h2, h3⟩
  have hord : MeasurableSet (G ∩ {x | ∀ j : ℤ,
      ((a x).translate j).lower ((b x).translate j) ∧
      ((b x).translate j).lower ((a x).translate (j+1)) ∧
      ¬ ((a x).translate j).sharedAny ((b x).translate j) ∧
      ¬ ((b x).translate j).sharedAny ((a x).translate (j+1))}) := by
    have e : G ∩ {x | ∀ j : ℤ,
          ((a x).translate j).lower ((b x).translate j) ∧
          ((b x).translate j).lower ((a x).translate (j+1)) ∧
          ¬ ((a x).translate j).sharedAny ((b x).translate j) ∧
          ¬ ((b x).translate j).sharedAny ((a x).translate (j+1))} =
        G ∩ ⋂ j : ℤ,
          ({x | tail (F (ea j) x) (-1) ⊆ tail (F (eb j) x) (-1) ∧
              tail (F (eb j) x) 1 ⊆ tail (F (ea j) x) 1 ∧
              F (ea j) x ⊆ closure (tail (F (eb j) x) (-1)) ∧
              F (eb j) x ⊆ closure (tail (F (ea j) x) 1)} ∩
            {x | tail (F (eb j) x) (-1) ⊆ tail (F (ea (j+1)) x) (-1) ∧
              tail (F (ea (j+1)) x) 1 ⊆ tail (F (eb j) x) 1 ∧
              F (eb j) x ⊆ closure (tail (F (ea (j+1)) x) (-1)) ∧
              F (ea (j+1)) x ⊆ closure (tail (F (eb j) x) 1)} ∩
            (G ∩ {x | Shared x.1 j x.2 j})ᶜ ∩ (G ∩ {x | Shared x.2 j x.1 (j+1)})ᶜ) := by
      ext x
      refine and_congr_right fun hx => ?_
      simp only [mem_setOf_eq, mem_iInter, mem_inter_iff, mem_compl_iff]
      refine forall_congr' fun j => ?_
      rw [lower_eq, lower_eq, shab, shba, hFa x hx, hFb x hx, hFa x hx]
      simp only [hx, true_and, and_assoc]
    rw [e]
    exact hG.inter (MeasurableSet.iInter fun j =>
      (((low _ _ (ma j) (mb j)).inter (low _ _ (mb j) (ma (j+1)))).inter
        (meas_shared c1 c2 G hG hG1 hG2 j j).compl).inter
        (meas_shared c2 c1 G hG hG2 hG1 j (j+1)).compl)
  -- the places of landing
  have hrec : ∀ s : Bool, MeasurableSet (I.receive s) := by
    intro s
    have h1 : Measurable fun z : Sph => I.edgeAngle (value z).im - fullTurn*I.outer.offsets s :=
      ((meas_edgeAngle I hI).comp (Complex.measurable_im.comp N1_1.measurable_value)).sub
        measurable_const
    exact hEm.inter (h1 (show MeasurableSet (I.outer.receivers s) from measurableSet_Ioo))
  have final : {x : DirectedPair | I.crossing x} =
      (G ∩ {x | Disjoint (x.1.trace \ {x.1.start}) T}) ∩
      (G ∩ {x | ∀ j : ℤ,
        ((a x).translate j).lower ((b x).translate j) ∧
        ((b x).translate j).lower ((a x).translate (j+1)) ∧
        ¬ ((a x).translate j).sharedAny ((b x).translate j) ∧
        ¬ ((b x).translate j).sharedAny ((a x).translate (j+1))}) ∩
      (Prod.fst ⁻¹' (Curve.finish ⁻¹' I.receive false)) ∩
      (Prod.snd ⁻¹' (Curve.finish ⁻¹' I.receive true)) := by
    ext x
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h1, h3⟩, h4⟩, h5⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, -, h3⟩, h4⟩, h5⟩
      exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
  rw [final]
  exact ((hdisj.inter hord).inter (c1 (N1_1.measurable_finish (hrec false)))).inter
    (c2 (N1_1.measurable_finish (hrec true)))

end IGBlueprint.CrossBorel

end CrossingEvent
