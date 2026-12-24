import IGBlueprint.Lib.N78_MyeAdm
import IGBlueprint.Lib.N78_MyeMea
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N21_2FinOut

/-!
# Node 78.1, the means: measurability of the covariances

Taken over from the other group (team/w3, commit 627cb14e, `Lib/N78_1MeansData.lean`), text and names unchanged, in the name space of this prefix.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric LQGMetric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3

/-! ### The cut -/

theorem measurable_cut_outerPaths : Measurable fun I : AnnularCut => I.outer.paths := by
  have h1 : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) :=
    comap_measurable _
  have h2 : Measurable fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots) :=
    comap_measurable _
  exact (measurable_fst.comp h2).comp (measurable_fst.comp h1)

theorem measurable_cut_stub : Measurable fun I : AnnularCut => I.stub := by
  have h1 : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) :=
    comap_measurable _
  exact measurable_fst.comp (measurable_snd.comp h1)

theorem measurable_cut_modulus : Measurable fun I : AnnularCut => I.modulus := by
  have h1 : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) :=
    comap_measurable _
  exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h1)))

theorem measurableSet_subset_cutRegion {θ : Type*} [MeasurableSpace θ] (cut : θ → AnnularCut) (hc : Measurable cut)
    {K : Set Sph} (hK : IsCompact K) : MeasurableSet {t | K ⊆ (cut t).region} := by
  have e : {t | K ⊆ (cut t).region} =
      {t | K ⊆ connectedComponentIn (((cut t).outer.paths.1.trace ∪ (cut t).outer.paths.2.trace)ᶜ) (pt 0)} ∩
        {t | K ⊆ connectedComponentIn ((cut t).stub.traceᶜ) pole} := by
    ext t
    change K ⊆ (cut t).outer.region \ (cut t).fill ↔ _
    unfold AnnularCut.fill
    rw [sdiff_compl]
    exact subset_inter_iff
  have hp := measurable_cut_outerPaths.comp hc
  rw [e]
  refine MeasurableSet.inter ?_ ?_
  · refine measurable_sphComponent
      (fun t => ((isCompact_trace _).isClosed.union (isCompact_trace _).isClosed).isOpen_compl) (fun C hC => ?_) _ hK
    have e2 : {t | C ⊆ ((cut t).outer.paths.1.trace ∪ (cut t).outer.paths.2.trace)ᶜ} =
        (fun t => (cut t).outer.paths.1) ⁻¹' {c : Curve | Disjoint c.trace C} ∩
          (fun t => (cut t).outer.paths.2) ⁻¹' {c : Curve | Disjoint c.trace C} := by
      ext t
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, subset_compl_iff_disjoint_right, disjoint_union_right,
        disjoint_comm]
    rw [e2]
    exact ((measurable_fst.comp hp) (IGBlueprint.Lib.N4_1.measurableSet_disjoint_trace hC)).inter
      ((measurable_snd.comp hp) (IGBlueprint.Lib.N4_1.measurableSet_disjoint_trace hC))
  · refine measurable_sphComponent (fun t => (isCompact_trace _).isClosed.isOpen_compl) (fun C hC => ?_) _ hK
    have e2 : {t | C ⊆ (cut t).stub.traceᶜ} = (fun t => (cut t).stub) ⁻¹' {c : Curve | Disjoint c.trace C} := by
      ext t
      simp only [mem_ofPred_eq, mem_preimage, subset_compl_iff_disjoint_right, disjoint_comm]
    rw [e2]
    exact (measurable_cut_stub.comp hc) (IGBlueprint.Lib.N4_1.measurableSet_disjoint_trace hC)

/-! ### The domain off the held path -/

theorem isOpen_heldDomain (z : Held) : IsOpen (heldDomain z) := by
  have h1 : IsOpen z.2.1.outer.region :=
    ((isCompact_trace _).isClosed.union (isCompact_trace _).isClosed).isOpen_compl.connectedComponentIn
  have h2 : IsClosed z.2.1.fill :=
    ((isCompact_trace _).isClosed.isOpen_compl.connectedComponentIn).isClosed_compl
  exact ((h1.sdiff h2).sdiff (isCompact_trace _).isClosed).preimage OnePoint.continuous_coe

theorem measurable_greenCov_heldDomain (φ : PlaneTest) : Measurable fun z => greenCov (heldDomain z) φ φ := by
  refine IGBlueprint.Lib.N21_2Fin.measurable_greenCov_open isOpen_heldDomain (fun K hK => ?_) _ _
  have hK' : IsCompact (pt '' K) := hK.image OnePoint.continuous_coe
  have e : {z : Held | K ⊆ heldDomain z} = {z : Held | pt '' K ⊆ z.2.1.region} ∩
      (fun z : Held => z.2.2) ⁻¹' {c : Curve | Disjoint c.trace (pt '' K)} := by
    ext z
    change K ⊆ pt ⁻¹' (z.2.1.region \ z.2.2.trace) ↔ pt '' K ⊆ z.2.1.region ∧ Disjoint z.2.2.trace (pt '' K)
    rw [← image_subset_iff, subset_sdiff, disjoint_comm]
  rw [e]
  exact (measurableSet_subset_cutRegion (fun z : Held => z.2.1) (measurable_fst.comp measurable_snd) hK').inter
    ((measurable_snd.comp measurable_snd) (IGBlueprint.Lib.N4_1.measurableSet_disjoint_trace hK'))

/-! ### The domain off both paths -/

/-- The boundary of the ring is not sent into the region, so a point of the closed strip read inside the region is a
point of the open strip. -/
theorem mapsTo_exp_closure_openStrip (J : AnnularCut) :
    MapsTo (fun w : ℂ => exp (w - (J.modulus : ℂ))) (closure J.openStrip) (closure (AnnularCut.ring J.modulus)) :=
  MapsTo.closure (fun w (hw : w.re ∈ Ioo 0 J.modulus) => by
    change Real.exp (-J.modulus) < ‖exp (w - (J.modulus : ℂ))‖ ∧ ‖exp (w - (J.modulus : ℂ))‖ < 1
    rw [Complex.norm_exp, sub_re, ofReal_re]
    exact ⟨Real.exp_lt_exp.2 (by linarith [hw.1]), Real.exp_lt_one_iff.2 (by linarith [hw.2])⟩)
    (Complex.continuous_exp.comp (continuous_id.sub continuous_const))

theorem mem_openStrip_of_logPoint (J : AnnularCut) (hJ : J.marked) {w : ℂ} (hw : w ∈ closure J.openStrip)
    (hr : J.logPoint w ∈ J.region) : w ∈ J.openStrip := by
  by_contra hn
  obtain ⟨⟨hU, -, hbij, -, hdiff⟩, hcl⟩ := hJ.2.2.2.2.1
  set R := AnnularCut.ring J.modulus with hR
  set b := exp (w - (J.modulus : ℂ)) with hb
  have hbc : b ∈ closure R := mapsTo_exp_closure_openStrip J hw
  have hbR : b ∉ R := by
    intro h
    apply hn
    change Real.exp (-J.modulus) < ‖b‖ ∧ ‖b‖ < 1 at h
    rw [hb, Complex.norm_exp, sub_re, ofReal_re, Real.exp_lt_exp, Real.exp_lt_one_iff] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hlp : J.logPoint w = J.map (pt b) := rfl
  have hpole : pole ∉ J.region := by
    intro h
    obtain ⟨γ, hγ, h1, -⟩ := exists_outer_point J.outer hJ.1
    have h1' : pole ∈ γ.trace := h1 ▸ finish_mem_trace γ
    have : pole ∈ (J.outer.paths.1.trace ∪ J.outer.paths.2.trace)ᶜ := connectedComponentIn_subset _ _ h.1
    rcases hγ with rfl | rfl
    · exact this (Or.inl h1')
    · exact this (Or.inr h1')
  have hfin : ∀ z ∈ R, J.map (pt z) = pt (localCoord J.map z) := by
    intro z hz
    have hne : J.map (pt z) ≠ pole := fun h => hpole (h ▸ hbij.mapsTo ⟨z, hz, rfl⟩)
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hne
    change J.map (pt z) = pt (value (J.map (pt z)))
    rw [← hv]
    rfl
  rw [hlp] at hr
  obtain ⟨s, ⟨u, hu, rfl⟩, hsb⟩ := hbij.surjOn hr
  set g := localCoord J.map with hg
  have hRo : IsOpen R :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hRc : IsPreconnected R :=
    OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 hU.2.isPreconnected
  have han : AnalyticOnNhd ℂ g R := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => (hdiff z ⟨z, hz, rfl⟩ ?_).differentiableWithinAt) hRo
    intro h
    exact hpole (h ▸ hbij.mapsTo ⟨z, hz, rfl⟩)
  rcases han.is_constant_or_isOpen hRc with ⟨c, hc⟩ | hop
  · have hu' : -u ∈ R := by
      change Real.exp (-J.modulus) < ‖-u‖ ∧ ‖-u‖ < 1
      rw [norm_neg]
      exact hu
    have e : J.map (pt (-u)) = J.map (pt u) := by rw [hfin _ hu', hfin u hu, hc _ hu', hc u hu]
    have h := OnePoint.coe_injective (hbij.injOn ⟨-u, hu', rfl⟩ ⟨u, hu, rfl⟩ e)
    have h0 : u = 0 := neg_eq_self.1 h
    have h1 := hu.1
    rw [h0, norm_zero] at h1
    exact absurd h1 (not_lt.2 (Real.exp_pos _).le)
  · obtain ⟨r, hr0, hrR⟩ := Metric.isOpen_iff.1 hRo u hu
    have hbu : b ≠ u := fun h => hbR (h ▸ hu)
    set ρ := min r (dist b u / 2) with hρ
    have hρ0 : 0 < ρ := lt_min hr0 (half_pos (dist_pos.2 hbu))
    have hρR : ball u ρ ⊆ R := (ball_subset_ball (min_le_left _ _)).trans hrR
    have hopen : IsOpen (pt '' (g '' ball u ρ)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (hop _ hρR isOpen_ball)
    have hmem : J.map (pt b) ∈ pt '' (g '' ball u ρ) :=
      ⟨g u, ⟨u, mem_ball_self hρ0, rfl⟩, by rw [← hfin u hu]; exact hsb⟩
    have hcw : ContinuousWithinAt (fun z => J.map (pt z)) R b := by
      have h : ContinuousOn (fun z => J.map (pt z)) (closure R) :=
        hcl.comp (f := pt) OnePoint.continuous_coe.continuousOn fun z hz =>
          image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩
      exact (h b hbc).mono subset_closure
    have : (𝓝[R] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hbc
    have hev : ∀ᶠ z in 𝓝[R] b, J.map (pt z) ∈ pt '' (g '' ball u ρ) ∧ z ∈ R ∧ z ∈ ball b ρ :=
      (hcw.eventually (hopen.mem_nhds hmem)).and
        (Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b hρ0)))
    obtain ⟨z, ⟨_, ⟨z', hz', rfl⟩, he⟩, hzR, hzb⟩ := hev.exists
    have e : J.map (pt z) = J.map (pt z') := by rw [hfin z' (hρR hz')]; exact he.symm
    have h := OnePoint.coe_injective (hbij.injOn ⟨z, hzR, rfl⟩ ⟨z', hρR hz', rfl⟩ e)
    subst h
    have h1 : dist z b < ρ := hzb
    have h2 : dist z u < ρ := hz'
    have h3 := dist_triangle_left b u z
    have h4 : ρ ≤ dist b u / 2 := min_le_right _ _
    linarith

theorem continuousOn_logPoint (J : AnnularCut) (hJ : J.marked) : ContinuousOn J.logPoint (closure J.openStrip) := by
  have hc : ContinuousOn J.map (closure (pt '' AnnularCut.ring J.modulus)) := hJ.2.2.2.2.1.2
  refine hc.comp (f := fun w : ℂ => pt (exp (w - (J.modulus : ℂ))))
    (OnePoint.continuous_coe.comp
      (Complex.continuous_exp.comp (continuous_id.sub continuous_const))).continuousOn fun w hw => ?_
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, mapsTo_exp_closure_openStrip J hw, rfl⟩

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- A compact part of the region misses a crossing if and only if the rational times stay away from it. -/
theorem disjoint_inRegion_iff (J : AnnularCut) (hJ : J.marked) (A : Curve) (h1 : pole ∉ A.trace)
    (h2 : A.trace ⊆ closure J.strip) {K : Set Sph} (hK : IsCompact K) (hne : K.Nonempty) (hKr : K ⊆ J.region) :
    Disjoint K (inRegion J A) ↔ ∃ n : ℕ, ∀ q : ℚ, (q : ℝ) ∈ unitInterval →
      value (A.run q) ∈ J.openStrip → 1 / ((n : ℝ) + 1) ≤ infDist (J.logPoint (value (A.run q))) K := by
  have hoe : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  set t : ℝ → ℂ := fun s => value (A.run s) with ht
  have hmem : ∀ s ∈ unitInterval, A.run s ∈ A.trace := fun s hs => mem_image_of_mem _ hs
  have hpt : ∀ s ∈ unitInterval, pt (t s) = A.run s := fun s hs => by
    have h : A.run s ≠ pole := fun h => h1 (h ▸ hmem s hs)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
    change pt (value (A.run s)) = A.run s
    rw [← hz]
    rfl
  have hcl : ∀ s ∈ unitInterval, t s ∈ closure J.openStrip := by
    have e : pt ⁻¹' closure J.strip = closure J.openStrip := by
      rw [hoe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe]
      change closure (pt ⁻¹' (pt '' J.openStrip)) = _
      rw [preimage_image_eq _ hoe.injective]
    intro s hs
    rw [← e]
    change pt (t s) ∈ closure J.strip
    rw [hpt s hs]
    exact h2 (hmem s hs)
  have htc : ContinuousOn t unitInterval := by
    rw [hoe.isInducing.continuousOn_iff]
    refine (IGBlueprint.Lib.N1_2.continuousOn_run A).congr fun s hs => ?_
    exact hpt s hs
  have hFc : ContinuousOn (fun s => J.logPoint (t s)) unitInterval :=
    (continuousOn_logPoint J hJ).comp htc hcl
  have hin : inRegion J A = (fun s => J.logPoint (t s)) '' unitInterval := by
    change (fun s => J.logPoint (value s)) '' (A.run '' unitInterval) = _
    rw [image_image]
  constructor
  · intro hd
    rw [hin] at hd
    set C := (fun s => J.logPoint (t s)) '' unitInterval with hC
    have hCc : IsCompact C := isCompact_Icc.image_of_continuousOn hFc
    have hCne : C.Nonempty := ⟨_, mem_image_of_mem _ (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)⟩
    obtain ⟨x, hx, hmin⟩ := hCc.exists_isMinOn hCne (continuous_infDist_pt K).continuousOn
    have hpos : 0 < infDist x K :=
      (hK.isClosed.notMem_iff_infDist_pos hne).1 fun h => hd.ne_of_mem h hx rfl
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact ⟨n, fun q hq _ => hn.le.trans (hmin (mem_image_of_mem _ hq))⟩
  · rintro ⟨n, hn⟩
    rw [hin, disjoint_left]
    rintro x hx ⟨s0, hs0, rfl⟩
    have h0 : t s0 ∈ J.openStrip := mem_openStrip_of_logPoint J hJ (hcl s0 hs0) (hKr hx)
    set D : Set ℝ := Ioo 0 1 ∩ range (Rat.cast : ℚ → ℝ) with hD
    have hDI : D ⊆ unitInterval := fun s hs => Ioo_subset_Icc_self hs.1
    have hsD : s0 ∈ closure D := by
      have h := (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
      have h' := closure_minimal h isClosed_closure
      rw [closure_Ioo zero_ne_one] at h'
      exact h' hs0
    have : (𝓝[D] s0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hsD
    have hstrip : IsOpen J.openStrip :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    have e1 : ∀ᶠ s in 𝓝[D] s0, t s ∈ J.openStrip :=
      ((htc s0 hs0).mono hDI).eventually (hstrip.mem_nhds h0)
    have e2 : ∀ᶠ s in 𝓝[D] s0, infDist (J.logPoint (t s)) K < 1 / ((n : ℝ) + 1) := by
      have h : ContinuousWithinAt (fun s => infDist (J.logPoint (t s)) K) D s0 :=
        (continuous_infDist_pt K).continuousAt.comp_continuousWithinAt ((hFc s0 hs0).mono hDI)
      refine h.eventually_lt_const ?_
      change infDist (J.logPoint (t s0)) K < _
      rw [infDist_zero_of_mem hx]
      positivity
    obtain ⟨s, ⟨hs1, hs2⟩, hsD'⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    obtain ⟨q, rfl⟩ := hsD'.2
    exact absurd (hn q (hDI hsD') hs1) (not_le.2 hs2)

instance : BorelSpace Sph := ⟨rfl⟩

/-- A point map which is measurable and agrees with `logPoint` on the open strips of marked cuts. -/
theorem measurable_greenCov_pairDomain {GP : Set (AnnularCut × DirectedPair)} (hGP : MeasurableSet GP)
    (hg : ∀ w ∈ GP, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace)
    (Pt : AnnularCut × ℂ → Sph) (hPt : Measurable Pt)
    (hPv : ∀ I : AnnularCut, I.marked → ∀ t ∈ I.openStrip, Pt (I, t) = I.logPoint t) (φ : PlaneTest) :
    Measurable fun w => greenCov (if w ∈ GP then pairDomain w else ∅) φ φ := by
  classical
  refine IGBlueprint.Lib.N21_2Fin.measurable_greenCov_open (fun w => ?_) (fun K hK => ?_) _ _
  · split_ifs with h
    · obtain ⟨hI, hX, h1, h2⟩ := hg w h
      exact (pair_admissible w.1 hI w.2 hX h1 h2).1
    · exact isOpen_empty
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hK' : IsCompact (pt '' K) := hK.image OnePoint.continuous_coe
  have hne' : (pt '' K).Nonempty := hne.image _
  set far : (AnnularCut × DirectedPair → Curve) → Set (AnnularCut × DirectedPair) := fun A =>
    {w | ∃ n : ℕ, ∀ q : ℚ, (q : ℝ) ∈ unitInterval → value ((A w).run q) ∈ w.1.openStrip →
      1 / ((n : ℝ) + 1) ≤ infDist (Pt (w.1, value ((A w).run q))) (pt '' K)} with hfar
  have hfm : ∀ A : AnnularCut × DirectedPair → Curve, Measurable A → MeasurableSet (far A) := by
    intro A hA
    have e : far A = ⋃ n : ℕ, ⋂ q : ℚ, {w | (q : ℝ) ∈ unitInterval → value ((A w).run q) ∈ w.1.openStrip →
        1 / ((n : ℝ) + 1) ≤ infDist (Pt (w.1, value ((A w).run q))) (pt '' K)} := by
      ext w
      simp only [hfar, mem_ofPred_eq, mem_iUnion, mem_iInter]
    rw [e]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
    have ht : Measurable fun w => value ((A w).run q) :=
      IGBlueprint.Lib.N1_1.measurable_value.comp ((IGBlueprint.Lib.N1_1.measurable_run _).comp hA)
    have hm : Measurable fun w : AnnularCut × DirectedPair => w.1.modulus :=
      measurable_cut_modulus.comp measurable_fst
    have hs : MeasurableSet {w : AnnularCut × DirectedPair | value ((A w).run q) ∈ w.1.openStrip} :=
      (measurableSet_lt measurable_const (Complex.measurable_re.comp ht)).inter
        (measurableSet_lt (Complex.measurable_re.comp ht) hm)
    have hd : MeasurableSet
        {w : AnnularCut × DirectedPair | 1 / ((n : ℝ) + 1) ≤ infDist (Pt (w.1, value ((A w).run q))) (pt '' K)} :=
      measurableSet_le measurable_const
        ((continuous_infDist_pt _).measurable.comp (hPt.comp (measurable_fst.prodMk ht)))
    by_cases hq : (q : ℝ) ∈ unitInterval
    · have e : {w : AnnularCut × DirectedPair | (q : ℝ) ∈ unitInterval → value ((A w).run q) ∈ w.1.openStrip →
          1 / ((n : ℝ) + 1) ≤ infDist (Pt (w.1, value ((A w).run q))) (pt '' K)} =
          {w | value ((A w).run q) ∈ w.1.openStrip}ᶜ ∪
            {w | 1 / ((n : ℝ) + 1) ≤ infDist (Pt (w.1, value ((A w).run q))) (pt '' K)} := by
        ext w
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, hq, imp_iff_not_or, not_true_eq_false, false_or]
      rw [e]
      exact hs.compl.union hd
    · have e : {w : AnnularCut × DirectedPair | (q : ℝ) ∈ unitInterval → value ((A w).run q) ∈ w.1.openStrip →
          1 / ((n : ℝ) + 1) ≤ infDist (Pt (w.1, value ((A w).run q))) (pt '' K)} = univ :=
        eq_univ_of_forall fun w h => absurd h hq
      rw [e]
      exact MeasurableSet.univ
  have e : {w | K ⊆ (if w ∈ GP then pairDomain w else ∅)} =
      GP ∩ ({w | pt '' K ⊆ w.1.region} ∩ (far (fun w => w.2.1) ∩ far (fun w => w.2.2))) := by
    ext w
    by_cases h : w ∈ GP
    swap
    · simp only [mem_ofPred_eq, mem_inter_iff, h, if_false, false_and, iff_false, subset_empty_iff]
      exact hne.ne_empty
    simp only [mem_ofPred_eq, mem_inter_iff, h, if_true, true_and]
    obtain ⟨hI, hX, h1, h2⟩ := hg w h
    change K ⊆ pt ⁻¹' (w.1.region \ (inRegion w.1 w.2.1 ∪ inRegion w.1 w.2.2)) ↔ _
    rw [← image_subset_iff, subset_sdiff, disjoint_union_right]
    refine and_congr_right fun hr => and_congr ?_ ?_
    · rw [disjoint_inRegion_iff w.1 hI w.2.1 h1 (hX.1 false).2.2.2.1 hK' hne' hr]
      refine exists_congr fun n => forall_congr' fun q => forall_congr' fun _ => forall_congr' fun hs => ?_
      rw [hPv w.1 hI _ hs]
    · rw [disjoint_inRegion_iff w.1 hI w.2.2 h2 (hX.1 true).2.2.2.1 hK' hne' hr]
      refine exists_congr fun n => forall_congr' fun q => forall_congr' fun _ => forall_congr' fun hs => ?_
      rw [hPv w.1 hI _ hs]
  rw [e]
  exact hGP.inter ((measurableSet_subset_cutRegion Prod.fst measurable_fst hK').inter
    ((hfm _ (measurable_fst.comp measurable_snd)).inter (hfm _ (measurable_snd.comp measurable_snd))))

end IGBlueprint.Lib.N78_Mye
