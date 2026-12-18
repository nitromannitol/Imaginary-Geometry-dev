import IGBlueprint.S02Field
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N1_1Curve
import SmallGammaGeodesics.CC.Pullback
import SupercriticalConformalCovariance.ZBConformal.Pullback

/-! # Node 4.1, input L1: the observations of a launch are measurable (part one)

* `measurable_pullAdd`: for an injective holomorphic `f` of a window into `ℍ` with nonvanishing
  derivative and a continuous `g`, `pullAdd V f g` tests `φ` as `h (P φ) + ∫ g φ` for the
  conformal push `P φ` (same route as `N6_3Field.pullAdd_eq`, which cannot be imported here).
* `measurable_localField`: so the middle field of a valid launch is a measurable function of
  the ambient field.
* Curve tools used for the segment: `ae_paired_geom` (the IG I path starts at `0` and stays in
  the closed half-plane, from node 2.3), and `run_mem_of_local`, the connectedness argument
  that a path in the closed half-plane cannot leave a closed set `F` before a set `E`, when
  `F` is relatively a neighborhood of each of its points off `E`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

/-! ### The middle field -/

section Pull

variable {V : Window} {f : ℂ → ℂ} {g : ℂ → ℝ}

theorem pullAdd_eq (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hH : MapsTo f (points V) IGBlueprint.H) (hd0 : ∀ z ∈ points V, deriv f z ≠ 0)
    (hg : ContinuousOn g (points V)) :
    ∃ P : Test V → HTest, (∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ f '' points V) ∧
      (∀ (h : HField) (φ : Test V), pullAdd V f g h φ = h (P φ) + ∫ z, g z * φ z) ∧
      (∀ (u : ℂ → ℝ) (φ : Test V), ∫ y, u y * P φ y = ∫ z, u (f z) * φ z) ∧
      ∀ (φ : Test V), ∀ z ∈ points V, P φ (f z) * ‖deriv f z‖ ^ 2 = φ z := by
  set Wo : Window := ⟨f '' points V, SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hd hi⟩
    with hWodef
  have hbij : SupercriticalConformalCovariance.IsConformalBijection f V Wo :=
    ⟨hd, hi.bijOn_image⟩
  have hWo : Wo ≤ hWin := by
    rintro _ ⟨z, hz, rfl⟩
    exact hH hz
  set P : Test V → HTest := fun φ =>
    asTest hWin (SupercriticalConformalCovariance.confPushTest hbij φ) with hPdef
  have hval : ∀ φ y, P φ y = SupercriticalConformalCovariance.confPushTest hbij φ y :=
    fun φ y => N4_7.asTest_apply hWo _ y
  have hinv : ∀ z ∈ points V, Function.invFunOn f (points V) (f z) = z :=
    fun z hz => hi.leftInvOn_invFunOn hz
  have hderiv : ∀ z ∈ points V,
      deriv (Function.invFunOn f (points V)) (f z) = (deriv f z)⁻¹ := by
    intro z hz
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hd hi hinv ⟨z, hz, rfl⟩
    rw [hinv z hz] at h
    exact h.deriv
  have hP2 : ∀ φ : Test V, ∀ z ∈ points V, P φ (f z) * ‖deriv f z‖ ^ 2 = φ z := by
    intro φ z hz
    rw [hval]
    change (Wo : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn f (points V)) y‖ ^ 2 *
      φ (Function.invFunOn f (points V) y)) (f z) * _ = _
    rw [indicator_of_mem (show f z ∈ (Wo : Set ℂ) from ⟨z, hz, rfl⟩), hderiv z hz, hinv z hz,
      norm_inv]
    have hn : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 (hd0 z hz)
    field_simp
  have hP1 : ∀ φ : Test V, tsupport (P φ : ℂ → ℝ) ⊆ f '' points V := by
    intro φ
    have he : (P φ : ℂ → ℝ) = SupercriticalConformalCovariance.confPushTest hbij φ :=
      funext (hval φ)
    rw [he]
    exact (SupercriticalConformalCovariance.confPushTest hbij φ).tsupport_subset
  have hspec : ∀ h : HField, PullAdd f g h (pullAdd V f g h) := by
    intro h
    refine Classical.epsilon_spec (p := PullAdd f g h)
      ⟨SupercriticalConformalCovariance.ZBConformal.distPullback hbij (restrictField Wo h) +
        Distribution.ofFun V g volume ⊤, fun φ => ⟨P φ, hP1 φ, hP2 φ, ?_⟩⟩
    show SupercriticalConformalCovariance.ZBConformal.distPullback hbij (restrictField Wo h) φ +
      Distribution.ofFun V g volume ⊤ φ = _
    rw [SupercriticalConformalCovariance.ZBConformal.distPullback_apply,
      N4_7.restrictField_apply hWo,
      Distribution.ofFun_apply (hg.locallyIntegrableOn V.isOpen.measurableSet)]
    congr 1
    congr 1
    funext z
    rw [smul_eq_mul, mul_comm]
  refine ⟨P, hP1, fun h φ => ?_, fun u φ => ?_, hP2⟩
  swap
  · have e : (fun y => u y * P φ y) =
        fun y => u y * SupercriticalConformalCovariance.confPushTest hbij φ y :=
      funext fun y => by rw [hval]
    rw [e]
    exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hbij φ u
  obtain ⟨ψ, hψs, hψ, hkφ⟩ := hspec h φ
  have hψe : ψ = P φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 z hz))
      exact mul_right_cancel₀ hn ((hψ z hz).trans (hP2 φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hψs h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hy (hP1 φ h'))]
  rw [hkφ, hψe]

theorem measurable_pullAdd (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hH : MapsTo f (points V) IGBlueprint.H) (hd0 : ∀ z ∈ points V, deriv f z ≠ 0)
    (hg : ContinuousOn g (points V)) : Measurable (pullAdd V f g : HField → Fld V) := by
  obtain ⟨P, -, hP, -⟩ := pullAdd_eq hd hi hH hd0 hg
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [hP]
  exact (N25_2.measurable_eval (P φ)).add_const _

end Pull

/-! ### Valid launches -/

theorem inside_le_hWin {A : Cap} (hA : A.valid) : A.inside ≤ hWin := by
  obtain ⟨-, -, -, -, -, ⟨z, hz, hU⟩, -⟩ := hA
  intro w hw
  have hmem : pt w ∈ onSphere A.inside := ⟨w, hw, rfl⟩
  rw [hU] at hmem
  obtain ⟨⟨y, hy, hyw⟩, -⟩ := connectedComponentIn_subset _ _ hmem
  have : y = w := OnePoint.coe_injective hyw
  subst this
  exact hy

theorem points_subset_of_onSphere {U V : Window} (h : onSphere U ⊆ onSphere V) :
    points U ⊆ points V := by
  intro z hz
  obtain ⟨y, hy, hyz⟩ := h ⟨z, hz, rfl⟩
  have : y = z := OnePoint.coe_injective hyz
  subst this
  exact hy

theorem middle_subset_outer {N : Nest} (hN : N.valid) :
    points N.middle.inside ⊆ points N.outer.inside :=
  points_subset_of_onSphere hN.2.2.2.2.2.2.1

theorem inner_subset_outer {N : Nest} (hN : N.valid) :
    points N.inner.inside ⊆ points N.outer.inside :=
  (points_subset_of_onSphere hN.2.2.2.1.2.2.1).trans (middle_subset_outer hN)

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

/-- In the outer cap, the embedding is `pt ∘ localCoord`. -/
theorem embed_pt {N : Nest} {A : Launch} (hA : A.valid N) {z : ℂ}
    (hz : z ∈ points N.outer.inside) :
    A.embed (pt z) = pt (localCoord A.embed z) ∧ localCoord A.embed z ∈ IGBlueprint.H := by
  obtain ⟨-, -, -, -, hmaps, -⟩ := id hA
  obtain ⟨w, hw, hwe⟩ := hmaps ⟨z, hz, rfl⟩
  refine ⟨?_, ?_⟩
  · show A.embed (pt z) = pt (value (A.embed (pt z)))
    rw [← hwe]
    rfl
  · show value (A.embed (pt z)) ∈ IGBlueprint.H
    rw [← hwe]
    exact hw

theorem injOn_localCoord {N : Nest} {A : Launch} (hA : A.valid N) :
    InjOn (localCoord A.embed) (points N.outer.inside) := by
  intro z₁ h₁ z₂ h₂ he
  have hinj := hA.2.2.2.1
  have e1 := (embed_pt hA h₁).1
  have e2 := (embed_pt hA h₂).1
  have hc : A.embed (pt z₁) = A.embed (pt z₂) := by rw [e1, e2, he]
  exact OnePoint.coe_injective (hinj (subset_closure ⟨z₁, h₁, rfl⟩)
    (subset_closure ⟨z₂, h₂, rfl⟩) hc)

/-- **The middle field of a valid launch is measurable.** -/
theorem measurable_localField {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N) (q : ℝ) :
    Measurable (A.localField N q) := by
  have hsub := middle_subset_outer hN
  obtain ⟨-, -, -, -, -, -, hd, ⟨hac, harg⟩, -⟩ := id hA
  refine measurable_pullAdd (hd.mono hsub) ((injOn_localCoord hA).mono hsub)
    (fun z hz => (embed_pt hA (hsub hz)).2) (fun z hz => (harg z (hsub hz)).1) ?_
  exact (continuousOn_const.mul (hac.mono hsub))

/-! ### Traces of curves -/

theorem range_subset_of_matchCost {f g : RawCurve} (h : matchCost f g = 0) :
    range f ⊆ range g := by
  rintro _ ⟨u, rfl⟩
  have hc : IsClosed (range g) := (isCompact_range g.continuous).isClosed
  refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨e, he⟩ := exists_mc_lt (show matchCost f g < ε by rw [h]; exact hε)
  exact ⟨g (e u), ⟨_, rfl⟩,
    (dist_le_sdist _ _).trans_lt ((le_mc f g e u).trans_lt he)⟩

theorem trace_eq_range (c : Curve) : c.trace = range c.rep := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, N17_2Chart.run_coe c u⟩

theorem trace_ofRaw (p : RawCurve) : (Curve.ofRaw p).trace = range p := by
  have hq : Curve.ofRaw (Curve.ofRaw p).rep = Curve.ofRaw p := N17_2Chart.ofRaw_rep _
  have h0 : matchCost (Curve.ofRaw p).rep p = 0 :=
    matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact hq)
  rw [trace_eq_range]
  exact Subset.antisymm (range_subset_of_matchCost h0)
    (range_subset_of_matchCost (by rw [matchCost_comm]; exact h0))

theorem firstTime_bdd (c : Curve) (A : Set Sph) :
    BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ A}) :=
  ⟨0, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1⟩

theorem firstTime_mem (c : Curve) (A : Set Sph) : c.firstTime A ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le (firstTime_bdd c A) (mem_insert 1 _)⟩
  rintro x (rfl | hx)
  · exact zero_le_one
  · exact hx.1.1

theorem firstTime_le {c : Curve} {A : Set Sph} {t : ℝ} (ht : t ∈ unitInterval)
    (hA : c.run t ∈ A) : c.firstTime A ≤ t :=
  csInf_le (firstTime_bdd c A) (mem_insert_of_mem 1 ⟨ht, hA⟩)

theorem trace_through_subset (c : Curve) (A : Set Sph) :
    (c.through A).trace ⊆ c.run '' Icc 0 (c.firstTime A) := by
  obtain ⟨hT0, hT1⟩ := firstTime_mem c A
  rw [N37_3.through_eq, trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  have hu0 : (0 : ℝ) ≤ c.firstTime A * u := mul_nonneg hT0 u.2.1
  have hu1 : c.firstTime A * u ≤ c.firstTime A := mul_le_of_le_one_right hT0 u.2.2
  refine ⟨c.firstTime A * u, ⟨hu0, hu1⟩, ?_⟩
  show c.run (c.firstTime A * u) = c.rep (projIcc 0 1 zero_le_one (c.firstTime A * u))
  rw [N17_2Window.run_eq]

/-- **A path in the closed half-plane stays in `F` until `E`**, when `F` is closed, contains
the start, and is relatively a neighborhood in the closed half-plane of its points off `E`. -/
theorem run_mem_of_local {F E : Set Sph} (hFc : IsClosed F)
    (hloc : ∀ p ∈ F, p ∉ E → ∃ V : Set Sph, IsOpen V ∧ p ∈ V ∧ V ∩ closure half ⊆ F)
    {c : Curve} (h0F : c.run 0 ∈ F) (hc : c.trace ⊆ closure half) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ c.firstTime E) : c.run t ∈ F := by
  set T := c.firstTime E with hT
  obtain ⟨hT0, hT1⟩ := firstTime_mem c E
  set W := ⋃₀ {V : Set Sph | IsOpen V ∧ V ∩ closure half ⊆ F} with hW
  have hWo : IsOpen W := isOpen_sUnion fun V hV => hV.1
  have hWF : W ∩ closure half ⊆ F := by
    rintro y ⟨⟨V, hV, hyV⟩, hyh⟩
    exact hV.2 ⟨hyV, hyh⟩
  have hrun : ∀ s ∈ Icc (0 : ℝ) 1, c.run s ∈ closure half := fun s hs => hc ⟨s, hs, rfl⟩
  have hnE : ∀ s ∈ Ico (0 : ℝ) T, c.run s ∉ E := fun s hs hsE =>
    absurd (firstTime_le ⟨hs.1, hs.2.le.trans hT1⟩ hsE) (not_le.2 hs.2)
  set S := c.run '' Ico 0 T with hS
  have hSpre : IsPreconnected S :=
    isPreconnected_Ico.image _ (N17_2Window.continuous_run c).continuousOn
  have hSh : S ⊆ closure half := by
    rintro _ ⟨s, hs, rfl⟩
    exact hrun s ⟨hs.1, hs.2.le.trans hT1⟩
  have hSWF : S ⊆ W ∪ Fᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases hsF : c.run s ∈ F
    · obtain ⟨V, hVo, hsV, hVF⟩ := hloc _ hsF (hnE s hs)
      exact Or.inl ⟨V, ⟨hVo, hVF⟩, hsV⟩
    · exact Or.inr hsF
  have hdisj : S ∩ (W ∩ Fᶜ) = ∅ := by
    ext y
    exact ⟨fun ⟨hyS, hyW, hyF⟩ => hyF (hWF ⟨hyW, hSh hyS⟩), fun h => h.elim⟩
  rcases eq_or_lt_of_le hT0 with hT00 | hTpos
  · have : t = 0 := le_antisymm (ht.trans hT00.symm.le) ht0
    rw [this]
    exact h0F
  have hSF : S ⊆ F := by
    rcases (isPreconnected_iff_subset_of_disjoint.1 hSpre) W Fᶜ hWo hFc.isOpen_compl
      hSWF hdisj with hSW | hSF'
    · exact fun y hy => hWF ⟨hSW hy, hSh hy⟩
    · exact absurd h0F (hSF' ⟨0, ⟨le_rfl, hTpos⟩, rfl⟩)
  rcases eq_or_lt_of_le ht with htT | htT
  · have hcl : T ∈ closure (Ico (0 : ℝ) T) := by
      rw [closure_Ico hTpos.ne]
      exact ⟨hT0, le_rfl⟩
    have := image_closure_subset_closure_image (N17_2Window.continuous_run c) ⟨T, hcl, rfl⟩
    rw [htT]
    exact (hFc.closure_subset_iff.2 hSF) this
  · exact hSF ⟨t, ⟨ht0, htT⟩, rfl⟩

theorem through_trace_subset_of_local {F E : Set Sph} (hFc : IsClosed F)
    (hloc : ∀ p ∈ F, p ∉ E → ∃ V : Set Sph, IsOpen V ∧ p ∈ V ∧ V ∩ closure half ⊆ F)
    {c : Curve} (h0F : c.run 0 ∈ F) (hc : c.trace ⊆ closure half) :
    (c.through E).trace ⊆ F := by
  refine (trace_through_subset c _).trans ?_
  rintro _ ⟨t, ⟨ht0, htT⟩, rfl⟩
  exact run_mem_of_local hFc hloc h0F hc ht0 htT

/-! ### The IG I path (node 2.3) -/

theorem coupled_spec {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    IsCoupledLaw k w (coupled k w) :=
  Classical.epsilon_spec (n2_3.1 k hk w hw).1.exists

theorem pt_mem_closure_half {z : ℂ} (h : 0 ≤ z.im) : pt z ∈ closure half := by
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  have hz : z ∈ closure QuantumZipper.H := by
    rw [show closure QuantumZipper.H = QuantumZipper.Hbar from Complex.closure_setOfPred_lt_im 0]
    exact h
  rw [hind.closure_eq_preimage_closure_image] at hz
  exact hz

open PathMeasurable in
/-- Stages whose path is the measurable path, starts at `0` and stays in the closed half-plane. -/
def Good2 : Set (Stage × HField) :=
  {a | a.1 ∈ good ∧ (Curve.ofRaw (raw a.1)).start = pt 0 ∧
    (Curve.ofRaw (raw a.1)).trace ⊆ closure half}

open PathMeasurable in
theorem measurableSet_Good2 : MeasurableSet Good2 := by
  have hm : Measurable fun a : Stage × HField => Curve.ofRaw (raw a.1) :=
    measurable_path'.comp measurable_fst
  refine (measurableSet_good.preimage measurable_fst).inter
    ((hm (N4_3Start.measurableSet_start (pt 0))).inter ?_)
  exact hm (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet

theorem im_nonneg {a : Stage} (h : a.generated) (t : ℝ≥0) : 0 ≤ (a.η t).im := by
  by_cases ht : (t : ℝ≥0∞) ≤ a.life
  · exact h.2.1 t ht
  · push_neg at ht
    rw [h.2.2.1 t ht.le]
    exact h.2.1 _ ENNReal.coe_toNNReal_le_self

open PathMeasurable in
theorem good2_of_generated {a : Stage} (h : a.generated) (g : HField) : (a, g) ∈ Good2 := by
  have hg := good_of_generated h
  refine ⟨hg, ?_, ?_⟩
  · rw [← path_eq_raw hg, N4_3Start.path_start h]
    rfl
  · rw [trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    rw [raw_apply, if_pos hg]
    unfold Stage.fromTime
    split_ifs with hu
    · exact pt_mem_closure_half (im_nonneg h _)
    · unfold Stage.endPoint
      split_ifs with hl
      · exact N17_2Chart.pole_mem
      · exact pt_mem_closure_half (im_nonneg h _)

theorem ae_good2 {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂coupled k w, a ∈ Good2 := by
  obtain ⟨e, X, h, ⟨-, -, hae⟩, hXh, hlaw⟩ := coupled_spec hk hw
  rw [← hlaw]
  refine (ae_map_iff hXh measurableSet_Good2).2 ?_
  filter_upwards [hae] with ω hω
  exact good2_of_generated hω.2 (h ω)

open PathMeasurable in
theorem aemeasurable_pathPair {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    AEMeasurable (fun a : Stage × HField => (a.1.path, a.2)) (coupled k w) := by
  refine ⟨fun a => (Curve.ofRaw (raw a.1), a.2),
    (measurable_path'.comp measurable_fst).prodMk measurable_snd, ?_⟩
  filter_upwards [ae_good2 hk hw] with a ha
  rw [path_eq_raw ha.1]

/-- **The IG I path starts at `0` and stays in the closed half-plane.** -/
theorem ae_paired_geom {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ x ∂paired k w, x.1.start = pt 0 ∧ x.1.trace ⊆ closure half := by
  have hS : MeasurableSet {x : Curve × HField | x.1.start = pt 0 ∧ x.1.trace ⊆ closure half} :=
    ((N4_3Start.measurableSet_start (pt 0)).preimage measurable_fst).inter
      ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_fst)
  unfold paired
  refine (ae_map_iff (aemeasurable_pathPair hk hw) hS).2 ?_
  filter_upwards [ae_good2 hk hw] with a ha
  show a.1.path.start = pt 0 ∧ a.1.path.trace ⊆ closure half
  rw [PathMeasurable.path_eq_raw ha.1]
  exact ha.2

end IGBlueprint.Lib.N4_1
