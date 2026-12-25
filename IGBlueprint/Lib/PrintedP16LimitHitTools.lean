import IGBlueprint.Lib.PrintedP16LimitField
import IGBlueprint.Lib.PrintedP16CutOffMean
import IGBlueprint.Lib.N30_2Around
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N27_4_ShiftLaw
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N21_3Ray
import LQGMetric.Field.StandardBorelRange
import LQGMetric.Field.MarkovWeyl3
import LQGMetric.Field.MarkovHarm
import LQGMetric.Field.HarmLocA

/-!
# Countably many test functions, weak harmonicity, and the plane mean of a stopped path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper QuantumZipper.K3
open InteractingSLE InteractingSLE.LocalSets LQGMetric
open scoped NNReal ENNReal Real Classical Distributions

namespace IGBlueprint.PrintedIV.Limit

open IGBlueprint.Lib.N22_1 (liftRay)

/-! ## Test functions -/

theorem exists_countable_tests_window (V : Window) :
    ∃ (I : Type) (_ : Countable I) (L : I → Set ℂ) (ψ : I → Test V),
      (∀ i, tsupport (ψ i) ⊆ L i) ∧
        ∀ W : Set ℂ, IsOpen W → W ⊆ points V → ∀ c c' : Fld V,
          (∀ i, L i ⊆ W → c (ψ i) = c' (ψ i)) → ∀ φ : Test V, tsupport φ ⊆ W → c φ = c' φ := by
  set ctr : ℚ × ℚ × ℚ → ℂ := fun b => ⟨(b.1 : ℝ), (b.2.1 : ℝ)⟩ with hctr
  set B : Finset (ℚ × ℚ × ℚ) → Set ℂ := fun s => ⋃ b ∈ s, Metric.closedBall (ctr b) (b.2.2 : ℝ) with hB
  have hBc : ∀ s, IsCompact (B s) := fun s => s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  set K : Finset (ℚ × ℚ × ℚ) → TopologicalSpace.Compacts ℂ := fun s => ⟨B s, hBc s⟩ with hK
  have hd : ∀ s, ∃ d : ℕ → 𝓓^{⊤}_{K s}(ℂ, ℝ), DenseRange d := fun s => TopologicalSpace.exists_dense_seq _
  choose d hd using hd
  refine ⟨{s : Finset (ℚ × ℚ × ℚ) // B s ⊆ points V} × ℕ, inferInstance, fun j => B j.1.1,
    fun j => TestFunction.ofSupportedIn (K := K j.1.1) j.1.2 (d j.1.1 j.2),
    fun j => (d j.1.1 j.2).tsupport_subset, ?_⟩
  intro W hW hWV c c' hcc φ hφW
  have hball : ∀ z ∈ W, ∃ b : ℚ × ℚ × ℚ, z ∈ Metric.ball (ctr b) (b.2.2 : ℝ) ∧
      Metric.closedBall (ctr b) (b.2.2 : ℝ) ⊆ W := by
    intro z hz
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hW z hz
    obtain ⟨q1, h1, h1'⟩ := exists_rat_btwn (show z.re - δ / 8 < z.re + δ / 8 by linarith)
    obtain ⟨q2, h2, h2'⟩ := exists_rat_btwn (show z.im - δ / 8 < z.im + δ / 8 by linarith)
    obtain ⟨r, h3, h3'⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
    have hdist : dist z (ctr (q1, q2, r)) < δ / 4 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have e1 : |(z - ctr (q1, q2, r)).re| < δ / 8 := by
        rw [Complex.sub_re, abs_sub_lt_iff]
        constructor <;> simp only [hctr] <;> linarith
      have e2 : |(z - ctr (q1, q2, r)).im| < δ / 8 := by
        rw [Complex.sub_im, abs_sub_lt_iff]
        constructor <;> simp only [hctr] <;> linarith
      linarith
    refine ⟨(q1, q2, r), Metric.mem_ball.2 (hdist.trans h3), fun w hw => hsub (Metric.mem_ball.2 ?_)⟩
    have h4 := dist_triangle w (ctr (q1, q2, r)) z
    rw [Metric.mem_closedBall] at hw
    rw [dist_comm] at hdist
    linarith
  set T : Set (ℚ × ℚ × ℚ) := {b | Metric.closedBall (ctr b) (b.2.2 : ℝ) ⊆ W} with hT
  obtain ⟨t, ht⟩ := φ.hasCompactSupport.isCompact.elim_finite_subcover
    (fun b : T => Metric.ball (ctr b.1) (b.1.2.2 : ℝ)) (fun _ => Metric.isOpen_ball) (fun z hz => by
      obtain ⟨b, h1, h2⟩ := hball z (hφW hz)
      exact mem_iUnion.2 ⟨⟨b, h2⟩, h1⟩)
  set s : Finset (ℚ × ℚ × ℚ) := t.image Subtype.val with hs
  have hφs : tsupport φ ⊆ B s := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion₂.2 ⟨b.1, Finset.mem_image_of_mem _ hb, Metric.ball_subset_closedBall hzb⟩
  have hsW : B s ⊆ W := by
    refine iUnion₂_subset fun b hb => ?_
    obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 hb
    exact b'.2
  have hsV : B s ⊆ points V := hsW.trans hWV
  set Φ : 𝓓^{⊤}_{K s}(ℂ, ℝ) →L[ℝ] Test V :=
    TestFunction.ofSupportedInCLM ℝ (show (K s : Set ℂ) ⊆ V from hsV) with hΦ
  set f : 𝓓^{⊤}_{K s}(ℂ, ℝ) :=
    ⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφs h)⟩ with hfdef
  have hfφ : Φ f = φ := by
    ext x
    rfl
  have heq : (fun u => c (Φ u)) = fun u => c' (Φ u) := by
    refine (hd s).equalizer (c.continuous.comp Φ.continuous) (c'.continuous.comp Φ.continuous)
      (funext fun n => ?_)
    exact hcc (⟨s, hsV⟩, n) hsW
  have := congrFun heq f
  simpa only [hfφ] using this

/-- `−Δ/(2π)` on the test functions of a window. -/
def cmL (V : Window) : Test V →L[ℝ] Test V :=
  (-(2 * Real.pi)⁻¹) •
    ((TestFunction.lineDerivCLM ℝ (1 : ℂ) : Test V →L[ℝ] Test V).comp
        (TestFunction.lineDerivCLM ℝ (1 : ℂ) : Test V →L[ℝ] Test V) +
      (TestFunction.lineDerivCLM ℝ Complex.I : Test V →L[ℝ] Test V).comp
        (TestFunction.lineDerivCLM ℝ Complex.I : Test V →L[ℝ] Test V))

theorem cmL_apply (V : Window) (φ : Test V) (x : ℂ) :
    cmL V φ x = -(2 * Real.pi)⁻¹ * Laplacian.laplacian (⇑φ) x := by
  have key : ∀ (v : ℂ) (ψ : Test V),
      (⇑(TestFunction.lineDerivCLM ℝ v ψ : Test V) : ℂ → ℝ) = fun y => fderiv ℝ ψ y v := by
    intro v ψ
    funext y
    rw [TestFunction.lineDerivCLM_apply_of_le le_top]
    exact ((ψ.contDiff.differentiable (by simp)) y).lineDeriv_eq_fderiv
  have two : ∀ v : ℂ,
      (TestFunction.lineDerivCLM ℝ v (TestFunction.lineDerivCLM ℝ v φ : Test V) : Test V) x =
        iteratedFDeriv ℝ 2 (⇑φ) x ![v, v] := by
    intro v
    have hd : Differentiable ℝ (fderiv ℝ (⇑φ)) :=
      (φ.contDiff.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiable
        one_ne_zero
    rw [congrFun (key v _) x, key v φ, iteratedFDeriv_two_apply,
      fderiv_clm_apply (hd x) (differentiableAt_const v)]
    simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  show -(2 * Real.pi)⁻¹ *
    ((TestFunction.lineDerivCLM ℝ (1 : ℂ) (TestFunction.lineDerivCLM ℝ (1 : ℂ) φ : Test V) : Test V) x +
      (TestFunction.lineDerivCLM ℝ Complex.I
        (TestFunction.lineDerivCLM ℝ Complex.I φ : Test V) : Test V) x) = _
  rw [two, two]

theorem tsupport_cmL (V : Window) (φ : Test V) : tsupport (cmL V φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => by_contra fun h => hx ?_) (isClosed_tsupport _)
  rw [cmL_apply, laplacian_eq_zero_of_notMem_tsupport h, mul_zero]

theorem harm_rep (V : Window) (S : Fld V) (W : Set ℂ) (hW : IsOpen W) (hWV : W ⊆ points V)
    (h : ∀ φ : Test V, tsupport φ ⊆ W → S (cmL V φ) = 0) :
    ∃ g : ℂ → ℝ, Harmonic W g ∧ Represents S W g := by
  let U : Window := ⟨W, hW⟩
  have hU : U ≤ V := hWV
  let inc : Test U →L[ℝ] Test V := TestFunction.monoCLM ℝ
  have hinc : ∀ φ : Test U, (inc φ : ℂ → ℝ) = φ := by
    intro φ
    unfold inc
    rw [TestFunction.monoCLM_apply, ite_eq_left ⟨le_rfl, hU⟩]
  let T : Fld U := S.comp inc
  have hweak : ∀ f : MarkovZB.zsSub (U : Set ℂ), T (MarkovHarm.cmTestOn f) = 0 := by
    intro f
    let fV : Test V := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hWV⟩
    have he : inc (MarkovHarm.cmTestOn f) = cmL V fV := by
      apply TestFunction.ext
      intro x
      rw [show inc (MarkovHarm.cmTestOn f) x = MarkovHarm.cmTestOn f x from congrFun (hinc _) x,
        cmL_apply]
      change cmTest (MarkovZB.zsTest f.2) x = _
      rw [cmTest_apply]
      rfl
    change S (inc (MarkovHarm.cmTestOn f)) = 0
    rw [he]
    exact h fV f.2.2.2
  obtain ⟨g, hg, hrep⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero T hweak
  refine ⟨g, hg, fun φ hφ => ?_⟩
  let φU : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have he : inc φU = φ := TestFunction.ext fun x => congrFun (hinc φU) x
  have hh := hrep φU
  change S (inc φU) = ∫ x, g x * φ x at hh
  rwa [he] at hh

theorem rep_unique {V : Window} {W : Set ℂ} (hW : IsOpen W) (hWV : W ⊆ points V) (S : Fld V)
    {g g' : ℂ → ℝ} (hg : ContinuousOn g W) (hg' : ContinuousOn g' W)
    (h : Represents S W g) (h' : Represents S W g') : EqOn g g' W := by
  have h0 : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ W → g x - g' x = 0 := by
    refine hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hg.sub hg').locallyIntegrableOn hW.measurableSet) fun f hf hfc hfs => ?_
    let φ : Test V := ⟨f, hf, hfc, hfs.trans hWV⟩
    have hi : ∀ k : ℂ → ℝ, ContinuousOn k W → Integrable (fun x => k x * f x) := by
      intro k hk
      refine Continuous.integrable_of_hasCompactSupport ?_ hfc.mul_left
      exact (hk.mul hf.continuous.continuousOn).continuous_of_tsupport_subset hW
        ((tsupport_mul_subset_right).trans hfs)
    have e : (fun x => f x • (g x - g' x)) = fun x => g x * f x - g' x * f x :=
      funext fun x => by rw [smul_eq_mul]; ring
    rw [e, integral_sub (hi g hg) (hi g' hg'), ← show S φ = ∫ x, g x * f x from h φ hfs,
      ← show S φ = ∫ x, g' x * f x from h' φ hfs, sub_self]
  refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℂ)) ?_ hW hg hg'
  rw [Filter.EventuallyEq, ae_restrict_iff' hW.measurableSet]
  filter_upwards [h0] with x hx hxW
  exact sub_eq_zero.1 (hx hxW)

/-! ## The plane mean of a stopped path -/

theorem notMem_exterior (e : PlaneRay) (s : ℝ) (hK : IsClosed (e.trace s)) {u : ℂ}
    (hu : u ∉ e.trace s) (hb : Bornology.IsBounded (connectedComponentIn (e.trace s)ᶜ u)) :
    u ∉ e.exterior s := by
  intro hx
  set C := connectedComponentIn (e.trace s)ᶜ u with hC
  have hx' : pt u ∈ connectedComponentIn (pt '' e.trace s)ᶜ pole := hx
  have hCo : IsOpen C := hK.isOpen_compl.connectedComponentIn
  have h1 : IsOpen (((↑) : ℂ → OnePoint ℂ) '' C) := OnePoint.isOpen_image_coe.2 hCo
  have h2 : IsOpen (((↑) : ℂ → OnePoint ℂ) '' closure C)ᶜ :=
    (hb.isCompact_closure.image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hpole : pole ∈ (pt '' e.trace s)ᶜ := fun ⟨y, _, hy⟩ => OnePoint.coe_ne_infty y hy
  have hsub : connectedComponentIn (pt '' e.trace s)ᶜ pole ⊆
      (((↑) : ℂ → OnePoint ℂ) '' C) ∪ (((↑) : ℂ → OnePoint ℂ) '' closure C)ᶜ := by
    intro v hv
    by_cases h : v ∈ ((↑) : ℂ → OnePoint ℂ) '' closure C
    · obtain ⟨y, hy, rfl⟩ := h
      have hyK : y ∈ (e.trace s)ᶜ := fun hyK => connectedComponentIn_subset _ _ hv ⟨y, hyK, rfl⟩
      obtain ⟨t, ht1, ht2⟩ := mem_closure_iff.1 hy _ hK.isOpen_compl.connectedComponentIn
        (mem_connectedComponentIn hyK)
      have e1 : connectedComponentIn (e.trace s)ᶜ y = C :=
        (connectedComponentIn_eq ht1).trans (connectedComponentIn_eq ht2).symm
      exact Or.inl ⟨y, e1 ▸ mem_connectedComponentIn hyK, rfl⟩
    · exact Or.inr h
  obtain ⟨v, -, hv1, hv2⟩ := isPreconnected_connectedComponentIn _ _ h1 h2 hsub
    ⟨pt u, hx', u, mem_connectedComponentIn hu, rfl⟩
    ⟨pole, mem_connectedComponentIn hpole, fun ⟨y, _, hy⟩ => OnePoint.coe_ne_infty y hy⟩
  exact hv2 (image_mono subset_closure hv1)

theorem exterior_nonempty (e : PlaneRay) (h0 : Tendsto e.η atBot (𝓝 0)) {u : ℂ}
    (hu : u ≠ 0) : ∃ t, u ∈ e.exterior t := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨T, hT⟩ := eventually_atBot.1 (h0.eventually (Metric.ball_mem_nhds 0 (half_pos hu')))
  refine ⟨T, ?_⟩
  have htr : e.trace T ⊆ Metric.ball 0 (‖u‖ / 2) :=
    insert_subset (Metric.mem_ball_self (half_pos hu')) (image_subset_iff.2 fun t ht => hT t ht)
  set R : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' ((fun r : ℝ => r • u) '' Ici 1) with hR
  have hRc : IsPreconnected R :=
    (isPreconnected_Ici.image _ (by fun_prop : Continuous fun r : ℝ => r • u).continuousOn).image _
      OnePoint.continuous_coe.continuousOn
  have hlim : Tendsto (fun r : ℝ => ((r • u : ℂ) : OnePoint ℂ)) atTop (𝓝 OnePoint.infty) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_smul, Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.atTop_mul_const hu'
  have hcl : OnePoint.infty ∈ closure R :=
    mem_closure_of_tendsto hlim ((eventually_ge_atTop 1).mono fun r hr => ⟨r • u, ⟨r, hr, rfl⟩, rfl⟩)
  have hA : IsPreconnected (insert OnePoint.infty R) :=
    hRc.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  have hsub : insert OnePoint.infty R ⊆ (pt '' e.trace T)ᶜ := by
    refine insert_subset (fun ⟨y, _, hy⟩ => OnePoint.coe_ne_infty y hy) ?_
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩ ⟨y, hy, he⟩
    have hy' : y = r • u := OnePoint.coe_injective he
    have h1 := htr hy
    rw [hy', mem_ball_zero_iff, norm_smul, Real.norm_eq_abs] at h1
    have h2 : 1 ≤ |r| := le_trans hr (le_abs_self r)
    nlinarith [mul_le_mul_of_nonneg_right h2 hu'.le]
  have := hA.subset_connectedComponentIn (mem_insert _ _) hsub
  exact this (mem_insert_of_mem _ ⟨u, ⟨1, le_refl (1 : ℝ), one_smul _ _⟩, rfl⟩)

theorem mean_stop (e : PlaneRay) (p : Seed) (s : ℝ) {u : ℂ} (hu : u ∉ e.exterior s)
    (hne : ∃ t, u ∈ e.exterior t) : (e.absolute s).mean p s u = e.mean p s u := by
  have hu' : u ∉ (e.absolute s).exterior s := by
    rw [IGBlueprint.Lib.N22_1.exterior_absolute, min_self]; exact hu
  have hset := IGBlueprint.Lib.N22_1.exterior_times_absolute (e := e) (T := s) (s := s) le_rfl hu
  have hloss : (e.absolute s).loss u = e.loss u := congrArg sSup hset
  have hle : e.loss u ≤ s := by
    refine csSup_le hne fun t ht => ?_
    by_contra h
    refine hu ?_
    exact IGBlueprint.Lib.N21_3.unboundedComp_anti
      (IGBlueprint.Lib.N21_3.trace_mono e (le_of_lt (not_le.1 h))) ht
  unfold PlaneRay.mean
  rw [ite_eq_right hu', ite_eq_right hu, hloss]
  unfold limUnder
  congr 1
  refine Filter.map_congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [IGBlueprint.Lib.N22_1.extMean_absolute (le_of_lt (lt_of_lt_of_le ht hle))]

theorem mean_indep (e : PlaneRay) (p : Seed) {s s' : ℝ} {u : ℂ} (h : u ∉ e.exterior s)
    (h' : u ∉ e.exterior s') : e.mean p s u = e.mean p s' u := by
  unfold PlaneRay.mean
  rw [ite_eq_right h, ite_eq_right h']

end IGBlueprint.PrintedIV.Limit
