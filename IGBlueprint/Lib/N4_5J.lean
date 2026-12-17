import IGBlueprint.Lib.N4_5I
import InteractingSLE.GFF.PushforwardLaw
import LQGMetric.Papers.GM.S2.SpatialIndepZB

/-!
# Node 4.5, (C2): the pocket fields from the field off the trace

Second conjunct of node 4.5 (IG.tex 1755-1804). This file proves the deterministic end of the
printed route: the conformal transport into a pocket (piece 3, covariance part) and the
independence across pockets from the direct-sum Green covariance (piece 6).

* `pchart f a`: a conformal map `f` of `H` with lift `a` as one of Leo's charts;
  `pullAdd_eq_pchart`: the frozen `pullAdd` through `f` is Leo's `chartTransport`.
* `pocket_facts`: the chart of a pocket of a chord is conformal on `H`, with image the pocket
  domain, and its lift is continuous.
* `offProc U m`: the field minus the mean `m`, tested against tests of the open set `U`.
* `zbgff_pocket`: if `offProc U m` is a zero-boundary GFF on `U = H \ trace`, the pocket field
  minus the transported mean `pmean` is a zero-boundary GFF on `H`.
* `indep_pockets`: the pocket fields of distinct pockets are independent.
* **`pocketFields_of`**, **`C2_of`**: (C2) follows from `FieldOff`: the conditional law of the field
  given the chord is, off the trace, a zero-boundary GFF around a mean whose pocket transports are
  the bounded harmonic extensions of the pocket heights.
* `changes_finite`: the jump set of a pocket is finite; with Leo's uniqueness of bounded harmonic
  extensions, `pocketMean_of_point` reads the pocket mean pointwise, and **`C2_at`** gives (C2)
  from `FieldAt`, the pointwise form of `FieldOff`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE (Chart)
open LQGMetric (IsZBGFFProcess)

namespace IGBlueprint.Lib.N4_5J

/-! ### A conformal map of `H` as a chart -/

/-- Leo's chart of a map `f` of `H` with lift `a`: inverse `f`, forward the inverse of `f` on `H`,
lift `a` read through the forward map. -/
def pchart (f : ℂ → ℂ) (a : ℂ → ℝ) : Chart :=
  (Function.invFunOn f QuantumZipper.H, f, a ∘ Function.invFunOn f QuantumZipper.H)

variable {f : ℂ → ℂ} {a : ℂ → ℝ}

theorem isConformal_pchart (hd : DifferentiableOn ℂ f QuantumZipper.H)
    (hm : MapsTo f QuantumZipper.H QuantumZipper.H) (hi : InjOn f QuantumZipper.H) :
    (pchart f a).IsConformal :=
  ⟨hd, hm, fun _ hw => hi.leftInvOn_invFunOn hw⟩

theorem lift_pchart (hi : InjOn f QuantumZipper.H) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    (pchart f a).2.2 ((pchart f a).2.1 w) = a w := by
  show a (Function.invFunOn f QuantumZipper.H (f w)) = a w
  rw [hi.leftInvOn_invFunOn hw]

theorem integral_lift (hi : InjOn f QuantumZipper.H) (φ : HTest) :
    ∫ w, (pchart f a).2.2 ((pchart f a).2.1 w) * φ w = ∫ w, a w * φ w := by
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ QuantumZipper.H
  · simp only
    rw [lift_pchart hi hw]
  · have h0 : φ w = 0 := φ.zero_on_compl hw
    simp only [h0, mul_zero]

theorem locInt_lift (hi : InjOn f QuantumZipper.H) (ha : ContinuousOn a QuantumZipper.H) :
    LocallyIntegrableOn (fun w => (pchart f a).2.2 ((pchart f a).2.1 w)) QuantumZipper.H :=
  Chart.locallyIntegrableOn_of_continuousOn (ha.congr fun _ hw => lift_pchart hi hw)

theorem deriv_mul_deriv (hc : (pchart f a).IsConformal) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    deriv (pchart f a).1 (f z) * deriv f z = 1 := by
  have hfz : (pchart f a).2.1 z ∈ (pchart f a).dom := hc.inv_mem_dom hz
  have hd1 : DifferentiableAt ℂ (pchart f a).1 (f z) :=
    hc.differentiableOn_fwd.differentiableAt ((pchart f a).dom.isOpen.mem_nhds hfz)
  have hd2 : DifferentiableAt ℂ f z :=
    (hc.1 : DifferentiableOn ℂ f QuantumZipper.H).differentiableAt
      (QuantumZipper.isOpen_H.mem_nhds hz)
  have hcomp := hd1.hasDerivAt.comp z hd2.hasDerivAt
  have hid : HasDerivAt ((pchart f a).1 ∘ f) 1 z := by
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
    exact hc.2.2 w hw
  exact hcomp.unique hid

/-- The chart transport satisfies the frozen relation `PullAdd`. -/
theorem pullAdd_pchart (hc : (pchart f a).IsConformal) (hi : InjOn f QuantumZipper.H)
    (ha : ContinuousOn a QuantumZipper.H) (σ : ℝ) (h : HField) :
    PullAdd f (fun z => -σ * a z) h (Chart.chartTransport hc 1 0 (-σ) h) := by
  have hℓ := locInt_lift hi ha
  intro φ
  refine ⟨Chart.pushTest hc φ, ?_, fun z hz => ?_, ?_⟩
  · have h1 := Chart.tsupport_pushTest_subset hc φ
    rw [hc.coe_dom] at h1
    exact h1
  · have hfz : (pchart f a).2.1 z ∈ (pchart f a).dom := hc.inv_mem_dom hz
    have e0 := Chart.pushTest_apply_of_mem hc φ hfz
    have e1 : (pchart f a).1 ((pchart f a).2.1 z) = z := hc.2.2 z hz
    change Chart.pushTest hc φ ((pchart f a).2.1 z) * _ = _
    rw [e0, e1, mul_comm _ (φ z), mul_assoc, ← mul_pow, ← norm_mul]
    change φ z * ‖deriv (pchart f a).1 (f z) * deriv f z‖ ^ 2 = φ z
    rw [deriv_mul_deriv hc hz, norm_one, one_pow, mul_one]
  · rw [Chart.chartTransport_apply hc hℓ, one_mul, zero_mul, add_zero, integral_lift hi,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring

/-- **The frozen `pullAdd` through a conformal map of `H` is Leo's chart transport.** -/
theorem pullAdd_eq_pchart (hc : (pchart f a).IsConformal) (hi : InjOn f QuantumZipper.H)
    (ha : ContinuousOn a QuantumZipper.H) (σ : ℝ) (h : HField) :
    pullAdd hWin f (fun z => -σ * a z) h = Chart.chartTransport hc 1 0 (-σ) h := by
  have hT := pullAdd_pchart hc hi ha σ h
  have hspec : PullAdd f (fun z => -σ * a z) h (pullAdd hWin f (fun z => -σ * a z) h) :=
    Classical.epsilon_spec ⟨_, hT⟩
  ext φ
  obtain ⟨ψ, hψs, hψ, hk⟩ := hspec φ
  obtain ⟨ψ', hψ's, hψ', hk'⟩ := hT φ
  have hunique : ∀ χ : HTest, tsupport χ ⊆ f '' points hWin →
      (∀ z ∈ points hWin, χ (f z) * ‖deriv f z‖ ^ 2 = φ z) →
      χ = Chart.pushTest hc φ := fun χ hχs hχ => by
    refine Chart.eq_pushTest hc hχs fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hy
    have e1 : (pchart f a).1 (f z) = z := hc.2.2 z hz
    have hn : ‖deriv (pchart f a).1 (f z)‖ ^ 2 * ‖deriv f z‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, deriv_mul_deriv hc hz, norm_one, one_pow]
    show χ (f z) = φ ((pchart f a).1 (f z)) * ‖deriv (pchart f a).1 (f z)‖ ^ 2
    rw [e1, ← hχ z hz, mul_assoc, mul_comm (‖deriv f z‖ ^ 2), hn, mul_one]
  rw [hk, hk', hunique ψ hψs hψ, hunique ψ' hψ's hψ']

/-! ### The chart of a pocket -/

/-- **The chart of a pocket of a chord is conformal on `H`, onto the pocket domain.** -/
theorem pocket_facts {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    DifferentiableOn ℂ (localCoord p.chart) QuantumZipper.H ∧
    MapsTo (localCoord p.chart) QuantumZipper.H QuantumZipper.H ∧
    InjOn (localCoord p.chart) QuantumZipper.H ∧
    localCoord p.chart '' QuantumZipper.H = points p.dom ∧
    ContinuousOn p.arg QuantumZipper.H := by
  obtain ⟨-, -, -, hcomp, hstrip, -, -, -, -, hcal⟩ := hp
  obtain ⟨⟨⟨⟨-, -, hbij, -, hdiff⟩, -⟩, -, -⟩, -⟩ := hstrip
  have hdH : points p.dom ⊆ QuantumZipper.H := by
    obtain ⟨z, -, hz⟩ := hcomp
    rw [hz]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have aux : ∀ z ∈ QuantumZipper.H, ∃ w ∈ points p.dom,
      p.chart (pt z) = pt w ∧ localCoord p.chart z = w := by
    intro z hz
    obtain ⟨w, hw, hwe⟩ := hbij.mapsTo (show pt z ∈ half from ⟨z, hz, rfl⟩)
    refine ⟨w, hw, hwe.symm, ?_⟩
    show value (p.chart (pt z)) = w
    rw [← hwe]
    rfl
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z₁ h₁ z₂ h₂ he => ?_, ?_, hcal.1.1⟩
  · obtain ⟨w, -, hwe, -⟩ := aux z hz
    refine (hdiff z ⟨z, hz, rfl⟩ ?_).differentiableWithinAt
    rw [hwe]
    exact OnePoint.coe_ne_infty w
  · obtain ⟨w, hw, -, hv⟩ := aux z hz
    rw [hv]
    exact hdH hw
  · obtain ⟨w₁, -, hw₁, hv₁⟩ := aux z₁ h₁
    obtain ⟨w₂, -, hw₂, hv₂⟩ := aux z₂ h₂
    have e : p.chart (pt z₁) = p.chart (pt z₂) := by
      rw [hw₁, hw₂, ← hv₁, ← hv₂, he]
    have e2 := hbij.injOn (show pt z₁ ∈ half from ⟨z₁, h₁, rfl⟩)
      (show pt z₂ ∈ half from ⟨z₂, h₂, rfl⟩) e
    exact OnePoint.coe_injective e2
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w', hw', -, hv⟩ := aux z hz
      rw [hv]
      exact hw'
    · intro hw
      obtain ⟨x, ⟨z, hz, rfl⟩, hxe⟩ := hbij.surjOn (show pt w ∈ onSphere p.dom from ⟨w, hw, rfl⟩)
      refine ⟨z, hz, ?_⟩
      show value (p.chart (pt z)) = w
      rw [hxe]
      rfl

/-! ### Components -/

theorem isOpen_diff_comp {A C : Set ℂ} (hA : IsOpen A) (hC : IsComp A C) : IsOpen (A \ C) := by
  obtain ⟨z, -, rfl⟩ := hC
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  refine ⟨connectedComponentIn A y, fun x hx => ⟨connectedComponentIn_subset _ _ hx,
    fun hxz => ?_⟩, hA.connectedComponentIn, mem_connectedComponentIn hy.1⟩
  apply hy.2
  rw [connectedComponentIn_eq hxz, ← connectedComponentIn_eq hx]
  exact mem_connectedComponentIn hy.1

theorem disjoint_comp {A C C' : Set ℂ} (hC : IsComp A C) (hC' : IsComp A C') (hne : C ≠ C') :
    Disjoint C C' := by
  obtain ⟨z, -, rfl⟩ := hC
  obtain ⟨z', -, rfl⟩ := hC'
  rw [Set.disjoint_left]
  intro x hx hx'
  exact hne ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm)

/-! ### The field off the trace and its transport into a pocket -/

/-- The field minus the mean `m`, tested against tests of `U` extended by zero to `H`. -/
def offProc (U : TopologicalSpace.Opens ℂ) (m : ℂ → ℝ) (ψ : Test U) (h : HField) : ℝ :=
  h (InteractingSLE.GFF.testIncl U hWin ψ) - ∫ z, m z * ψ z

/-- The transported mean of a pocket. -/
def pmean (f : ℂ → ℂ) (a : ℂ → ℝ) (σ : ℝ) (m : ℂ → ℝ) (φ : HTest) : ℝ :=
  (∫ w, m (f w) * φ w) - σ * ∫ w, a w * φ w

/-- The transported test as a test of `U`. -/
def ztest (hc : (pchart f a).IsConformal) (U : TopologicalSpace.Opens ℂ) (φ : HTest) : Test U :=
  InteractingSLE.GFF.testIncl (pchart f a).dom U
    (SupercriticalConformalCovariance.confPushTest hc.isConformalBijection φ)

variable {U : TopologicalSpace.Opens ℂ}

theorem coe_ztest (hc : (pchart f a).IsConformal) (hdU : (pchart f a).dom ≤ U) (φ : HTest) :
    (ztest hc U φ : ℂ → ℝ) = Chart.pushTest hc φ := by
  rw [ztest, InteractingSLE.GFF.coe_testIncl hdU]
  exact (InteractingSLE.GFF.coe_testIncl hc.dom_le _).symm

theorem incl_ztest (hc : (pchart f a).IsConformal) (hdU : (pchart f a).dom ≤ U) (hUH : U ≤ hWin)
    (φ : HTest) : InteractingSLE.GFF.testIncl U hWin (ztest hc U φ) = Chart.pushTest hc φ := by
  ext z
  rw [InteractingSLE.GFF.coe_testIncl hUH, coe_ztest hc hdU]

/-- **The pocket field is the field off the trace, transported, plus the transported mean.** -/
theorem pull_apply (hc : (pchart f a).IsConformal) (hi : InjOn f QuantumZipper.H)
    (ha : ContinuousOn a QuantumZipper.H) (hdU : (pchart f a).dom ≤ U) (hUH : U ≤ hWin)
    (σ : ℝ) (m : ℂ → ℝ) (h : HField) (φ : HTest) :
    pullAdd hWin f (fun z => -σ * a z) h φ = offProc U m (ztest hc U φ) h + pmean f a σ m φ := by
  rw [pullAdd_eq_pchart hc hi ha, Chart.chartTransport_apply hc (locInt_lift hi ha),
    integral_lift hi, offProc, incl_ztest hc hdU hUH, coe_ztest hc hdU,
    Chart.integral_mul_pushTest hc φ m, pmean]
  change (1 * h (Chart.pushTest hc φ) + 0 * ∫ w, φ w) + -σ * ∫ w, a w * φ w =
    (h (Chart.pushTest hc φ) - ∫ w, m (f w) * φ w) + ((∫ w, m (f w) * φ w) - σ * ∫ w, a w * φ w)
  ring

theorem zero_off (hc : (pchart f a).IsConformal) (hdU : (pchart f a).dom ≤ U) (φ : HTest) :
    ∀ x ∈ (U : Set ℂ) \ (pchart f a).dom, (ztest hc U φ : ℂ → ℝ) x = 0 := by
  intro x hx
  rw [coe_ztest hc hdU]
  exact Chart.pushTest_apply_of_notMem hc φ hx.2

/-- **The field off the trace, transported into a pocket, is a zero-boundary GFF on `H`.** -/
theorem zbgff_pull (hc : (pchart f a).IsConformal) (hdU : (pchart f a).dom ≤ U)
    (hsplit : IsOpen ((U : Set ℂ) \ (pchart f a).dom)) {m : ℂ → ℝ} {μ : Measure HField}
    (hG : IsZBGFFProcess U (offProc U m) μ) :
    IsZBGFFProcess hWin (fun φ => offProc U m (ztest hc U φ)) μ := by
  refine ⟨fun φ => hG.measurable _, hG.gaussian.comp_right (ztest hc U), fun φ => hG.centered _,
    fun φ ψ => ?_⟩
  rw [hG.covariance_eq, LQGMetric.GM.zeroGFFTestCov_union_eq_left
    (union_sdiff_cancel hdU).symm (pchart f a).dom.isOpen hsplit disjoint_sdiff_right
    (zero_off hc hdU φ) (zero_off hc hdU ψ), coe_ztest hc hdU, coe_ztest hc hdU]
  exact Chart.zeroGFFTestCov_pushTest hc φ ψ

/-! ### Independence across pockets -/

theorem comap_comp_le {Ω β γ : Type*} [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    (Y : Ω → β) {g : β → γ} (hg : Measurable g) :
    MeasurableSpace.comap (g ∘ Y) mγ ≤ MeasurableSpace.comap Y mβ := by
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

theorem comap_shift {Ω ι : Type*} (Y : Ω → ι → ℝ) (c : ι → ℝ) :
    MeasurableSpace.comap (fun ω i => Y ω i + c i) MeasurableSpace.pi =
      MeasurableSpace.comap Y MeasurableSpace.pi := by
  refine le_antisymm (comap_comp_le Y (g := fun y i => y i + c i)
    (measurable_pi_iff.2 fun i => (measurable_pi_apply i).add_const _)) ?_
  have h2 := comap_comp_le (fun ω i => Y ω i + c i) (g := fun y i => y i - c i)
    (measurable_pi_iff.2 fun i => (measurable_pi_apply i).sub_const _)
  have e : ((fun y i => y i - c i) ∘ fun ω i => Y ω i + c i) = Y := by
    funext ω i
    simp
  rw [e] at h2
  exact h2

/-- **Transported fields of charts with disjoint domains in `U` are independent.** -/
theorem indep_pull {n : ℕ} (F : Fin n → ℂ → ℂ) (A : Fin n → ℂ → ℝ)
    (hc : ∀ i, (pchart (F i) (A i)).IsConformal) (hi : ∀ i, InjOn (F i) QuantumZipper.H)
    (ha : ∀ i, ContinuousOn (A i) QuantumZipper.H) (hdU : ∀ i, (pchart (F i) (A i)).dom ≤ U)
    (hUH : U ≤ hWin) (hsplit : ∀ i, IsOpen ((U : Set ℂ) \ (pchart (F i) (A i)).dom))
    (hdisj : Pairwise fun i j =>
      Disjoint ((pchart (F i) (A i)).dom : Set ℂ) ((pchart (F j) (A j)).dom))
    (σ : ℝ) {m : ℂ → ℝ} {μ : Measure HField} (hG : IsZBGFFProcess U (offProc U m) μ) :
    iIndepFun (fun i h => pullAdd hWin (F i) (fun z => -σ * A i z) h) μ := by
  have hadm := LQGMetric.zbAdmissible_of_subset_H (U := U) hUH
  set X : (i : Fin n) → HTest → HField → ℝ := fun i φ => offProc U m (ztest (hc i) U φ)
    with hXdef
  have hX : IsGaussianProcess (fun (s : (i : Fin n) × HTest) h => X s.1 s.2 h) μ :=
    hG.gaussian.comp_right fun s : (i : Fin n) × HTest => ztest (hc s.1) U s.2
  have mX : ∀ i φ, AEMeasurable (X i φ) μ := fun i φ => (hG.measurable _).aemeasurable
  have hcov : ∀ i j, i ≠ j → ∀ φ ψ : HTest, cov[X i φ, X j ψ; μ] = 0 := by
    intro i j hij φ ψ
    rw [hXdef]
    simp only
    rw [hG.covariance_eq]
    have hψ0 : ∀ x ∈ ((pchart (F i) (A i)).dom : Set ℂ), (ztest (hc j) U ψ : ℂ → ℝ) x = 0 := by
      intro x hx
      rw [coe_ztest (hc j) (hdU j)]
      exact Chart.pushTest_apply_of_notMem (hc j) ψ
        (Set.disjoint_left.1 (hdisj hij) hx)
    exact LQGMetric.GM.zeroGFFTestCov_eq_zero_of_split (union_sdiff_cancel (hdU i)).symm
      (pchart (F i) (A i)).dom.isOpen (hsplit i) disjoint_sdiff_right (zero_off (hc i) (hdU i) φ)
      hψ0 ((hadm _).1.2.2) ((hadm _).2.2.2) ((hadm _).1.2.2) ((hadm _).2.2.2)
  have hind := hX.iIndepFun_of_covariance_eq_zero mX hcov
  rw [iIndepFun_iff_iIndep] at hind ⊢
  convert hind using 1
  funext i
  show MeasurableSpace.comap _ (MeasurableSpace.comap (fun (T : HField) (φ : HTest) => T φ)
    MeasurableSpace.pi) = _
  rw [MeasurableSpace.comap_comp]
  have e : ((fun (T : HField) (φ : HTest) => T φ) ∘
      fun h => pullAdd hWin (F i) (fun z => -σ * A i z) h) =
      fun h φ => X i φ h + pmean (F i) (A i) σ m φ := by
    funext h φ
    exact pull_apply (hc i) (hi i) (ha i) (hdU i) hUH σ m h φ
  rw [e, comap_shift (fun h φ => X i φ h)]

/-! ### The pocket fields -/

/-- The chart of a pocket. -/
abbrev pc (p : Pocket) : Chart := pchart (localCoord p.chart) p.arg

/-- The transported mean of a pocket carries its boundary data. -/
def PocketMean (k : ℝ) (w : Word) (p : Pocket) (m : ℂ → ℝ) : Prop :=
  ∀ u₀ : ℂ → ℝ, InteractingSLE.IsBoundedHarmonicExtension (p.pocketHeights w k) (p.changes w) u₀ →
    ∀ φ : HTest, ∫ z, u₀ z * φ z = pmean (localCoord p.chart) p.arg (chi k) m φ

/-- The field given the chord, off the trace: a zero-boundary GFF on `H \ trace` around a mean
whose pocket transports carry the pocket boundary data. -/
def FieldOff (k : ℝ) (w : Word) (c : Curve) (μ : Measure HField) : Prop :=
  ∃ (U : TopologicalSpace.Opens ℂ) (m : ℂ → ℝ), (U : Set ℂ) = H \ c.finiteTrace ∧
    IsZBGFFProcess U (offProc U m) μ ∧ ∀ p : Pocket, p.eligible w c → PocketMean k w p m

theorem pc_conformal {p : Pocket} {c : Curve} (hp : p.ofChord c) : (pc p).IsConformal :=
  isConformal_pchart (pocket_facts hp).1 (pocket_facts hp).2.1 (pocket_facts hp).2.2.1

theorem coe_pc_dom {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    ((pc p).dom : Set ℂ) = points p.dom := by
  rw [(pc_conformal hp).coe_dom]
  exact (pocket_facts hp).2.2.2.1

theorem inPocket_eq (p : Pocket) (k : ℝ) (h : HField) :
    p.inPocket k h = pullAdd hWin (localCoord p.chart) (fun z => -chi k * p.arg z) h := rfl

/-- **(C2), deterministic part: the field off the trace gives the pocket fields.** -/
theorem pocketFields_of {k : ℝ} {w : Word} {c : Curve} {μ : Measure HField}
    (hF : FieldOff k w c μ) : PocketFields k w c μ := by
  obtain ⟨U, m, hU, hG, hM⟩ := hF
  have hUH : U ≤ hWin := by
    intro z hz
    have hz' : z ∈ (U : Set ℂ) := hz
    rw [hU] at hz'
    exact hz'.1
  have hUo : IsOpen (H \ c.finiteTrace) := hU ▸ U.isOpen
  have hdU : ∀ p : Pocket, p.ofChord c → (pc p).dom ≤ U := fun p hp z hz => by
    have hz' : z ∈ points p.dom := by rw [← coe_pc_dom hp]; exact hz
    obtain ⟨z₀, -, e⟩ := hp.2.2.2.1
    show z ∈ (U : Set ℂ)
    rw [hU]
    rw [e] at hz'
    exact connectedComponentIn_subset _ _ hz'
  have hsplit : ∀ p : Pocket, p.ofChord c → IsOpen ((U : Set ℂ) \ (pc p).dom) := fun p hp => by
    rw [coe_pc_dom hp, hU]
    exact isOpen_diff_comp hUo hp.2.2.2.1
  refine ⟨fun p hp => ⟨?_, fun u₀ hu₀ => ?_⟩, fun n p hp hinj => ?_⟩
  · have hc := pc_conformal hp.1
    have e : p.inPocket k = Chart.chartTransport hc 1 0 (-chi k) := funext fun h =>
      pullAdd_eq_pchart hc (pocket_facts hp.1).2.2.1 (pocket_facts hp.1).2.2.2.2 (chi k) h
    rw [e]
    exact Chart.measurable_chartTransport hc 1 0 (-chi k)
  · have hc := pc_conformal hp.1
    have hz := zbgff_pull hc (hdU p hp.1) (hsplit p hp.1) hG
    convert hz using 2 with φ
    funext h
    rw [inPocket_eq, pull_apply hc (pocket_facts hp.1).2.2.1 (pocket_facts hp.1).2.2.2.2
      (hdU p hp.1) hUH (chi k) m h φ, hM p hp u₀ hu₀ φ]
    ring
  · have hdisj : Pairwise fun i j =>
        Disjoint ((pc (p i)).dom : Set ℂ) ((pc (p j)).dom) := by
      intro i j hij
      rw [coe_pc_dom (hp i).1, coe_pc_dom (hp j).1]
      refine disjoint_comp (hp i).1.2.2.2.1 (hp j).1.2.2.2.1 fun he => hij (hinj ?_)
      exact TopologicalSpace.Opens.ext he
    exact indep_pull (fun i => localCoord (p i).chart) (fun i => (p i).arg)
      (fun i => pc_conformal (hp i).1) (fun i => (pocket_facts (hp i).1).2.2.1)
      (fun i => (pocket_facts (hp i).1).2.2.2.2) (fun i => hdU (p i) (hp i).1) hUH
      (fun i => hsplit (p i) (hp i).1) hdisj (chi k) hG

/-- **(C2) from the conditional field off the trace.** -/
theorem C2_of {k : ℝ} {w : Word}
    (h : Conditional (paired k w) Prod.fst Prod.snd (FieldOff k w)) :
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) := by
  obtain ⟨K, hK, hR⟩ := h
  exact ⟨K, hK, hR.mono fun _ hc => pocketFields_of hc⟩

/-! ### The pocket mean from a pointwise identity -/

theorem marks_fin (w : Word) : w.marks.Finite := by
  unfold Word.marks InteractingSLE.forceJumpSet
  exact ((Set.finite_range _).union (Set.finite_range _)).insert 0

theorem realPt_mem_closure (x : ℝ) : realPt x ∈ closure half := by
  have hx : (x : ℂ) ∈ closure QuantumZipper.H := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨(x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < ((x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I).im
      simp
      linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  exact map_mem_closure (f := pt) OnePoint.continuous_coe hx fun z hz => ⟨z, hz, rfl⟩

/-- **The jump set of a pocket is finite.** -/
theorem changes_finite {p : Pocket} {c : Curve} (hp : p.ofChord c) (w : Word) :
    (p.changes w).Finite := by
  have hbase : p.base ⊆ p.side.physicalRay := hp.2.2.2.2.2.1
  have hinj : InjOn p.chart (closure half) := hp.2.2.2.2.1.2
  have aux : ∀ x ∈ p.side.ray, p.chart (realPt x) = realPt (p.atReal x) := by
    intro x hx
    obtain ⟨y, -, hy⟩ := hbase ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩
    show p.chart (realPt x) = realPt (value (p.chart (realPt x))).re
    rw [← hy]
    rfl
  have hI : InjOn p.atReal p.side.ray := by
    intro x₁ h₁ x₂ h₂ he
    have e : p.chart (realPt x₁) = p.chart (realPt x₂) := by rw [aux x₁ h₁, aux x₂ h₂, he]
    have e2 := hinj (realPt_mem_closure x₁) (realPt_mem_closure x₂) e
    exact Complex.ofReal_injective (OnePoint.coe_injective e2)
  refine Set.Finite.insert 0 (Set.Finite.of_finite_image ((marks_fin w).subset ?_)
    (hI.mono fun x hx => hx.1))
  rintro _ ⟨x, hx, rfl⟩
  exact hx.2

theorem integrable_mul_test {v : ℂ → ℝ} (hv : ContinuousOn v QuantumZipper.H) (φ : HTest) :
    Integrable fun w => v w * φ w := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hsub : tsupport φ ⊆ QuantumZipper.H := φ.tsupport_subset
  have hon : IntegrableOn (fun w => v w * φ w) (tsupport φ) :=
    ((hv.mono hsub).mul φ.continuous.continuousOn).integrableOn_compact hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hon
  intro w hw
  by_contra hn
  exact hw (by show v w * φ w = 0; rw [image_eq_zero_of_notMem_tsupport hn, mul_zero])

/-- The mean read in a pocket is the bounded harmonic extension of the pocket heights, plus the
winding term. -/
def PointMean (k : ℝ) (w : Word) (p : Pocket) (m : ℂ → ℝ) : Prop :=
  ∃ u : ℂ → ℝ, InteractingSLE.IsBoundedHarmonicExtension (p.pocketHeights w k) (p.changes w) u ∧
    ∀ z ∈ QuantumZipper.H, m (localCoord p.chart z) = u z + chi k * p.arg z

theorem pocketMean_of_point {k : ℝ} {w : Word} {p : Pocket} {c : Curve} {m : ℂ → ℝ}
    (hp : p.ofChord c) (hm : PointMean k w p m) : PocketMean k w p m := by
  obtain ⟨u, hu, he⟩ := hm
  intro u₀ hu₀ φ
  have hEq := InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension
    (changes_finite hp w) hu hu₀
  have huc : ContinuousOn u QuantumZipper.H := fun z hz =>
    (hu.1 z hz).1.continuousAt.continuousWithinAt
  have hac : ContinuousOn p.arg QuantumZipper.H := (pocket_facts hp).2.2.2.2
  have e1 : ∫ z, u₀ z * φ z = ∫ z, u z * φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ QuantumZipper.H
    · simp only
      rw [hEq hz]
    · have h0 : φ z = 0 := φ.zero_on_compl hz
      simp only [h0, mul_zero]
  have e2 : ∫ z, m (localCoord p.chart z) * φ z =
      ∫ z, (u z * φ z + chi k * (p.arg z * φ z)) := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ QuantumZipper.H
    · simp only
      rw [he z hz]
      ring
    · have h0 : φ z = 0 := φ.zero_on_compl hz
      simp only [h0, mul_zero, add_zero]
  rw [e1, pmean, e2, integral_add (integrable_mul_test huc φ)
    ((integrable_mul_test hac φ).const_mul _), integral_const_mul]
  ring

/-- The field given the chord, off the trace, with the mean read pointwise in each pocket. -/
def FieldAt (k : ℝ) (w : Word) (c : Curve) (μ : Measure HField) : Prop :=
  ∃ (U : TopologicalSpace.Opens ℂ) (m : ℂ → ℝ), (U : Set ℂ) = H \ c.finiteTrace ∧
    IsZBGFFProcess U (offProc U m) μ ∧ ∀ p : Pocket, p.eligible w c → PointMean k w p m

theorem fieldOff_of_at {k : ℝ} {w : Word} {c : Curve} {μ : Measure HField}
    (h : FieldAt k w c μ) : FieldOff k w c μ := by
  obtain ⟨U, m, hU, hG, hM⟩ := h
  exact ⟨U, m, hU, hG, fun p hp => pocketMean_of_point hp.1 (hM p hp)⟩

/-- **(C2) from the conditional field off the trace, pointwise form.** -/
theorem C2_at {k : ℝ} {w : Word}
    (h : Conditional (paired k w) Prod.fst Prod.snd (FieldAt k w)) :
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) := by
  obtain ⟨K, hK, hR⟩ := h
  exact C2_of ⟨K, hK, hR.mono fun _ hc => fieldOff_of_at hc⟩

end IGBlueprint.Lib.N4_5J
