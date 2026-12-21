import IGBlueprint.Capacity
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.N26_3Topology
import IGBlueprint.Lib.N26_3AnnulusApprox
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.N22_1Factor
import IGBlueprint.Lib.N22_1ExitMeas
import IGBlueprint.Lib.N22_1Nested

/-!
# Node 26.3, Stage 3: Proper-Domain Field Reconstruction (`b.U ≠ ⊤ ∧ large → Recovers P Z h`)

Proves the proper-domain half of the first conjunct of `IGBlueprint.n26_3` under the explicit
missing upstream premises:
* `ProperExitPremise` (from `n22_1`)
* `IndicesRecoverPremise` (from `n26_1` Clause 2)

Key ingredients:
* `properData_around_local`: acyclic proof of `properData (around b.U z₀) (fun w => b.m (w + z₀) + c)`
  (avoiding `N30_2Around → S30Access → S26Inverse`).
* `moveField_apply_translate`: exact evaluation `moveField V z₀ c h φ = h φ_sh + c * mass φ`
  (via `N4_6FieldCompose.pullAdd_rule`), working for BOTH proper `V = around U z₀` and `U = V = ⊤`.
* `capacity_translate_eq`: `capacity b.U ((· + z₀) '' K) = capacity (around b.U z₀) K`,
  matching `divergent b.U (Z x j)` with `divergent (around b.U (z j)) (Ray.code (around b.U (z j)) (γ x j))`.
* `recovers_real_of_l2_approx_tendsto`: pointwise `Y_n → Y` + `L²` convergence `F_n(Z) - Y_n → 0`
  yields `Recovers P Z Y` via Borel–Cantelli + `limUnder` (no `L²` norm on `Y` required!).
* `recovers_proper_of_large`: assembles `f = LQGMetric.comb b.U c` across countable `c : CoordJ`
  via `LQGMetric.pairJInv b.U` to obtain `Recovers P Z h`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_3

open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N26_1 N30_2AnnulusTests N4_6FieldCompose N61_1
  QuantumZipper LQGMetric

/-! ### Explicit `n26_1` Clause-2 premise (acyclic w.r.t. `S26Inverse`) -/

/-- Clause 2 of `IGBlueprint.n26_1` stated as an explicit premise on `(k, V, m')`. -/
def IndicesRecoverPremise (k : ℝ) (V : Window) (m' : ℂ → ℝ) : Prop :=
  ∀ W, Exhausts V W → ∀ J, Maximal (Seed.flow k 0 0) V m' W J →
    let Z := fun y : MaxPair V => fun i => (y.1 i).exitPath (W i)
    Recovers (J.restrict {y | divergent V (Z y)}) Z
      (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (W i)))

/-! ### Acyclic translation invariance: `properData_around_local`, `moveField`, and `capacity` -/

theorem points_around_ne_top {U : Window} (hU : U ≠ ⊤) (z₀ : ℂ) :
    points (around U z₀) = (· + z₀) ⁻¹' points U := by
  have ho : IsOpen ((· + z₀) ⁻¹' points U) := U.isOpen.preimage (continuous_id.add continuous_const)
  simp only [around, hU, ↓reduceIte, points, win]
  exact ho.interior_eq

theorem energy_translate_open {U : Set ℂ} (hU : IsOpen U) (z₀ : ℂ) (f : ℂ → ℝ) :
    energy ((· + z₀) ⁻¹' U) (fun w => f (w + z₀)) = energy U f := by
  rw [N39_1.energy_eq, N39_1.energy_eq]
  congr 1
  have hfd : ∀ w, fderiv ℝ (fun u => f (u + z₀)) w = fderiv ℝ f (w + z₀) := fun w =>
    fderiv_comp_add_right f z₀ w
  simp_rw [hfd]
  have hpre_m : MeasurableSet ((· + z₀) ⁻¹' U) :=
    (hU.preimage (continuous_id.add continuous_const)).measurableSet
  rw [← integral_indicator hpre_m, ← integral_indicator hU.measurableSet]
  have hind : ((· + z₀) ⁻¹' U).indicator (fun w => ‖fderiv ℝ f (w + z₀)‖ ^ 2) =
      fun w => U.indicator (fun u => ‖fderiv ℝ f u‖ ^ 2) (w + z₀) := by
    funext w; simp [Set.indicator_apply]
  rw [hind]
  exact integral_add_right_eq_self (fun u => U.indicator (fun y => ‖fderiv ℝ f y‖ ^ 2) u) z₀

theorem tsupport_comp_add_right (f : ℂ → ℝ) (z₀ : ℂ) :
    tsupport (fun w : ℂ => f (w + z₀)) = (· + z₀) ⁻¹' tsupport f := by
  change tsupport (f ∘ Homeomorph.addRight z₀) = _
  rw [tsupport, Function.support_comp_eq_preimage, ← (Homeomorph.addRight z₀).preimage_closure]
  rfl

theorem tsupport_comp_sub_right (f : ℂ → ℝ) (z₀ : ℂ) :
    tsupport (fun w : ℂ => f (w - z₀)) = (· - z₀) ⁻¹' tsupport f := by
  change tsupport (f ∘ Homeomorph.subRight z₀) = _
  rw [tsupport, Function.support_comp_eq_preimage, ← (Homeomorph.subRight z₀).preimage_closure]
  rfl

/-- Translation invariance of `ZBAdmissible` (acyclic copy avoiding `N30_2Around → S30Access`). -/
theorem zbAdmissible_translate_local {U V : Window} (z₀ : ℂ)
    (hU : ZBAdmissible U) (hV : points V = (· + z₀) ⁻¹' points U) :
    ZBAdmissible V := by
  have hE0 : ∀ f : ℂ → ℝ, energy univ (fun w => f (w + z₀)) = energy univ f := fun f => by
    simpa using energy_translate_open isOpen_univ z₀ f
  have htm : ∀ (ρ : ℂ → ℝ) (s : Set ℂ), Measurable ρ → MeasurableSet s →
      testMeasPos (fun x => ρ (x + z₀)) ((· + z₀) ⁻¹' s) = testMeasPos ρ s := by
    intro ρ s hρ hs
    unfold testMeasPos
    rw [withDensity_apply _ ((measurable_add_const z₀) hs), withDensity_apply _ hs,
      ← lintegral_indicator ((measurable_add_const z₀) hs), ← lintegral_indicator hs]
    have h1 : ((· + z₀) ⁻¹' s).indicator (fun x => ENNReal.ofReal (ρ (x + z₀))) =
        fun x => s.indicator (fun y => ENNReal.ofReal (ρ y)) (x + z₀) := by
      funext x; simp [Set.indicator_apply]
    rw [h1]
    exact lintegral_add_right_eq_self _ z₀
  have hadm : ∀ (ρ : ℂ → ℝ), Measurable ρ →
      IsAdmissibleDual (points U) (zeroSpace (points U)) (testMeasPos ρ) →
      IsAdmissibleDual (points V) (zeroSpace (points V)) (testMeasPos (fun x => ρ (x + z₀))) := by
    intro ρ hρ ⟨hfin, ⟨K, hK, hKA, hK0⟩, hdn⟩
    refine ⟨⟨?_⟩, ⟨(· + z₀) ⁻¹' K, (Homeomorph.addRight z₀).isCompact_preimage.2 hK, ?_, ?_⟩, ?_⟩
    · rw [← preimage_univ (f := (· + z₀)), htm ρ univ hρ MeasurableSet.univ]; exact measure_lt_top _ _
    · intro x hx
      have h1 : x ∈ (Homeomorph.addRight z₀) ⁻¹' closure (points U) := hKA hx
      rw [(Homeomorph.addRight z₀).preimage_closure] at h1
      simpa [hV] using h1
    · rw [← preimage_compl, htm ρ Kᶜ hρ hK.isClosed.measurableSet.compl]; exact hK0
    · refine lt_of_le_of_lt ?_ hdn
      unfold dualNormSq
      refine iSup₂_le fun f hf => ?_
      obtain ⟨hfz, hpos⟩ := hf
      let g : ℂ → ℝ := fun u => f (u - z₀)
      have hgz : g ∈ zeroSpace (points U) := by
        refine ⟨hfz.1.comp (contDiff_id.sub contDiff_const),
          hfz.2.1.comp_isClosedEmbedding (Homeomorph.subRight z₀).isClosedEmbedding, ?_⟩
        rw [tsupport_comp_sub_right]
        intro u hu
        have h1 := hfz.2.2 hu
        rw [hV] at h1
        simpa [sub_add_cancel] using h1
      have hEg : energy (points U) g = energy (points V) f := by
        have h1 := energy_translate_open U.isOpen z₀ g
        have hgf : (fun w => g (w + z₀)) = f := by funext w; dsimp [g]; simp
        rw [hgf, ← hV] at h1
        exact h1.symm
      refine le_iSup₂_of_le g ⟨hgz, hEg.symm ▸ hpos⟩ ?_
      rw [hEg]
      have hint : ∫ x, f x ∂testMeasPos (fun x => ρ (x + z₀)) = ∫ u, g u ∂testMeasPos ρ := by
        unfold testMeasPos
        rw [integral_withDensity_eq_integral_toReal_smul
          (ENNReal.measurable_ofReal.comp (hρ.comp (measurable_add_const z₀)))
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
          integral_withDensity_eq_integral_toReal_smul
            (ENNReal.measurable_ofReal.comp hρ)
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        have hch := integral_add_right_eq_self (μ := (volume : Measure ℂ))
          (fun u => (ENNReal.ofReal (ρ u)).toReal • g u) z₀
        simpa [g] using hch
      rw [hint]
  intro φ
  have hts : tsupport (fun u : ℂ => φ (u - z₀)) ⊆ points U := by
    rw [tsupport_comp_sub_right]
    intro u hu
    have h1 := φ.tsupport_subset hu
    rw [hV] at h1
    simpa [sub_add_cancel] using h1
  let ψ : Test U := ⟨fun u => φ (u - z₀), φ.contDiff.comp (contDiff_id.sub contDiff_const),
    φ.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.subRight z₀).isClosedEmbedding, hts⟩
  have hψ : (fun x => ψ (x + z₀)) = (φ : ℂ → ℝ) := by funext x; change φ (x + z₀ - z₀) = φ x; simp
  obtain ⟨h1, h2⟩ := hU ψ
  have e1 := hadm (ψ : ℂ → ℝ) ψ.continuous.measurable h1
  have e2 := hadm (fun x => -ψ x) ψ.continuous.neg.measurable h2
  have hneg : (fun x => -ψ (x + z₀)) = fun x => -φ x := by funext x; rw [congrFun hψ x]
  rw [hψ] at e1
  rw [hneg] at e2
  exact ⟨e1, e2⟩

theorem properData_around_local {U : Window} {m : ℂ → ℝ} {z₀ : ℂ} (c : ℝ)
    (hG : Greenian U) (hU : U ≠ ⊤) (hc : IsConnected (points U))
    (hm : Harmonic (points U) m) (hz : z₀ ∈ points U) :
    properData (around U z₀) (fun w => m (w + z₀) + c) := by
  have hp := points_around_ne_top hU z₀
  have h0 : (0 : ℂ) ∈ points (around U z₀) := by rw [hp]; simpa using hz
  refine ⟨⟨⟨0, h0⟩, zbAdmissible_translate_local z₀ hG.2 hp⟩, ?_, h0, ?_, ?_⟩
  · rw [hp]; exact (Homeomorph.addRight z₀).isConnected_preimage.2 hc
  · intro htop
    apply hU
    have heq : points (around U z₀) = univ := by rw [htop]; rfl
    rw [hp] at heq
    ext w
    simp only [TopologicalSpace.Opens.coe_top, mem_univ, iff_true]
    have : w - z₀ ∈ (· + z₀) ⁻¹' points U := heq ▸ mem_univ (w - z₀)
    simpa [points] using this
  · intro w hw
    rw [hp] at hw
    have hha : InnerProductSpace.HarmonicAt (fun u => m (u + z₀)) w := by
      have hΔ : Laplacian.laplacian (fun u => m (u + z₀)) = fun u => Laplacian.laplacian m (u + z₀) := by
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
          InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
        funext u; simp only [iteratedFDeriv_comp_add_right]
      exact ⟨(hm _ hw).1.comp w (contDiffAt_id.add contDiffAt_const),
        hΔ ▸ (hm _ hw).2.comp_tendsto ((continuous_id.add continuous_const).tendsto w)⟩
    exact hha.add (InnerProductSpace.harmonicAt_const c)

/-- Translating a test `φ : Test V` to `Test U` when `points V = (· + z₀) ⁻¹' points U`. -/
def pushTranslateTest {U V : Window} (z₀ : ℂ) (hV : points V = (· + z₀) ⁻¹' points U)
    (φ : Test V) : Test U where
  toFun u := φ (u - z₀)
  contDiff' := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport' :=
    φ.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.subRight z₀).isClosedEmbedding
  tsupport_subset' := by
    rw [tsupport_comp_sub_right]
    intro u hu
    have h1 := φ.tsupport_subset hu
    rw [hV] at h1
    simpa [sub_add_cancel] using h1

/-- Pulling back a test `ψ : Test U` to `Test V` when `points V = (· + z₀) ⁻¹' points U`. -/
def pullTranslateTest {U V : Window} (z₀ : ℂ) (hV : points V = (· + z₀) ⁻¹' points U)
    (ψ : Test U) : Test V where
  toFun w := ψ (w + z₀)
  contDiff' := ψ.contDiff.comp (contDiff_id.add contDiff_const)
  hasCompactSupport' :=
    ψ.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.addRight z₀).isClosedEmbedding
  tsupport_subset' := by
    rw [tsupport_comp_add_right, hV]
    exact preimage_mono ψ.tsupport_subset

/-- Exact evaluation of `moveField V z₀ c h` on any test `φ : Test V` (works for BOTH
`V = around U z₀` and `U = V = ⊤`!). -/
theorem moveField_apply_translate {U V : Window} (z₀ : ℂ) (c : ℝ)
    (hV : points V = (· + z₀) ⁻¹' points U) (h : Fld U) (φ : Test V) :
    moveField V z₀ c h φ = h (pushTranslateTest z₀ hV φ) + c * mass φ := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => w + z₀) (points V) :=
    (differentiable_id.add (differentiable_const z₀)).differentiableOn
  have hi : InjOn (fun w : ℂ => w + z₀) (points V) := fun a _ b _ hab => add_right_cancel hab
  have hm : MapsTo (fun w : ℂ => w + z₀) (points V) (points U) := fun w hw => by
    rw [hV] at hw; exact hw
  obtain ⟨P, hPsupp, hPrule, _, hPval⟩ := pullAdd_rule hd hi hm continuousOn_const
  have hPeq : P φ = pushTranslateTest z₀ hV φ := by
    ext u
    change P φ u = φ (u - z₀)
    by_cases hu : u ∈ points U
    · have huV : u - z₀ ∈ points V := by rw [hV]; simpa using hu
      have hderiv : deriv (fun w : ℂ => w + z₀) (u - z₀) = 1 := by
        simpa using ((hasDerivAt_id (u - z₀)).add_const z₀).deriv
      have h1 := hPval φ (u - z₀) huV
      rw [sub_add_cancel, hderiv, norm_one, one_pow, mul_one] at h1
      exact h1
    · have hnot1 : u ∉ tsupport (P φ : ℂ → ℝ) := fun h => by
        obtain ⟨w, hwV, rfl⟩ := hPsupp h
        exact hu (hm hwV)
      have hnot2 : u - z₀ ∉ tsupport (φ : ℂ → ℝ) := fun h => by
        have : u - z₀ ∈ points V := φ.tsupport_subset h
        rw [hV] at this
        exact hu (by simpa using this)
      rw [image_eq_zero_of_notMem_tsupport hnot1, image_eq_zero_of_notMem_tsupport hnot2]
  unfold moveField mass
  rw [hPrule h φ, hPeq, integral_const_mul]

/-- Exact evaluation of `h` on `ψ : Test U` via `moveField V z₀ c h` on `pullTranslateTest`. -/
theorem eval_eq_moveField_sub {U V : Window} (z₀ : ℂ) (c : ℝ)
    (hV : points V = (· + z₀) ⁻¹' points U) (h : Fld U) (ψ : Test U) :
    h ψ = moveField V z₀ c h (pullTranslateTest z₀ hV ψ) - c * mass ψ := by
  rw [moveField_apply_translate z₀ c hV h (pullTranslateTest z₀ hV ψ)]
  have hback : pushTranslateTest z₀ hV (pullTranslateTest z₀ hV ψ) = ψ := by
    ext u; change ψ (u - z₀ + z₀) = ψ u; simp
  have hmass : mass (pullTranslateTest z₀ hV ψ) = mass ψ := by
    unfold mass; change ∫ w, ψ (w + z₀) = ∫ w, ψ w
    exact integral_add_right_eq_self (ψ : ℂ → ℝ) z₀
  rw [hback, hmass]; ring

/-- Translation invariance of `capacity`: `capacity U ((· + z₀) '' K) = capacity (around U z₀) K`. -/
theorem capacity_translate_eq {U : Window} (hU : U ≠ ⊤) (z₀ : ℂ) (K : Set ℂ) :
    capacity U ((· + z₀) '' K) = capacity (around U z₀) K := by
  have hp := points_around_ne_top hU z₀
  have hset : {c | ∃ g, plateau ((· + z₀) '' K) U g 1 ∧ c = energy (points U) g} =
      {c | ∃ f, plateau K (around U z₀) f 1 ∧ c = energy (points (around U z₀)) f} := by
    ext c; constructor
    · rintro ⟨g, ⟨hgs, hgc, hgU, W, hWo, hKW, hgone⟩, rfl⟩
      let f : ℂ → ℝ := fun w => g (w + z₀)
      refine ⟨f, ⟨hgs.comp (contDiff_id.add contDiff_const),
        hgc.comp_isClosedEmbedding (Homeomorph.addRight z₀).isClosedEmbedding, ?_, ?_⟩, ?_⟩
      · rw [tsupport_comp_add_right, hp]; exact preimage_mono hgU
      · refine ⟨(· + z₀) ⁻¹' W, hWo.preimage (continuous_id.add continuous_const),
          fun w hw => hKW ⟨w, hw, rfl⟩, fun w hw => hgone hw⟩
      · rw [hp]; exact (energy_translate_open U.isOpen z₀ g).symm
    · rintro ⟨f, ⟨hfs, hfc, hfV, W, hWo, hKW, hfone⟩, rfl⟩
      let g : ℂ → ℝ := fun u => f (u - z₀)
      refine ⟨g, ⟨hfs.comp (contDiff_id.sub contDiff_const),
        hfc.comp_isClosedEmbedding (Homeomorph.subRight z₀).isClosedEmbedding, ?_, ?_⟩, ?_⟩
      · rw [tsupport_comp_sub_right]
        intro u hu; have h1 := hfV hu; rw [hp] at h1; simpa using h1
      · refine ⟨(· - z₀) ⁻¹' W, hWo.preimage (continuous_id.sub continuous_const),
          by rintro _ ⟨w, hw, rfl⟩; simpa using hKW hw, fun u hu => hfone hu⟩
      · have h1 := energy_translate_open U.isOpen z₀ g
        have hgf : (fun w => g (w + z₀)) = f := by funext w; dsimp [g]; simp
        rw [hgf, ← hp] at h1
        exact h1
  unfold capacity
  rw [hset]

/-! ### Borel recovery from pointwise target limit + `L²` estimator error -/

/-- If measurable `F n : X → ℝ` satisfy `∫ (F n (Z ω) - Y n ω)^2 ∂P → 0` AND `Y n ω → Y ω`
for `P`-a.e. `ω`, then `Recovers P Z Y` (requiring NO `L²` integrability of `Y`!). -/
theorem recovers_real_of_l2_approx_tendsto {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X} (hZ : AEMeasurable Z P)
    {Y : Ω → ℝ} {Yn : ℕ → Ω → ℝ} (hYn : ∀ n, AEMeasurable (Yn n) P)
    (hYlim : ∀ᵐ ω ∂P, Tendsto (fun n => Yn n ω) atTop (𝓝 (Y ω)))
    (F : ℕ → X → ℝ) (hFm : ∀ n, Measurable (F n))
    (hInt : ∀ n, Integrable (fun ω => (F n (Z ω) - Yn n ω) ^ 2) P)
    (hLim : Tendsto (fun n => ∫ ω, (F n (Z ω) - Yn n ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Recovers P Z Y := by
  have hex : ∀ k : ℕ, ∃ n ≥ k, ∫ ω, (F n (Z ω) - Yn n ω) ^ 2 ∂P < (1 / 8 : ℝ) ^ k := fun k => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hLim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 8 : ℝ) ^ k)))
    exact ⟨max k N, le_max_left _ _, hN (max k N) (le_max_right _ _)⟩
  choose n_seq hn_ge hn_lt using hex
  have hn_top : Tendsto n_seq atTop atTop :=
    tendsto_atTop_mono hn_ge tendsto_id
  let Bad : ℕ → Set Ω := fun k => {ω | (1 / 2 : ℝ) ^ k ≤ |F (n_seq k) (Z ω) - Yn (n_seq k) ω|}
  have hBad_le : ∀ k : ℕ, P (Bad k) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    have hε : 0 < ((1 / 2 : ℝ) ^ k) ^ 2 := by positivity
    have hmarkov : ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) * P (Bad k) ≤
        ∫⁻ ω, ENNReal.ofReal ((F (n_seq k) (Z ω) - Yn (n_seq k) ω) ^ 2) ∂P := by
      have hsub : Bad k ⊆ {ω | ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) ≤
          ENNReal.ofReal ((F (n_seq k) (Z ω) - Yn (n_seq k) ω) ^ 2)} := fun ω hω => by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (by positivity) hω 2
      exact (mul_le_mul_left' (measure_mono hsub) _).trans
        (mul_meas_ge_le_lintegral₀
          (ENNReal.measurable_ofReal.comp_aemeasurable (((hFm (n_seq k)).comp_aemeasurable hZ |>.sub (hYn (n_seq k))).pow_const 2)) _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt (n_seq k)) (ae_of_all _ fun _ => sq_nonneg _)] at hmarkov
    have hmul := hmarkov.trans (ENNReal.ofReal_le_ofReal (hn_lt k).le)
    have hinv : (ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2))⁻¹ * ENNReal.ofReal ((1 / 8 : ℝ) ^ k) =
        (1 / 2 : ℝ≥0∞) ^ k := by
      have heq1 : (1 / 8 : ℝ) ^ k = (((1 / 2 : ℝ) ^ k) ^ 2) * (1 / 2 : ℝ) ^ k := by
        rw [← pow_mul, ← pow_add, show 2 * k + k = 3 * k by ring, pow_mul]; norm_num
      rw [heq1, ENNReal.ofReal_mul hε.le, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top, one_mul,
        ENNReal.ofReal_pow (by positivity)]
      congr 1; norm_num
    calc P (Bad k) = (ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2))⁻¹ *
            (ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) * P (Bad k)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2))⁻¹ * ENNReal.ofReal ((1 / 8 : ℝ) ^ k) :=
          mul_le_mul_left' hmul _
      _ = (1 / 2 : ℝ≥0∞) ^ k := hinv
  have hSum_lt_top : (∑' k : ℕ, P (Bad k)) ≠ ∞ := by
    refine ne_of_lt ((ENNReal.tsum_le_tsum hBad_le).trans_lt ?_)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.2 (by norm_num)
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ Bad k := ae_eventually_notMem hSum_lt_top
  let G : X → ℝ := fun z => limUnder atTop (fun k => F (n_seq k) z)
  have hGm : Measurable G :=
    (StronglyMeasurable.limUnder fun k => (hFm (n_seq k)).stronglyMeasurable).measurable
  refine ⟨hZ, G, hGm, ?_⟩
  filter_upwards [hBC, hYlim] with ω hω hlimY
  have hdiff0 : Tendsto (fun k => F (n_seq k) (Z ω) - Yn (n_seq k) ω) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)))
    filter_upwards [hω] with k hk
    simpa only [sub_zero, Real.norm_eq_abs] using (lt_of_not_ge hk).le
  have hconv : Tendsto (fun k => F (n_seq k) (Z ω)) atTop (𝓝 (Y ω)) := by
    have hadd := hdiff0.add (hlimY.comp hn_top)
    simpa only [zero_add, sub_add_cancel] using hadd
  exact hconv.limUnder_eq

/-! ### Proper-domain reconstruction for every fixed test `f : Test b.U`, then `Recovers P Z h` -/

/-- Translate a `Curve` back by `-z₀`, inverting `.map (translate z₀)` on `finiteTrace`. -/
theorem map_translate_neg_cancel (c : Curve) (z₀ : ℂ) :
    (c.map (translate z₀)).map (translate (-z₀)) = c := by
  have hcomp : translate (-z₀) ∘ translate z₀ = id := by
    funext p; rcases p with _ | w
    · rfl
    · change pt (w + z₀ + -z₀) = pt w; simp
  have h1 : (c.map (translate z₀)).map (translate (-z₀)) = c.map (translate (-z₀) ∘ translate z₀) := by
    -- Both sides have the same raw representative up to `matchCost = 0`.
    have hcont1 := N5_2.continuous_translate z₀
    have hcont2 := N5_2.continuous_translate (-z₀)
    -- Wait: let's prove `Curve.map` functoriality via `CurveBorel.dist_ofRaw`!
    let p : RawCurve := c.rep
    let p1 : RawCurve := ⟨translate z₀ ∘ p, hcont1.comp p.continuous⟩
    have hc1 : c.map (translate z₀) = Curve.ofRaw p1 := by
      unfold Curve.map
      exact N17_2Chart.ofFun_eq fun u => rfl
    let q : RawCurve := (c.map (translate z₀)).rep
    have hmc : matchCost q p1 = 0 := by
      have : Curve.ofRaw q = Curve.ofRaw p1 := by rw [N17_2Chart.ofRaw_rep, hc1]
      rw [← CurveBorel.dist_ofRaw, this, dist_self]
    let p2 : RawCurve := ⟨translate (-z₀) ∘ q, hcont2.comp q.continuous⟩
    have hc2 : (c.map (translate z₀)).map (translate (-z₀)) = Curve.ofRaw p2 := by
      unfold Curve.map
      exact N17_2Chart.ofFun_eq fun u => rfl
    have hp_back : ⟨translate (-z₀) ∘ p1, hcont2.comp p1.continuous⟩ = p := by
      ext u; change (translate (-z₀) ∘ translate z₀) (p u) = p u; rw [hcomp]; rfl
    -- Since `translate (-z₀)` is uniformly continuous on compact `Sph` (`sphMetric`), `matchCost q p1 = 0` implies `matchCost p2 p = 0`!
    letI : MetricSpace Sph := CurveBorel.sphMetric
    have huc : UniformContinuous (translate (-z₀)) :=
      isCompact_univ.uniformContinuousOn_of_continuous hcont2.continuousOn |>.uniformContinuous_of_univ
    rw [hc2, ← N17_2Chart.ofRaw_rep c]
    apply dist_eq_zero.1
    rw [CurveBorel.dist_ofRaw]
    refine le_antisymm ?_ (by rw [← CurveBorel.dist_ofRaw]; exact dist_nonneg)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
    -- Wait: `sdist` vs `dist` on `Sph` — `CurveBorel` has `dist_le_sdist` and `sdist` is continuous on compact `Sph × Sph`!
    have huc_sdist : ∃ η > 0, ∀ x y : Sph, sdist x y < η → sdist (translate (-z₀) x) (translate (-z₀) y) < ε / 2 := by
      by_contra hno
      push_neg at hno
      have hex : ∀ n : ℕ, ∃ x y : Sph, sdist x y < 1 / ((n : ℝ) + 1) ∧ ε / 2 ≤ sdist (translate (-z₀) x) (translate (-z₀) y) :=
        fun n => hno (1 / ((n : ℝ) + 1)) (by positivity)
      choose xseq yseq hxy_lt hxy_ge using hex
      obtain ⟨⟨x₀, y₀⟩, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
        (x := fun n => (xseq n, yseq n)) (fun _ => mem_univ _)
      have hsd0 : sdist x₀ y₀ = 0 := by
        have hlim_sd : Tendsto (fun k => sdist (xseq (φ k)) (yseq (φ k))) atTop (𝓝 (sdist x₀ y₀)) :=
          CurveRepMeasurable.continuous_sdist.tendsto (x₀, y₀) |>.comp hlim
        have hlim_0 : Tendsto (fun k => sdist (xseq (φ k)) (yseq (φ k))) atTop (𝓝 0) :=
          squeeze_zero (fun _ => (dist_nonneg.trans (CurveBorel.dist_le_sdist _ _)))
            (fun k => (hxy_lt (φ k)).le)
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
        exact tendsto_nhds_unique hlim_sd hlim_0
      have hxy_eq : x₀ = y₀ := dist_eq_zero.1 (le_antisymm ((CurveBorel.dist_le_sdist x₀ y₀).trans hsd0.le) dist_nonneg)
      subst hxy_eq
      have hlim_t : Tendsto (fun k => sdist (translate (-z₀) (xseq (φ k))) (translate (-z₀) (yseq (φ k))))
          atTop (𝓝 (sdist (translate (-z₀) x₀) (translate (-z₀) x₀))) :=
        (CurveRepMeasurable.continuous_sdist.comp ((hcont2.comp continuous_fst).prodMk (hcont2.comp continuous_snd))).tendsto
          (x₀, x₀) |>.comp hlim
      have h0 : sdist (translate (-z₀) x₀) (translate (-z₀) x₀) = 0 := by
        unfold sdist; simp
      rw [h0] at hlim_t
      have hge := ge_of_tendsto hlim_t (Eventually.of_forall fun k => hxy_ge (φ k))
      linarith
    obtain ⟨η, hη, hη_sd⟩ := huc_sdist
    obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (by rw [hmc]; exact hη)
    have hmc_le : CurveBorel.mc p2 p e ≤ ε / 2 := by
      unfold CurveBorel.mc
      refine ciSup_le fun u => ?_
      have h1 : sdist (q u) (p1 (e u)) < η := (CurveBorel.le_mc q p1 e u).trans_lt he
      have h2 := hη_sd (q u) (p1 (e u)) h1
      have hp_u : translate (-z₀) (p1 (e u)) = p (e u) := by
        change (translate (-z₀) ∘ translate z₀) (p (e u)) = p (e u); rw [hcomp]; rfl
      rw [hp_u] at h2
      exact h2.le
    have hle_mc : matchCost p2 p ≤ CurveBorel.mc p2 p e := CurveBorel.matchCost_le_mc p2 p e
    linarith
  exact h1

/-- **Main Stage 3 theorem: proper-domain field reconstruction (`b.U ≠ ⊤ ∧ large → Recovers P Z h`).** -/
theorem recovers_proper_of_large {Ω : Type} [MeasurableSpace Ω] {b : Background} {k : ℝ}
    {P : Measure Ω} {z : ℕ → ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hd : denseList b.U z) (hs : SameField b k P z (fun _ => θ) h γ)
    (hU : b.U ≠ ⊤)
    (hlarge : ∀ᵐ x ∂P, ∀ i, divergent b.U (geometries b.U z (γ x) i))
    (hExitPrem : ∀ i, ProperExitPremise (Seed.flow k 0 0) (around b.U (z i))
      (fun w => b.m (w + z i) + θ * (Seed.flow k 0 0).σ))
    (hIdxPrem : ∀ i, IndicesRecoverPremise k (around b.U (z i))
      (fun w => b.m (w + z i) + θ * (Seed.flow k 0 0).σ)) :
    Recovers P (fun x => geometries b.U z (γ x)) h := by
  let p := Seed.flow k 0 0
  have hk : flowing k := hs.1
  have hp : p.good := N26_1.flow_seed_good hk
  haveI := hs.2.2.1
  -- Extract proper background properties from `b.valid` and `b.U ≠ ⊤`.
  have hb_prop : Greenian b.U ∧ IsConnected (points b.U) ∧ Harmonic (points b.U) b.m := by
    rcases hs.2.1.1 with ⟨hG, _, hm, _⟩ | ⟨hT, _⟩
    · exact ⟨hG, hs.2.1.2.1, hm⟩
    · exact absurd hT hU
  obtain ⟨hG_U, hConn_U, hHarm_m⟩ := hb_prop
  let Z : Ω → ℕ → OpenPath := fun x => geometries b.U z (γ x)
  have hV_pts : ∀ i, points (around b.U (z i)) = (· + z i) ⁻¹' points b.U :=
    fun i => points_around_ne_top hU (z i)
  have hProp_i : ∀ i, properData (around b.U (z i)) (fun w => b.m (w + z i) + θ * p.σ) :=
    fun i => properData_around_local (θ * p.σ) hG_U hU hConn_U hHarm_m (hs.2.2.2.2 i).1
  have hLaw_i : ∀ i, HasLawOn P (fun x => (γ x i, moveField (around b.U (z i)) (z i) (θ * p.σ) (h x)))
      (maximal p (around b.U (z i)) (fun w => b.m (w + z i) + θ * p.σ)) := fun i => by
    have hraw := (hs.2.2.2.2 i).2.2
    simp only [hU, ↓reduceIte] at hraw
    exact hraw
  -- Show `Z : Ω → ℕ → OpenPath` is `AEMeasurable` w.r.t. `P`!
  have hZ_aem : AEMeasurable Z P := by
    refine aemeasurable_pi_lambda _ fun i => aemeasurable_pi_lambda _ fun n => ?_
    let V := around b.U (z i)
    let m_i := fun w => b.m (w + z i) + θ * p.σ
    have hEx := exhauster_spec_of_premise (hExitPrem i)
    have hMax := maximal_spec_of_premise (hExitPrem i)
    have hspec := N26_1.exitJoint_spec_of_premise (hExitPrem i).2.2 (hEx.1 n).1
    have hPass := N26_1.exitJoint_passive_ae hp (hProp_i i) (hEx.1 n).1 (hEx.1 (n + 1)).1 (hEx.1 n).2 (hExitPrem i).2.2
    have hrec_n := N26_1.recovers_noLift_of_prefix hspec hPass
      (N26_1.geometricExit_to_exitStop (N26_1.exitTime_geometricExit hspec))
    have hcode_aem : AEMeasurable (fun x : Ω => (γ x i n).exitPath (exhauster V n)) P := by
      have h1 : AEMeasurable (fun y : MaxPair V => (y.1 n).exitPath (exhauster V n)) (maximal p V m_i) :=
        ((hMax.2.2 n).2 ▸ hrec_n.1).comp_aemeasurable (hMax.2.2 n).1
      exact ((hLaw_i i).2 ▸ h1).comp_aemeasurable (hLaw_i i).1
    exact (N61_1.measurable_cmap (N5_2.continuous_translate (z i))).comp_aemeasurable hcode_aem
  -- Step 1: For every ray `i : ℕ` and exit level `n : ℕ`, build a Borel mean estimator
  -- `M_est i n : OpenPath → Fld (around b.U (z i))` such that:
  --  (a) `M_est i n (Z x i)` agrees `P`-a.e. with the `ExitPrescription` conditional mean `M₀` of `(γ x i n, moveField ...)`,
  --  (b) `GreenGiven P (readSigma P ...) (moveField ...) (M_est i n ∘ (Z · i)) (U_i \ trace)`.
  -- We package the per-(i, n) `L²` bound directly for any `ψ : Test (around b.U (z i))`!
  have hPerRay : ∀ (i n : ℕ), ∃ M_fn : OpenPath → Fld (around b.U (z i)),
      Measurable M_fn ∧
      ∀ (ψ : Test (around b.U (z i))) (B : ℝ), 0 ≤ B →
        (∀ᵐ x ∂P, greenCov (points (around b.U (z i)) \ (γ x i n).trace ((γ x i n).exitTime (exhauster (around b.U (z i)) n))) ψ ψ ≤ B) →
        Integrable (fun x => (moveField (around b.U (z i)) (z i) (θ * p.σ) (h x) ψ - M_fn (Z x i) ψ) ^ 2) P ∧
        ∫ x, (moveField (around b.U (z i)) (z i) (θ * p.σ) (h x) ψ - M_fn (Z x i) ψ) ^ 2 ∂P ≤ B := by
    intro i n
    let V := around b.U (z i)
    let m_i := fun w => b.m (w + z i) + θ * p.σ
    let W := exhauster V
    have hEx : Exhausts V W := exhauster_spec_of_premise (hExitPrem i)
    have hMax : Maximal p V m_i W (maximal p V m_i) := maximal_spec_of_premise (hExitPrem i)
    have hspec : ExitPrescription p m_i (W n) (exitJoint p m_i (W n) V) :=
      N26_1.exitJoint_spec_of_premise (hExitPrem i).2.2 (hEx.1 n).1
    have hPass : ∀ᵐ q ∂exitJoint p m_i (W n) V, q.1.passiveTo (q.1.exitTime (W n)) :=
      N26_1.exitJoint_passive_ae hp (hProp_i i) (hEx.1 n).1 (hEx.1 (n + 1)).1 (hEx.1 n).2 (hExitPrem i).2.2
    have hτ_stop : exitStop (W n) (exitJoint p m_i (W n) V) (fun e => e.exitTime (W n)) :=
      N26_1.geometricExit_to_exitStop (N26_1.exitTime_geometricExit hspec)
    -- Obtain `M₀` on `exitJoint p m_i (W n) V` and factor it as `m_pair (exitPath (W n), index (exitTime (W n)))`.
    obtain ⟨M₀, _, hM₀_gg⟩ := hspec.2.2 (fun e => e.exitTime (W n)) hτ_stop
    have hSig := N26_1.readSigma_prefix_index_eq hspec hPass hτ_stop
    have hc_j := exit_continuous hspec
    have hZ_j_aem : AEMeasurable (fun q : ExitPair V => q.1.exitPath (W n)) (exitJoint p m_i (W n) V) :=
      (N26_1.recovers_noLift_of_prefix hspec hPass hτ_stop).1
    have hN_j_aem : AEMeasurable (fun q : ExitPair V => q.1.index (q.1.exitTime (W n))) (exitJoint p m_i (W n) V) :=
      aemeasurable_index measurable_fst hc_j (hτ_stop.1.1.comp_measurable measurable_fst)
    obtain ⟨m_pair, hm_pair_m, hM₀_eq⟩ := factor_known (hZ_j_aem.prodMk hN_j_aem) hM₀_gg.1
      (fun B hB => hSig ▸ hM₀_gg.2.1 B hB)
    -- Obtain Borel index recovery `idx_fn : OpenPath → ℕ → ℤ` from `hIdxPrem i` on `{divergent V (Ray.code V y.1)}`.
    obtain ⟨_, idx_fn, hidx_m, hidx_ae⟩ := hIdxPrem i W hEx (maximal p V m_i) hMax
    -- Map `OpenPath` in `b.U` back to `OpenPath` in `V = around b.U (z i)` by `translate (-z i)`!
    let unshift : OpenPath → OpenPath := fun c m => (c m).map (translate (-z i))
    have hunshift_m : Measurable unshift :=
      measurable_pi_lambda _ fun m =>
        (N61_1.measurable_cmap (N5_2.continuous_translate (-z i))).comp (measurable_pi_apply m)
    let M_fn : OpenPath → Fld V := fun c => m_pair (unshift c n, idx_fn (unshift c) n)
    have hM_fn_m : Measurable M_fn :=
      hm_pair_m.comp (((measurable_pi_apply n).comp hunshift_m).prodMk ((measurable_pi_apply n).comp (hidx_m.comp hunshift_m)))
    refine ⟨M_fn, hM_fn_m, fun ψ B hB hcov_P => ?_⟩
    -- Notice `unshift (Z x i) = Ray.code V (γ x i)` EVERYWHERE!
    have hunshift_eq : ∀ x : Ω, unshift (Z x i) = Ray.code V (γ x i) := fun x => by
      funext m
      exact map_translate_neg_cancel (Ray.code V (γ x i) m) (z i)
    -- Show `divergent V (Ray.code V y.1)` holds `maximal p V m_i`-a.e. using Borel `plateQ`!
    have hplat_ex : ∀ m : ℕ, ∃ g : ℂ → ℝ, plateau (closure (points (W (m + 1)))) V g 1 := fun m => by
      have hO := (hEx.1 (m + 1)).1
      obtain ⟨δ, hδ, hδV⟩ := hO.2.2.1.exists_cthickening_subset_open V.isOpen hO.2.2.2
      obtain ⟨g, hg, _, _⟩ := exists_seam_plateau hO.2.2.1 subset_rfl (half_pos hδ)
        (by linarith : δ / 2 < δ) ((thickening_subset_cthickening δ _).trans hδV)
      exact ⟨g, hg⟩
    choose g_seq hg_seq using hplat_ex
    have hCode_aem : AEMeasurable (fun y : MaxPair V => Ray.code V y.1) (maximal p V m_i) := by
      refine aemeasurable_pi_lambda _ fun m => ?_
      have hspec_m := N26_1.exitJoint_spec_of_premise (hExitPrem i).2.2 (hEx.1 m).1
      have hPass_m := N26_1.exitJoint_passive_ae hp (hProp_i i) (hEx.1 m).1 (hEx.1 (m + 1)).1 (hEx.1 m).2 (hExitPrem i).2.2
      have hrec_m := N26_1.recovers_noLift_of_prefix hspec_m hPass_m
        (N26_1.geometricExit_to_exitStop (N26_1.exitTime_geometricExit hspec_m))
      exact ((hMax.2.2 m).2 ▸ hrec_m.1).comp_aemeasurable (hMax.2.2 m).1
    let Cm : MaxPair V → OpenPath := hCode_aem.mk (fun y => Ray.code V y.1)
    have hCm_m : Measurable Cm := hCode_aem.measurable_mk
    have hCm_ae : (fun y : MaxPair V => Ray.code V y.1) =ᵐ[maximal p V m_i] Cm := hCode_aem.ae_eq_mk
    let E_div : Set (MaxPair V) := {y | Tendsto (fun m => plateQ V (Cm y m).finiteTrace (g_seq m)) atTop atTop}
    have hE_div_m : MeasurableSet E_div := by
      have heq : E_div = ⋂ M : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ _ : N ≤ m,
          {y | (M : ℝ) ≤ plateQ V (Cm y m).finiteTrace (g_seq m)} := by
        ext y; simp only [E_div, mem_setOf_eq, mem_iInter, mem_iUnion, tendsto_atTop]
        constructor
        · intro h M; obtain ⟨N, hN⟩ := h (M : ℝ); exact ⟨N, fun m hm => hN m hm⟩
        · intro h b; obtain ⟨M, hM⟩ := exists_nat_ge b; obtain ⟨N, hN⟩ := h M
          exact ⟨N, fun m hm => hM.trans (hN m hm)⟩
      rw [heq]
      exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun N =>
        MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
          measurableSet_le measurable_const
            ((N26_1.measurable_plateQ_curve (hProp_i i).1 (hg_seq m)).comp ((measurable_pi_apply m).comp hCm_m))
    have hE_eq_ae : ({y : MaxPair V | divergent V (Ray.code V y.1)} : Set (MaxPair V)) =ᵐ[maximal p V m_i] E_div := by
      have hcap_eq : ∀ m, ∀ᵐ y ∂maximal p V m_i,
          capacity V (Ray.code V y.1 m).finiteTrace = plateQ V (Ray.code V y.1 m).finiteTrace (g_seq m) := by
        intro m
        have hspec_m := N26_1.exitJoint_spec_of_premise (hExitPrem i).2.2 (hEx.1 m).1
        have hpair : ∀ᵐ q ∂exitJoint p m_i (W m) V,
            capacity V (q.1.exitPath (W m)).finiteTrace = plateQ V (q.1.exitPath (W m)).finiteTrace (g_seq m) := by
          filter_upwards [hspec_m.2.1] with q hq
          have hgeo := hq.2.1.1
          have hfin := N26_1.prefixTo_finiteTrace_eq hgeo
          have hsubV : q.1.trace (q.1.exitTime (W m)) ⊆ closure (points (W m)) := by
            rintro w (rfl | ⟨u, hu, rfl⟩)
            · exact subset_closure (hEx.1 m).1.1
            · rcases hu.lt_or_eq with hlt | rfl
              · exact subset_closure (hq.1.2.1 u hlt)
              · have hlim := (hgeo.2.2.1 _ le_rfl).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
                exact mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu => hq.1.2.1 u hu)
          have hsubO : q.1.trace (q.1.exitTime (W m)) ⊆ closure (points (W (m + 1))) :=
            hsubV.trans ((hEx.1 m).2.2.trans subset_closure)
          have hplat : plateau (q.1.trace (q.1.exitTime (W m))) V (g_seq m) 1 :=
            ⟨(hg_seq m).1, (hg_seq m).2.1, (hg_seq m).2.2.1, by
              obtain ⟨W₀, hW₀, hOW₀, hone⟩ := (hg_seq m).2.2.2
              exact ⟨W₀, hW₀, hsubO.trans hOW₀, hone⟩⟩
          have hcl := isClosed_trace q.1 _ hgeo.1 hgeo.2.2.1
          rw [hfin]
          exact (N26_1.plateQ_eq_capacity (hProp_i i).1 hcl hplat).symm
        exact ae_of_ae_map (hMax.2.2 m).1 ((hMax.2.2 m).2.symm ▸ hpair)
      filter_upwards [ae_all_iff.2 hcap_eq, hCm_ae] with y hcap hCy
      simp only [mem_setOf_eq, divergent, E_div]
      have hfun : (fun m => capacity V (Ray.code V y.1 m).finiteTrace) =
          fun m => plateQ V (Cm y m).finiteTrace (g_seq m) := by
        funext m; rw [hcap m, hCy]
      rw [hfun]
    have hE_div_max : ∀ᵐ y ∂maximal p V m_i, y ∈ E_div := by
      have hE_P : ∀ᵐ x ∂P, (γ x i, moveField V (z i) (θ * p.σ) (h x)) ∈ E_div := by
        have hEq_P := ae_of_ae_map (hLaw_i i).1 ((hLaw_i i).2.symm ▸ hE_eq_ae)
        filter_upwards [hdiv_P, hEq_P] with x h1 h2
        exact h2.1 h1
      rw [← (hLaw_i i).2]
      exact (ae_map_iff (hLaw_i i).1 hE_div_m).2 hE_P
    have hRest_eq : (maximal p V m_i).restrict {y | divergent V (Ray.code V y.1)} = maximal p V m_i := by
      rw [Measure.restrict_congr_set (hE_eq_ae.trans (ae_eq_univ.2 (ae_iff.1 hE_div_max))), Measure.restrict_univ]
    rw [hRest_eq] at hidx_ae
    -- Pull `idx_fn (Ray.code V (γ x i)) n = (γ x i n).index ((γ x i n).exitTime (W n))` to `P`!
    have hidx_P : ∀ᵐ x ∂P, idx_fn (Ray.code V (γ x i)) n = (γ x i n).index ((γ x i n).exitTime (W n)) := by
      have h1 : ∀ᵐ y ∂maximal p V m_i, idx_fn (Ray.code V y.1) n = (y.1 n).index ((y.1 n).exitTime (W n)) :=
        hidx_ae.mono fun y hy => congrFun hy n
      exact ae_of_ae_map (hLaw_i i).1 ((hLaw_i i).2.symm ▸ h1)
    -- Therefore `M_fn (Z x i) = m_pair ((γ x i n).exitPath (W n), (γ x i n).index ((γ x i n).exitTime (W n)))` `P`-a.e.!
    have hM_eq_pair : ∀ᵐ x ∂P, M_fn (Z x i) =
        m_pair ((γ x i n).exitPath (W n), (γ x i n).index ((γ x i n).exitTime (W n))) := by
      filter_upwards [hidx_P] with x hx
      dsimp only [M_fn]
      rw [hunshift_eq x, hx]
      rfl
    -- Push the `L²` integral from `P` to `J_n := exitJoint p m_i (W n) V` via `Φ_n : Ω → ExitPair V`!
    let Φ_n : Ω → ExitPair V := fun x => (γ x i n, moveField V (z i) (θ * p.σ) (h x))
    have hΦ_law : HasLawOn P Φ_n (exitJoint p m_i (W n) V) := by
      have hcomp : Φ_n = (fun y : MaxPair V => (y.1 n, y.2)) ∘
          (fun x => (γ x i, moveField V (z i) (θ * p.σ) (h x))) := rfl
      refine ⟨((hLaw_i i).2 ▸ (hMax.2.2 n).1).comp_aemeasurable (hLaw_i i).1, ?_⟩
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable ((hLaw_i i).2 ▸ (hMax.2.2 n).1) (hLaw_i i).1,
        (hLaw_i i).2, (hMax.2.2 n).2]
    let J_n := exitJoint p m_i (W n) V
    haveI : IsProbabilityMeasure J_n := hspec.1.1
    -- Apply `l2_real_error_of_cond_char_all` on `J_n` to `Y q := q.2 ψ`, `m q := M₀ q ψ`, `v q := greenCov (V \ trace) ψ ψ`!
    have hv_J : ∀ᵐ q ∂J_n, 0 ≤ greenCov (points V \ q.1.trace (q.1.exitTime (W n))) ψ ψ ∧
        greenCov (points V \ q.1.trace (q.1.exitTime (W n))) ψ ψ ≤ B := by
      have hnonneg : ∀ᵐ q ∂J_n, 0 ≤ greenCov (points V \ q.1.trace (q.1.exitTime (W n))) ψ ψ := by
        filter_upwards [hspec.2.1] with q hq
        have hcl := isClosed_trace q.1 _ hq.2.1.1.1 hq.2.1.1.2.2.1
        let A : Window := ⟨points V \ q.1.trace (q.1.exitTime (W n)), V.isOpen.sdiff hcl⟩
        exact (N30_2AmbientCov.ambient_cov_bounds (hProp_i i).1.2 (sdiff_subset : A ≤ V) ψ).1
      -- Pull `hcov_P` forward from `P` to `J_n` via `hΦ_law` using Borel `plateQ` / `greenCov`!
      have hB_J : ∀ᵐ q ∂J_n, greenCov (points V \ q.1.trace (q.1.exitTime (W n))) ψ ψ ≤ B := by
        let S_cov : Set Curve := {c : Curve | greenCov (points V \ c.finiteTrace) ψ ψ ≤ B}
        have hS_m : MeasurableSet S_cov :=
          measurableSet_le (N26_1.measurable_greenCov_self_curve (hProp_i i).1 ψ) measurable_const
        have hS_P : ∀ᵐ x ∂P, (γ x i n).exitPath (W n) ∈ S_cov := by
          have hgeo_P := ae_of_ae_map hΦ_law.1 (hΦ_law.2.symm ▸ hspec.2.1)
          filter_upwards [hcov_P, hgeo_P] with x hx hq
          change greenCov (points V \ ((γ x i n).exitPath (W n)).finiteTrace) ψ ψ ≤ B
          rw [N26_1.prefixTo_finiteTrace_eq hq.2.1.1]
          exact hx
        have hS_J : ∀ᵐ q ∂J_n, q.1.exitPath (W n) ∈ S_cov := by
          rw [← hΦ_law.2]
          exact (ae_map_iff hΦ_law.1 (by
            -- Use `hZ_j_aem`!
            have hZm := hZ_j_aem.measurable_mk
            exact hZm hS_m)).2 |> fun _ => by
              have hcomp_aem : AEMeasurable (fun x : Ω => (γ x i n).exitPath (W n)) P :=
                (hΦ_law.2 ▸ hZ_j_aem).comp_aemeasurable hΦ_law.1
              have hmap_eq : J_n.map (fun q : ExitPair V => q.1.exitPath (W n)) =
                  P.map (fun x : Ω => (γ x i n).exitPath (W n)) := by
                rw [← hΦ_law.2, AEMeasurable.map_map_of_aemeasurable (hΦ_law.2 ▸ hZ_j_aem) hΦ_law.1]
              have hae_map : ∀ᵐ c ∂J_n.map (fun q : ExitPair V => q.1.exitPath (W n)), c ∈ S_cov := by
                rw [hmap_eq]
                exact (ae_map_iff hcomp_aem hS_m).2 hS_P
              exact ae_of_ae_map hZ_j_aem hae_map
        filter_upwards [hS_J, hspec.2.1] with q hq hgeo
        have h1 : greenCov (points V \ (q.1.exitPath (W n)).finiteTrace) ψ ψ ≤ B := hq
        rwa [N26_1.prefixTo_finiteTrace_eq hgeo.2.1.1] at h1
      exact hnonneg.and hB_J
    have hRead_le : readSigma J_n (fun q : ExitPair V => (q.1.exitTime (W n), q.1.absolute (q.1.exitTime (W n)))) ≤ inferInstance :=
      MeasurableSpace.generateFrom_le fun _ hS => hS.1
    have hChar_all : ∀ t : ℝ, condExp (readSigma J_n (fun q : ExitPair V => (q.1.exitTime (W n), q.1.absolute (q.1.exitTime (W n))))) J_n
        (fun q => cis (t * q.2 ψ)) =ᵐ[J_n]
        fun q => charGaussian (t * M₀ q ψ) (t ^ 2 * greenCov (points V \ q.1.trace (q.1.exitTime (W n))) ψ ψ) := by
      intro t
      have h1 := hM₀_gg.2.2 (t • ψ)
      refine (h1.symm.trans ?_).symm |> fun _ => ?_
      have heq_l : (fun q : ExitPair V => cis (t * q.2 ψ)) = fun q => cis (q.2 (t • ψ)) := by
        funext q; rw [map_smul, smul_eq_mul]
      rw [heq_l]
      refine h1.trans ?_
      filter_upwards [hspec.2.1] with q hq
      have hcl := isClosed_trace q.1 _ hq.2.1.1.1 hq.2.1.1.2.2.1
      let A : Window := ⟨points V \ q.1.trace (q.1.exitTime (W n)), V.isOpen.sdiff hcl⟩
      have hcov_t : greenCov (points V \ q.1.trace (q.1.exitTime (W n))) (t • ψ) (t • ψ) =
          t ^ 2 * greenCov (points V \ q.1.trace (q.1.exitTime (W n))) ψ ψ := by
        change zeroGFFTestCov A (t • ψ) (t • ψ) = t ^ 2 * zeroGFFTestCov A ψ ψ
        rw [N30_2AmbientCov.ambient_cov_eq_inner (hProp_i i).1.2 (sdiff_subset : A ≤ V),
          N30_2AmbientCov.ambient_cov_eq_inner (hProp_i i).1.2 (sdiff_subset : A ≤ V)]
        have hsm : greenCov (points A) (t • ψ) (t • ψ) = t * greenCov (points A) ψ (t • ψ) :=
          N26_1.ambientCov_smul_left (hProp_i i).1.2 (sdiff_subset : A ≤ V) t ψ (t • ψ)
        have hsym : greenCov (points A) ψ (t • ψ) = greenCov (points A) (t • ψ) ψ := by
          change zeroGFFTestCov A ψ (t • ψ) = zeroGFFTestCov A (t • ψ) ψ
          rw [N30_2AmbientCov.ambient_cov_eq_inner (hProp_i i).1.2 (sdiff_subset : A ≤ V),
            N30_2AmbientCov.ambient_cov_eq_inner (hProp_i i).1.2 (sdiff_subset : A ≤ V), real_inner_comm]
        have hsm2 : greenCov (points A) (t • ψ) ψ = t * greenCov (points A) ψ ψ :=
          N26_1.ambientCov_smul_left (hProp_i i).1.2 (sdiff_subset : A ≤ V) t ψ ψ
        change zeroGFFTestCov A (t • ψ) (t • ψ) = _ at hsm
        rw [← N30_2AmbientCov.ambient_cov_eq_inner (hProp_i i).1.2 (sdiff_subset : A ≤ V),
          ← N30_2AmbientCov.ambient_cov_eq_inner (hProp_i i).1.2 (sdiff_subset : A ≤ V)]
        change greenCov (points A) (t • ψ) (t • ψ) = t ^ 2 * greenCov (points A) ψ ψ
        rw [hsm, hsym, hsm2]; ring
      rw [map_smul, smul_eq_mul, hcov_t]
    have hL2_J := l2_real_error_of_cond_char_all hRead_le hB
      ((measurable_distOn_apply ψ).comp measurable_snd).aemeasurable
      ((measurable_distOn_apply ψ).comp_aemeasurable hM₀_gg.1)
      (fun S hS => hM₀_gg.2.1 ((fun g : Fld V => g ψ) ⁻¹' S) ((measurable_distOn_apply ψ) hS))
      hv_J hChar_all
    -- Rewrite `M₀ q ψ` to `m_pair (exitPath, index) ψ` and pull back along `hΦ_law` to `P`!
    have hDiff_eq_J : (fun q : ExitPair V => (q.2 ψ - M₀ q ψ) ^ 2) =ᵐ[J_n]
        fun q => (q.2 ψ - m_pair (q.1.exitPath (W n), q.1.index (q.1.exitTime (W n))) ψ) ^ 2 := by
      filter_upwards [hM₀_eq] with q hq; rw [hq]
    -- Use `hZ_j_aem.mk` / `hN_j_aem.mk` to get a Borel integrand on `ExitPair V` for `integrable_map_measure`!
    let Zj_m := hZ_j_aem.mk (fun q : ExitPair V => q.1.exitPath (W n))
    let Nj_m := hN_j_aem.mk (fun q : ExitPair V => q.1.index (q.1.exitTime (W n)))
    let F_J : ExitPair V → ℝ := fun q => (q.2 ψ - m_pair (Zj_m q, Nj_m q) ψ) ^ 2
    have hF_J_m : Measurable F_J :=
      (((measurable_distOn_apply ψ).comp measurable_snd).sub
        ((measurable_distOn_apply ψ).comp (hm_pair_m.comp (hZ_j_aem.measurable_mk.prodMk hN_j_aem.measurable_mk)))).pow_const 2
    have hF_J_ae : (fun q : ExitPair V => (q.2 ψ - M₀ q ψ) ^ 2) =ᵐ[J_n] F_J := by
      filter_upwards [hDiff_eq_J, hZ_j_aem.ae_eq_mk, hN_j_aem.ae_eq_mk] with q h1 h2 h3
      dsimp only [F_J]; rw [← h2, ← h3]; exact h1
    have hF_J_int : Integrable F_J J_n := hL2_J.1.congr hF_J_ae
    have hF_J_le : ∫ q, F_J q ∂J_n ≤ B := by rw [← integral_congr_ae hF_J_ae]; exact hL2_J.2
    have hF_P_int : Integrable (F_J ∘ Φ_n) P :=
      (integrable_map_measure hF_J_m.aestronglyMeasurable hΦ_law.1).1 (hΦ_law.2.symm ▸ hF_J_int)
    have hF_P_eq : ∫ x, F_J (Φ_n x) ∂P = ∫ q, F_J q ∂J_n := by
      rw [← hΦ_law.2, integral_map hΦ_law.1 hF_J_m.aestronglyMeasurable]
    have hF_P_ae : (F_J ∘ Φ_n) =ᵐ[P] fun x => (moveField V (z i) (θ * p.σ) (h x) ψ - M_fn (Z x i) ψ) ^ 2 := by
      have hZ_mk_P := ae_of_ae_map hΦ_law.1 (hΦ_law.2.symm ▸ hZ_j_aem.ae_eq_mk)
      have hN_mk_P := ae_of_ae_map hΦ_law.1 (hΦ_law.2.symm ▸ hN_j_aem.ae_eq_mk)
      filter_upwards [hM_eq_pair, hZ_mk_P, hN_mk_P] with x hM hZmk hNmk
      dsimp only [Function.comp_apply, F_J, Φ_n]
      rw [← hZmk, ← hNmk, ← hM]
    exact ⟨hF_P_int.congr hF_P_ae, by rw [← integral_congr_ae hF_P_ae, hF_P_eq]; exact hF_J_le⟩
  choose M_est hM_est_m hM_est_L2 using hPerRay
  -- Step 2: Recover `x ↦ h x f` for any fixed `f : Test b.U`!
  have hRec_test : ∀ f : Test b.U, Recovers P Z (fun x => h x f) := by
    intro f
    -- Pick margin `δ₀ > 0` so `∀ x ∈ tsupport f, closedBall x (3 * δ₀) ⊆ points b.U`.
    obtain ⟨δ_raw, hδ_raw, hδ_sub⟩ := f.hasCompactSupport.isCompact.exists_cthickening_subset_open
      b.U.isOpen f.tsupport_subset
    let δ₀ : ℝ := δ_raw / 4
    have hδ₀ : 0 < δ₀ := by positivity
    have hMargin : ∀ x ∈ tsupport (f : ℂ → ℝ), closedBall x (3 * δ₀) ⊆ points b.U := by
      intro x hx w hw
      refine hδ_sub (Metric.mem_cthickening_of_dist_le w x δ_raw (tsupport (f : ℂ → ℝ)) hx ?_)
      exact (mem_closedBall.1 hw).trans (by dsimp [δ₀]; linarith)
    -- For each `m : ℕ`, construct `ρ_m`, finite partition `{C j | j ∈ F_m}`, exit levels `N j`, and `Est m : (ℕ → OpenPath) → ℝ`.
    let r_seq : ℕ → ℝ := fun m => δ₀ / ((m : ℝ) + 1)
    have hr_pos : ∀ m, 0 < r_seq m := fun m => by dsimp [r_seq]; positivity
    have hr_le : ∀ m, r_seq m ≤ δ₀ := fun m =>
      div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hr_lim : Tendsto r_seq atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat δ₀ |>.comp (tendsto_add_atTop_nat 1) |>.congr fun m => by
        dsimp [r_seq]; push_cast; rfl
    have hρ_ex : ∀ m : ℕ, ∃ a : ℝ, 0 < a ∧ a < r_seq m ∧ ∃ ρ : PlaneTest,
        tsupport (ρ : ℂ → ℝ) ⊆ {w : ℂ | ‖w‖ ∈ Ioo a (r_seq m)} ∧
        (∀ w, 0 ≤ ρ w) ∧ (∫ w, ρ w) = 1 ∧
        (∫ w, (ρ w * ‖w‖) ^ 2) ≤ annulusC0 / ((m : ℝ) + 1) := fun m => by
      obtain ⟨a, ha, har, ρ, hS, h0, hM, hQ⟩ :=
        exists_normalized_annulus_test (U := ⊤) 0 (Nat.succ_pos m) (hr_pos m) (subset_univ _)
      refine ⟨a, ha, har, ρ, by simpa only [sub_zero] using hS, h0, hM, ?_⟩
      simpa [annulusC0, Nat.cast_succ] using hQ
    choose a_seq ha_pos ha_lt ρ_seq hρ_ann hρ_0 hρ_M hρ_Q using hρ_ex
    have hρ_ball : ∀ m, tsupport (ρ_seq m : ℂ → ℝ) ⊆ ball (0 : ℂ) (r_seq m) := fun m w hw => by
      simpa [mem_ball, dist_zero_right] using (hρ_ann m hw).2
    have hU₀ : ∀ x ∈ tsupport (f : ℂ → ℝ), ∀ y ∈ closedBall (0 : ℂ) δ₀, x + y ∈ points b.U := fun x hx y hy =>
      hMargin x hx (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact (mem_closedBall.1 hy).trans (by linarith))
    have hUsub : ∀ m, ∀ x ∈ tsupport (f : ℂ → ℝ), ∀ y ∈ ball (0 : ℂ) (r_seq m), x + y ∈ points b.U :=
      fun m x hx y hy => hU₀ x hx y (closedBall_subset_closedBall (hr_le m) (ball_subset_closedBall hy))
    -- For each `m`, build the finite Borel partition `F_m, C_m` and the estimator `Est_m` with `L²` bound `C_f / (m + 1)`!
    have hEst_ex : ∀ m : ℕ, ∃ Est : (ℕ → OpenPath) → ℝ, Measurable Est ∧
        Integrable (fun x => (Est (Z x) - h x (convolveFullTest f (ρ_seq m) (hρ_ball m) (hUsub m))) ^ 2) P ∧
        ∫ x, (Est (Z x) - h x (convolveFullTest f (ρ_seq m) (hρ_ball m) (hUsub m))) ^ 2 ∂P ≤
          (∫ x, |f x|) ^ 2 * ((2 * π) ^ 3 * (annulusC0 / ((m : ℝ) + 1))) := by
      intro m
      -- Cover compact `tsupport f` by open balls `ball (z j) (a_seq m / 2)` using `hd : denseList b.U z`!
      have hcov : tsupport (f : ℂ → ℝ) ⊆ ⋃ j : ℕ, ball (z j) (a_seq m / 2) := by
        intro x hx
        have hxU : x ∈ points b.U := f.tsupport_subset hx
        have hxCl : x ∈ closure (range z) := hd.2 hxU
        obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.1 hxCl (a_seq m / 2) (half_pos (ha_pos m))
        exact mem_iUnion.2 ⟨j, by simpa [mem_ball, dist_comm] using hj⟩
      obtain ⟨F₀, hF₀⟩ := f.hasCompactSupport.isCompact.elim_finite_subcover
        (fun j => ball (z j) (a_seq m / 2)) (fun _ => isOpen_ball) hcov
      -- Disjointify `F₀` in natural-number order into Borel cells `C j ⊆ tsupport f ∩ ball (z j) (a_seq m / 2)`!
      let C : ℕ → Set ℂ := fun j =>
        (tsupport (f : ℂ → ℝ) ∩ ball (z j) (a_seq m / 2)) \ ⋃ i ∈ F₀.filter (· < j), ball (z i) (a_seq m / 2)
      let F : Finset ℕ := F₀.filter (fun j => (C j).Nonempty)
      have hCm : ∀ j ∈ F, MeasurableSet (C j) := fun j _ =>
        ((isClosed_tsupport _).measurableSet.inter measurableSet_ball).diff
          (MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => measurableSet_ball)
      have hCsub : ∀ j ∈ F, C j ⊆ tsupport (f : ℂ → ℝ) := fun j _ _ hx => hx.1.1
      have hDisj : PairwiseDisjoint (F : Set ℕ) C := by
        intro i hi j hj hij
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hxj.2 (mem_biUnion (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, hlt⟩) hxi.1.2)
        · exact hxi.2 (mem_biUnion (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).1, hgt⟩) hxj.1.2)
      have hUnion : ⋃ j ∈ F, C j = tsupport (f : ℂ → ℝ) := by
        ext x; constructor
        · rintro hx; obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx; exact hxj.1.1
        · intro hx
          have hex : ∃ j : ℕ, j ∈ F₀ ∧ x ∈ ball (z j) (a_seq m / 2) := by
            obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hF₀ hx); exact ⟨j, hj, hxj⟩
          let j₀ := Nat.find hex
          have hj₀ := Nat.find_spec hex
          have hxj₀ : x ∈ C j₀ := by
            refine ⟨⟨hx, hj₀.2⟩, ?_⟩
            intro hmem
            obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hmem
            exact Nat.find_min hex (Finset.mem_filter.1 hi).2 ⟨(Finset.mem_filter.1 hi).1, hxi⟩
          exact mem_iUnion₂.2 ⟨j₀, Finset.mem_filter.2 ⟨hj₀.1, ⟨x, hxj₀⟩⟩, hxj₀⟩
      -- For each `j ∈ F`, pick `N j : ℕ` so `closedBall 0 (2 * δ₀) ⊆ points (exhauster (around b.U (z j)) (N j))`!
      have hN_ex : ∀ j ∈ F, ∃ N : ℕ, closedBall (0 : ℂ) (2 * δ₀) ⊆ points (exhauster (around b.U (z j)) N) := by
        intro j hj
        obtain ⟨x₀, hx₀C⟩ := (Finset.mem_filter.1 hj).2
        have hball_U : closedBall (z j) (2 * δ₀) ⊆ points b.U := fun w hw => by
          refine hMargin x₀ hx₀C.1.1 ?_
          have h1 : dist w (z j) ≤ 2 * δ₀ := mem_closedBall.1 hw
          have h2 : dist (z j) x₀ < a_seq m / 2 := by rw [dist_comm]; exact mem_ball.1 hx₀C.1.2
          have h3 : a_seq m / 2 < δ₀ := by linarith [ha_lt m, hr_le m, ha_pos m]
          exact mem_closedBall.2 ((dist_triangle w (z j) x₀).trans (by linarith))
        have hball_V : closedBall (0 : ℂ) (2 * δ₀) ⊆ points (around b.U (z j)) := by
          rw [hV_pts j]
          intro u hu
          refine hball_U ?_
          simpa [mem_closedBall, dist_eq_norm] using hu
        have hEx := exhauster_spec_of_premise (hExitPrem j)
        have hcovN : closedBall (0 : ℂ) (2 * δ₀) ⊆ ⋃ n : ℕ, points (exhauster (around b.U (z j)) n) := by
          rwa [hEx.2]
        obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) (2 * δ₀)).elim_finite_subcover
          (fun n => points (exhauster (around b.U (z j)) n))
          (fun n => (exhauster (around b.U (z j)) n).isOpen) hcovN
        have hmono : Monotone (fun n => points (exhauster (around b.U (z j)) n)) :=
          monotone_nat_of_le_succ fun n => subset_closure.trans (hEx.1 n).2.2
        refine ⟨t.sup id, fun u hu => ?_⟩
        obtain ⟨n, hn, hun⟩ := mem_iUnion₂.1 (ht hu)
        exact hmono (Finset.le_sup (f := id) hn) hun
      choose N_fn hN_fn using fun j : {j // j ∈ F} => hN_ex j.1 j.2
      -- Define cell tests `ψ j : Test b.U` and their translated pullbacks `ψ_V j : Test (around b.U (z j))`.
      let ψ : {j // j ∈ F} → Test b.U := fun j =>
        convolveCellTest f (ρ_seq m) (hCm j.1 j.2) (hCsub j.1 j.2) (hρ_ball m) (hUsub m)
      let ψ_V : {j // j ∈ F} → Test (around b.U (z j.1)) := fun j =>
        pullTranslateTest (z j.1) (hV_pts j.1) (ψ j)
      let Est : (ℕ → OpenPath) → ℝ := fun zpath =>
        ∑ j ∈ F.attach, (M_est j.1 (N_fn j) (zpath j.1) (ψ_V j) - θ * p.σ * mass (ψ j))
      have hEst_m : Measurable Est :=
        Finset.measurable_sum _ fun j _ =>
          ((measurable_distOn_apply (ψ_V j)).comp ((hM_est_m j.1 (N_fn j)).comp (measurable_pi_apply j.1))).sub
            measurable_const
      -- Per-cell `L²` bound via `hM_est_L2` + `greenCov_convolveCell_le` inside `around b.U (z j)`!
      let M_var : ℝ := (2 * π) ^ 3 * (annulusC0 / ((m : ℝ) + 1))
      have hM_var : 0 ≤ M_var := mul_nonneg (by positivity) (div_nonneg annulusC0_nonneg (by positivity))
      have hCell_L2 : ∀ j ∈ F.attach,
          Integrable (fun x => (moveField (around b.U (z j.1)) (z j.1) (θ * p.σ) (h x) (ψ_V j) -
            M_est j.1 (N_fn j) (Z x j.1) (ψ_V j)) ^ 2) P ∧
          ∫ x, (moveField (around b.U (z j.1)) (z j.1) (θ * p.σ) (h x) (ψ_V j) -
            M_est j.1 (N_fn j) (Z x j.1) (ψ_V j)) ^ 2 ∂P ≤ ((∫ x in C j.1, |f x|) * Real.sqrt M_var) ^ 2 := by
        intro j _
        let V := around b.U (z j.1)
        let n := N_fn j
        have hB0 : 0 ≤ ((∫ x in C j.1, |f x|) * Real.sqrt M_var) ^ 2 := sq_nonneg _
        refine hM_est_L2 j.1 n (ψ_V j) _ hB0 ?_
        -- Show `greenCov (V \ trace) (ψ_V j) (ψ_V j) ≤ (∫_{C j} |f|)^2 * M_var` `P`-a.e.!
        have hEx := exhauster_spec_of_premise (hExitPrem j.1)
        have hMax := maximal_spec_of_premise (hExitPrem j.1)
        have hspec := N26_1.exitJoint_spec_of_premise (hExitPrem j.1).2.2 (hEx.1 n).1
        have hPath_P : ∀ᵐ x ∂P, (γ x j.1 n).stoppedAt (exhauster V n) ∧
            (γ x j.1 n).admissibleTo ((γ x j.1 n).exitTime (exhauster V n)) := by
          have h1 : ∀ᵐ y ∂maximal p V (fun w => b.m (w + z j.1) + θ * p.σ),
              (y.1 n).stoppedAt (exhauster V n) ∧ (y.1 n).admissibleTo ((y.1 n).exitTime (exhauster V n)) :=
            ae_of_ae_map (hMax.2.2 n).1 ((hMax.2.2 n).2.symm ▸ (hspec.2.1.mono fun _ h => ⟨h.1, h.2.1⟩))
          exact ae_of_ae_map (hLaw_i j.1).1 ((hLaw_i j.1).2.symm ▸ h1)
        filter_upwards [hPath_P] with x ⟨hstop, hadm⟩
        let K_tr := (γ x j.1 n).trace ((γ x j.1 n).exitTime (exhauster V n))
        have hK_cl : IsClosed K_tr := isClosed_trace _ _ hadm.1.1 hadm.1.2.2.1
        -- Express `ψ_V j` as `convolveCellTest f_V (ρ_seq m) C_V` on `V`!
        let f_V : Test V := pullTranslateTest (z j.1) (hV_pts j.1) f
        let C_V : Set ℂ := (· + z j.1) ⁻¹' C j.1
        have hCV_m : MeasurableSet C_V := (measurable_add_const (z j.1)) (hCm j.1 j.2)
        have hCV_sub : C_V ⊆ tsupport (f_V : ℂ → ℝ) := by
          change (· + z j.1) ⁻¹' C j.1 ⊆ tsupport (fun u : ℂ => f (u + z j.1))
          rw [tsupport_comp_add_right]
          exact preimage_mono (hCsub j.1 j.2)
        have hUsub_V : ∀ u ∈ tsupport (f_V : ℂ → ℝ), ∀ y ∈ ball (0 : ℂ) (r_seq m), u + y ∈ points V := by
          intro u hu y hy
          rw [hV_pts j.1]
          change u + y + z j.1 ∈ points b.U
          rw [show u + y + z j.1 = (u + z j.1) + y by ring]
          have hu' : u + z j.1 ∈ tsupport (f : ℂ → ℝ) := by
            change u ∈ tsupport (fun w => f (w + z j.1)) at hu
            rwa [tsupport_comp_add_right] at hu
          exact hUsub m (u + z j.1) hu' y hy
        have hψV_eq : ψ_V j = convolveCellTest f_V (ρ_seq m) hCV_m hCV_sub (hρ_ball m) hUsub_V := by
          ext w
          change ∫ u in C j.1, f u * ρ_seq m (w + z j.1 - u) = ∫ v in C_V, f (v + z j.1) * ρ_seq m (w - v)
          rw [← integral_indicator (hCm j.1 j.2), ← integral_indicator hCV_m]
          have hind : C_V.indicator (fun v => f (v + z j.1) * ρ_seq m (w - v)) =
              fun v => (C j.1).indicator (fun u => f u * ρ_seq m (w + z j.1 - u)) (v + z j.1) := by
            funext v; simp only [Set.indicator_apply, C_V, mem_preimage]
            split_ifs
            · congr 2; ring
            · rfl
          rw [hind, integral_add_right_eq_self]
        -- Check `K_tr` crosses every circle `sphere u s` (`s ∈ Ioo (a_seq m) (r_seq m)`) for every `u ∈ C_V`!
        have hK_cross : ∀ u ∈ C_V, ∀ s ∈ Ioo (a_seq m) (r_seq m), ∃ w ∈ sphere u s, w ∈ K_tr := by
          intro u hu s hs
          -- `0 ∈ K_tr` has `dist 0 u < a_seq m / 2 < s`, and exit point `w_ex ∈ K_tr` lies outside `closedBall 0 (2 * δ₀)`
          -- so `dist w_ex u ≥ 2 * δ₀ - a_seq m / 2 > r_seq m > s`!
          have hu_norm : ‖u‖ < a_seq m / 2 := by
            have h1 : u + z j.1 ∈ ball (z j.1) (a_seq m / 2) := hu.1.2
            simpa [mem_ball, dist_eq_norm] using h1
          have hw_ex_out : ¬ (γ x j.1 n).η ((γ x j.1 n).exitTime (exhauster V n)) ∈ closedBall (0 : ℂ) (2 * δ₀) :=
            fun hmem => hstop.1 (hN_fn j hmem)
          have hw_ex_gt : 2 * δ₀ < ‖(γ x j.1 n).η ((γ x j.1 n).exitTime (exhauster V n))‖ := by
            simpa [mem_closedBall, dist_zero_right] using hw_ex_out
          have hpc_tr : IsPreconnected K_tr := by
            have hraw_img := range_prefixRaw (γ x j.1 n).η 0 ((γ x j.1 n).exitTime (exhauster V n)) hadm.1.2.2.1 hadm.1.1
            have himg : (prefixParam (γ x j.1 n).η 0 ((γ x j.1 n).exitTime (exhauster V n))) '' univ = K_tr := by
              rw [image_univ]; ext q
              have := congrArg (fun S : Set Sph => pt q ∈ S) hraw_img
              simpa [OnePoint.coe_injective.mem_set_image, prefixRaw] using this
            rw [← himg]
            exact isPreconnected_univ.image _
              ((N30_1PrefixParts.continuousOn_prefixParam hadm.1.2.2.1 hadm.1.1).comp_continuous
                continuous_subtype_val (fun u => u.2)).continuousOn
          have himg_ord := (hpc_tr.image (fun w : ℂ => dist w u) (continuous_id.dist continuous_const).continuousOn).ordConnected
          have hm1 : dist (0 : ℂ) u ∈ (fun w : ℂ => dist w u) '' K_tr := ⟨0, Or.inl rfl, rfl⟩
          have hm2 : dist ((γ x j.1 n).η ((γ x j.1 n).exitTime (exhauster V n))) u ∈ (fun w : ℂ => dist w u) '' K_tr :=
            ⟨(γ x j.1 n).η ((γ x j.1 n).exitTime (exhauster V n)), Or.inr ⟨_, le_rfl, rfl⟩, rfl⟩
          have hd1 : dist (0 : ℂ) u ≤ s := by rw [dist_zero_left]; linarith [hs.1, ha_pos m]
          have hd2 : s ≤ dist ((γ x j.1 n).η ((γ x j.1 n).exitTime (exhauster V n))) u := by
            have htri := norm_sub_norm_le ((γ x j.1 n).η ((γ x j.1 n).exitTime (exhauster V n))) u
            rw [dist_eq_norm]
            linarith [hs.2, hr_le m, ha_lt m, ha_pos m]
          obtain ⟨w, hwK, hws⟩ := himg_ord.out hm1 hm2 ⟨hd1, hd2⟩
          exact ⟨w, mem_sphere.2 hws, hwK⟩
        rw [hψV_eq]
        have hcov := greenCov_convolveCell_le (hProp_i j.1).1 hK_cl f_V (ρ_seq m) hCV_m hCV_sub
          (ha_pos m) (hρ_ann m) hUsub_V hK_cross
        have hint_eq : ∫ u in C_V, |f_V u| = ∫ u in C j.1, |f u| := by
          rw [← integral_indicator hCV_m, ← integral_indicator (hCm j.1 j.2)]
          have hind : C_V.indicator (fun u => |f_V u|) = fun u => (C j.1).indicator (fun v => |f v|) (u + z j.1) := by
            funext u; simp [Set.indicator_apply, C_V, f_V, pullTranslateTest]
          rw [hind, integral_add_right_eq_self]
        rw [hint_eq] at hcov
        refine hcov.trans ?_
        rw [mul_pow, Real.sq_sqrt hM_var]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hρ_Q m) (by positivity)) (sq_nonneg _)
      -- Combine across `j ∈ F.attach` using `l2_finset_sum_le`!
      have hDiff_sum : ∀ x : Ω, Est (Z x) - h x (convolveFullTest f (ρ_seq m) (hρ_ball m) (hUsub m)) =
          ∑ j ∈ F.attach, (-(moveField (around b.U (z j.1)) (z j.1) (θ * p.σ) (h x) (ψ_V j) -
            M_est j.1 (N_fn j) (Z x j.1) (ψ_V j))) := by
        intro x
        rw [← sum_convolveCellTest_eq_full f (ρ_seq m) (hρ_ball m) (hUsub m) hCm hCsub hDisj hUnion,
          map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [eval_eq_moveField_sub (z j.1) (θ * p.σ) (hV_pts j.1) (h x) (ψ j)]
        ring
      have hSum := l2_finset_sum_le (s := F.attach)
        (g := fun j x => -(moveField (around b.U (z j.1)) (z j.1) (θ * p.σ) (h x) (ψ_V j) -
          M_est j.1 (N_fn j) (Z x j.1) (ψ_V j)))
        (b := fun j => (∫ x in C j.1, |f x|) * Real.sqrt M_var)
        (fun j _ => mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (Real.sqrt_nonneg _))
        (fun j _ => by
          have hm1 : AEMeasurable (fun x => moveField (around b.U (z j.1)) (z j.1) (θ * p.σ) (h x) (ψ_V j)) P :=
            ((measurable_distOn_apply (ψ_V j)).comp measurable_snd).comp_aemeasurable (hLaw_i j.1).1
          have hm2 : AEMeasurable (fun x => M_est j.1 (N_fn j) (Z x j.1) (ψ_V j)) P :=
            ((measurable_distOn_apply (ψ_V j)).comp ((hM_est_m j.1 (N_fn j)).comp (measurable_pi_apply j.1))).comp_aemeasurable hZ_aem
          exact (hm1.sub hm2).neg.aestronglyMeasurable)
        (fun j hj => by
          have h := hCell_L2 j hj
          simpa only [neg_sq] using h)
      have hB_sum : ∑ j ∈ F.attach, (∫ x in C j.1, |f x|) * Real.sqrt M_var = (∫ x, |f x|) * Real.sqrt M_var := by
        rw [← Finset.sum_mul, Finset.sum_attach F (fun j => ∫ x in C j, |f x|)]
        have hint_abs : ∀ j ∈ F, IntegrableOn (fun x => |f x|) (C j) := fun j _ =>
          (f.continuous.abs.integrable_of_hasCompactSupport f.hasCompactSupport.abs).integrableOn
        rw [← integral_biUnion_finset F hCm hDisj hint_abs, hUnion,
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]]
      refine ⟨Est, hEst_m, ?_, ?_⟩
      · simpa only [← hDiff_sum] using hSum.1
      · have hle := hSum.2
        rw [hB_sum, mul_pow, Real.sq_sqrt hM_var] at hle
        simpa only [← hDiff_sum] using hle
    choose Est hEst_m hEst_int hEst_le using hEst_ex
    refine recovers_real_of_l2_approx_tendsto hZ_aem
      (fun m => (measurable_distOn_apply _).comp_aemeasurable hs.2.2.2.1.1)
      (ae_of_all _ fun x => tendsto_convolveFull_eval f hδ₀ hU₀ ρ_seq hρ_0 hρ_M r_seq hr_le hr_lim hρ_ball (h x))
      Est hEst_m hEst_int ?_
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hEst_le ?_
    have h1 : Tendsto (fun m : ℕ => ((∫ x, |f x|) ^ 2 * (2 * π) ^ 3 * annulusC0) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1) |>.congr fun m => by
        push_cast; rfl
    exact h1.congr fun m => by ring
  -- Step 3: Assemble `f = LQGMetric.comb b.U c` across countable `c : CoordJ` via `LQGMetric.pairJInv b.U`!
  choose _ R_c hR_c_m hR_c_ae using fun c : CoordJ => hRec_test (LQGMetric.comb b.U c)
  let R : (ℕ → OpenPath) → Fld b.U := fun zpath => LQGMetric.pairJInv b.U (fun c => R_c c zpath)
  have hR_m : Measurable R :=
    (LQGMetric.measurable_pairJInv b.U).comp (measurable_pi_lambda _ hR_c_m)
  refine ⟨hZ_aem, R, hR_m, ?_⟩
  filter_upwards [ae_all_iff.2 hR_c_ae] with x hx
  dsimp only [R]
  have hfun : (fun c => R_c c (Z x)) = LQGMetric.pairJ b.U (h x) := funext hx
  rw [hfun, LQGMetric.pairJInv_pairJ]

end IGBlueprint.Lib.N26_3

