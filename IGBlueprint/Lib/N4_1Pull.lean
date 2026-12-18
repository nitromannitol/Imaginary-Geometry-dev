import IGBlueprint.Lib.N4_1CorrA
import SmallGammaGeodesics.CC.Pullback
import SupercriticalConformalCovariance.ZBConformal.GFFLaw

/-! # Node 4.1: the pulled-back side of the corridor comparison (IG.tex 1449-1479)

* `imgWin`, `bij_imgWin`: the image window of an injective holomorphic map.
* `pullAdd_unique`, **`pullAdd_eq_pull`**: `pullAdd Ob f g T` is the restriction to `Ob` of the
  conformal pullback of `T` from the image window, plus `g`.
* `pull_rep`: the pullback of a represented distribution is represented by the composition.
* `BV U W f Ob`: the boundary vanishing along `f` of the harmonic part of the Markov decomposition
  of a zero-boundary field of `U` along `W` (statement V1 of report 2321).
* **`equivalent_pull`**: a field of mean `m` on any `ZBAdmissible` window `U`, read through an
  injective holomorphic chart `f` of a corridor `O ⊆ H` and observed in `Ob`, is equivalent to the
  reference law `ref O Ob (m ∘ f − σ a)`, given `BV`.
* **`vside_of_bv`**: `VSide q` from `BV` for every fitting corridor.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N4_1

open IGBlueprint LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N25_2
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

section Pull

variable {O Ob U : Window} {f : ℂ → ℂ}

/-- The image window of an injective holomorphic map. -/
def imgWin (O : Window) (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (points O))
    (hi : InjOn f (points O)) : Window :=
  ⟨f '' points O, SmallGammaGeodesics.CC.isOpen_image_conf O.isOpen hd hi⟩

theorem bij_imgWin (hd : DifferentiableOn ℂ f (points O)) (hi : InjOn f (points O)) :
    IsConformalBijection f (O : Set ℂ) (imgWin O f hd hi : Set ℂ) :=
  ⟨hd, hi.bijOn_image⟩

theorem confPush_apply_image (hd : DifferentiableOn ℂ f (points O)) (hi : InjOn f (points O))
    (hd0 : ∀ z ∈ points O, deriv f z ≠ 0) (ψ : Test O) {z : ℂ} (hz : z ∈ points O) :
    confPushTest (bij_imgWin hd hi) ψ (f z) * ‖deriv f z‖ ^ 2 = ψ z := by
  have hinv : ∀ z ∈ points O, Function.invFunOn f (points O) (f z) = z :=
    fun z hz => hi.leftInvOn_invFunOn hz
  have hderiv : deriv (Function.invFunOn f (points O)) (f z) = (deriv f z)⁻¹ := by
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv O.isOpen hd hi hinv ⟨z, hz, rfl⟩
    rw [hinv z hz] at h
    exact h.deriv
  change ((imgWin O f hd hi : Set ℂ)).indicator (fun y => ‖deriv (Function.invFunOn f (points O))
    y‖ ^ 2 * ψ (Function.invFunOn f (points O) y)) (f z) * _ = _
  rw [indicator_of_mem (show f z ∈ (imgWin O f hd hi : Set ℂ) from ⟨z, hz, rfl⟩), hderiv,
    hinv z hz, norm_inv]
  have hn : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 (hd0 z hz)
  field_simp

theorem pullAdd_unique {g : ℂ → ℝ} {T : Fld U} {k₁ k₂ : Fld Ob}
    (hd0 : ∀ z ∈ points Ob, deriv f z ≠ 0) (h₁ : PullAdd f g T k₁) (h₂ : PullAdd f g T k₂) :
    k₁ = k₂ := by
  refine fld_ext fun φ => ?_
  obtain ⟨ψ₁, hs₁, hv₁, he₁⟩ := h₁ φ
  obtain ⟨ψ₂, hs₂, hv₂, he₂⟩ := h₂ φ
  have hψ : ψ₁ = ψ₂ := by
    ext y
    by_cases hy : y ∈ f '' points Ob
    · obtain ⟨z, hz, rfl⟩ := hy
      have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 z hz))
      exact mul_right_cancel₀ hn ((hv₁ z hz).trans (hv₂ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hs₁ h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hy (hs₂ h'))]
  rw [he₁, he₂, hψ]

/-- **`pullAdd` through the image window.** -/
theorem pullAdd_eq_pull {g : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points O))
    (hi : InjOn f (points O)) (hWU : imgWin O f hd hi ≤ U) (hObO : Ob ≤ O)
    (hd0 : ∀ z ∈ points O, deriv f z ≠ 0) (hg : LocallyIntegrableOn g (points Ob)) (T : Fld U) :
    pullAdd Ob f g T = restrictField Ob (distPullback (bij_imgWin hd hi)
      (restrictDist (imgWin O f hd hi) T)) + regular Ob g := by
  set W := imgWin O f hd hi
  set hb := bij_imgWin hd hi
  have hP : PullAdd f g T (restrictField Ob (distPullback hb (restrictDist W T)) + regular Ob g) := by
    intro φ
    set ψ : Test U := testIncl W U (confPushTest hb (testIncl Ob O φ)) with hψ
    have hval : ∀ y, ψ y = confPushTest hb (testIncl Ob O φ) y := fun y => by
      rw [hψ, coe_testIncl hWU]
    have himg : ∀ z ∈ points O, ψ (f z) * ‖deriv f z‖ ^ 2 = φ z := fun z hz => by
      rw [hval, confPush_apply_image hd hi hd0 _ hz, coe_testIncl hObO]
    refine ⟨ψ, ?_, fun z hz => himg z (hObO hz), ?_⟩
    · have hK : IsCompact (f '' tsupport φ) :=
        φ.hasCompactSupport.isCompact.image_of_continuousOn
          (hd.continuousOn.mono (φ.tsupport_subset.trans hObO))
      have hsupp : Function.support ψ ⊆ f '' tsupport φ := by
        intro y hy
        have hyW : y ∈ points W := by
          by_contra h
          apply hy
          rw [hval]
          exact image_eq_zero_of_notMem_tsupport (fun h' =>
            h ((confPushTest hb (testIncl Ob O φ)).tsupport_subset h'))
        obtain ⟨x, hx, rfl⟩ := hyW
        refine ⟨x, subset_tsupport _ ?_, rfl⟩
        intro h0
        have := himg x hx
        rw [h0] at this
        exact hy (by
          have hn : ‖deriv f x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 x hx))
          exact (mul_eq_zero.1 this).resolve_right hn)
      exact (closure_minimal hsupp hK.isClosed).trans (image_mono φ.tsupport_subset)
    · show (restrictField Ob (distPullback hb (restrictDist W T))) φ + regular Ob g φ = _
      rw [restrictField_eq hObO, restrictDist_apply, distPullback_apply, restrictDist_apply,
        regular_apply hg]
  have hspec : PullAdd f g T (pullAdd Ob f g T) := by
    unfold pullAdd
    exact Classical.epsilon_spec (p := PullAdd f g T) ⟨_, hP⟩
  exact pullAdd_unique (fun z hz => hd0 z (hObO hz)) hspec hP

/-- The pullback of a represented distribution is represented by the composition. -/
theorem pull_rep (hd : DifferentiableOn ℂ f (points O)) (hi : InjOn f (points O))
    {k : Fld (imgWin O f hd hi)} {u : ℂ → ℝ}
    (hk : ∀ φ : Test (imgWin O f hd hi), k φ = ∫ y, u y * φ y)
    (hu : LocallyIntegrableOn (fun z => u (f z)) (points O)) :
    distPullback (bij_imgWin hd hi) k = regular O fun z => u (f z) := by
  refine fld_ext fun ψ => ?_
  rw [distPullback_apply, hk, regular_apply hu, integral_mul_confPushTest]

theorem distPullback_add' (hd : DifferentiableOn ℂ f (points O)) (hi : InjOn f (points O))
    (k₁ k₂ : Fld (imgWin O f hd hi)) :
    distPullback (bij_imgWin hd hi) (k₁ + k₂) =
      distPullback (bij_imgWin hd hi) k₁ + distPullback (bij_imgWin hd hi) k₂ :=
  fld_ext fun _ => rfl

end Pull

/-! ### The comparison through a chart -/

/-- **Boundary vanishing along a chart** (statement V1): for every Markov decomposition of a
zero-boundary field of `U` along `W`, almost surely the harmonic part read through `f` tends to `0`
at the contact segments of `Ob`. -/
def BV (U W : Window) (f : ℂ → ℂ) (Ob : Window) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h hW : Ω → Fld U},
    IsZeroBoundaryGFF U h P → IsMarkovDecomposition W U h hW P →
    ∀ᵐ ω ∂P, ∀ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points W) →
      (∀ φ : Test W, restrictDist W (h ω - hW ω) φ = ∫ x, g x * φ x) →
      ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
        ∀ t ∈ Ioo (x - r) (x + r), Tendsto (fun z => g (f z)) (𝓝[H] (t : ℂ)) (𝓝 0)

/-- **The comparison through a chart.** -/
theorem equivalent_pull {O Ob U : Window} {m : ℂ → ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ} {σ : ℝ}
    (hUZ : ZBAdmissible U) (hm : ContinuousOn m (points U))
    (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    (hne : (points Ob).Nonempty)
    (hcon : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points O)
    (hd : DifferentiableOn ℂ f (points O)) (hi : InjOn f (points O))
    (hfU : MapsTo f (points O) (points U)) (hd0 : ∀ z ∈ points O, deriv f z ≠ 0)
    (ha : ContinuousOn a (points O)) (hBV : BV U (imgWin O f hd hi) f Ob) :
    Equivalent ((gffLaw U m).map (coordField Ob f a σ))
      (ref O Ob fun z => m (f z) - σ * a z) := by
  set W := imgWin O f hd hi with hWdef
  set hb := bij_imgWin hd hi
  have hWU : W ≤ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hfU hz
  have hObW : Ob ≤ O := fun z hz => hObO hz
  have hOZ : ZBAdmissible O := zbAdmissible_of_subset_H hOH
  have hml : LocallyIntegrableOn m (points U) := hm.locallyIntegrableOn U.isOpen.measurableSet
  have := isProbabilityMeasure_gffLaw hUZ hml
  set μ := gffLaw U m with hμ
  set A : Fld U → Fld U := fun T => T - regular U m with hAdef
  have hA : IsZeroBoundaryGFF U A μ := isZeroBoundaryGFF_gffLaw hUZ hml
  have hAm : Measurable A := hA.measurable
  obtain ⟨G, hGm, hG⟩ := exists_markovMap hWU hUZ
  have hdec := hG hA
  set Z : Fld U → Fld O := fun T => distPullback hb (restrictDist W (G (A T))) with hZdef
  set K : Fld U → Fld O := fun T => distPullback hb (restrictDist W (A T - G (A T))) with hKdef
  have hpm : Measurable fun k : Fld W => distPullback hb k := measurable_distPullback hb
  have hZm : Measurable Z := hpm.comp ((measurable_restrictDist W).comp (hGm.comp hAm))
  have hsub : Measurable fun T : Fld U => A T - G (A T) :=
    measurable_distOn_iff.2 fun φ =>
      ((measurable_distOn_apply φ).comp hAm).sub ((measurable_distOn_apply φ).comp (hGm.comp hAm))
  have hKm : Measurable K := hpm.comp ((measurable_restrictDist W).comp hsub)
  have hZ : IsZeroBoundaryGFF O Z μ := isZeroBoundaryGFF_distPullback hb hdec.isZeroBoundaryGFF
  have hind : IndepFun Z K μ :=
    hdec.indepFun.comp (hpm.comp (measurable_restrictDist W))
      (hpm.comp (measurable_restrictDist W))
  have hrO : Measurable (restrictField (U := O) Ob) := measurable_restrictField hObW
  have : MeasurableAdd₂ (Fld Ob) := measurableAdd₂_fld
  have hΦ : Measurable fun p : Fld O × Fld O => restrictField Ob p.1 + restrictField Ob p.2 :=
    (hrO.comp measurable_fst).add (hrO.comp measurable_snd)
  have hfib : ∀ᵐ T ∂μ, Equivalent ((μ.map Z).map fun z => restrictField Ob (z, K T).1 +
      restrictField Ob (z, K T).2) ((μ.map Z).map (restrictField Ob)) := by
    filter_upwards [hdec.ae_harmonic, hBV hA hdec] with T ⟨g, hg, hgT⟩ hT
    have hgc : ContinuousOn g (points W) := continuousOn_of_harmonic hg
    have hgf : ContinuousOn (fun z => g (f z)) (points O) :=
      hgc.comp hd.continuousOn fun z hz => ⟨z, hz, rfl⟩
    have hgfh : InnerProductSpace.HarmonicOnNhd (fun z => g (f z)) (points O) := fun z hz =>
      harmonicAt_comp (hg (f z) ⟨z, hz, rfl⟩) (hd.analyticAt (O.isOpen.mem_nhds hz))
    have hloc : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
        ball (x : ℂ) r ∩ H ⊆ points O ∧
        ∀ t ∈ Ioo (x - r) (x + r), Tendsto (fun z => g (f z)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
      intro x hx
      obtain ⟨r₁, hr₁, hsub⟩ := hcon x hx
      obtain ⟨r₂, hr₂, hlim⟩ := hT g hg hgT x hx
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz =>
        hsub ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩, fun t ht => hlim t ⟨?_, ?_⟩⟩
      · linarith [ht.1, min_le_right r₁ r₂]
      · linarith [ht.2, min_le_right r₁ r₂]
    obtain ⟨G', hG'c, hG'eq⟩ := exists_halfCut hOH hObO hObc hclO hgfh hloc
    have hgl : LocallyIntegrableOn (fun z => g (f z)) (points Ob) :=
      (hgf.mono hObO).locallyIntegrableOn Ob.isOpen.measurableSet
    have hG'l : LocallyIntegrableOn G' (points O) :=
      (hG'c.smooth.continuousOn.mono hOH).locallyIntegrableOn O.isOpen.measurableSet
    have hKT : K T = regular O fun z => g (f z) :=
      pull_rep hd hi hgT (hgf.locallyIntegrableOn O.isOpen.measurableSet)
    have hKT' : restrictField Ob (K T) = restrictField Ob (regular O G') := by
      rw [hKT, restrictField_regular hObW (hgf.locallyIntegrableOn O.isOpen.measurableSet),
        restrictField_regular hObW hG'l]
      exact regular_congr hgl (hG'l.mono_set hObO) fun z hz => (hG'eq z hz).symm
    have e : (fun z : Fld O => restrictField Ob (z, K T).1 + restrictField Ob (z, K T).2) =
        restrictField Ob ∘ fun z => z + regular O G' := by
      funext z
      simp only [Function.comp, restrictField_add hObW, hKT']
    rw [e, ← Measure.map_map hrO (measurable_add_fld _)]
    exact N25_2.equivalent_map hrO
      (equivalent_shift_half hOH (hne.mono hObO) hZ hG'c)
  have hmix := equivalent_map_indep hZm hKm hind hΦ hrO hfib
  have hc := N25_2.equivalent_map
    (measurable_add_fld (regular Ob fun z => m (f z) - σ * a z)) hmix
  -- the reading of a field through the chart
  have hmf : ContinuousOn (fun z => m (f z)) (points O) :=
    hm.comp hd.continuousOn hfU
  have hs : ContinuousOn (fun z => -σ * a z) (points Ob) :=
    (continuousOn_const.mul ha).mono hObO
  have hsplit : ∀ T, coordField Ob f a σ T =
      restrictField Ob (Z T) + restrictField Ob (K T) + regular Ob fun z => m (f z) - σ * a z :=
    fun T => by
    unfold coordField
    rw [pullAdd_eq_pull hd hi hWU hObW hd0 (hs.locallyIntegrableOn Ob.isOpen.measurableSet),
      ← restrictField_add hObW]
    have hT : T = (G (A T) + (A T - G (A T))) + regular U m := by
      simp only [hAdef]; abel
    have hreg : distPullback hb (restrictDist W (regular U m)) = regular O fun z => m (f z) :=
      pull_rep hd hi (fun φ => by
        rw [restrictDist_apply, regular_apply hml]
        congr 1
        funext y
        rw [coe_testIncl hWU]) (hmf.locallyIntegrableOn O.isOpen.measurableSet)
    conv_lhs => rw [hT]
    rw [N25_2.restrictDist_add, distPullback_add', hreg, restrictField_add hObW,
      restrictField_regular hObW (hmf.locallyIntegrableOn O.isOpen.measurableSet), add_assoc]
    congr 1
    · have h1 := regular_add_sub (V := Ob) (s₁ := fun z => m (f z) - σ * a z)
        (s₂ := fun z => m (f z)) ((hmf.mono hObO).sub ((continuousOn_const.mul ha).mono hObO))
        (hmf.mono hObO)
      rw [← h1, add_comm]
      congr 1
      exact regular_congr (hs.locallyIntegrableOn Ob.isOpen.measurableSet)
        ((((hmf.mono hObO).sub ((continuousOn_const.mul ha).mono hObO)).sub
          (hmf.mono hObO)).locallyIntegrableOn Ob.isOpen.measurableSet)
        fun z _ => by ring
  have hS : Measurable fun T => restrictField Ob (Z T) + restrictField Ob (K T) :=
    (hrO.comp hZm).add (hrO.comp hKm)
  have eL : (μ.map fun T => restrictField Ob (Z T) + restrictField Ob (K T)).map
      (· + regular Ob fun z => m (f z) - σ * a z) = μ.map (coordField Ob f a σ) := by
    rw [Measure.map_map (measurable_add_fld _) hS]
    exact congrArg (fun F => μ.map F) (funext fun T => (hsplit T).symm)
  have eR : ((μ.map Z).map (restrictField Ob)).map (· + regular Ob fun z => m (f z) - σ * a z) =
      ref O Ob fun z => m (f z) - σ * a z := by
    rw [map_eq_gffLaw_zero hOZ hZ, Measure.map_map (measurable_add_fld _) hrO]
    rfl
  rw [eL, eR] at hc
  exact hc

/-- **The conditional-domain side from boundary vanishing.** -/
theorem vside_of_bv {q : ℝ}
    (hBV : ∀ (C : Corridor) (V : Window), C.fits V → ∀ (hd : DifferentiableOn ℂ C.f (points C.outer))
      (hi : InjOn C.f (points C.outer)), BV V (imgWin C.outer C.f hd hi) C.f C.obs) :
    VSide q := by
  intro C V w m hfit hw hm hmat
  have hfit' := hfit
  obtain ⟨hG, -, hOH, hObreg, hObc, hclO, hObO, -, -, -, hfd, hfi, hfmaps, hlift, hcont⟩ := hfit'
  have hcon : ∀ x : ℝ, (x : ℂ) ∈ closure (points C.obs) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points C.outer := fun x hx => by
    obtain ⟨r, hr, hsub, -⟩ := hcont x hx
    exact ⟨r, hr, hsub⟩
  exact equivalent_pull hG.2 hm.continuousOn hOH hObO hObc hclO hObreg.2.nonempty hcon hfd hfi
    hfmaps (fun z hz => (hlift.2 z hz).1) hlift.1 (hBV C V hfit hfd hfi)

end IGBlueprint.Lib.N4_1
