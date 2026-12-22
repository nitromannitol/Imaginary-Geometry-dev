import InteractingSLE.GFF.LocalSets.AbsContConformal

/-! # Node 4.1, fact 7: two fields with a common piece in two charts

`f₁`, `f₂` are conformal on an open set `W` with values in two simply connected domains `D₁`,
`D₂`. The pullbacks to `E ≤ W` of zero-boundary fields on `D₁`, `D₂`, the second one shifted by a
harmonic function `g` which vanishes at the regular boundary points of `W`, are comparable
(`ac_active`). `one_side` is the Markov decomposition read in the coordinate of `W`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open LQGMetric InteractingSLE.GFF
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal (distPullback distPullback_apply
  measurable_distPullback integral_mul_confPushTest isZeroBoundaryGFF_distPullback)
open SupercriticalConformalCovariance.GM24 (smoothDist smoothDist_apply integrable_test_mul)

namespace IGBlueprint.Lib.N4_1Field

/-- The image of an open set under a conformal map, as an open set. -/
def imageOpens {f : ℂ → ℂ} (E : Opens ℂ) (hd : DifferentiableOn ℂ f E) (hi : InjOn f E) :
    Opens ℂ := ⟨f '' E, SmallGammaGeodesics.CC.isOpen_image_conf E.isOpen hd hi⟩

theorem conf_image {f : ℂ → ℂ} (E : Opens ℂ) (hd : DifferentiableOn ℂ f E) (hi : InjOn f E) :
    IsConformalBijection f E (imageOpens E hd hi) := ⟨hd, hi.bijOn_image⟩

/-- `z₀` is a regular boundary point for the chart `f` of `W` into `D`. -/
def Reg (D W : Set ℂ) (f : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∃ ζ, Tendsto f (𝓝[W] z₀) (𝓝 ζ) ∧ ζ ∉ f '' W ∧ ζ ∉ closure (D \ f '' W)

/-- The field on `E` read in the chart `f` from a field on `D`. -/
def readIn {f : ℂ → ℂ} {D E : Opens ℂ} (hd : DifferentiableOn ℂ f E) (hi : InjOn f E)
    (T : DistOn D) : DistOn E :=
  distPullback (conf_image E hd hi) (restrictDist (imageOpens E hd hi) T)

theorem measurable_readIn {f : ℂ → ℂ} {D E : Opens ℂ} (hd : DifferentiableOn ℂ f E)
    (hi : InjOn f E) : Measurable (readIn (D := D) hd hi) :=
  (measurable_distPullback _).comp (measurable_restrictDist _)

theorem distPullback_add {f : ℂ → ℂ} {U V : Opens ℂ} (hf : IsConformalBijection f U V)
    (S T : DistOn V) : distPullback hf (S + T) = distPullback hf S + distPullback hf T := by
  ext φ; simp [distPullback_apply]

theorem distPullback_smoothDist {f : ℂ → ℂ} {U V : Opens ℂ} (hf : IsConformalBijection f U V)
    {u : ℂ → ℝ} (hu : ContinuousOn u V) :
    distPullback hf (smoothDist V u) = smoothDist U (u ∘ f) := by
  have hc : ContinuousOn (u ∘ f) U := hu.comp hf.1.continuousOn hf.2.mapsTo
  ext φ
  rw [distPullback_apply, smoothDist_apply hu, smoothDist_apply hc]
  have := integral_mul_confPushTest hf φ u
  simp only [Function.comp_apply]
  rw [show (∫ x, (confPushTest hf φ) x * u x) = ∫ y, u y * (confPushTest hf φ) y from by
    congr 1; funext y; ring, this]
  congr 1; funext x; ring

theorem restrict_pullback {f : ℂ → ℂ} {W E : Opens ℂ} (hd : DifferentiableOn ℂ f W)
    (hi : InjOn f W) (hEW : E ≤ W) (T : DistOn (imageOpens W hd hi)) :
    distPullback (conf_image E (hd.mono hEW) (hi.mono hEW)) (restrictDist _ T) =
      restrictDist E (distPullback (conf_image W hd hi) T) := by
  have hle : imageOpens E (hd.mono hEW) (hi.mono hEW) ≤ imageOpens W hd hi := image_mono hEW
  ext φ
  rw [distPullback_apply, restrictDist_apply, restrictDist_apply, distPullback_apply]
  congr 1
  apply DFunLike.coe_injective
  rw [coe_testIncl hle]
  exact coe_confPushTest_restrict (conf_image W hd hi) (conf_image E _ _) hEW (testIncl E W φ) φ
    (coe_testIncl hEW φ).symm

/-- **The Markov decomposition of a field on `D` over the chart piece `W`, read on `E ≤ W`.** -/
theorem one_side {D W E : Opens ℂ} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f W) (hi : InjOn f W)
    (hm : MapsTo f W D) (hEW : E ≤ W) (hDc : IsConnected (D : Set ℂ))
    (hDs : IsSimplyConnected (D : Set ℂ)) (hDne : (D : Set ℂ) ≠ univ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistOn D}
    (hh : IsZeroBoundaryGFF D h P) :
    ∃ (Z : Ω → DistOn W) (Y : Ω → DistOn E), IsZeroBoundaryGFF W Z P ∧ Measurable Y ∧
      IndepFun (fun ω => restrictDist E (Z ω)) Y P ∧
      (∀ᵐ ω ∂P, ∃ u : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd u W ∧ Y ω = smoothDist E u ∧
        ∀ z₀, Reg D W f z₀ → Tendsto u (𝓝[(W : Set ℂ)] z₀) (𝓝 0)) ∧
      ∀ ω, readIn (hd.mono hEW) (hi.mono hEW) (h ω) = restrictDist E (Z ω) + Y ω := by
  set W' := imageOpens W hd hi with hW'
  set E' := imageOpens E (hd.mono hEW) (hi.mono hEW) with hE'
  have hWD : W' ≤ D := image_subset_iff.2 hm
  have hEW' : E' ≤ W' := image_mono hEW
  have hz : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => (0 : ℝ)) D := fun x _ =>
    InnerProductSpace.harmonicAt_const 0
  obtain ⟨Z', Y', hZ, hYm, hind, hae, hsum⟩ := exists_restrictAdd_decomposition_tendsto
    (U'' := (closure ((D : Set ℂ) \ W'))ᶜ) hWD hEW' hDc hDs hDne hh hz fun z hz => hz.2
  have hcE := conf_image E (hd.mono hEW) (hi.mono hEW)
  have hcW := conf_image W hd hi
  refine ⟨fun ω => distPullback hcW (Z' ω), fun ω => distPullback hcE (Y' ω),
    isZeroBoundaryGFF_distPullback hcW hZ, (measurable_distPullback hcE).comp hYm, ?_, ?_, ?_⟩
  · refine (hind.comp (measurable_distPullback hcE) (measurable_distPullback hcE)).congr
      (Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    exact restrict_pullback hd hi hEW (Z' ω)
  · filter_upwards [hae] with ω ⟨u, hu, hYu, hlim⟩
    have hcu : ContinuousOn u W' := (contDiffOn_of_harmonicOnNhd (n := 0) hu).continuousOn
    refine ⟨u ∘ f, LQGMetric.harmonicOnNhd_comp_holo W'.isOpen W.isOpen hu hd
      (fun z hz => mem_image_of_mem f hz), ?_, ?_⟩
    · simp only [hYu]
      exact distPullback_smoothDist hcE (hcu.mono hEW')
    · rintro z₀ ⟨ζ, hζ, hζW, hζD⟩
      rcases eq_or_neBot (𝓝[(W : Set ℂ)] z₀) with hb | hb
      · rw [hb]; exact tendsto_bot
      have hζ' : Tendsto f (𝓝[(W : Set ℂ)] z₀) (𝓝[(W' : Set ℂ)] ζ) :=
        tendsto_nhdsWithin_iff.2 ⟨hζ, eventually_mem_nhdsWithin.mono fun z hz =>
          mem_image_of_mem f hz⟩
      have hfr : ζ ∈ frontier (W' : Set ℂ) := by
        rw [frontier, W'.isOpen.interior_eq]
        exact ⟨mem_closure_of_tendsto hζ (eventually_mem_nhdsWithin.mono fun z hz =>
          mem_image_of_mem f hz), hζW⟩
      have := (hlim ζ ⟨hfr, hζD⟩).comp hζ'
      simpa [Function.comp_def] using this
  · intro ω
    have h0 := hsum ω
    have hz0 : smoothDist E' (fun _ : ℂ => (0 : ℝ)) = 0 := by
      ext φ
      rw [smoothDist_apply continuousOn_const]
      simp
    rw [restrictAdd, hz0, add_zero] at h0
    rw [readIn, h0, distPullback_add, restrict_pullback hd hi hEW]

/-- **Two fields with a common piece in two charts.** -/
theorem ac_active {D₁ D₂ W E : Opens ℂ} {f₁ f₂ : ℂ → ℂ} (hd₁ : DifferentiableOn ℂ f₁ W)
    (hi₁ : InjOn f₁ W) (hm₁ : MapsTo f₁ W D₁) (hd₂ : DifferentiableOn ℂ f₂ W)
    (hi₂ : InjOn f₂ W) (hm₂ : MapsTo f₂ W D₂) (hEW : E ≤ W)
    (hEb : Bornology.IsBounded (E : Set ℂ)) (hWadm : ZBAdmissible W)
    (hD₁c : IsConnected (D₁ : Set ℂ)) (hD₁s : IsSimplyConnected (D₁ : Set ℂ))
    (hD₁ne : (D₁ : Set ℂ) ≠ univ) (hD₂c : IsConnected (D₂ : Set ℂ))
    (hD₂s : IsSimplyConnected (D₂ : Set ℂ)) (hD₂ne : (D₂ : Set ℂ) ≠ univ)
    {U'' : Set ℂ} (hU''o : IsOpen U'') (hEU : closure (E : Set ℂ) ⊆ U'')
    (hreg₁ : ∀ z ∈ frontier (W : Set ℂ) ∩ U'', Reg D₁ W f₁ z)
    (hreg₂ : ∀ z ∈ frontier (W : Set ℂ) ∩ U'', Reg D₂ W f₂ z)
    {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g W)
    (hg0 : ∀ z ∈ frontier (W : Set ℂ) ∩ U'', Tendsto g (𝓝[(W : Set ℂ)] z) (𝓝 0))
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {h₁ : Ω₁ → DistOn D₁} {h₂ : Ω₂ → DistOn D₂} (hh₁ : IsZeroBoundaryGFF D₁ h₁ P₁)
    (hh₂ : IsZeroBoundaryGFF D₂ h₂ P₂) :
    P₂.map (fun ω => readIn (hd₂.mono hEW) (hi₂.mono hEW) (h₂ ω) + smoothDist E g) ≪
      P₁.map (fun ω => readIn (hd₁.mono hEW) (hi₁.mono hEW) (h₁ ω)) := by
  obtain ⟨Z₁, Y₁, hZ₁, hY₁m, hin₁, hY₁, he₁⟩ := one_side hd₁ hi₁ hm₁ hEW hD₁c hD₁s hD₁ne hh₁
  obtain ⟨Z₂, Y₂, hZ₂, hY₂m, hin₂, hY₂, he₂⟩ := one_side hd₂ hi₂ hm₂ hEW hD₂c hD₂s hD₂ne hh₂
  have hr := measurable_restrictDist E (D := W)
  have hZ₁m : Measurable fun ω => restrictDist E (Z₁ ω) := hr.comp hZ₁.measurable
  have hZ₂m : Measurable fun ω => restrictDist E (Z₂ ω) := hr.comp hZ₂.measurable
  have hlaw : P₂.map (fun ω => restrictDist E (Z₂ ω)) = P₁.map (fun ω => restrictDist E (Z₁ ω)) := by
    have e1 := Measure.map_map (μ := P₁) hr hZ₁.measurable
    have e2 := Measure.map_map (μ := P₂) hr hZ₂.measurable
    change P₂.map (restrictDist E ∘ Z₂) = P₁.map (restrictDist E ∘ Z₁)
    rw [← e1, ← e2, hZ₁.map_eq hZ₂]
  have hshift : ∀ y : DistOn E, Measurable fun T : DistOn E => T + y := fun y =>
    (measurable_add_distOn E).comp (measurable_id.prodMk measurable_const)
  have hcont : ∀ {w : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd w W → ContinuousOn w E :=
    fun hw => ((contDiffOn_of_harmonicOnNhd (n := 0) hw).continuousOn).mono hEW
  set S : Set (DistOn E) := {y | ∃ w : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd w W ∧
    y = smoothDist E w ∧ ∀ z ∈ frontier (W : Set ℂ) ∩ U'',
      Tendsto w (𝓝[(W : Set ℂ)] z) (𝓝 0)} with hS
  have hSac : ∀ y ∈ S, ∀ y' ∈ S, (P₂.map fun ω => restrictDist E (Z₂ ω)).map (· + y) ≪
      (P₂.map fun ω => restrictDist E (Z₂ ω)).map (· + y') := by
    rintro _ ⟨w, hw, rfl, hwl⟩ _ ⟨w', hw', rfl, hwl'⟩
    rw [Measure.map_map (hshift _) hZ₂m,
      Measure.map_map (hshift _) hZ₂m]
    exact map_restrictAdd_absolutelyContinuous_of_tendsto_frontier hWadm hEb hEW hU''o hEU hZ₂
      hw hw' fun z hz => by simpa using (hwl z hz).sub (hwl' z hz)
  have hY₂S : ∀ᵐ ω ∂P₂, Y₂ ω + smoothDist E g ∈ S := hY₂.mono fun ω ⟨u, hu, hYu, hl⟩ => by
    refine ⟨fun x => u x + g x, hu.add hg, ?_, fun z hz => by
      simpa using (hl z (hreg₂ z hz)).add (hg0 z hz)⟩
    rw [hYu]
    ext φ
    rw [add_apply, smoothDist_apply (hcont hu), smoothDist_apply (hcont hg),
      smoothDist_apply (Y := fun x => u x + g x) ((hcont hu).add (hcont hg)),
      ← integral_add (integrable_test_mul (hcont hu) φ) (integrable_test_mul (hcont hg) φ)]
    simp only [mul_add]
  have hY₁S : ∀ᵐ ω ∂P₁, Y₁ ω ∈ S := hY₁.mono fun ω ⟨u, hu, hYu, hl⟩ =>
    ⟨u, hu, hYu, fun z hz => hl z (hreg₁ z hz)⟩
  have key := map_add_absolutelyContinuous_of_indepFun (measurable_add_distOn E)
    hZ₂m ((hshift (smoothDist E g)).comp hY₂m) hZ₁m hY₁m
    (hin₂.comp measurable_id (hshift (smoothDist E g))) hin₁ hlaw S hSac hY₂S hY₁S
  have e₁ : (fun ω => readIn (hd₁.mono hEW) (hi₁.mono hEW) (h₁ ω)) =
      fun ω => restrictDist E (Z₁ ω) + Y₁ ω := funext he₁
  have e₂ : (fun ω => readIn (hd₂.mono hEW) (hi₂.mono hEW) (h₂ ω) + smoothDist E g) =
      fun ω => restrictDist E (Z₂ ω) + (Y₂ ω + smoothDist E g) := by
    funext ω; rw [he₂, add_assoc]
  rw [e₁, e₂]
  exact key

end IGBlueprint.Lib.N4_1Field
