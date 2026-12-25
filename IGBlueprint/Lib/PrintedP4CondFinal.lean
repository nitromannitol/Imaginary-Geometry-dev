import IGBlueprint.Lib.PrintedP4CondMean

/-!
# The conditional law of the field given its restriction near the domain

The data `g` agree with piecewise constant data `b` near the closure of `V`.  A Gaussian conditional
law off `K` for `b` gives one for `g`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real RealInnerProductSpace
open InnerProductSpace QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint
open IGBlueprint.Lib.N30_2AmbientCov IGBlueprint.Lib.N30_2EnergyDistribution
open IGBlueprint.Lib.N22_1

namespace IGBlueprint.PrintedIV.General

/-- **Boundary values of the part of `f` seen from the complement of `K`** (a classical fact of the
Dirichlet problem; stated here, proved as `wall_regular` in `PrintedP4CondWall`).  `F` is the harmonic
function on `H \ K` whose pairings are those of `f` minus those of the projection of `f` onto the energy
space of `H \ K`.  When every point of `K` lies on a connected subset of `K` with two points, every
boundary point is regular (Ransford, *Potential theory in the complex plane*, Theorem 4.2.2), so `F` is
bounded, tends to `0` on the real line off `K` and to `f` on the boundary of `K`. -/
def WallRegular : Prop :=
  ∀ K : Set ℂ, IsClosed K → Bornology.IsBounded K →
    (∀ z ∈ K ∩ H, ∃ C ⊆ K, z ∈ C ∧ IsConnected C ∧ C.Nontrivial) →
  ∀ (W : Window), points W = H \ K → ∀ (hW : W ≤ hWin) (f F : ℂ → ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f → (∀ x : ℝ, f x = 0) →
    HarmonicOnNhd F (H \ K) →
    (∀ j : Test W, ∫ z, F z * j z = (∫ z, f z * j z)
      - ⟪(inclEnergy hW (ambientVector W (asTest hWin j))).1, gradFeat hWin f⟫) →
    (∃ C : ℝ, ∀ z ∈ H \ K, |F z| ≤ C) ∧
    (∀ y : ℝ, (y : ℂ) ∉ K → Tendsto F (𝓝[H \ K] (y : ℂ)) (𝓝 0)) ∧
    (∀ z ∈ frontier K ∩ H, Tendsto F (𝓝[H \ K] z) (𝓝 (f z)))

lemma gffLaw_add_win {W : Window} (hW : W ≤ hWin) {m r : ℂ → ℝ} (hm : LocallyIntegrableOn m (points W))
    (hr : LocallyIntegrableOn r (points W)) :
    (gffLaw W m).map (fun ω => ω + regular W r) = gffLaw W (fun z => m z + r z) := by
  have hWadm : ZBAdmissible W := zbAdmissible_of_subset_H hW
  have hG := Lib.N25_2.gff_gffLaw hWadm (m := m) hm
  refine Lib.N22_1Weight.gff_map_adm (m := fun z => m z + r z) hWadm (hm.add hr)
    ⟨hG.1, Lib.N25_2.measurable_add_fld _, ?_⟩
  have e : (fun (φ : Test W) (ω : Fld W) => (ω + regular W r) φ - ∫ z, (m z + r z) * φ z)
      = fun φ ω => ω φ - ∫ z, m z * φ z := by
    funext φ ω
    have h1 : (ω + regular W r) φ = ω φ + regular W r φ := rfl
    have h2 : ∫ z, (m z + r z) * φ z = (∫ z, m z * φ z) + ∫ z, r z * φ z := by
      simp only [add_mul]
      exact integral_add (integrable_mul_win hm φ) (integrable_mul_win hr φ)
    rw [h1, h2, Lib.N25_2.regular_apply (W := W) hr]
    ring
  rw [e]
  exact hG.2.2

lemma restrictField_shift {W : Window} (hW : W ≤ hWin) {r : ℂ → ℝ} (hr : LocallyIntegrableOn r H)
    (y : HField) :
    restrictField W (y + regular hWin r) = restrictField W y + regular W r := by
  have hrW : LocallyIntegrableOn r (points W) := hr.mono_set hW
  refine DFunLike.ext _ _ fun j => ?_
  have h1 : (restrictField W y + regular W r) j = restrictField W y j + regular W r j := rfl
  have h2 : (y + regular hWin r) (asTest hWin j)
      = y (asTest hWin j) + regular hWin r (asTest hWin j) := rfl
  rw [h1, Lib.N2_3R.restrictField_apply hW, Lib.N2_3R.restrictField_apply hW, h2,
    Lib.N25_2.regular_apply (W := hWin) hr, Lib.N25_2.regular_apply (W := W) hrW,
    Lib.N2_3.coe_asTest j (j.tsupport_subset.trans hW)]

lemma restrictField_trans {U W : Window} (hUW : U ≤ W) (hW : W ≤ hWin) (y : HField) :
    restrictField U (restrictField W y) = restrictField U y := by
  refine DFunLike.ext _ _ fun j => ?_
  rw [Lib.N2_3R.restrictField_apply hUW, Lib.N2_3R.restrictField_apply hW,
    Lib.N2_3R.restrictField_apply (hUW.trans hW)]
  refine congrArg y (DFunLike.ext _ _ fun z => ?_)
  have hj : tsupport (j : ℂ → ℝ) ⊆ points W := j.tsupport_subset.trans hUW
  have e := Lib.N2_3.coe_asTest (U := W) j hj
  rw [Lib.N2_3.coe_asTest (asTest W j) (by rw [e]; exact hj.trans hW), e,
    Lib.N2_3.coe_asTest j (hj.trans hW)]

lemma withDensity_comp_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    {ρ : α → β} (hρ : Measurable ρ) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (fun y => g (ρ y))).map ρ = (μ.map ρ).withDensity g := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hρ hs, withDensity_apply _ (hρ hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hρ]

theorem conditional_law_of_wall (hwall : WallRegular)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b : Steps) (V : Set ℂ) (hd : NearData g S u b V)
    (h : Ω → HField) (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw hWin u))
    {Z : Type} [MeasurableSpace Z] (R : Fld (win V hd.open_) → Z) (hR : Measurable R)
    (K : Z → Set ℂ) (hK : ∀ r, IsClosed (K r)) (hKV : ∀ r, K r ⊆ closure V) (M : Z → ℂ → ℝ)
    (κ : Kernel Z HField) [IsMarkovKernel κ]
    (hκ : b.law.map (fun y => (R (restrictField (win V hd.open_) y), y)) =
      (b.law.map (fun y => R (restrictField (win V hd.open_) y))) ⊗ₘ κ)
    (hG : ∀ᵐ r ∂(b.law.map (fun y => R (restrictField (win V hd.open_) y))),
      (∀ z ∈ K r ∩ H, ∃ C ⊆ K r, z ∈ C ∧ IsConnected C ∧ C.Nontrivial) ∧
      LocallyIntegrableOn (M r) (H \ K r) ∧
      (κ r).map (restrictField (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin)) =
        gffLaw (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin) (M r)) :
    ∃ (κ' : Kernel Z HField) (w : Z → ℂ → ℝ), IsMarkovKernel κ' ∧
      P.map (fun ω => (R (restrictField (win V hd.open_) (h ω)), h ω)) =
        (P.map (fun ω => R (restrictField (win V hd.open_) (h ω)))) ⊗ₘ κ' ∧
      ∀ᵐ r ∂(P.map (fun ω => R (restrictField (win V hd.open_) (h ω)))),
        IsCorrection g S b (K r) (w r) ∧
        (κ' r).map (restrictField (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin)) =
          gffLaw (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin) (fun z => M r z + w r z) := by
  obtain ⟨f, V', hf, hfc, h0, hV', hcl, hfV⟩ := shift_data hd
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hu := hd.mean
  have hb := Lib.N42_1WordField.steps_mean_spec hd.valid
  obtain ⟨C₁, h1⟩ := hu.2.1
  obtain ⟨C₂, h2⟩ := hb.2.1
  set m : ℂ → ℝ := b.mean with hmdef
  set d : ℂ → ℝ := fun z => u z - m z with hddef
  have hml : LocallyIntegrableOn m H := ContinuousOn.locallyIntegrableOn
    (fun z hz => (hb.1 z hz).1.continuousAt.continuousWithinAt) hHo.measurableSet
  have hul : LocallyIntegrableOn u H := ContinuousOn.locallyIntegrableOn
    (fun z hz => (hu.1 z hz).1.continuousAt.continuousWithinAt) hHo.measurableSet
  have hdl : LocallyIntegrableOn d H := hul.sub hml
  have hfl : LocallyIntegrableOn f H := hf.continuous.locallyIntegrable.locallyIntegrableOn _
  -- the density
  set U0 := outer V with hU0
  have hU0H : U0 ≤ hWin := inf_le_right
  have hsupp : ∀ ψ : HTest, (∀ z, negLap f z = 0 → ψ z = 0) → tsupport ψ ⊆ points U0 := by
    intro ψ hψ z hz
    have hzH : z ∈ H := ψ.tsupport_subset hz
    refine ⟨fun hzV => ?_, hzH⟩
    have hN : V' ∩ H ∈ 𝓝 z := (hV'.inter hHo).mem_nhds ⟨hcl hzV, hzH⟩
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
    filter_upwards [hN] with y hy
    exact hψ y (negLap_shift_zero hd hV' hfV hy)
  obtain ⟨ψ, χ, ℓ, c, hψ, hχ, hℓm, ⟨n, hn, hae⟩, htilt⟩ := shift_density hml hf hfc h0 hU0H hsupp
  set ν₀ := b.law with hν₀
  have hν₀e : ν₀ = gffLaw hWin m := rfl
  have hP0 : IsProbabilityMeasure ν₀ := (Lib.N25_2.gff_gffLaw hWin_adm' (m := m) hml).1
  set A : HField → Z := fun y => R (restrictField (win V hd.open_) y) with hAdef
  have hA : Measurable A := hR.comp (Lib.N2_3R.measurable_restrictField inf_le_right)
  set D : HField → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (ℓ (restrictField U0 y) - c / 2)) with hDdef
  have hD : Measurable D :=
    (Real.measurable_exp.comp ((hℓm.comp (Lib.N2_3R.measurable_restrictField hU0H)).sub_const _)).ennreal_ofReal
  set T : HField → HField := fun y => y + regular hWin (fun z => d z - f z) with hTdef
  have hT : Measurable T := Lib.N25_2.measurable_add_fld _
  have hdfl : LocallyIntegrableOn (fun z => d z - f z) H := hdl.sub hfl
  have hwinH : win V hd.open_ ≤ hWin := inf_le_right
  have hAT : ∀ y, A (T y) = A y := by
    intro y
    have hz : restrictField (win V hd.open_) (T y) = restrictField (win V hd.open_) y := by
      rw [hTdef]
      simp only
      rw [restrictField_shift hwinH hdfl]
      refine DFunLike.ext _ _ fun j => ?_
      have hrW : LocallyIntegrableOn (fun z => d z - f z) (points (win V hd.open_)) := hdfl.mono_set hwinH
      have e1 : (restrictField (win V hd.open_) y + regular (win V hd.open_) (fun z => d z - f z)) j
          = restrictField (win V hd.open_) y j + regular (win V hd.open_) (fun z => d z - f z) j := rfl
      have e2 : ∫ z, (d z - f z) * j z = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
        by_cases hjz : j z = 0
        · simp [hjz]
        have hzW : z ∈ points (win V hd.open_) := j.tsupport_subset (subset_tsupport _ hjz)
        have hfz : f z = d z := hfV ⟨hcl (subset_closure hzW.1), hzW.2⟩
        simp [hfz]
      rw [e1, Lib.N25_2.regular_apply hrW, e2, add_zero]
    simp only [hAdef, hz]
  have htiltD : ν₀.withDensity D = gffLaw hWin (fun z => m z + f z) := htilt
  have hPt : IsProbabilityMeasure (ν₀.withDensity D) := by
    rw [htiltD]
    exact (Lib.N25_2.gff_gffLaw hWin_adm' (m := fun z => m z + f z) (hml.add hfl)).1
  have hνu : gffLaw hWin u = (ν₀.withDensity D).map T := by
    rw [htiltD, hTdef, gffLaw_add (m := fun z => m z + f z) (hml.add hfl) hdfl]
    congr 1
    funext z
    simp only [hddef]
    ring
  obtain ⟨κ', hκ', hdis, hac, hker⟩ := tilt_disintegration ν₀ hA κ hκ hD
    (fun y => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') (fun y => ENNReal.ofReal_ne_top) hT hAT hνu
  -- the law of the given field
  have hPh : P.map h = gffLaw hWin u := hlaw.2
  have hPA : P.map (fun ω => A (h ω)) = (gffLaw hWin u).map A := by
    rw [← hPh, Measure.map_map hA hm]
    rfl
  have hAid : Measurable fun y => (A y, y) := hA.prodMk measurable_id
  have hPAh : P.map (fun ω => (A (h ω), h ω)) = (gffLaw hWin u).map (fun y => (A y, y)) := by
    rw [← hPh, Measure.map_map hAid hm]
    rfl
  -- the limit, under the conditional laws
  have hlim : ∀ᵐ r ∂(ν₀.map A), ∀ᵐ y ∂κ r, Tendsto (fun k => y (ψ (n k)) - ∫ z, m z * ψ (n k) z) atTop
      (𝓝 (ℓ (restrictField U0 y))) := by
    have hs : MeasurableSet {p : Z × HField | Tendsto (fun k => p.2 (ψ (n k)) - ∫ z, m z * ψ (n k) z)
        atTop (𝓝 (ℓ (restrictField U0 p.2)))} :=
      measurableSet_tendsto_fun
        (fun k => ((measurable_distOn_apply (ψ (n k))).comp measurable_snd).sub_const _)
        (hℓm.comp ((Lib.N2_3R.measurable_restrictField hU0H).comp measurable_snd))
    have h3 : ∀ᵐ p ∂(ν₀.map fun y => (A y, y)), Tendsto
        (fun k => p.2 (ψ (n k)) - ∫ z, m z * ψ (n k) z) atTop (𝓝 (ℓ (restrictField U0 p.2))) :=
      (ae_map_iff hAid.aemeasurable hs).2 hae
    rw [hκ] at h3
    exact (Measure.ae_compProd_iff hs).1 h3
  -- the corrected mean, one `r` at a time
  have hstep : ∀ᵐ r ∂(ν₀.map A), ∀ κr' : Measure HField, (∫⁻ y, D y ∂κ r) ≠ 0 → (∫⁻ y, D y ∂κ r) ≠ ∞ →
      κr' = ((∫⁻ y, D y ∂κ r)⁻¹ • (κ r).withDensity D).map T →
      ∃ w : ℂ → ℝ, IsCorrection g S b (K r) w ∧
        κr'.map (restrictField (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin)) =
          gffLaw (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin) (fun z => M r z + w z) := by
    filter_upwards [hG, hlim] with r hr hrlim κr' _ _ hκr'
    obtain ⟨hcont, hMl, hlawr⟩ := hr
    set W : Window := ⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin with hWdef
    have hWH : W ≤ hWin := inf_le_right
    have hpts : points W = H \ K r := by
      ext z
      exact ⟨fun hz => ⟨hz.2, hz.1⟩, fun hz => ⟨hz.2, hz.1⟩⟩
    have hKb : Bornology.IsBounded (K r) := hd.isBounded.closure.subset (hKV r)
    have hWne : (points W).Nonempty := by
      rw [hpts]
      obtain ⟨C, hC⟩ := hKb.subset_closedBall 0
      refine ⟨(|C| + 1 : ℝ) * Complex.I, ?_, fun hz => ?_⟩
      · show (0 : ℝ) < ((|C| + 1 : ℝ) * Complex.I).im
        simp
        positivity
      · have := hC hz
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
        linarith [le_abs_self C]
    have hU0W : U0 ≤ W := fun z hz => ⟨fun hzK => hz.1 (hKV r hzK), hz.2⟩
    have hMW : LocallyIntegrableOn (M r) (points W) := hpts ▸ hMl
    set ρ : HField → Fld W := restrictField W with hρdef
    have hρ : Measurable ρ := Lib.N2_3R.measurable_restrictField hWH
    have htr : ∀ y, restrictField U0 (ρ y) = restrictField U0 y := fun y => restrictField_trans hU0W hWH y
    set ℓr : Fld W → ℝ := fun x => ℓ (restrictField U0 x) with hℓr
    have hℓrm : Measurable ℓr := hℓm.comp (Lib.N2_3R.measurable_restrictField hU0W)
    have hsub : ∀ k, tsupport (χ k : ℂ → ℝ) ⊆ points W := fun k => (χ k).tsupport_subset.trans hU0W
    set χ' : ℕ → Test W := fun k => asTest W (χ k) with hχ'def
    have hχ' : ∀ k z, χ' k z = ψ k z := fun k z => by
      rw [hχ'def]
      simp only
      rw [Lib.N2_3.coe_asTest (χ k) (hsub k)]
      exact hχ k z
    have hρχ : ∀ (y : HField) k, ρ y (χ' k) = y (ψ k) := fun y k => by
      rw [hρdef, Lib.N2_3R.restrictField_apply hWH]
      refine congrArg y (DFunLike.ext _ _ fun z => ?_)
      rw [Lib.N2_3.coe_asTest (χ' k) ((χ' k).tsupport_subset.trans hWH)]
      exact hχ' k z
    have haeW : ∀ᵐ x ∂gffLaw W (M r), Tendsto (fun k => x (χ' (n k)) - ∫ z, m z * ψ (n k) z) atTop
        (𝓝 (ℓr x)) := by
      have hs : MeasurableSet {x : Fld W | Tendsto (fun k => x (χ' (n k)) - ∫ z, m z * ψ (n k) z)
          atTop (𝓝 (ℓr x))} :=
        measurableSet_tendsto_fun (fun k => (measurable_distOn_apply (χ' (n k))).sub_const _) hℓrm
      rw [← hlawr]
      refine (ae_map_iff hρ.aemeasurable hs).2 ?_
      filter_upwards [hrlim] with y hy
      simp only [hρχ, hℓr, htr]
      exact hy
    obtain ⟨F, hF, hFj, hZ0, hZt, hFlaw⟩ :=
      tilt_mean hWH hWne hMW hf hfc h0 hψ hχ' hn haeW c
    have hF' : HarmonicOnNhd F (H \ K r) := hpts ▸ hF
    obtain ⟨⟨C, hFC⟩, hFR, hFK⟩ := hwall (K r) (hK r) hKb hcont W hpts hWH f F hf hfc h0 hF' hFj
    refine ⟨fun z => d z - F z, ⟨?_, ⟨C₁ + C₂ + C, fun z hz => ?_⟩, ?_, ?_⟩, ?_⟩
    · intro z hz
      exact ((hu.1 z hz.1).sub (hb.1 z hz.1)).sub (hF' z hz)
    · have h3 : |d z| ≤ C₁ + C₂ := (abs_sub _ _).trans (add_le_add (h1 z hz.1) (h2 z hz.1))
      exact (abs_sub _ _).trans (add_le_add h3 (hFC z hz))
    · intro y hyS hyb hyK
      have h3 : Tendsto d (𝓝[H] (y : ℂ)) (𝓝 (g y - b.value y)) := (hu.2.2 y hyS).sub (hb.2.2 y hyb)
      have := (h3.mono_left (nhdsWithin_mono _ sdiff_subset)).sub (hFR y hyK)
      rwa [sub_zero] at this
    · intro z hz
      have hzH : z ∈ H := hz.2
      have hzV : z ∈ V' := hcl (closure_minimal (hKV r) isClosed_closure
        ((hK r).frontier_subset hz.1 |> subset_closure))
      have h3 : Tendsto d (𝓝 z) (𝓝 (d z)) :=
        ((hu.1 z hzH).1.continuousAt.sub (hb.1 z hzH).1.continuousAt)
      have h4 := (h3.mono_left (nhdsWithin_le_nhds (s := H \ K r))).sub (hFK z hz)
      rwa [hfV ⟨hzV, hzH⟩, sub_self] at h4
    · have hdfW : LocallyIntegrableOn (fun z => d z - f z) (points W) := hdfl.mono_set hWH
      have hfW : LocallyIntegrableOn f (points W) := hfl.mono_set hWH
      have hFl : LocallyIntegrableOn F (points W) :=
        ContinuousOn.locallyIntegrableOn (fun z hz => (hF z hz).1.continuousAt.continuousWithinAt)
          W.isOpen.measurableSet
      set Dr : Fld W → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (ℓr x - c / 2)) with hDr
      have hDrm : Measurable Dr := (Real.measurable_exp.comp (hℓrm.sub_const _)).ennreal_ofReal
      have hDD : D = fun y => Dr (ρ y) := by
        funext y
        simp only [hDdef, hDr, hℓr, htr]
      have hint : ∫⁻ y, D y ∂κ r = ∫⁻ x, Dr x ∂gffLaw W (M r) := by
        rw [← hlawr, lintegral_map hDrm hρ, hDD]
      have hTρ : (fun y => ρ (T y)) = (fun x => x + regular W (fun z => d z - f z)) ∘ ρ := by
        funext y
        simp only [hρdef, hTdef, Function.comp_apply]
        exact restrictField_shift hWH hdfl y
      have hmap : κr'.map ρ = (((∫⁻ x, Dr x ∂gffLaw W (M r))⁻¹ • (gffLaw W (M r)).withDensity Dr)).map
          (fun x => x + regular W (fun z => d z - f z)) := by
        have hadd : Measurable fun x : Fld W => x + regular W (fun z => d z - f z) :=
          Lib.N25_2.measurable_add_fld _
        rw [hκr', hint, Measure.map_map hρ hT]
        rw [show ρ ∘ T = (fun x => x + regular W (fun z => d z - f z)) ∘ ρ from hTρ,
          ← Measure.map_map hadd hρ, Measure.map_smul, hDD, withDensity_comp_map _ hρ hDrm, hρdef, hlawr]
        all_goals exact hρ.aemeasurable
      rw [hmap, hFlaw]
      refine Eq.trans (gffLaw_add_win (m := fun z => M r z + (f z - F z)) hWH
        (hMW.add (hfW.sub hFl)) hdfW) ?_
      congr 1
      funext z
      try dsimp only
      ring
  -- assemble
  have hfinal : ∀ᵐ r ∂((gffLaw hWin u).map A), ∃ w : ℂ → ℝ, IsCorrection g S b (K r) w ∧
      (κ' r).map (restrictField (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin)) =
        gffLaw (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin) (fun z => M r z + w z) := by
    filter_upwards [hac.ae_le hstep, hker] with r hr hr'
    exact hr (κ' r) hr'.1 hr'.2.1 hr'.2.2
  have hex : ∀ r, ∃ w : ℂ → ℝ, (∃ w' : ℂ → ℝ, IsCorrection g S b (K r) w' ∧
      (κ' r).map (restrictField (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin)) =
        gffLaw (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin) (fun z => M r z + w' z)) →
      IsCorrection g S b (K r) w ∧
      (κ' r).map (restrictField (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin)) =
        gffLaw (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin) (fun z => M r z + w z) := fun r => by
    by_cases hr : ∃ w' : ℂ → ℝ, IsCorrection g S b (K r) w' ∧
        (κ' r).map (restrictField (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin)) =
          gffLaw (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin) (fun z => M r z + w' z)
    · obtain ⟨w', hw'⟩ := hr
      exact ⟨w', fun _ => hw'⟩
    · exact ⟨0, fun h' => absurd h' hr⟩
  choose w hw using hex
  refine ⟨κ', w, hκ', ?_, ?_⟩
  · change P.map (fun ω => (A (h ω), h ω)) = (P.map fun ω => A (h ω)) ⊗ₘ κ'
    rw [hPAh, hPA]
    exact hdis
  · change ∀ᵐ r ∂(P.map fun ω => A (h ω)), _
    rw [hPA]
    filter_upwards [hfinal] with r hr
    exact hw r hr

end IGBlueprint.PrintedIV.General
