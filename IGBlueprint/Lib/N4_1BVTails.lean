import IGBlueprint.Lib.N4_1BVCov
import InteractingSLE.GFF.LocalSets.BoundaryVanishing

/-! Borel–Cantelli on boundary layers for a harmonic process with the same moment upper
bound as the harmonic projection of a simply connected domain. Adapted from the dyadic
layer argument in `InteractingSLE.GFF.LocalSets.BoundaryVanishing`. -/

set_option autoImplicit false

noncomputable section

open Complex Set Metric TopologicalSpace MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open InteractingSLE.GFF
open QuantumZipper.CA.Koebe (koebeCovConst koebeDistExp koebeCovConst_pos koebeDistExp_pos)

namespace IGBlueprint.Lib.N4_1BVTails

/-- Expected layer integral from the pointwise moment bound alone. -/
theorem lintegral_layer_le_of_mgf {D : Opens ℂ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω × ℂ → ℝ} (hGm : Measurable G)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hMoment : ∀ y ∈ D, dist y c < 3*R → koebeScale D y R ≤ 1/4 → ∀ l : ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l * G (ω,y))) ∂P ≤
        ENNReal.ofReal (Real.exp (2*l^2 * koebeScale D y R))) {n : ℕ}
    (hτ : (2 * (2 * (1 / 2 : ℝ) ^ n) / (koebeCovConst * R)) ^ koebeDistExp⁻¹ ≤ 1 / 4)
    {l : ℝ} (hl : 2 * l ^ 2 * (2 * (2 * (1 / 2 : ℝ) ^ n) / (koebeCovConst * R)) ^ koebeDistExp⁻¹ ≤ 1) :
    ∫⁻ ω, (∫⁻ y in layerSet D c R n, ENNReal.ofReal (Real.exp (l * G (ω, y)))) ∂P ≤
      ENNReal.ofReal (Real.exp 1) * volume (ball c (3 * R)) := by
  have hm : Measurable fun p : Ω × ℂ => ENNReal.ofReal (Real.exp (l * G p)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hGm))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc ∫⁻ y in layerSet D c R n, ∫⁻ ω, ENNReal.ofReal (Real.exp (l * G (ω, y))) ∂P
      ≤ ∫⁻ _ in layerSet D c R n, ENNReal.ofReal (Real.exp 1) := by
        refine setLIntegral_mono measurable_const fun y hy => ?_
        have hyD : y ∈ (D : Set ℂ) := hy.1.1.1
        have hyc : dist y c < 3 * R := hy.1.1.2
        have hk := koebeScale_le (D := (D : Set ℂ)) (x := y) hR hy.2
        refine (hMoment y hyD hyc (hk.trans hτ) l).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
        have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 2 * l ^ 2)
        linarith
    _ = ENNReal.ofReal (Real.exp 1) * volume (layerSet D c R n) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (Real.exp 1) * volume (ball c (3 * R)) := by
        gcongr; exact layerSet_subset_ball _ _ _ _

/-- Uniform eventual smallness on dyadic boundary layers for a dominated harmonic process. -/
theorem ae_eventually_abs_lt_of_mgf {U D : Opens ℂ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω × ℂ → ℝ} (hGm : Measurable G)
    (hGharm : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (fun z => G (ω,z)) U)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hcR : ∀ y ∈ D, dist y c < 4*R → y ∈ U)
    (hMoment : ∀ y ∈ D, dist y c < 3*R → koebeScale D y R ≤ 1/4 → ∀ l : ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l * G (ω,y))) ∂P ≤
        ENNReal.ofReal (Real.exp (2*l^2 * koebeScale D y R))) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ (D : Set ℂ), dist w c < 2 * R →
      (1 / 2 : ℝ) ^ (n + 1) ≤ infDist w (D : Set ℂ)ᶜ →
      infDist w (D : Set ℂ)ᶜ ≤ (1 / 2 : ℝ) ^ n → |G (ω,w)| < η := by
  set lam : ℕ → ℝ := fun n => n * Real.log 8 / η with hlam
  set e₁ := expNegInvGlue 1 with he₁
  set I : ℕ → ℝ → Ω → ℝ≥0∞ := fun n l ω =>
    ∫⁻ y in layerSet D c R n, ENNReal.ofReal (Real.exp (l * G (ω, y))) with hI
  have hIm : ∀ n l, Measurable (I n l) := fun n l =>
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul hGm))).lintegral_prod_right'
  set F : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal (Real.exp (lam n * η) *
      (((1 / 2 : ℝ) ^ (n + 2)) ^ 2 * bumpMass)) ≤
      ENNReal.ofReal e₁ * (I n (lam n) ω + I n (-lam n) ω)} with hF
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_params hR η)
  -- the probability of a bad layer
  set X : ℝ≥0∞ := ENNReal.ofReal (Real.exp 1) * volume (ball c (3 * R)) with hX
  set K : ℝ≥0∞ := ENNReal.ofReal e₁ * (X + X) / ENNReal.ofReal (bumpMass / 16) with hK
  have hc₁ := bumpMass_pos
  have hPF : ∀ n ≥ n₀, P (F n) ≤ K * 2⁻¹ ^ n := by
    intro n hn
    obtain ⟨-, hτ, hl⟩ := hn₀ n hn
    have hl' : 2 * (-lam n) ^ 2 *
        (2 * (2 * (1 / 2 : ℝ) ^ n) / (koebeCovConst * R)) ^ koebeDistExp⁻¹ ≤ 1 := by
      rwa [neg_sq]
    have h1 := lintegral_layer_le_of_mgf hGm hR hMoment hτ hl
    have h2 := lintegral_layer_le_of_mgf hGm hR hMoment hτ hl'
    have hexp : Real.exp (lam n * η) = 8 ^ n := by
      have : lam n * η = n * Real.log 8 := by simp only [hlam]; field_simp
      rw [this, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hden : ENNReal.ofReal (Real.exp (lam n * η) * (((1 / 2 : ℝ) ^ (n + 2)) ^ 2 * bumpMass)) =
        ENNReal.ofReal (bumpMass / 16) * 2 ^ n := by
      rw [hexp, ← mul_assoc, eight_pow_mul_half_pow_sq, show (2 : ℝ) ^ n / 16 * bumpMass =
        bumpMass / 16 * 2 ^ n by ring, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have ha0 : ENNReal.ofReal (bumpMass / 16) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hden0 : ENNReal.ofReal (bumpMass / 16) * 2 ^ n ≠ 0 :=
      mul_ne_zero ha0 (pow_ne_zero _ two_ne_zero)
    have hdentop : ENNReal.ofReal (bumpMass / 16) * 2 ^ n ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    have hmeasF : AEMeasurable (fun ω => ENNReal.ofReal e₁ * (I n (lam n) ω + I n (-lam n) ω)) P :=
      (measurable_const.mul ((hIm n _).add (hIm n _))).aemeasurable
    calc P (F n) ≤ (∫⁻ ω, ENNReal.ofReal e₁ * (I n (lam n) ω + I n (-lam n) ω) ∂P) /
          (ENNReal.ofReal (bumpMass / 16) * 2 ^ n) := by
          have := meas_ge_le_lintegral_div hmeasF hden0 hdentop
          simp only [hF, hden]
          exact this
      _ = ENNReal.ofReal e₁ * ((∫⁻ ω, I n (lam n) ω ∂P) + ∫⁻ ω, I n (-lam n) ω ∂P) /
          (ENNReal.ofReal (bumpMass / 16) * 2 ^ n) := by
          rw [lintegral_const_mul (f := fun ω => I n (lam n) ω + I n (-lam n) ω) _
            ((hIm n _).add (hIm n _)), lintegral_add_left (hIm n _)]
      _ ≤ ENNReal.ofReal e₁ * (X + X) / (ENNReal.ofReal (bumpMass / 16) * 2 ^ n) := by
          gcongr
      _ = K * 2⁻¹ ^ n := by
          rw [hK, div_eq_mul_inv, ENNReal.mul_inv (Or.inl ha0) (Or.inl ENNReal.ofReal_ne_top),
            ENNReal.inv_pow, ← mul_assoc, ← div_eq_mul_inv]
  have hKtop : K ≠ ⊤ := by
    refine ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have : X ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    exact ENNReal.add_ne_top.2 ⟨this, this⟩
  have hsum : ∑' k, P (F (k + n₀)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, K * 2⁻¹ ^ k) ?_ (ENNReal.tsum_le_tsum fun k =>
      (hPF (k + n₀) (by omega)).trans (mul_le_mul_right
        (pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) (Nat.le_add_right k n₀))
        K))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top hKtop ENNReal.ofNat_ne_top
  -- Borel–Cantelli
  filter_upwards [ae_eventually_notMem hsum, hGharm] with ω hev hω
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hev
  refine ⟨K₀ + n₀, fun n hn w _hwD hwc h1 h2 => ?_⟩
  have hn' : n₀ ≤ n := by omega
  have hnotF : ω ∉ F n := by
    have := hK₀ (n - n₀) (by omega)
    rwa [Nat.sub_add_cancel hn'] at this
  obtain ⟨hεR, -, -⟩ := hn₀ n hn'
  have hball := closedBall_subset_layerSet hεR hwc h1 h2
  have hLU := layerSet_subset hR hcR n (U := (U : Set ℂ))
  have hBU : closedBall w ((1 / 2 : ℝ) ^ (n + 2)) ⊆ U := hball.trans hLU
  have hJ := fun l => ofReal_exp_mul_le_lintegral_of_harmonic U.isOpen hω (by positivity) hBU l hball
  by_contra hlt
  push Not at hlt
  apply hnotF
  show ENNReal.ofReal (Real.exp (lam n * η) * (((1 / 2 : ℝ) ^ (n + 2)) ^ 2 * bumpMass)) ≤
    ENNReal.ofReal e₁ * (I n (lam n) ω + I n (-lam n) ω)
  have hlam0 : 0 ≤ lam n := by simp only [hlam]; positivity
  have hpos : 0 ≤ ((1 / 2 : ℝ) ^ (n + 2)) ^ 2 * bumpMass := by positivity
  rcases le_abs'.1 hlt with hneg | hpos'
  · calc ENNReal.ofReal (Real.exp (lam n * η) * (((1 / 2 : ℝ) ^ (n + 2)) ^ 2 * bumpMass))
        ≤ ENNReal.ofReal (Real.exp (-lam n * G (ω, w)) * (((1 / 2 : ℝ) ^ (n + 2)) ^ 2 * bumpMass)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.2 (by nlinarith)) hpos)
      _ ≤ ENNReal.ofReal e₁ * I n (-lam n) ω := hJ (-lam n)
      _ ≤ _ := by gcongr; exact le_add_self
  · calc ENNReal.ofReal (Real.exp (lam n * η) * (((1 / 2 : ℝ) ^ (n + 2)) ^ 2 * bumpMass))
        ≤ ENNReal.ofReal (Real.exp (lam n * G (ω, w)) * (((1 / 2 : ℝ) ^ (n + 2)) ^ 2 * bumpMass)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.2 (by nlinarith)) hpos)
      _ ≤ ENNReal.ofReal e₁ * I n (lam n) ω := hJ (lam n)
      _ ≤ _ := by gcongr; exact le_self_add


/-- The dyadic moment bound yields vanishing at all boundary points of a smaller patch. -/
theorem ae_tendsto_patch_of_mgf {U D : Opens ℂ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω × ℂ → ℝ} (hGm : Measurable G)
    (hGharm : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (fun z => G (ω,z)) U)
    (hUD : U ≤ D) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hcR : ∀ y ∈ D, dist y c < 4*R → y ∈ U)
    (hMoment : ∀ y ∈ D, dist y c < 3*R → koebeScale D y R ≤ 1/4 → ∀ l : ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l * G (ω,y))) ∂P ≤
        ENNReal.ofReal (Real.exp (2*l^2 * koebeScale D y R))) :
    ∀ᵐ ω ∂P, ∀ z₀ ∈ frontier (D : Set ℂ), dist z₀ c < R →
      Tendsto (fun z => G (ω,z)) (𝓝[(U : Set ℂ)] z₀) (𝓝 0) := by
  have hall := ae_all_iff.2 fun m : ℕ =>
    ae_eventually_abs_lt_of_mgf hGm hGharm hR hcR hMoment (η := 1/((m : ℝ)+1)) (by positivity)
  filter_upwards [hall] with ω hω z₀ hz₀ hz₀c
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hω m
  refine ⟨min R ((1/2 : ℝ)^N),by positivity,fun {x} hxU hxz => ?_⟩
  have hxD : x ∈ (D : Set ℂ) := hUD hxU
  have hz₀D : z₀ ∈ (D : Set ℂ)ᶜ := fun h => hz₀.2 (by rwa [D.isOpen.interior_eq])
  have hd0 : 0 < infDist x (D : Set ℂ)ᶜ :=
    (IsClosed.notMem_iff_infDist_pos D.isOpen.isClosed_compl ⟨z₀,hz₀D⟩).1 (fun h => h hxD)
  have hdx : infDist x (D : Set ℂ)ᶜ ≤ dist x z₀ := infDist_le_dist_of_mem hz₀D
  have hdN : infDist x (D : Set ℂ)ᶜ < (1/2 : ℝ)^N :=
    lt_of_le_of_lt hdx (lt_of_lt_of_le hxz (min_le_right _ _))
  obtain ⟨n,hnN,h1,h2⟩ := exists_layer_index hd0 hdN
  have hxc : dist x c < 2*R := by
    have := dist_triangle x z₀ c
    have := lt_of_lt_of_le hxz (min_le_left _ _)
    linarith
  have h := hN n hnN x hxD hxc h1 h2
  rw [Real.dist_eq,sub_zero]
  exact h.trans hm

end IGBlueprint.Lib.N4_1BVTails
