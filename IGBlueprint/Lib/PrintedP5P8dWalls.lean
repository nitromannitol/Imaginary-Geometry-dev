import IGBlueprint.Lib.N29_7TerminalGreen
import IGBlueprint.Lib.PrintedP5P8dGreen
import IGBlueprint.Lib.PrintedP5P8dPoincare

/-!
# The zero boundary covariance off finitely many increasing connected walls

The complement of the first `n` pieces of finitely many increasing closed connected sets decreases, and the limit need
not be the complement of the closure of their union in any naive sense: nothing is assumed about the limit points. The
gradients which belong to all the decreasing spaces belong to the space of the complement of the closure, so the
covariances converge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric Real QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N4_5P IGBlueprint.Lib.N29_7.Green

/-! ## Parts of a gradient over a set -/

private lemma ind_sub {S : Set ℂ} (hS : MeasurableSet S) (x y : GradSpace univ) :
    ind hS (x - y) = ind hS x - ind hS y := by
  have h := ind_add hS y (x - y)
  rw [add_sub_cancel] at h
  rw [h, add_sub_cancel_left]

private lemma continuous_ind {S : Set ℂ} (hS : MeasurableSet S) : Continuous (ind hS) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← ind_sub, NNReal.coe_one, one_mul]
    exact norm_ind_le hS _).continuous

private lemma norm_ind_mono {S T : Set ℂ} (hS : MeasurableSet S) (hT : MeasurableSet T) (h : S ⊆ T)
    (x : GradSpace univ) : ‖ind hS x‖ ≤ ‖ind hT x‖ := by
  have e : ind hS x = ind hS (ind hT x) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_ind hS x, coeFn_ind hS (ind hT x), coeFn_ind hT x] with q h1 h2 h3
    rw [h1, h2]
    by_cases hq : q ∈ S ×ˢ (univ : Set (Fin 2))
    · rw [indicator_of_mem hq, indicator_of_mem hq, h3,
        indicator_of_mem (show q ∈ T ×ˢ (univ : Set (Fin 2)) from ⟨h hq.1, mem_univ _⟩)]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq]
  rw [e]
  exact norm_ind_le hS _

/-- Gradients of test functions which live off `F` have no part over a subset of `F`. -/
private lemma ind_eq_zero_of_mem_off {F G W : Set ℂ} (hG : MeasurableSet G) (hGF : G ⊆ F) (hW : Disjoint W F)
    {v : GradSpace univ} (hv : v ∈ gradClosure univ (zeroSpace W)) : ind hG v = 0 := by
  have hcl : IsClosed {v | ind hG v = 0} := isClosed_eq (continuous_ind hG) continuous_const
  refine closure_minimal ?_ hcl (IGBlueprint.Lib.N24_4.ground_dense hv)
  rintro _ ⟨g, hg, rfl⟩
  have hg' : g ∈ zeroSpace univ := ⟨hg.1, hg.2.1, subset_univ _⟩
  show ind hG (gradFeat univ g) = 0
  refine Lp.ext ?_
  filter_upwards [coeFn_ind hG (gradFeat univ g), coeFn_plane hg',
    Lp.coeFn_zero ℝ 2 (gradMeasure univ)] with q h1 h2 h3
  rw [h1, h3, Pi.zero_apply]
  by_cases hq : q ∈ G ×ˢ (univ : Set (Fin 2))
  · rw [indicator_of_mem hq, h2]
    refine IGBlueprint.Lib.N4_5O.gradVal_eq_zero (fderiv_of_notMem_tsupport ℝ fun h => ?_)
    exact hW.ne_of_mem (hg.2.2 h) (hGF hq.1) rfl
  · rw [indicator_of_notMem hq]

private lemma thick_small {G : Set ℂ} (hG : IsClosed G) (x : GradSpace univ) (h0 : ind hG.measurableSet x = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ‖ind (isOpen_thickening (δ := 3 * δ) (E := G)).measurableSet x‖ ≤ ε := by
  set A : ℕ → Set ℂ := fun n => thickening (3 / (n + 1)) G with hA
  have hAm (n : ℕ) : MeasurableSet (A n) := isOpen_thickening.measurableSet
  have hint : Integrable (fun q => x q ^ 2) (gradMeasure univ) := (Lp.memLp x).integrable_sq
  have hlim := tendsto_setIntegral_of_antitone (μ := gradMeasure univ) (f := fun q => x q ^ 2)
    (s := fun n => A n ×ˢ (univ : Set (Fin 2))) (fun n => (hAm n).prod MeasurableSet.univ)
    (fun i j h => prod_mono (thickening_mono (by
      have : (i : ℝ) ≤ j := by exact_mod_cast h
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) G) subset_rfl)
    ⟨0, hint.integrableOn⟩
  have e : (⋂ n, A n ×ˢ (univ : Set (Fin 2))) = G ×ˢ (univ : Set (Fin 2)) := by
    refine Subset.antisymm (fun q hq => ⟨?_, mem_univ _⟩) (subset_iInter fun n =>
      prod_mono (self_subset_thickening (by positivity) G) subset_rfl)
    rw [← hG.closure_eq]
    refine Metric.mem_closure_iff.2 fun r hr => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (3 / r)
    obtain ⟨y, hy, hd⟩ := mem_thickening_iff.1 (mem_iInter.1 hq n).1
    refine ⟨y, hy, hd.trans ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hr] at hn
    nlinarith
  rw [e, ← norm_ind_sq hG.measurableSet, h0, norm_zero, zero_pow two_ne_zero] at hlim
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hlim (ε ^ 2) (by positivity)
  refine ⟨1 / (n + 1), by positivity, fun δ _ hle => ?_⟩
  have h1 := hn n le_rfl
  rw [Real.dist_eq, sub_zero, ← norm_ind_sq (hAm n)] at h1
  have h2 : ‖ind (hAm n) x‖ ^ 2 < ε ^ 2 := (le_abs_self _).trans_lt h1
  have h3 : ‖ind (hAm n) x‖ ≤ ε := by nlinarith [norm_nonneg (ind (hAm n) x)]
  refine (norm_ind_mono _ (hAm n) (thickening_mono ?_ G) x).trans h3
  calc 3 * δ ≤ 3 * (1 / (n + 1)) := by linarith
    _ = 3 / (n + 1) := by ring

/-! ## The walls -/

variable {ι : Type} [Finite ι] {K : ι → ℕ → Set ℂ} {O : Set ℂ}

/-- The Poincaré inequality near a compact part of the closure of the walls. -/
private lemma walls_poincare (hco : ∀ i n, IsConnected (K i n)) (hnt : ∀ i, (K i 0).Nontrivial)
    (hm : ∀ i, Monotone (K i)) :
    ∃ δ₁ > 0, ∀ G : Set ℂ, IsCompact G → G ⊆ closure (⋃ i, ⋃ n, K i n) → ∀ δ, 0 < δ → δ ≤ δ₁ →
      ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ f ∈ zeroSpace (O \ ⋃ i, K i N),
        ∫⁻ x in thickening (3 * δ) G, ENNReal.ofReal (f x ^ 2) ≤
          ENNReal.ofReal (400 * π ^ 2 * 196 / 9 * δ ^ 2) *
            ∫⁻ x in thickening (17 * δ) G, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2) := by
  have h2 (i : ι) : ∃ a ∈ K i 0, ∃ b ∈ K i 0, a ≠ b := hnt i
  choose a ha b hb hab using h2
  obtain ⟨δ₁, hδ₁, hle⟩ : ∃ δ₁ > 0, ∀ i, 40 * δ₁ ≤ dist (a i) (b i) := by
    have : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, 40 * δ ≤ dist (a i) (b i) := by
      refine eventually_all.2 fun i => nhdsWithin_le_nhds ?_
      have h0 : (0 : ℝ) < dist (a i) (b i) / 40 := by
        have := dist_pos.2 (hab i)
        positivity
      filter_upwards [Iio_mem_nhds h0] with δ hδ
      have : δ < dist (a i) (b i) / 40 := hδ
      linarith
    obtain ⟨δ, hδ, h0⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨δ, h0, hδ⟩
  refine ⟨δ₁, hδ₁, fun G hG hGF δ hδ hδle => ?_⟩
  set A : ℕ → Set ℂ := fun n => thickening δ (⋃ i, K i n) with hA
  have hAm : Monotone A := fun m n h => thickening_subset_of_subset δ (iUnion_mono fun i => hm i h)
  have hcov : G ⊆ ⋃ n, A n := by
    intro z hz
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (hGF hz) δ hδ
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨n, hn⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨n, mem_thickening_iff.2 ⟨y, mem_iUnion.2 ⟨i, hn⟩, hd⟩⟩
  obtain ⟨N₀, hN₀⟩ := hG.elim_directed_cover A (fun _ => isOpen_thickening) hcov hAm.directed_le
  refine ⟨N₀, fun N hN f hf => ?_⟩
  refine thick_poincare (hf.1.of_le (by exact_mod_cast le_top)) G hδ fun z hz => ?_
  obtain ⟨g, hg, hzg⟩ := mem_thickening_iff.1 hz
  obtain ⟨p, hp, hgp⟩ := mem_thickening_iff.1 (hAm hN (hN₀ hg))
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  refine ⟨p, ?_, fun r hr => ?_⟩
  · have := dist_triangle p g z
    rw [dist_comm p g, dist_comm g z] at this
    linarith
  obtain ⟨e, he, hfar⟩ : ∃ e ∈ K i N, 10 * δ ≤ dist e p := by
    have ha' := hm i (Nat.zero_le N) (ha i)
    have hb' := hm i (Nat.zero_le N) (hb i)
    have h := dist_triangle_right (a i) (b i) p
    have h40 := hle i
    by_cases h1 : 10 * δ ≤ dist (a i) p
    · exact ⟨_, ha', h1⟩
    · exact ⟨_, hb', by linarith [not_le.1 h1]⟩
  have hc : ContinuousOn (fun y => dist y p) (K i N) := (continuous_id.dist continuous_const).continuousOn
  obtain ⟨q, hq, hqr⟩ := (hco i N).isPreconnected.intermediate_value hi he hc
    (show r ∈ Icc (dist p p) (dist e p) by rw [dist_self]; exact ⟨hr.1.le, hr.2.trans hfar⟩)
  refine ⟨q, by rw [← dist_eq_norm]; exact hqr, image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  exact (hf.2.2 h).2 (mem_iUnion.2 ⟨i, hq⟩)

/-! ## The gradient of a limit vanishes on the walls -/

private lemma fderiv_sinCut {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {η : ℝ} (hη : η ≠ 0) (z : ℂ) :
    fderiv ℝ (fun z => η * Real.sin (f z / η)) z = Real.cos (f z / η) • fderiv ℝ f z := by
  have h1 : HasFDerivAt f (fderiv ℝ f z) z := (hf.differentiable one_ne_zero z).hasFDerivAt
  have h2 := ((h1.mul_const η⁻¹).sin).const_mul η
  simp only [← div_eq_mul_inv] at h2
  rw [h2.fderiv, smul_smul, smul_smul]
  congr 1
  field_simp

/-- Bounded smooth functions of small size have gradients which tend weakly to zero. -/
private lemma inner_small {h : ℂ → ℝ} (hh : h ∈ zeroSpace univ) {g : ℂ → ℝ} (hg : g ∈ zeroSpace univ) :
    ⟪gradFeat univ h, gradFeat univ g⟫ = -((2 * π)⁻¹ * ∑ i : Fin 2,
      ∫ z, h z * fderiv ℝ (fun w => fderiv ℝ g w (gradVec i)) z (gradVec i)) := by
  have h1 : ContDiff ℝ 1 h := (IGBlueprint.Lib.N24_4.ground_space univ).smooth h hh
  have hu (i : Fin 2) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => fderiv ℝ g w (gradVec i)) :=
    (hg.1.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
  have huc (i : Fin 2) : HasCompactSupport (fun w => fderiv ℝ g w (gradVec i)) :=
    hg.2.1.fderiv_apply ℝ (gradVec i)
  have hcd (i : Fin 2) : Continuous fun z => fderiv ℝ h z (gradVec i) :=
    (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcu (i : Fin 2) : Continuous fun z => fderiv ℝ (fun w => fderiv ℝ g w (gradVec i)) z (gradVec i) :=
    (((hu i).of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hprod (i : Fin 2) : Integrable fun z => fderiv ℝ h z (gradVec i) * fderiv ℝ g z (gradVec i) :=
    ((hcd i).mul (hu i).continuous).integrable_of_hasCompactSupport (huc i).mul_left
  have parts (i : Fin 2) : ∫ z, fderiv ℝ h z (gradVec i) * fderiv ℝ g z (gradVec i) =
      -∫ z, h z * fderiv ℝ (fun w => fderiv ℝ g w (gradVec i)) z (gradVec i) := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := h)
      (g := fun w => fderiv ℝ g w (gradVec i)) (v := gradVec i) (hprod i)
      ((h1.continuous.mul (hcu i)).integrable_of_hasCompactSupport hh.2.1.mul_right)
      ((h1.continuous.mul (hu i).continuous).integrable_of_hasCompactSupport hh.2.1.mul_right)
      (fun z _ => h1.differentiable one_ne_zero z) (fun z _ => (hu i).differentiable (by simp) z)
    rw [this, neg_neg]
  have e : ⟪gradFeat univ h, gradFeat univ g⟫ =
      ∫ q, gradVal h q * gradVal g q ∂gradMeasure univ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_plane hh, coeFn_plane hg] with q a b
    rw [a, b, RCLike.inner_apply, conj_trivial, mul_comm]
  have hint : Integrable (fun q => gradVal h q * gradVal g q) (gradMeasure univ) := by
    have m (u : ℂ → ℝ) (hu : u ∈ zeroSpace univ) : MemLp (gradVal u) 2 (gradMeasure univ) :=
      memLp_gradVal ((IGBlueprint.Lib.N24_4.ground_space univ).smooth u hu)
        ((IGBlueprint.Lib.N24_4.ground_space univ).energy u hu)
    exact (m h hh).integrable_mul (m g hg)
  have hc : ((Real.sqrt (2 * π))⁻¹) ^ 2 = (2 * π)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [e, integral_prod _ hint]
  simp only [integral_count, Measure.restrict_univ]
  have e2 (z : ℂ) : ∑ i : Fin 2, gradVal h (z, i) * gradVal g (z, i) =
      (2 * π)⁻¹ * ∑ i : Fin 2, fderiv ℝ h z (gradVec i) * fderiv ℝ g z (gradVec i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [gradVal]
    rw [← hc]
    ring
  simp_rw [e2]
  rw [integral_const_mul, integral_finset_sum _ fun i _ => hprod i]
  simp_rw [parts]
  rw [Finset.sum_neg_distrib, mul_neg]

/-- A vector of all the decreasing spaces has no gradient on a compact part of the closure of the walls. -/
private lemma ind_eq_zero_on_walls (hco : ∀ i n, IsConnected (K i n)) (hnt : ∀ i, (K i 0).Nontrivial)
    (hm : ∀ i, Monotone (K i)) {x : GradSpace univ}
    (hx : ∀ n, x ∈ gradClosure univ (zeroSpace (O \ ⋃ i, K i n))) {G : Set ℂ} (hG : IsCompact G)
    (hGF : G ⊆ closure (⋃ i, ⋃ n, K i n)) : ind hG.measurableSet x = 0 := by
  obtain ⟨δ₁, hδ₁, hP⟩ := walls_poincare (O := O) hco hnt hm
  set η : ℕ → ℝ := fun k => (1 / 2) ^ k with hη
  have hη0 (k : ℕ) : 0 < η k := by positivity
  set δ : ℕ → ℝ := fun k => min δ₁ ((1 / 4) ^ k) with hδ
  have hδ0 (k : ℕ) : 0 < δ k := lt_min hδ₁ (by positivity)
  have pick (k : ℕ) : ∃ f : ℂ → ℝ, f ∈ zeroSpace univ ∧ ‖x - gradFeat univ f‖ ≤ η k ∧
      ∫⁻ z in G, ENNReal.ofReal (f z ^ 2) ≤ ENNReal.ofReal (400 * π ^ 2 * 196 / 9 * δ k ^ 2) *
        ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
    obtain ⟨N, hN⟩ := hP G hG hGF (δ k) (hδ0 k) (min_le_left _ _)
    obtain ⟨g0, hg0, hd⟩ := Metric.mem_closure_iff.1 (IGBlueprint.Lib.N24_4.ground_dense (hx N)) (η k) (hη0 k)
    obtain ⟨f, hf, rfl⟩ := hg0
    refine ⟨f, ⟨hf.1, hf.2.1, subset_univ _⟩, by rw [← dist_eq_norm]; exact hd.le, ?_⟩
    refine (lintegral_mono_set (self_subset_thickening (by have := hδ0 k; positivity) G)).trans
      ((hN N le_rfl f hf).trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _))
  choose f hf hfx hfG using pick
  set h : ℕ → ℂ → ℝ := fun k z => η k * Real.sin (f k z / η k) with hh
  have hh0 (k : ℕ) : h k ∈ zeroSpace univ := by
    refine ⟨contDiff_const.mul (Real.contDiff_sin.comp ((hf k).1.div_const _)), ?_, subset_univ _⟩
    exact (hf k).2.1.comp_left (g := fun t => η k * Real.sin (t / η k)) (by simp)
  have hf1 (k : ℕ) : ContDiff ℝ 1 (f k) := (IGBlueprint.Lib.N24_4.ground_space univ).smooth _ (hf k)
  have hdh (k : ℕ) (z : ℂ) : fderiv ℝ (h k) z = Real.cos (f k z / η k) • fderiv ℝ (f k) z :=
    fderiv_sinCut (hf1 k) (hη0 k).ne' z
  have hgv (k : ℕ) (q : ℂ × Fin 2) : gradVal (h k) q = Real.cos (f k q.1 / η k) * gradVal (f k) q := by
    simp only [gradVal, hdh, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
    ring
  set B : ℝ := ‖x‖ + 1 with hB
  have hnf (k : ℕ) : ‖gradFeat univ (f k)‖ ≤ B := by
    have h1 := norm_le_insert x (gradFeat univ (f k))
    have h2 : η k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := hfx k
    linarith
  have henergy (k : ℕ) : ∫ z, ‖fderiv ℝ (f k) z‖ ^ 2 ≤ 2 * π * B ^ 2 := by
    have h1 := norm_plane_sq (hf k)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hnf k) 2
    rw [h1] at h2
    exact (inv_mul_le_iff₀ (by positivity)).1 h2
  have hnh (k : ℕ) : ‖gradFeat univ (h k)‖ ≤ B := by
    refine le_trans ?_ (hnf k)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_plane_sq (hh0 k), norm_plane_sq (hf k)]
    have i1 (u : ℂ → ℝ) (hu : u ∈ zeroSpace univ) : Integrable fun z => ‖fderiv ℝ u z‖ ^ 2 := by
      have := (IGBlueprint.Lib.N24_4.ground_space univ).energy _ hu
      rwa [integrableOn_univ] at this
    refine mul_le_mul_of_nonneg_left (integral_mono (i1 _ (hh0 k)) (i1 _ (hf k)) fun z => ?_) (by positivity)
    rw [hdh, norm_smul, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) 2
  have hcos : ∀ᵐ z ∂volume.restrict G, Tendsto (fun k => Real.cos (f k z / η k)) atTop (𝓝 1) := by
    set M : ℝ := 400 * π ^ 2 * 196 / 9 * (2 * π * B ^ 2) with hM
    have hM0 : 0 ≤ M := by positivity
    have hm (k : ℕ) : Measurable fun z => ENNReal.ofReal ((f k z / η k) ^ 2) :=
      ENNReal.measurable_ofReal.comp (((hf1 k).continuous.div_const _).pow 2).measurable
    have hk (k : ℕ) : ∫⁻ z in G, ENNReal.ofReal ((f k z / η k) ^ 2) ≤ ENNReal.ofReal (M * (1 / 4) ^ k) := by
      have e : (fun z => ENNReal.ofReal ((f k z / η k) ^ 2)) =
          fun z => ENNReal.ofReal ((η k ^ 2)⁻¹) * ENNReal.ofReal (f k z ^ 2) := by
        funext z
        rw [← ENNReal.ofReal_mul (by positivity), div_pow, div_eq_inv_mul]
      rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have i1 : Integrable fun z => ‖fderiv ℝ (f k) z‖ ^ 2 := by
        have := (IGBlueprint.Lib.N24_4.ground_space univ).energy _ (hf k)
        rwa [integrableOn_univ] at this
      have h1 := hfG k
      rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)] at h1
      refine (mul_le_mul_right h1 _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd : δ k ^ 2 ≤ ((1 / 4 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (hδ0 k).le (min_le_right _ _) 2
      have he : (η k ^ 2)⁻¹ * ((1 / 4 : ℝ) ^ k) = 1 := by
        have : η k ^ 2 = (1 / 4 : ℝ) ^ k := by
          rw [hη]; dsimp only; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [this, inv_mul_cancel₀ (by positivity)]
      calc (η k ^ 2)⁻¹ * (400 * π ^ 2 * 196 / 9 * δ k ^ 2 * ∫ z, ‖fderiv ℝ (f k) z‖ ^ 2)
          ≤ (η k ^ 2)⁻¹ * (400 * π ^ 2 * 196 / 9 * ((1 / 4 : ℝ) ^ k) ^ 2 * (2 * π * B ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) (henergy k)
              (integral_nonneg fun _ => sq_nonneg _) (by positivity)
        _ = M * (1 / 4) ^ k * ((η k ^ 2)⁻¹ * (1 / 4 : ℝ) ^ k) := by rw [hM]; ring
        _ = M * (1 / 4) ^ k := by rw [he, mul_one]
    have hsum : ∫⁻ z in G, ∑' k, ENNReal.ofReal ((f k z / η k) ^ 2) ≠ ⊤ := by
      rw [lintegral_tsum fun k => (hm k).aemeasurable]
      have hs : Summable fun k : ℕ => M * (1 / 4) ^ k :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hk)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) hsum] with z hz
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
    have h2 : Tendsto (fun k => (f k z / η k) ^ 2) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      refine this.congr fun k => ?_
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    have h3 : Tendsto (fun k => f k z / η k) atTop (𝓝 0) := by
      have h4 := h2.sqrt
      rw [Real.sqrt_zero] at h4
      refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h4.congr fun k => ?_)
      exact Real.sqrt_sq_eq_abs _
    have := (Real.continuous_cos.tendsto 0).comp h3
    rwa [Real.cos_zero] at this
  set u := ind hG.measurableSet x with hu
  have hηt : Tendsto η atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  -- the pairings of the cut functions with the part of `x` over `G` tend to its square norm
  have lim1 : Tendsto (fun k => ⟪gradFeat univ (h k), u⟫) atTop (𝓝 (‖u‖ ^ 2)) := by
    set S : Set (ℂ × Fin 2) := G ×ˢ (univ : Set (Fin 2)) with hS
    have hSm : MeasurableSet S := hG.measurableSet.prod MeasurableSet.univ
    set c : ℕ → ℂ × Fin 2 → ℝ := fun k q => Real.cos (f k q.1 / η k) with hc
    have hcm (k : ℕ) : Measurable (c k) :=
      (Real.continuous_cos.comp ((hf1 k).continuous.div_const _)).measurable.comp measurable_fst
    have hxi : Integrable (fun q => x q ^ 2) (gradMeasure univ) := (Lp.memLp x).integrable_sq
    set d : ℕ → GradSpace univ := fun k => gradFeat univ (f k) - x with hd
    have hdi (k : ℕ) : Integrable (fun q => d k q ^ 2) (gradMeasure univ) := (Lp.memLp (d k)).integrable_sq
    have hnorm (v : GradSpace univ) : ∫ q, v q ^ 2 ∂gradMeasure univ = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      show v q ^ 2 = ⟪v q, v q⟫
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hci (k : ℕ) : Integrable (fun q => S.indicator (fun q => c k q * x q ^ 2) q) (gradMeasure univ) := by
      refine (hxi.bdd_mul (c := 1) (hcm k).aestronglyMeasurable (ae_of_all _ fun q => ?_)).indicator hSm
      exact Real.abs_cos_le_one _
    have A : Tendsto (fun k => ∫ q, S.indicator (fun q => c k q * x q ^ 2) q ∂gradMeasure univ) atTop
        (𝓝 (‖u‖ ^ 2)) := by
      rw [hu, norm_ind_sq hG.measurableSet, ← hS, ← integral_indicator hSm]
      refine tendsto_integral_of_dominated_convergence (fun q => x q ^ 2)
        (fun k => (hci k).aestronglyMeasurable) hxi (fun k => ae_of_all _ fun q => ?_) ?_
      · refine (norm_indicator_le_norm_self _ _).trans ?_
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg (x q))]
        exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)
      · have hq : ∀ᵐ q ∂gradMeasure univ, q.1 ∈ G → Tendsto (fun k => c k q) atTop (𝓝 1) := by
          have := (ae_restrict_iff' hG.measurableSet).1 hcos
          rw [gradMeasure, Measure.restrict_univ]
          exact Measure.quasiMeasurePreserving_fst.ae this
        filter_upwards [hq] with q hq
        by_cases h1 : q ∈ S
        · simp only [indicator_of_mem h1]
          have := (hq h1.1).mul_const (x q ^ 2)
          rwa [one_mul] at this
        · simp only [indicator_of_notMem h1]
          exact tendsto_const_nhds
    have Bd (k : ℕ) : |⟪gradFeat univ (h k), u⟫ - ∫ q, S.indicator (fun q => c k q * x q ^ 2) q ∂gradMeasure univ|
        ≤ η k * ((1 + ‖x‖ ^ 2) / 2) := by
      have e1 : ⟪gradFeat univ (h k), u⟫ =
          ∫ q, S.indicator (fun q => c k q * (d k q * x q) + c k q * x q ^ 2) q ∂gradMeasure univ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_plane (hh0 k), coeFn_plane (hf k), coeFn_ind hG.measurableSet x,
          Lp.coeFn_sub (gradFeat univ (f k)) x] with q a b cq s
        rw [hu, cq, a, RCLike.inner_apply, conj_trivial, ← hS]
        by_cases h1 : q ∈ S
        · rw [indicator_of_mem h1, indicator_of_mem h1, hgv]
          have e : d k q = gradVal (f k) q - x q := by rw [hd]; dsimp only; rw [s, Pi.sub_apply, b]
          rw [e]
          simp only [hc]
          ring
        · rw [indicator_of_notMem h1, indicator_of_notMem h1, zero_mul]
      have hdx : Integrable (fun q => d k q * x q) (gradMeasure univ) := (Lp.memLp (d k)).integrable_mul (Lp.memLp x)
      have hcdx : Integrable (fun q => S.indicator (fun q => c k q * (d k q * x q)) q) (gradMeasure univ) :=
        (hdx.bdd_mul (c := 1) (hcm k).aestronglyMeasurable
          (ae_of_all _ fun q => Real.abs_cos_le_one _)).indicator hSm
      have e2 : ⟪gradFeat univ (h k), u⟫ - ∫ q, S.indicator (fun q => c k q * x q ^ 2) q ∂gradMeasure univ =
          ∫ q, S.indicator (fun q => c k q * (d k q * x q)) q ∂gradMeasure univ := by
        rw [e1, sub_eq_iff_eq_add, ← integral_add hcdx (hci k)]
        exact integral_congr_ae (ae_of_all _ fun q => by
          by_cases h1 : q ∈ S <;> simp [h1])
      rw [e2, ← Real.norm_eq_abs]
      have he := hη0 k
      have hbound : Integrable (fun q => ((η k)⁻¹ * d k q ^ 2 + η k * x q ^ 2) / 2) (gradMeasure univ) :=
        (((hdi k).const_mul _).add (hxi.const_mul _)).div_const 2
      refine (norm_integral_le_of_norm_le hbound (ae_of_all _ fun q => ?_)).trans ?_
      · refine (norm_indicator_le_norm_self _ _).trans ?_
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans ?_
        rw [Real.norm_eq_abs, abs_mul, le_div_iff₀ two_pos, inv_mul_eq_div]
        have h1 : 0 ≤ (|d k q| - η k * |x q|) ^ 2 / η k := div_nonneg (sq_nonneg _) he.le
        have h2 : (|d k q| - η k * |x q|) ^ 2 / η k =
            d k q ^ 2 / η k + η k * x q ^ 2 - |d k q| * |x q| * 2 := by
          rw [← sq_abs (d k q), ← sq_abs (x q)]
          field_simp
          ring
        linarith
      · rw [integral_div, integral_add ((hdi k).const_mul _) (hxi.const_mul _), integral_const_mul,
          integral_const_mul, hnorm, hnorm]
        have h1 : ‖d k‖ ≤ η k := by
          rw [hd]; dsimp only; rw [norm_sub_rev]; exact hfx k
        have h2 : (η k)⁻¹ * ‖d k‖ ^ 2 ≤ η k := by
          rw [inv_mul_le_iff₀ he, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith
    have C : Tendsto (fun k => ⟪gradFeat univ (h k), u⟫ -
        ∫ q, S.indicator (fun q => c k q * x q ^ 2) q ∂gradMeasure univ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => (Real.norm_eq_abs _).le.trans (Bd k)) ?_
      have := hηt.mul_const ((1 + ‖x‖ ^ 2) / 2)
      rwa [zero_mul] at this
    have := C.add A
    rw [zero_add] at this
    exact this.congr fun k => sub_add_cancel _ _
  -- and they tend to zero
  have lim2 : Tendsto (fun k => ⟪gradFeat univ (h k), u⟫) atTop (𝓝 0) := by
    set L := gradClosure univ (zeroSpace (univ : Set ℂ)) with hL
    have : CompleteSpace L := (Submodule.isClosed_topologicalClosure _ :
      IsClosed (L : Set (GradSpace univ))).completeSpace_coe
    have hmem (k : ℕ) : gradFeat univ (h k) ∈ L := gradFeat_mem_gradClosure (hh0 k)
    have test (g : ℂ → ℝ) (hg : g ∈ zeroSpace univ) :
        Tendsto (fun k => ⟪gradFeat univ (h k), gradFeat univ g⟫) atTop (𝓝 0) := by
      set D2 : Fin 2 → ℂ → ℝ := fun i z => fderiv ℝ (fun w => fderiv ℝ g w (gradVec i)) z (gradVec i)
        with hD2
      have hD2i (i : Fin 2) : Integrable (D2 i) := by
        have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => fderiv ℝ g w (gradVec i)) :=
          (hg.1.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
        refine Continuous.integrable_of_hasCompactSupport ?_
          ((hg.2.1.fderiv_apply ℝ (gradVec i)).fderiv_apply ℝ (gradVec i))
        exact ((h1.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
          one_ne_zero).clm_apply continuous_const
      have h0 (i : Fin 2) : Tendsto (fun k => ∫ z, h k z * D2 i z) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k => η k * ∫ z, ‖D2 i z‖) (fun k => ?_) ?_
        · rw [← integral_const_mul]
          refine norm_integral_le_of_norm_le ((hD2i i).norm.const_mul _) (ae_of_all _ fun z => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [hh]; dsimp only
          rw [norm_mul, Real.norm_of_nonneg (hη0 k).le]
          exact mul_le_of_le_one_right (hη0 k).le (Real.abs_sin_le_one _)
        · have := hηt.mul_const (∫ z, ‖D2 i z‖)
          rwa [zero_mul] at this
      have hs := ((tendsto_finsetSum Finset.univ fun i _ => h0 i).const_mul (2 * π)⁻¹).neg
      simp only [Finset.sum_const_zero, mul_zero, neg_zero] at hs
      exact hs.congr fun k => (inner_small (hh0 k) hg).symm
    have weak (v : GradSpace univ) (hv : v ∈ L) :
        Tendsto (fun k => ⟪gradFeat univ (h k), v⟫) atTop (𝓝 0) := by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      have hB0 : 0 < B := by positivity
      obtain ⟨g0, hg0, hd⟩ := Metric.mem_closure_iff.1 (IGBlueprint.Lib.N24_4.ground_dense hv)
        (ε / (2 * B)) (by positivity)
      obtain ⟨g, hg, rfl⟩ := hg0
      obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (test g hg) (ε / 2) (by positivity)
      refine ⟨n, fun k hk => ?_⟩
      have h1 := hn k hk
      rw [Real.dist_eq, sub_zero] at h1 ⊢
      have e : ⟪gradFeat univ (h k), v⟫ = ⟪gradFeat univ (h k), gradFeat univ g⟫ +
          ⟪gradFeat univ (h k), v - gradFeat univ g⟫ := by rw [inner_sub_right]; ring
      have h2 : |⟪gradFeat univ (h k), v - gradFeat univ g⟫| ≤ B * (ε / (2 * B)) := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hnh k) ?_ (norm_nonneg _) hB0.le)
        rw [← dist_eq_norm]; exact hd.le
      have h3 : B * (ε / (2 * B)) = ε / 2 := by field_simp
      rw [e]
      exact (abs_add_le _ _).trans_lt (by linarith)
    refine (weak _ (Submodule.starProjection_apply_mem L u)).congr fun k => ?_
    have h1 := Submodule.starProjection_inner_eq_zero (K := L) u _ (hmem k)
    rw [inner_sub_left, sub_eq_zero] at h1
    rw [real_inner_comm, ← h1, real_inner_comm]
  have h0 : ‖u‖ ^ 2 = 0 := tendsto_nhds_unique lim1 lim2
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

/-! ## Synthesis -/

/-- A cut-off at a large radius: it keeps the closure of the walls inside a disc, and the rest of a test function which
vanishes on a far reaching piece pairs little with a vector with a small tail. -/
private lemma far_cut (hco : ∀ i n, IsConnected (K i n)) (hnt : ∀ i, (K i 0).Nontrivial)
    (hm : ∀ i, Monotone (K i)) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ (y : GradSpace univ) (ε : ℝ), 0 < ε →
      ∃ (R : ℝ) (χ : ℂ → ℝ) (N₀ : ℕ), 1 ≤ R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
        (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z, ‖fderiv ℝ χ z‖ ≤ M) ∧
        (∀ z ∈ tsupport χ, z ∈ closure (⋃ i, ⋃ n, K i n) → ‖z‖ ≤ 2 * R) ∧
        ∀ N, N₀ ≤ N → ∀ f ∈ zeroSpace (O \ ⋃ i, K i N),
          |⟪y, gradFeat univ (f * fun z => 1 - χ z)⟫| ≤ ε * (C * ‖gradFeat univ f‖) := by
  have : Fintype ι := Fintype.ofFinite ι
  have h2 (i : ι) : ∃ a, a ∈ K i 0 := let ⟨a, ha, _⟩ := hnt i; ⟨a, ha⟩
  choose a ha using h2
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_cut
  set C : ℝ := 2 + 8 * π ^ 2 * (2 * M) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨M, √C, hM0, sqrt_nonneg _, fun y ε hε => ?_⟩
  set F := closure (⋃ i, ⋃ n, K i n) with hF
  set R₀ : ℝ := 1 + ∑ i, ‖a i‖ with hR₀
  have hsum0 : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have haR (i : ι) : ‖a i‖ ≤ R₀ := by
    have := Finset.single_le_sum (f := fun i => ‖a i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  by_cases hb : Bornology.IsBounded F
  · obtain ⟨r, hr⟩ := hb.subset_closedBall 0
    refine ⟨max 1 r, fun _ => 1, 0, le_max_left _ _, contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩,
      fun z => by simpa using hM0, fun z _ hz => ?_, fun N _ f _ => ?_⟩
    · have h1 := mem_closedBall_zero_iff.1 (hr hz)
      have h3 := le_max_right 1 r
      have h4 := le_max_left 1 r
      linarith
    · have e : (f * fun _ : ℂ => (1 : ℝ) - 1) = 0 := by funext z; simp
      have e0 : gradFeat univ (0 : ℂ → ℝ) = 0 := by
        have h0 : (0 : ℂ → ℝ) ∈ zeroSpace univ := (IGBlueprint.Lib.N24_4.ground_space univ).zero_mem
        have h1 := norm_plane_sq h0
        simp only [fderiv_zero, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, integral_zero, mul_zero] at h1
        exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
      rw [e, e0, inner_zero_right, abs_zero]
      positivity
  obtain ⟨m, hmt⟩ := tail_small y hε
  set R : ℝ := max R₀ (m + 1) with hR
  have hR1 : 1 ≤ R := le_trans (by linarith) (le_max_left R₀ _)
  have hR0 : 0 < R := by linarith
  set S : Set ℂ := {z | R ≤ ‖z‖} with hSdef
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have htail : ‖ind hS y‖ ≤ ε := by
    have hm' : MeasurableSet {z : ℂ | (m : ℝ) ≤ ‖z‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    refine (norm_ind_mono hS hm' (fun z hz => ?_) y).trans (hmt hm')
    have h1 : R ≤ ‖z‖ := hz
    have h3 : (m : ℝ) + 1 ≤ R := le_max_right _ _
    show (m : ℝ) ≤ ‖z‖
    linarith
  obtain ⟨i, N₀, z₁, hz₁, hfar⟩ : ∃ i N₀, ∃ z ∈ K i N₀, 2 * R < ‖z‖ := by
    by_contra hcon
    push Not at hcon
    refine hb ((isBounded_closedBall (x := (0 : ℂ)) (r := 2 * R)).subset
      (closure_minimal (iUnion_subset fun i => iUnion_subset fun n z hz => ?_) isClosed_closedBall))
    exact mem_closedBall_zero_iff.2 (hcon i n z hz)
  set w : ℂ → ℝ := fun z => 1 - bump 0 (2 * R) z with hwdef
  have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := contDiff_const.sub (contDiff_bump 0 _)
  have hb0 : (0 : ℝ) < 2 * R := by positivity
  refine ⟨R, bump 0 (2 * R), N₀, hR1, contDiff_bump 0 _,
    fun z => ⟨bump_nonneg _ _ _, bump_le_one _ _ _⟩, fun z => ?_, fun z hz _ => ?_, fun N hN f hf => ?_⟩
  · refine (norm_fderiv_bump_le hb0 hM z).trans ?_
    rw [div_le_iff₀ hb0]
    nlinarith
  · have : tsupport (bump 0 (2 * R)) ⊆ closedBall 0 (2 * R) := by
      refine closure_minimal (fun b hb' => ?_) isClosed_closedBall
      rw [mem_closedBall_zero_iff]
      by_contra hc
      exact hb' (bump_of_ge hb0 (by rw [sub_zero]; exact (not_le.1 hc).le))
    exact mem_closedBall_zero_iff.1 (this hz)
  have hfu : f ∈ zeroSpace univ := ⟨hf.1, hf.2.1, subset_univ _⟩
  have hfw : f * w ∈ zeroSpace univ := IGBlueprint.Lib.N4_5Q.mem_zeroSpace_mul hfu hw
  change |⟪y, gradFeat univ (f * w)⟫| ≤ ε * (√C * ‖gradFeat univ f‖)
  have hz : ∀ r ∈ Icc R (2 * R), ∃ z, ‖z - 0‖ = r ∧ f z = 0 := by
    intro r hr
    have hlo : ‖a i‖ ≤ r := (haR i).trans ((le_max_left _ _).trans hr.1)
    have hhi : r ≤ ‖z₁‖ := hr.2.trans hfar.le
    have ha' : a i ∈ K i N := hm i (Nat.zero_le N) (ha i)
    have hz' : z₁ ∈ K i N := hm i hN hz₁
    obtain ⟨q, hq, hqr⟩ := (hco i N).isPreconnected.intermediate_value ha' hz'
      continuous_norm.continuousOn ⟨hlo, hhi⟩
    refine ⟨q, by rw [sub_zero]; exact hqr, image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    exact (hf.2.2 h).2 (mem_iUnion.2 ⟨i, hq⟩)
  have hfd : ∀ z ∉ S, fderiv ℝ (f * w) z = 0 := by
    intro z hzS
    have hlt : ‖z‖ < R := not_le.1 hzS
    refine IGBlueprint.Lib.N4_5Q.fderiv_mul_eq_zero ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with b hb'
    have : bump 0 (2 * R) b = 1 := bump_of_le hb0
      (by rw [sub_zero]; have h' : ‖b‖ < R := hb'; linarith)
    simp [hwdef, this]
  have hbd : ‖gradFeat univ (f * w)‖ ≤ √C * ‖ind hS (gradFeat univ f)‖ := by
    have hL := lintegral_energy_mul (f := f) (w := w) ((IGBlueprint.Lib.N24_4.ground_space univ).smooth f hfu)
      (hw.of_le (by simp)) hS (p := 0) (a := R) (b := 2 * R) (K := M / R) hR0
      (fun z => by
        have h1 := bump_nonneg 0 (2 * R) z
        have h2 := bump_le_one 0 (2 * R) z
        rw [hwdef]; dsimp only; rw [abs_le]; constructor <;> linarith)
      (fun z hz => by
        by_contra hc
        have : bump 0 (2 * R) z = 1 := bump_of_le hb0
          (by rw [sub_zero]; have : ‖z‖ < R := not_le.1 hc; linarith)
        exact hz (by simp [hwdef, this]))
      (fun z => by
        have h1 : fderiv ℝ w z = -fderiv ℝ (bump 0 (2 * R)) z := fderiv_const_sub 1
        rw [h1, norm_neg]
        refine (norm_fderiv_bump_le hb0 hM z).trans (le_of_eq ?_)
        field_simp)
      (fun z hz => by
        have h1 : fderiv ℝ w z = -fderiv ℝ (bump 0 (2 * R)) z := fderiv_const_sub 1
        rw [h1, neg_ne_zero] at hz
        have h2 := mt (fderiv_bump_eq_zero (p := 0) (z := z) hb0) hz
        rw [not_or, not_lt, not_lt, sub_zero] at h2
        exact ⟨by rw [sub_zero]; linarith [h2.1], by rw [sub_zero]; exact h2.2⟩)
      (fun z hz => by
        have := hz.1
        rw [sub_zero] at this
        exact this)
      hz
    have e3 : 2 + 8 * π ^ 2 * (M / R) ^ 2 * (2 * R) ^ 2 = 2 + 8 * π ^ 2 * (2 * M) ^ 2 := by
      field_simp
    have i1 : Integrable fun z => ‖fderiv ℝ (f * w) z‖ ^ 2 := by
      have := (IGBlueprint.Lib.N24_4.ground_space univ).energy _ hfw
      rwa [integrableOn_univ] at this
    have i2 : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) S :=
      ((IGBlueprint.Lib.N24_4.ground_space univ).energy f hfu).mono_set (subset_univ _)
    rw [e3, ← hC, ← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul hC0, ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hC0 (setIntegral_nonneg hS fun _ _ => sq_nonneg _))] at hL
    have h2 : ‖gradFeat univ (f * w)‖ ^ 2 ≤ C * ‖ind hS (gradFeat univ f)‖ ^ 2 := by
      rw [norm_plane_sq hfw, norm_ind_gradFeat_sq hS hfu, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hL (by positivity)
    refine le_of_sq_le_sq (h2.trans_eq ?_) (by positivity)
    rw [mul_pow, sq_sqrt hC0]
  rw [inner_ind hS y hfw hfd]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul htail ?_ (norm_nonneg _) hε.le)
  exact hbd.trans (mul_le_mul_of_nonneg_left (norm_ind_le hS _) (sqrt_nonneg _))

set_option maxHeartbeats 1600000 in
/-- **Synthesis off the walls**: a gradient of all the decreasing spaces belongs to the space off the closure. -/
private lemma synth_walls (hco : ∀ i n, IsConnected (K i n)) (hnt : ∀ i, (K i 0).Nontrivial)
    (hm : ∀ i, Monotone (K i)) {x : GradSpace univ}
    (hx : ∀ n, x ∈ gradClosure univ (zeroSpace (O \ ⋃ i, K i n))) :
    x ∈ gradClosure univ (zeroSpace (O \ closure (⋃ i, ⋃ n, K i n))) := by
  set F := closure (⋃ i, ⋃ n, K i n) with hF
  set W : Set ℂ := O \ F with hW
  set L := gradClosure univ (zeroSpace W) with hL
  have : CompleteSpace L := (Submodule.isClosed_topologicalClosure _ :
    IsClosed (L : Set (GradSpace univ))).completeSpace_coe
  set y := x - L.starProjection x with hy
  have hyL : ∀ v ∈ L, ⟪y, v⟫ = 0 := fun v hv => Submodule.starProjection_inner_eq_zero x v hv
  have hsubW (n : ℕ) : W ⊆ O \ ⋃ i, K i n := by
    refine diff_subset_diff_right (iUnion_subset fun i => ?_)
    exact (subset_iUnion_of_subset i (subset_iUnion (K i) n)).trans subset_closure
  have hyn (n : ℕ) : y ∈ gradClosure univ (zeroSpace (O \ ⋃ i, K i n)) :=
    sub_mem (hx n) (IGBlueprint.Lib.N24_4.ground_mono (hsubW n) (Submodule.starProjection_apply_mem L x))
  obtain ⟨M, C, hM0, hC0, hfar⟩ := far_cut (O := O) hco hnt hm
  obtain ⟨Cw, hCw0, hcutw⟩ := exists_wall_cutoff
  obtain ⟨δ₁, hδ₁, hP⟩ := walls_poincare (O := O) hco hnt hm
  set A : ℝ := M + Cw with hA
  set P : ℝ := 400 * π ^ 2 * 196 / 9 with hPdef
  have hP0 : 0 ≤ P := by positivity
  set C₃ : ℝ := 2 + 2 * A ^ 2 * P with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  have key : ∀ ε, 0 < ε → ε ≤ 1 → ‖y‖ ^ 2 ≤ ε * (‖y‖ + (√C₃ + C) * (‖x‖ + 1)) := by
    intro ε hε hε1
    obtain ⟨R, χ, Na, hR1, hχ, hχ01, hχd, hχF, hχfar⟩ := hfar y ε hε
    set G : Set ℂ := F ∩ closedBall 0 (2 * R) with hG
    have hGc : IsCompact G := (isCompact_closedBall _ _).inter_left isClosed_closure
    have hGF : G ⊆ F := inter_subset_left
    have hxG : ind hGc.isClosed.measurableSet x = 0 := ind_eq_zero_on_walls hco hnt hm hx hGc hGF
    have hyG : ind hGc.isClosed.measurableSet y = 0 := by
      rw [hy, ind_sub, hxG, ind_eq_zero_of_mem_off hGc.isClosed.measurableSet hGF
        (show Disjoint W F from disjoint_sdiff_left) (Submodule.starProjection_apply_mem L x), sub_zero]
    obtain ⟨δ₀, hδ₀, hsm⟩ := thick_small hGc.isClosed y hyG hε
    set δ : ℝ := min (min 1 δ₁) δ₀ with hδdef
    have hδ : 0 < δ := lt_min (lt_min one_pos hδ₁) hδ₀
    have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    set S : Set ℂ := thickening (3 * δ) G with hSdef
    have hSm : MeasurableSet S := isOpen_thickening.measurableSet
    have htail : ‖ind hSm y‖ ≤ ε := hsm δ hδ (min_le_right _ _)
    obtain ⟨Nb, hNb⟩ := hP G hGc hGF δ hδ ((min_le_left _ _).trans (min_le_right _ _))
    set N := max Na Nb with hN
    obtain ⟨g0, hg0, hd⟩ := Metric.mem_closure_iff.1 (IGBlueprint.Lib.N24_4.ground_dense (hx N)) ε hε
    obtain ⟨f, hf, rfl⟩ := hg0
    have hfu : f ∈ zeroSpace univ := ⟨hf.1, hf.2.1, subset_univ _⟩
    have hPf := hNb N (le_max_right _ _) f hf
    obtain ⟨w, hw, hw01, hw1, hw0, hwd⟩ := hcutw G δ hδ
    set u : ℂ → ℝ := f * χ * w with hu
    have huu : u ∈ zeroSpace univ :=
      IGBlueprint.Lib.N4_5Q.mem_zeroSpace_mul (IGBlueprint.Lib.N4_5Q.mem_zeroSpace_mul hfu hχ) hw
    have hgu : f * χ * (fun z => 1 - w z) ∈ zeroSpace univ :=
      IGBlueprint.Lib.N4_5Q.mem_zeroSpace_mul (IGBlueprint.Lib.N4_5Q.mem_zeroSpace_mul hfu hχ)
        (contDiff_const.sub hw)
    have hfar' : f * (fun z => 1 - χ z) ∈ zeroSpace univ :=
      IGBlueprint.Lib.N4_5Q.mem_zeroSpace_mul hfu (contDiff_const.sub hχ)
    have hgW : f * χ * (fun z => 1 - w z) ∈ zeroSpace W := by
      refine ⟨hgu.1, hgu.2.1, fun z hz => ?_⟩
      have h1 : z ∈ tsupport (f * χ) := tsupport_mul_subset_left hz
      have h2 : z ∈ tsupport (fun z => 1 - w z) := tsupport_mul_subset_right hz
      have h3 : z ∈ tsupport f := tsupport_mul_subset_left h1
      have h4 : z ∈ tsupport χ := tsupport_mul_subset_right h1
      refine ⟨(hf.2.2 h3).1, fun hzF => ?_⟩
      have h5 : z ∈ thickening δ G :=
        self_subset_thickening hδ G ⟨hzF, mem_closedBall_zero_iff.2 (hχF z h4 hzF)⟩
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ h2
      filter_upwards [isOpen_thickening.mem_nhds h5] with b hb
      simp [hw1 b hb]
    -- the part near the walls
    have hf1 : ContDiff ℝ 1 f := (IGBlueprint.Lib.N24_4.ground_space univ).smooth f hfu
    have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
    have hw1' : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast le_top)
    have hdu (z : ℂ) : fderiv ℝ u z =
        (χ z * w z) • fderiv ℝ f z + f z • (χ z • fderiv ℝ w z + w z • fderiv ℝ χ z) := by
      have e : u = f * (χ * w) := by rw [hu, mul_assoc]
      rw [e, fderiv_mul (hf1.differentiable one_ne_zero z)
        ((hχ1.differentiable one_ne_zero z).mul (hw1'.differentiable one_ne_zero z)),
        fderiv_mul (hχ1.differentiable one_ne_zero z) (hw1'.differentiable one_ne_zero z), Pi.mul_apply,
        add_comm]
    have hout (z : ℂ) (hz : z ∉ S) : w z = 0 ∧ fderiv ℝ w z = 0 := by
      refine ⟨hw0 z hz, IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun b => ?_)⟩
      rw [hw0 z hz]
      exact (hw01 b).1
    have hud (z : ℂ) (hz : z ∉ S) : fderiv ℝ u z = 0 := by
      obtain ⟨h1, h2⟩ := hout z hz
      rw [hdu, h1, h2]
      simp
    have hpt (z : ℂ) : ‖fderiv ℝ u z‖ ^ 2 ≤
        2 * ‖fderiv ℝ f z‖ ^ 2 + 2 * (A / δ) ^ 2 * S.indicator (fun z => f z ^ 2) z := by
      by_cases hz : z ∈ S
      swap
      · rw [hud z hz, indicator_of_notMem hz, norm_zero, mul_zero, add_zero]
        nlinarith [sq_nonneg ‖fderiv ℝ f z‖]
      rw [indicator_of_mem hz]
      have h1 : ‖(χ z * w z) • fderiv ℝ f z‖ ≤ ‖fderiv ℝ f z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hχ01 z).1 (hw01 z).1)]
        exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hχ01 z).2 (hw01 z).1 (hw01 z).2)
      have h2 : ‖χ z • fderiv ℝ w z + w z • fderiv ℝ χ z‖ ≤ A / δ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hχ01 z).1, Real.norm_of_nonneg (hw01 z).1]
        have a1 : χ z * ‖fderiv ℝ w z‖ ≤ Cw / δ :=
          (mul_le_of_le_one_left (norm_nonneg _) (hχ01 z).2).trans (hwd z)
        have a2 : w z * ‖fderiv ℝ χ z‖ ≤ M / δ := by
          refine (mul_le_of_le_one_left (norm_nonneg _) (hw01 z).2).trans ((hχd z).trans ?_)
          rw [le_div_iff₀ hδ]
          exact mul_le_of_le_one_right hM0 hδ1
        rw [hA, add_div]
        linarith
      have h3 : ‖fderiv ℝ u z‖ ≤ ‖fderiv ℝ f z‖ + |f z| * (A / δ) := by
        rw [hdu]
        refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      have h5 : (|f z| * (A / δ)) ^ 2 = (A / δ) ^ 2 * f z ^ 2 := by rw [mul_pow, sq_abs, mul_comm]
      nlinarith [sq_nonneg (‖fderiv ℝ f z‖ - |f z| * (A / δ))]
    have i1 (v : ℂ → ℝ) (hv : v ∈ zeroSpace univ) : Integrable fun z => ‖fderiv ℝ v z‖ ^ 2 := by
      have := (IGBlueprint.Lib.N24_4.ground_space univ).energy _ hv
      rwa [integrableOn_univ] at this
    have if2 : Integrable fun z => f z ^ 2 := by
      refine (hf1.continuous.pow 2).integrable_of_hasCompactSupport ?_
      exact hfu.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    set E : ℝ := ∫ z, ‖fderiv ℝ f z‖ ^ 2 with hE
    have hE0 : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
    have hfS : ∫ z in S, f z ^ 2 ≤ P * δ ^ 2 * E := by
      have h1 := hPf.trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
      rw [← ofReal_integral_eq_lintegral_ofReal (if2.integrableOn) (ae_of_all _ fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal (i1 f hfu) (ae_of_all _ fun _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    have hEu : ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ C₃ * E := by
      have iS : Integrable fun z => S.indicator (fun z => f z ^ 2) z := if2.indicator hSm
      have h1 := integral_mono (i1 u huu) (((i1 f hfu).const_mul 2).add (iS.const_mul (2 * (A / δ) ^ 2))) hpt
      simp only [Pi.add_apply] at h1
      rw [integral_add ((i1 f hfu).const_mul 2) (iS.const_mul (2 * (A / δ) ^ 2)), integral_const_mul,
        integral_const_mul, integral_indicator hSm, ← hE] at h1
      refine h1.trans ?_
      have h2 : 2 * (A / δ) ^ 2 * (∫ z in S, f z ^ 2) ≤ 2 * (A / δ) ^ 2 * (P * δ ^ 2 * E) :=
        mul_le_mul_of_nonneg_left hfS (by positivity)
      have h3 : 2 * (A / δ) ^ 2 * (P * δ ^ 2 * E) = 2 * A ^ 2 * P * E := by
        field_simp
      rw [hC₃, add_mul]
      linarith
    have hnu : ‖gradFeat univ u‖ ≤ √C₃ * ‖gradFeat univ f‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq_sqrt hC₃0, norm_plane_sq huu, norm_plane_sq hfu, ← hE, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hEu (by positivity)
    have hnear : |⟪y, gradFeat univ u⟫| ≤ ε * (√C₃ * ‖gradFeat univ f‖) := by
      rw [inner_ind hSm y huu hud]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul htail hnu (norm_nonneg _) hε.le)
    -- assembly
    have hsplit : gradFeat univ f = gradFeat univ (f * χ * fun z => 1 - w z) + gradFeat univ u +
        gradFeat univ (f * fun z => 1 - χ z) := by
      have hV := IGBlueprint.Lib.N24_4.ground_space (univ : Set ℂ)
      have e5 : f = f * χ * (fun z => 1 - w z) + u + f * (fun z => 1 - χ z) := by
        funext z; simp only [hu, Pi.add_apply, Pi.mul_apply]; ring
      conv_lhs => rw [e5]
      rw [gradFeat_add hV (hV.add_mem _ (by exact hgu) _ (by exact huu)) hfar', gradFeat_add hV hgu huu]
    have h0g : ⟪y, gradFeat univ (f * χ * fun z => 1 - w z)⟫ = 0 := hyL _ (gradFeat_mem_gradClosure hgW)
    have h6 : ⟪y, gradFeat univ f⟫ ≤ ε * (√C₃ * ‖gradFeat univ f‖) + ε * (C * ‖gradFeat univ f‖) := by
      rw [hsplit, inner_add_right, inner_add_right, h0g, zero_add, ← hsplit]
      exact add_le_add ((le_abs_self _).trans hnear)
        ((le_abs_self _).trans (hχfar N (le_max_left _ _) f hf))
    have hxf : ‖x - gradFeat univ f‖ ≤ ε := by rw [← dist_eq_norm]; exact hd.le
    have hnf : ‖gradFeat univ f‖ ≤ ‖x‖ + 1 := by
      have := norm_le_insert x (gradFeat univ f)
      linarith
    have h7 : ‖y‖ ^ 2 = ⟪y, x - gradFeat univ f⟫ + ⟪y, gradFeat univ f⟫ := by
      have h1 := hyL _ (Submodule.starProjection_apply_mem L x)
      have h2 : ⟪y, x⟫ = ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        conv_rhs => arg 2; rw [hy]
        rw [inner_sub_right, h1, sub_zero]
      rw [inner_sub_right, h2]
      ring
    have h8 : ⟪y, x - gradFeat univ f⟫ ≤ ‖y‖ * ε :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hxf (norm_nonneg _))
    have h9 : ε * ((√C₃ + C) * ‖gradFeat univ f‖) ≤ ε * ((√C₃ + C) * (‖x‖ + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnf (by positivity)) hε.le
    nlinarith
  have hlim : Tendsto (fun ε : ℝ => ε * (‖y‖ + (√C₃ + C) * (‖x‖ + 1))) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => ε * (‖y‖ + (√C₃ + C) * (‖x‖ + 1)) := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have h0y : ‖y‖ ^ 2 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (zero_lt_one' ℝ))] with ε h1 h2
    exact key ε h1 h2
  have hy0 : y = 0 := by
    rw [← norm_eq_zero]
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h0y (sq_nonneg _))
  rw [hy, sub_eq_zero] at hy0
  rw [hy0]
  exact Submodule.starProjection_apply_mem L x

/-! ## The covariance -/

/-- Finitely many increasing connected walls: the covariance off the first `n` pieces tends to the covariance off the
closure of all of them. -/
lemma greenCov_off_walls [Nonempty ι] (D : Window) (hD : Greenian D ∨ D = ⊤)
    (hcl : ∀ i n, IsClosed (K i n)) (hco : ∀ i n, IsConnected (K i n))
    (hnt : ∀ i, (K i 0).Nontrivial) (hm : ∀ i, Monotone (K i)) (φ : Test D) :
    Tendsto (fun n => zeroGFFTestCov (points D \ ⋃ i, K i n) φ φ) atTop
      (𝓝 (zeroGFFTestCov (points D \ closure (⋃ i, ⋃ n, K i n)) φ φ)) := by
  set U : ℕ → Set ℂ := fun n => points D \ ⋃ i, K i n with hU
  set W : Set ℂ := points D \ closure (⋃ i, ⋃ n, K i n) with hW
  have hopen (n : ℕ) : IsOpen (U n) := D.isOpen.sdiff (isClosed_iUnion_of_finite fun i => hcl i n)
  have hWo : IsOpen W := D.isOpen.sdiff isClosed_closure
  have hUa : Antitone U := fun a b h => diff_subset_diff_right (iUnion_mono fun i => hm i h)
  have hWU (n : ℕ) : W ⊆ U n := diff_subset_diff_right (iUnion_subset fun i =>
    (subset_iUnion_of_subset i (subset_iUnion (K i) n)).trans subset_closure)
  have hfin : IsFiniteMeasure (testMeasPos φ) ∧ IsFiniteMeasure (testMeasNeg φ) :=
    ⟨isFiniteMeasure_withDensity_ofReal
        (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).hasFiniteIntegral,
      isFiniteMeasure_withDensity_ofReal
        (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).neg.hasFiniteIntegral⟩
  have := hfin.1
  have := hfin.2
  have hzero : testMeasPos φ (tsupport φ)ᶜ = 0 ∧ testMeasNeg φ (tsupport φ)ᶜ = 0 := by
    have hms : MeasurableSet (tsupport φ)ᶜ := (isClosed_tsupport _).isOpen_compl.measurableSet
    constructor <;> [unfold testMeasPos; unfold testMeasNeg] <;>
      (rw [withDensity_apply _ hms]
       refine setLIntegral_eq_zero hms fun z hz => ?_
       simp [image_eq_zero_of_notMem_tsupport hz])
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 := dualNormSq_test_lt_top (W := ⟨U 0, hopen 0⟩) hD (show U 0 ⊆ points D from diff_subset)
    (fun _ => ⟨K i₀ 0, hcl i₀ 0, hco i₀ 0, hnt i₀,
      disjoint_left.2 fun z hz h => hz.2 (mem_iUnion.2 ⟨i₀, h⟩)⟩) φ
  have adm (m : Measure ℂ) [IsFiniteMeasure m] (hm0 : m (tsupport φ)ᶜ = 0)
      (hfm : dualNormSq (U 0) (zeroSpace (U 0)) m < ⊤) :
      IsAdmissibleDual univ (zeroSpace (U 0)) (m.restrict (U 0)) := by
    refine ⟨inferInstance, ⟨tsupport φ, φ.hasCompactSupport.isCompact, by simp,
      Measure.absolutelyContinuous_of_le Measure.restrict_le_self hm0⟩, ?_⟩
    rw [← IGBlueprint.Lib.N24_4.ground_dual, ← dualNormSq_zeroSpace_restrict (hopen 0)]
    exact hfm
  set μ := (testMeasPos φ).restrict (U 0)
  set ν := (testMeasNeg φ).restrict (U 0)
  have hμ : IsAdmissibleDual univ (zeroSpace (U 0)) μ := adm _ hzero.1 h0.1
  have hν : IsAdmissibleDual univ (zeroSpace (U 0)) ν := adm _ hzero.2 h0.2
  have form (V : Set ℂ) (hV : IsOpen V) (hsub : V ⊆ U 0) :
      zeroGFFTestCov V φ φ = ‖rieszVec univ (zeroSpace V) μ - rieszVec univ (zeroSpace V) ν‖ ^ 2 := by
    have hμV := IGBlueprint.Lib.N24_4.ground_bound hsub hμ
    have hνV := IGBlueprint.Lib.N24_4.ground_bound hsub hν
    have tr (a b : Measure ℂ) [IsFiniteMeasure a] [IsFiniteMeasure b] :
        dualCov V (zeroSpace V) a b =
          dualCov V (zeroSpace V) (a.restrict (U 0)) (b.restrict (U 0)) := by
      rw [QuantumZipper.K3.dualCov_zeroSpace_restrict hV,
        QuantumZipper.K3.dualCov_zeroSpace_restrict hV (μ := a.restrict (U 0)) (ν := b.restrict (U 0)),
        Measure.restrict_restrict_of_subset hsub, Measure.restrict_restrict_of_subset hsub]
    unfold zeroGFFTestCov
    rw [tr (testMeasPos φ) (testMeasPos φ), tr (testMeasPos φ) (testMeasNeg φ),
      tr (testMeasNeg φ) (testMeasPos φ), tr (testMeasNeg φ) (testMeasNeg φ),
      IGBlueprint.Lib.N24_4.ground_cov hμV hμV, IGBlueprint.Lib.N24_4.ground_cov hμV hνV,
      IGBlueprint.Lib.N24_4.ground_cov hνV hμV, IGBlueprint.Lib.N24_4.ground_cov hνV hνV,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    ring
  have lim (m : Measure ℂ) (hmm : IsAdmissibleDual univ (zeroSpace (U 0)) m) :
      Tendsto (fun n => rieszVec univ (zeroSpace (U n)) m) atTop
        (𝓝 (rieszVec univ (zeroSpace W) m)) := by
    obtain ⟨x, _, hx⟩ := IGBlueprint.Lib.N24_4.ground_limit hUa hmm
    have hcl' (n : ℕ) : IsClosed (gradClosure univ (zeroSpace (U n)) : Set (GradSpace univ)) :=
      Submodule.isClosed_topologicalClosure _
    have hxn (n : ℕ) : x ∈ gradClosure univ (zeroSpace (U n)) := by
      refine (hcl' n).mem_of_tendsto hx (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      exact IGBlueprint.Lib.N24_4.ground_mono (hUa hk) rieszVec_mem
    have hxW : x ∈ gradClosure univ (zeroSpace W) := synth_walls hco hnt hm hxn
    have : CompleteSpace (gradClosure univ (zeroSpace W)) :=
      (Submodule.isClosed_topologicalClosure _ :
        IsClosed (gradClosure univ (zeroSpace W) : Set (GradSpace univ))).completeSpace_coe
    have hc : Continuous (gradClosure univ (zeroSpace W)).starProjection :=
      ContinuousLinearMap.continuous _
    have ht := (hc.tendsto x).comp hx
    have e1 : (fun n => (gradClosure univ (zeroSpace W)).starProjection
        (rieszVec univ (zeroSpace (U n)) m)) = fun _ => rieszVec univ (zeroSpace W) m := by
      funext n
      exact IGBlueprint.Lib.N24_4.ground_project (hWU n)
        (IGBlueprint.Lib.N24_4.ground_bound (hUa (Nat.zero_le n)) hmm)
    rw [Function.comp_def, e1, (Submodule.starProjection_eq_self_iff).2 hxW] at ht
    rw [tendsto_nhds_unique tendsto_const_nhds ht]
    exact hx
  have hmain := ((lim μ hμ).sub (lim ν hν)).norm.pow 2
  rw [form W hWo (hWU 0)]
  exact hmain.congr fun n => (form (U n) (hopen n) (hUa (Nat.zero_le n))).symm

end IGBlueprint.PrintedIV
