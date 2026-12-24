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

end IGBlueprint.PrintedIV
