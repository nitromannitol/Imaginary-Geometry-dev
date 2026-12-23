import IGBlueprint.Lib.N78_KmiInt
import IGBlueprint.Lib.N78_KmiCel

/-!
# Node 78.1, the Markov step: a conditional mean is a function, for a general record

The argument of `N78_KmiFar`, `N78_KmiInt` for a general record space `X` in place of the curves: `S x` is the removed set, `N x` the conditional
mean of the field as a distribution, `m x` the harmonic function which represents it off `S x`. If the sets are thin, `m x` is locally integrable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mco

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Kmi
open IGBlueprint.Lib.N29_7.Growth (bump tsupport_bump integral_mul_bump bump_apply bump_nonneg bump_zero_of exists_base_le)

/-- The points of `K` within distance `ε` of the set `A`. -/
def nearSet (K A : Set ℂ) (ε : ℝ) : Set ℂ := {z ∈ K | ∃ y ∈ A, dist z y ≤ ε}

/-- The neighbourhoods of `A` have area at most a power of their width, on compact sets of the half-plane. -/
def ThinIn (A : Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ points hWin → ∃ α C : ℝ, 0 < α ∧
    ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearSet K A ε) ≤ ENNReal.ofReal (C * ε ^ α)

/-- A record with a removed set `S x`, the conditional mean `N x` of the field of `w` and its harmonic function `m x`. -/
structure MeanOff {X : Type} [MeasurableSpace X] (ν : Measure X) (k : ℝ) (w : Word) (S : X → Set ℂ) (N : X → HField)
    (m : X → ℂ → ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  sets : ∀ (c : ℂ) (r : ℝ), MeasurableSet {x | Disjoint (S x) (ball c r)}
  isOpen : ∀ x, IsOpen (points hWin \ S x)
  mean : Measurable N
  fct : Measurable fun p : X × ℂ => m p.1 p.2
  harm : ∀ᵐ x ∂ν, Harmonic (points hWin \ S x) (m x)
  rep : ∀ᵐ x ∂ν, Represents (N x) (points hWin \ S x) (m x)
  sq : ∀ φ : Test hWin, MemLp (fun T : HField => T φ) 2 (w.field k) →
    ∫⁻ x, ‖N x φ‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal (∫ T, (T φ) ^ 2 ∂w.field k)
  thin : ∀ᵐ x ∂ν, ThinIn (S x)

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {k : ℝ} {w : Word} {S : X → Set ℂ} {N : X → HField} {m : X → ℂ → ℝ}

/-- The pairs of a record and a point which a rational ball separates from the set, with room `δ`. -/
def farS (S : X → Set ℂ) (δ : ℝ) : Set (X × ℂ) :=
  ⋃ (i : ℕ) (q : ℚ), {x : X | Disjoint (S x) (ball (TopologicalSpace.denseSeq ℂ i) q)} ×ˢ
    {z : ℂ | dist z (TopologicalSpace.denseSeq ℂ i) + δ < q}

omit [MeasurableSpace X] in
theorem mem_farS {δ : ℝ} {x : X} {z : ℂ} : (x, z) ∈ farS S δ ↔
    ∃ (i : ℕ) (q : ℚ), Disjoint (S x) (ball (TopologicalSpace.denseSeq ℂ i) q) ∧
      dist z (TopologicalSpace.denseSeq ℂ i) + δ < q := by
  simp only [farS, mem_iUnion, mem_prod, mem_ofPred_eq]

theorem measurableSet_farS (hS : ∀ (c : ℂ) (r : ℝ), MeasurableSet {x | Disjoint (S x) (ball c r)}) (δ : ℝ) : MeasurableSet (farS S δ) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.prod (hS _ _)
    (isOpen_lt ((continuous_id.dist continuous_const).add continuous_const) continuous_const).measurableSet

omit [MeasurableSpace X] in
theorem farS_ball {δ : ℝ} {x : X} {z : ℂ} (h : (x, z) ∈ farS S δ) {y : ℂ} (hy : y ∈ closedBall z δ) : y ∉ S x := by
  obtain ⟨i, q, h1, h2⟩ := mem_farS.1 h
  intro ht
  refine disjoint_left.1 h1 ht ?_
  rw [mem_ball]
  rw [mem_closedBall] at hy
  linarith [dist_triangle y z (TopologicalSpace.denseSeq ℂ i)]

omit [MeasurableSpace X] in
theorem near_of_not_farS {δ : ℝ} (hδ : 0 < δ) {x : X} {z : ℂ} (h : (x, z) ∉ farS S δ) : ∃ y ∈ S x, dist z y ≤ 2 * δ := by
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (show 0 < δ / 4 by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show δ + δ / 4 < 2 * δ - δ / 4 by linarith)
  refine h (mem_farS.2 ⟨i, q, disjoint_left.2 fun y ht hy => ?_, by linarith⟩)
  have h1 := hne y ht
  rw [mem_ball] at hy
  linarith [dist_triangle z (TopologicalSpace.denseSeq ℂ i) y, dist_comm y (TopologicalSpace.denseSeq ℂ i)]

omit [MeasurableSpace X] in
theorem not_farS_sub {K : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (x : X) : {z ∈ K | (x, z) ∉ farS S δ} ⊆ nearSet K (S x) (2 * δ) :=
  fun _ hz => ⟨hz.1, near_of_not_farS hδ hz.2⟩

/-- Thin traces at geometric scales. -/
theorem thin_geomS {A : Set ℂ} (hthin : ThinIn A) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ points hWin)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) : ∃ D q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ m : ℕ, volume (nearSet K A (b / 2 ^ m)) ≤ ENNReal.ofReal (D * (q ^ m * q ^ m)) := by
  obtain ⟨α, C, hα, h⟩ := hthin K hK hKH
  have hq : ∀ m : ℕ, (((1 / 2 : ℝ) ^ (α / 2)) ^ m * ((1 / 2 : ℝ) ^ (α / 2)) ^ m) = (1 / 2 ^ m) ^ α := fun m => by
    rw [← mul_pow, ← Real.rpow_add (by norm_num), add_halves, ← one_div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  refine ⟨C * b ^ α, (1 / 2 : ℝ) ^ (α / 2), by positivity, Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity), fun m => ?_⟩
  have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  refine (h (b / 2 ^ m) ⟨by positivity, (div_le_self hb.le h2).trans hb1⟩).trans (le_of_eq ?_)
  rw [hq, mul_assoc, ← Real.mul_rpow hb.le (by positivity), mul_one_div]

/-- **Second moment of the mean at a point farS S from the trace.** -/
theorem pair_sq_leS (H : MeanOff ν k w S N m) {R : ℝ} (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ R → closedBall z (1 / 2 ^ n) ⊆ points hWin →
      ∫⁻ c, (farS S (1 / 2 ^ n)).indicator (fun p : X × ℂ => ‖m p.1 p.2‖ₑ ^ 2) (c, z) ∂ν ≤
        ENNReal.ofReal (A * (n + 1)) := by
  obtain ⟨A, hA, h⟩ := field_sq_le k w hR
  obtain ⟨B, hB, hbase⟩ := exists_base_le
  refine ⟨A * B ^ 2, by positivity, fun n z hz hH => ?_⟩
  have hδ : (0 : ℝ) < 1 / 2 ^ n := by positivity
  have h1 : ∀ x, |bmp n z hH x| ≤ 4 ^ n * B := fun x => by
    rw [bmp_apply, abs_of_nonneg (bump_nonneg hδ _ _), bump_apply hδ]
    have e : ((1 / 2 ^ n : ℝ) ^ 2)⁻¹ = 4 ^ n := by
      rw [one_div, inv_pow, inv_inv, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left (hbase _) (by positivity)
  have h2 : ∀ x, x ∉ ball z (2 / 2 ^ n) → bmp n z hH x = 0 := fun x hx => by
    refine bump_zero_of hδ ?_
    rw [mem_ball, not_lt, dist_eq_norm] at hx
    refine le_trans ?_ hx
    gcongr
    norm_num
  obtain ⟨h3, h4⟩ := h n (bmp n z hH) _ z hz h1 h2
  have h5 := H.sq _ h3
  refine le_trans (lintegral_mono_ae ?_) (h5.trans (ENNReal.ofReal_le_ofReal (h4.trans (le_of_eq ?_))))
  · filter_upwards [H.harm, H.rep] with c hh hc
    by_cases hf : (c, z) ∈ farS S (1 / 2 ^ n)
    · rw [indicator_of_mem hf]
      have hsub : closedBall z (1 / 2 ^ n) ⊆ points hWin \ S c := fun y hy => ⟨hH hy, farS_ball hf hy⟩
      rw [hc _ ((tsupport_bump hδ z).trans hsub)]
      have h6 := integral_mul_bump (H.isOpen c) hh hδ hsub
      simp only [bmp_apply, h6]
      exact le_rfl
    · rw [indicator_of_notMem hf]
      exact zero_le
  · have h16 : ((4 : ℝ) ^ n) ^ 2 = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, h16]
    field_simp

/-- Integrability on one compact set. -/
theorem integrable_compactS (H : MeanOff ν k w S N m) {K : Set ℂ} (hK : IsCompact K)
    (hKH : K ⊆ points hWin) : ∀ᵐ c ∂ν, IntegrableOn (m c) K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have := H.prob
  obtain ⟨A, hA, hp⟩ := pair_sq_leS H (abs_nonneg R)
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hWin.isOpen hKH
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, 2 / 2 ^ n₀ ≤ min δ 1 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < min δ 1 / 2 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, ?_⟩
    rw [one_div_pow] at hn
    calc (2 : ℝ) / 2 ^ n = 2 * (1 / 2 ^ n) := by ring
      _ ≤ _ := by linarith
  have hball : ∀ l : ℕ, ∀ z ∈ K, closedBall z (1 / 2 ^ (l + n₀)) ⊆ points hWin := fun l z hz => by
    refine (closedBall_subset_closedBall ?_).trans ((closedBall_subset_cthickening hz δ).trans hδK)
    refine le_trans ?_ (hn₀.trans (min_le_left _ _))
    have : (2 : ℝ) ^ n₀ ≤ 2 ^ (l + n₀) := pow_le_pow_right₀ (by norm_num) (by omega)
    gcongr
    norm_num
  have hKf : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  let g : ℕ → X × ℂ → ℝ≥0∞ := fun l => (farS S (1 / 2 ^ (l + n₀))).indicator fun p => ‖m p.1 p.2‖ₑ ^ 2
  have hg : ∀ l, Measurable (g l) := fun l => (H.fct.enorm.pow_const 2).indicator (measurableSet_farS H.sets _)
  have hgr := ae_growth (ν := ν) (F := fun l c => ∫⁻ z in K, g l (c, z)) (fun l => (hg l).lintegral_prod_right')
    (A := A * (n₀ + 1) * (volume K).toReal) (fun l => by
      rw [lintegral_lintegral_swap (f := fun c z => g l (c, z)) (hg l).aemeasurable]
      calc ∫⁻ z in K, ∫⁻ c, g l (c, z) ∂ν
          ≤ ∫⁻ _z in K, ENNReal.ofReal (A * (n₀ + 1) * (l + 1)) := by
            refine setLIntegral_mono' hK.measurableSet fun z hz => ?_
            have hz' : ‖z‖ ≤ |R| := (mem_closedBall_zero_iff.1 (hR hz)).trans (le_abs_self R)
            refine (hp (l + n₀) z hz' (hball l z hz)).trans (ENNReal.ofReal_le_ofReal ?_)
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hA
            push_cast
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg (α := ℝ) n₀)]
        _ = _ := by
            rw [setLIntegral_const, ← ENNReal.ofReal_toReal hKf, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hKf]
            congr 1; ring)
  filter_upwards [hgr, H.thin] with
    c ⟨V, hS, hV⟩ hth
  obtain ⟨D, q, hq, hq1, hD⟩ := thin_geomS hth hK hKH (b := 2 / 2 ^ n₀) (by positivity) (hn₀.trans (min_le_right _ _))
  have hMc : Measurable (m c) := H.fct.comp measurable_prodMk_left
  refine ⟨hMc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lt_top_iff_ne_top]
  refine shells (D := D) (E := fun l => {z | (c, z) ∈ farS S (1 / 2 ^ (l + n₀))}) hMc.enorm hKf hq hq1 hS (fun l => ?_) (fun l => ?_)
  · refine le_trans (measure_mono ?_) (hD l)
    have e : (2 / 2 ^ n₀ / 2 ^ l : ℝ) = 2 * (1 / 2 ^ (l + n₀)) := by rw [pow_add]; field_simp
    rw [e]
    exact not_farS_sub (by positivity) c
  · have hEm : MeasurableSet {z : ℂ | (c, z) ∈ farS S (1 / 2 ^ (l + n₀))} := measurable_prodMk_left (measurableSet_farS H.sets _)
    refine le_trans (le_of_eq ?_) (hV l)
    rw [inter_comm, ← Measure.restrict_restrict hEm, ← lintegral_indicator hEm]
    rfl

/-- **The mean is locally integrable.** -/
theorem MeanOff.integrable (H : MeanOff ν k w S N m) : ∀ᵐ x ∂ν, LocallyIntegrableOn (m x) (points hWin) := by
  let K : ℕ → Set ℂ := fun j => closedBall 0 j ∩ {z | 1 / ((j : ℝ) + 1) ≤ z.im}
  have hK : ∀ j, IsCompact (K j) := fun j =>
    (isCompact_closedBall (0 : ℂ) j).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKH : ∀ j, K j ⊆ points hWin := fun j z hz =>
    show 0 < z.im from lt_of_lt_of_le (by positivity) hz.2
  filter_upwards [ae_all_iff.2 fun j => integrable_compactS H (hK j) (hKH j)] with c hc
  intro z hz
  have hz0 : 0 < z.im := hz
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hz0
  obtain ⟨j, hj⟩ := exists_nat_gt ‖z‖
  refine ⟨K (max i j), mem_nhdsWithin_of_mem_nhds ?_, hc _⟩
  refine inter_mem ?_ ?_
  · refine closedBall_mem_nhds_of_mem ?_
    rw [mem_ball_zero_iff]
    exact hj.trans_le (by exact_mod_cast le_max_right i j)
  · refine mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show 1 / (((max i j : ℕ) : ℝ) + 1) < z.im from ?_)) fun y (hy : _ < y.im) => hy.le
    refine lt_of_le_of_lt ?_ hi
    have : (i : ℝ) ≤ (max i j : ℕ) := by exact_mod_cast le_max_left i j
    gcongr

end IGBlueprint.Lib.N78_Mco
