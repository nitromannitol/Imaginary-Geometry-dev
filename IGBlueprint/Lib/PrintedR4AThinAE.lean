import IGBlueprint.Lib.PrintedR4AThinL

/-!
# Almost sure limit of the field on the cuts of a test function away from a set

Almost surely the field on the cells of side `2⁻ⁿ` is at most a constant times `(n+1) 4⁻ⁿ`. Hence
`h φ` is the limit of `h` on the cuts of `φ` away from every set `A` whose neighbourhoods of width
`2⁻ⁿ` have area `o (1/n)`. The set `A` may depend on the field in any way.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal ContDiff Distributions
open QuantumZipper InteractingSLE IGBlueprint.PrintedIV LQGMetric
open InteractingSLE.Ito InteractingSLE.Coupling

namespace IGBlueprint.PrintedIV.R4A

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

theorem card_cellIndex_le (n N : ℕ) : (cellIndex n N).card ≤ (2 * N + 1) ^ 2 * 4 ^ n := by
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e : (Finset.Icc (-(N * 2 ^ n : ℤ)) (N * 2 ^ n)).card = 2 * (N * 2 ^ n) + 1 := by
    rw [Int.card_Icc]
    have : (N * 2 ^ n : ℤ) = ((N * 2 ^ n : ℕ) : ℤ) := by push_cast; rfl
    rw [this]
    omega
  have h4 : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    rfl
  rw [cellIndex, Finset.card_product, e, h4]
  have : 2 * (N * 2 ^ n) + 1 ≤ (2 * N + 1) * 2 ^ n := by nlinarith
  calc (2 * (N * 2 ^ n) + 1) * (2 * (N * 2 ^ n) + 1)
      ≤ ((2 * N + 1) * 2 ^ n) * ((2 * N + 1) * 2 ^ n) := Nat.mul_le_mul this this
    _ = _ := by ring

/-- Gaussian tail of one centred value. -/
theorem measureReal_abs_ge_le_of_zbgff [IsProbabilityMeasure P]
    {X : TestOn upperHalfPlaneOpens → Ω → ℝ} (hX : IsZBGFFProcess upperHalfPlaneOpens X P)
    (χ : TestOn upperHalfPlaneOpens) {S t : ℝ} (hS : ∫ o, (X χ o) ^ 2 ∂P ≤ S ^ 2)
    (hS0 : 0 < S) (ht : 0 ≤ t) :
    P.real {o | t * S ≤ |X χ o|} ≤ 2 * Real.exp (-(t ^ 2) / 2) := by
  have hg := hX.gaussian.hasGaussianLaw_eval χ
  set v : ℝ := Var[X χ; P] with hv
  have hm : AEMeasurable (X χ) P := (hX.measurable χ).aemeasurable
  have hlaw : P.map (X χ) = gaussianReal 0 v.toNNReal := by
    have := hg.map_eq_gaussianReal
    rwa [hX.centered χ] at this
  have hv0 : 0 ≤ v := variance_nonneg _ _
  have hvS : v ≤ S ^ 2 := by
    refine le_trans (le_of_eq ?_) hS
    rw [hv, variance_eq_integral hm, hX.centered χ]
    simp
  have hsub : HasSubgaussianMGF (X χ) v.toNNReal P := by
    refine ⟨fun s => ?_, fun s => ?_⟩
    · have : Integrable (fun x => Real.exp (s * x)) (P.map (X χ)) := by
        rw [hlaw]
        exact integrable_exp_mul_gaussianReal _
      exact (integrable_map_measure this.aestronglyMeasurable hm).1 this
    · have := mgf_gaussianReal (X := X χ) ⟨hm, hlaw⟩ s
      rw [this]
      simp
  have hrhs : 0 ≤ Real.exp (-(t ^ 2) / 2) := (Real.exp_pos _).le
  rcases ht.lt_or_eq with ht0 | ht0
  swap
  · refine measureReal_le_one.trans ?_
    rw [← ht0]
    norm_num
  rcases hv0.lt_or_eq with hv1 | hv1
  swap
  · have h0 : P {o | t * S ≤ |X χ o|} = 0 := by
      have e : {o | t * S ≤ |X χ o|} = X χ ⁻¹' {x | t * S ≤ |x|} := rfl
      rw [e, ← Measure.map_apply_of_aemeasurable hm
        (measurableSet_le measurable_const continuous_abs.measurable), hlaw, ← hv1, Real.toNNReal_zero,
        gaussianReal_zero_var, Measure.dirac_apply' _
          (measurableSet_le measurable_const continuous_abs.measurable), indicator_of_notMem]
      simp only [mem_ofPred_eq, abs_zero, not_le]
      exact mul_pos ht0 hS0
    rw [measureReal_def, h0, ENNReal.toReal_zero]
    positivity
  have h1 : ∀ Y : Ω → ℝ, HasSubgaussianMGF Y v.toNNReal P →
      P.real {o | t * S ≤ Y o} ≤ Real.exp (-(t ^ 2) / 2) := by
    intro Y hY
    refine (hY.measure_ge_le (mul_nonneg ht hS0.le)).trans (Real.exp_le_exp.2 ?_)
    rw [Real.coe_toNNReal v hv0, neg_div, neg_div, neg_le_neg_iff,
      div_le_div_iff₀ two_pos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hvS (sq_nonneg t)]
  have hsub' : {o | t * S ≤ |X χ o|} ⊆ {o | t * S ≤ X χ o} ∪ {o | t * S ≤ (-X χ) o} := by
    intro o ho
    simp only [mem_union, mem_ofPred_eq, Pi.neg_apply] at ho ⊢
    exact le_abs.1 ho
  refine (measureReal_mono hsub' (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (h1 _ hsub) (h1 _ hsub.neg)

/-- Almost surely every cell of side `2⁻ⁿ` carries at most `C (n+1) 4⁻ⁿ`. -/
theorem ae_eventually_cell_le [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens}
    {u0 : ℂ → ℝ} (hu : ContinuousOn u0 H)
    (hX : IsZBGFFProcess upperHalfPlaneOpens (fun φ o => h o φ - ∫ y, u0 y * φ y) P)
    (φ : TestOn upperHalfPlaneOpens) {N : ℕ} (hN : ∀ x ∈ tsupport φ, ‖x‖ ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ o ∂P, ∀ᶠ n : ℕ in atTop, ∀ k ∈ cellsOf φ n N,
      |h o (cutOn φ n {k})| ≤ C * ((2 ^ n : ℝ)⁻¹) ^ 2 * (n + 1) := by
  obtain ⟨C, hC, hmom⟩ := exists_cell_moment hu hX φ hN
  set C1 : ℝ := C + 1 with hC1
  have hC10 : 0 < C1 := by linarith
  set S : ℕ → ℝ := fun n => Real.sqrt (C1 * ((2 ^ n : ℝ)⁻¹) ^ 4 * (n + 1)) with hS
  have hS0 : ∀ n, 0 < S n := fun n => Real.sqrt_pos.2 (by positivity)
  set m : ℕ → ℤ × ℤ → ℝ := fun n k => ∫ y, u0 y * cutOn φ n {k} y with hm
  set t : ℕ → ℝ := fun n => 2 * Real.sqrt (n + 1) with ht
  set E : ℕ → Set Ω := fun n => open Classical in
    if 2 ≤ n then ⋃ k ∈ cellsOf φ n N,
      {o | t n * S n ≤ |h o (cutOn φ n {k}) - m n k|} else ∅ with hE
  have hsecond : ∀ n, 2 ≤ n → ∀ k ∈ cellsOf φ n N,
      ∫ o, (h o (cutOn φ n {k})) ^ 2 ∂P ≤ S n ^ 2 := by
    intro n hn k hk
    refine (hmom n hn k hk).2.trans ?_
    rw [hS]
    dsimp only
    rw [Real.sq_sqrt (by positivity)]
    gcongr
    rw [hC1]
    linarith
  have hmean : ∀ n, 2 ≤ n → ∀ k ∈ cellsOf φ n N,
      |m n k| ≤ S n ∧ ∫ o, (h o (cutOn φ n {k}) - m n k) ^ 2 ∂P ≤ S n ^ 2 := by
    intro n hn k hk
    obtain ⟨hL2, hsq⟩ := integral_sq_zbgff hX (cutOn φ n {k})
    have hA := (hmom n hn k hk).1
    have hc := hX.centered (cutOn φ n {k})
    have hvar : ∫ o, (h o (cutOn φ n {k}) - m n k) ^ 2 ∂P
        = (∫ o, (h o (cutOn φ n {k})) ^ 2 ∂P) - m n k ^ 2 := by
      have hmeanh : ∫ o, h o (cutOn φ n {k}) ∂P = m n k := by
        rw [integral_sub (hA.integrable one_le_two) (integrable_const _), integral_const] at hc
        simp only [probReal_univ, one_smul] at hc
        exact sub_eq_zero.1 hc
      have e : (fun o => (h o (cutOn φ n {k}) - m n k) ^ 2) = fun o =>
          (h o (cutOn φ n {k})) ^ 2 - 2 * m n k * h o (cutOn φ n {k}) + m n k ^ 2 := by
        funext o
        ring
      rw [e, integral_add (f := fun o => (h o (cutOn φ n {k})) ^ 2
          - 2 * m n k * h o (cutOn φ n {k}))
          (hA.integrable_sq.sub ((hA.integrable one_le_two).const_mul _)) (integrable_const _),
        integral_sub hA.integrable_sq ((hA.integrable one_le_two).const_mul _),
        integral_const_mul, hmeanh, integral_const]
      simp only [probReal_univ, one_smul]
      ring
    have h0 : 0 ≤ ∫ o, (h o (cutOn φ n {k}) - m n k) ^ 2 ∂P :=
      integral_nonneg fun o => sq_nonneg _
    have h1 := hsecond n hn k hk
    refine ⟨abs_le_of_sq_le_sq (by linarith [hvar ▸ h0]) (hS0 n).le, ?_⟩
    rw [hvar]
    linarith [sq_nonneg (m n k)]
  have hbound : ∀ n, P.real (E n) ≤ (2 * N + 1) ^ 2 * 2 * Real.exp (-2) * (4 * Real.exp (-2)) ^ n := by
    intro n
    have hrhs : (0 : ℝ) ≤ (2 * N + 1) ^ 2 * 2 * Real.exp (-2) * (4 * Real.exp (-2)) ^ n := by
      positivity
    rw [hE]
    dsimp only
    split_ifs with hn
    swap
    · simpa using hrhs
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have h1 : ∀ k ∈ cellsOf φ n N,
        P.real {o | t n * S n ≤ |h o (cutOn φ n {k}) - m n k|}
          ≤ 2 * Real.exp (-2) * Real.exp (-2) ^ n := by
      intro k hk
      refine (measureReal_abs_ge_le_of_zbgff hX (cutOn φ n {k}) (hmean n hn k hk).2 (hS0 n)
        (by positivity)).trans_eq ?_
      have e : -(t n ^ 2) / 2 = -2 + (n : ℝ) * (-2) := by
        rw [ht]
        dsimp only
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rw [e, Real.exp_add, Real.exp_nat_mul, mul_assoc]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ((cellsOf φ n N).card : ℝ) ≤ (2 * N + 1) ^ 2 * 4 ^ n := by
      classical
      exact_mod_cast (Finset.card_filter_le _ _).trans (card_cellIndex_le n N)
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring
  have hr : 4 * Real.exp (-2) < 1 := by
    have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : 4 < Real.exp 2 := by
      have e : (2 : ℝ) = 1 + 1 := by norm_num
      rw [e, Real.exp_add]
      nlinarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact h2
  have hsum : Summable fun n => P.real (E n) :=
    Summable.of_nonneg_of_le (fun n => measureReal_nonneg) hbound
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left _)
  have htop : ∑' n, P (E n) ≠ ⊤ := by
    have e : (fun n => P (E n)) = fun n => ENNReal.ofReal (P.real (E n)) :=
      funext fun n => (ofReal_measureReal (measure_ne_top _ _)).symm
    rw [e, ← ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  refine ⟨3 * Real.sqrt C1, by positivity, ?_⟩
  filter_upwards [ae_eventually_notMem htop] with o ho
  filter_upwards [ho, eventually_ge_atTop 2] with n hn hn2
  intro k hk
  have h1 : |h o (cutOn φ n {k}) - m n k| < t n * S n := by
    by_contra hc
    refine hn ?_
    rw [hE]
    dsimp only
    rw [if_pos hn2]
    exact mem_biUnion hk (not_lt.1 hc)
  have h3 : |h o (cutOn φ n {k})| ≤ t n * S n + S n := by
    have h4 := abs_sub_abs_le_abs_sub (h o (cutOn φ n {k})) (m n k)
    have h5 := (hmean n hn2 k hk).1
    linarith
  have hsq1 : 1 ≤ Real.sqrt (n + 1) :=
    Real.one_le_sqrt.2 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have eS : S n = Real.sqrt C1 * ((2 ^ n : ℝ)⁻¹) ^ 2 * Real.sqrt (n + 1) := by
    rw [hS]
    dsimp only
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC10.le]
    have e : ((2 ^ n : ℝ)⁻¹) ^ 4 = (((2 ^ n : ℝ)⁻¹) ^ 2) ^ 2 := by ring
    rw [e, Real.sqrt_sq (sq_nonneg _)]
  refine h3.trans ?_
  have h6 : t n * S n + S n ≤ 3 * Real.sqrt (n + 1) * S n := by
    rw [ht]
    dsimp only
    nlinarith [mul_le_mul_of_nonneg_right hsq1 (hS0 n).le]
  refine h6.trans_eq ?_
  have e : Real.sqrt (n + 1) * Real.sqrt (n + 1) = (n : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  rw [eS]
  linear_combination (3 * Real.sqrt C1 * ((2 ^ n : ℝ)⁻¹) ^ 2) * e

/-- **The limit of the cuts away from any set with thin neighbourhoods.** -/
theorem ae_tendsto_apply_cutOn [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens}
    {u0 : ℂ → ℝ} (hu : ContinuousOn u0 H)
    (hX : IsZBGFFProcess upperHalfPlaneOpens (fun φ o => h o φ - ∫ y, u0 y * φ y) P)
    (φ : TestOn upperHalfPlaneOpens) {N : ℕ} (hN : ∀ x ∈ tsupport φ, ‖x‖ ≤ N)
    {V : Set ℂ} (hV : IsCompact V) {δ : ℝ} (hδ : 0 < δ)
    (hVt : Metric.cthickening δ (tsupport φ) ⊆ V) :
    ∀ᵐ o ∂P, ∀ A : Set ℂ,
      Tendsto (fun n : ℕ => (n + 1) * volume.real (V ∩ Metric.cthickening (5 * (2 ^ n)⁻¹) A))
        atTop (𝓝 0) →
      Tendsto (fun n => h o (cutOn φ n (goodCells (fun _ => A) φ n N o))) atTop (𝓝 (h o φ)) := by
  obtain ⟨C, hC, hcell⟩ := ae_eventually_cell_le hu hX φ hN
  have hsmall : ∀ᶠ n : ℕ in atTop, 4 * ((2 ^ n : ℝ))⁻¹ ≤ δ := by
    have h1 : Tendsto (fun n : ℕ => 4 * ((2 ^ n : ℝ))⁻¹) atTop (𝓝 (4 * 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul 4
    rw [mul_zero] at h1
    exact h1.eventually_le_const hδ
  filter_upwards [hcell] with o ho A hA
  have key : ∀ᶠ n : ℕ in atTop, ‖h o (cutOn φ n (goodCells (fun _ => A) φ n N o)) - h o φ‖
      ≤ 3 * C * ((n + 1) * volume.real (V ∩ Metric.cthickening (5 * (2 ^ n)⁻¹) A)) := by
    filter_upwards [ho, hsmall] with n hn hn4
    classical
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    set a : ℝ := (2 ^ n)⁻¹ with ha
    have ha0 : 0 < a := inv_pos.2 h2
    set W := V ∩ Metric.cthickening (5 * a) A with hW
    have hWm : MeasurableSet W := hV.measurableSet.inter Metric.isClosed_cthickening.measurableSet
    have hWfin : volume W ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt hV.measure_lt_top).ne
    set Bk := (cellsOf φ n N).filter fun k => o ∈ badCell (fun _ => A) φ n k with hBk
    have hsub : ∀ k ∈ Bk, cellBox n k ⊆ W := by
      intro k hk x hx
      obtain ⟨y, hy, b, hb, hyb⟩ := (Finset.mem_filter.1 hk).2
      have h1 := dist_le_of_mem_cellBox hx hy.1
      refine ⟨hVt (Metric.mem_cthickening_of_dist_le x y δ _ hy.2 (h1.trans hn4)), ?_⟩
      refine Metric.mem_cthickening_of_dist_le x b _ _ hb ?_
      have h3 := dist_triangle x y b
      linarith
    have hdiff : h o φ - h o (cutOn φ n (goodCells (fun _ => A) φ n N o))
        = ∑ k ∈ Bk, h o (cutOn φ n {k}) := by
      rw [apply_sub_cutOn_good (h o) o hN, hBk, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by rw [indicator_apply]
    have hcard : (Bk.card : ℝ) * (3 * a ^ 2) ≤ 9 * volume.real W := by
      have hind : ∀ k ∈ Bk, Integrable ((cellBox n k).indicator fun _ => (1 : ℝ))
          (volume.restrict W) := fun k _ => by
        have : IsFiniteMeasure (volume.restrict W) := ⟨by
          rw [Measure.restrict_apply_univ]
          exact hWfin.lt_top⟩
        exact (integrable_const _).indicator (measurableSet_cellBox n k)
      have e : ∀ k ∈ Bk, volume.real (cellBox n k)
          = ∫ x in W, (cellBox n k).indicator (fun _ => (1 : ℝ)) x := by
        intro k hk
        rw [setIntegral_indicator (measurableSet_cellBox n k),
          inter_eq_self_of_subset_right (hsub k hk), setIntegral_const, smul_eq_mul, mul_one]
      have h1 : ∑ _k ∈ Bk, 3 * a ^ 2 ≤ ∑ k ∈ Bk, volume.real (cellBox n k) :=
        Finset.sum_le_sum fun k _ => le_volume_cellBox n k
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      refine h1.trans ?_
      rw [Finset.sum_congr rfl e, ← integral_finsetSum _ hind]
      have h9 : ∫ x in W, (9 : ℝ) = 9 * volume.real W := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← h9]
      refine integral_mono (integrable_finsetSum _ hind)
        (integrableOn_const (C := (9 : ℝ)) hWfin) fun x => ?_
      have h3 : ∑ k ∈ Bk, (cellBox n k).indicator (fun _ => (1 : ℝ)) x
          = ((Bk.filter fun k => x ∈ cellBox n k).card : ℝ) := by
        rw [Finset.natCast_card_filter]
        exact Finset.sum_congr rfl fun k _ => by rw [indicator_apply]
      dsimp only
      rw [h3]
      exact_mod_cast card_cellBox_le n Bk x
    rw [Real.norm_eq_abs, abs_sub_comm, hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk => hn k (Finset.mem_filter.1 hk).1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h4 : (Bk.card : ℝ) * a ^ 2 ≤ 3 * volume.real W := by nlinarith
    have h5 : (Bk.card : ℝ) * (C * a ^ 2 * (n + 1)) = C * (n + 1) * ((Bk.card : ℝ) * a ^ 2) := by
      ring
    rw [h5]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    ring
  have h0 := hA.const_mul (3 * C)
  rw [mul_zero] at h0
  have h1 := squeeze_zero_norm' key h0
  have h2 := h1.add_const (h o φ)
  simpa using h2

end IGBlueprint.PrintedIV.R4A
