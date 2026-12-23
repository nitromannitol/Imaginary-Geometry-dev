import IGBlueprint.Lib.N78_1Small
import IGBlueprint.Lib.ExtBeffaraOnePoint
import QuantumZipper.Proofs.RS.TraceMeas

/-! `SLE_κ`, `κ ∈ (0,8)`, has thin traces (for `thin_trace`, node 78.1): Beffara's one-point estimate, Tonelli,
and a summable series at the widths `2^-n`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology InteractingSLE QuantumZipper
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_1Small

/-- The box of `H` which the exhaustion uses. -/
def box (j : ℕ) : Set ℂ := {z | ‖z‖ ≤ j ∧ 1 / ((j : ℝ) + 1) ≤ z.im}

theorem isCompact_box (j : ℕ) : IsCompact (box j) := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  · exact isBounded_closedBall.subset fun z (hz : z ∈ box j) => mem_closedBall_zero_iff.2 hz.1

theorem box_subset_H (j : ℕ) : box j ⊆ H := fun z hz =>
  lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)) hz.2

theorem exists_box {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) : ∃ j, K ⊆ box j := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, empty_subset _⟩
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have h0 : 0 < z0.im := hKH hz0
  obtain ⟨j, hj⟩ := exists_nat_ge (max R (1 / z0.im))
  refine ⟨j, fun z hz => ⟨(hR z hz).trans ((le_max_left _ _).trans hj), ?_⟩⟩
  refine le_trans ?_ (hmin hz)
  rw [one_div_le (by positivity) h0]
  exact ((le_max_right _ _).trans hj).trans (le_add_of_nonneg_right zero_le_one)

/-- Neighbourhoods of width at most `1/(2j+2)` of the box `j` lie in the box `2j+1`. -/
theorem cthickening_box {j : ℕ} {ε : ℝ} (hε : ε ≤ 1 / (2 * (j : ℝ) + 2)) :
    cthickening ε (box j) ⊆ box (2 * j + 1) := by
  rcases lt_or_ge ε 0 with h0 | h0
  · rw [cthickening_of_nonpos h0.le, (isCompact_box j).isClosed.closure_eq]
    intro z hz
    refine ⟨hz.1.trans (by exact_mod_cast (by omega : j ≤ 2 * j + 1)), le_trans ?_ hz.2⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : j + 1 ≤ 2 * j + 1 + 1))
  intro z hz
  rw [(isCompact_box j).cthickening_eq_biUnion_closedBall h0] at hz
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
  have hd : ‖z - y‖ ≤ ε := by rwa [← dist_eq_norm]
  have h2 : (0 : ℝ) < 2 * (j : ℝ) + 2 := by positivity
  have hcast : (((2 * j + 1 : ℕ)) : ℝ) = 2 * j + 1 := by push_cast; ring
  have hε1 : ε ≤ 1 := hε.trans ((div_le_one h2).2 (by linarith [j.cast_nonneg (α := ℝ)]))
  refine ⟨?_, ?_⟩
  · rw [hcast]
    have := norm_le_norm_add_norm_sub' z y
    linarith [hy.1, j.cast_nonneg (α := ℝ)]
  · have him : y.im - ε ≤ z.im := by
      have := (Complex.abs_im_le_norm (z - y)).trans hd
      rw [Complex.sub_im] at this
      linarith [(abs_le.1 this).1]
    have e : (1 : ℝ) / ((j : ℝ) + 1) = 1 / (2 * (j : ℝ) + 2) + 1 / (2 * (j : ℝ) + 2) := by
      field_simp
      ring
    rw [hcast, show (2 * (j : ℝ) + 1 + 1) = 2 * j + 2 by ring]
    linarith [hy.2]

/-- **`SLE_κ` has thin traces.** -/
theorem sle_small (κ : ℝ) (hκ : 0 < κ) (hκ8 : κ < 8) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ K : Set ℂ, IsCompact K → K ⊆ H →
      ThinSet (range (fun t : ℝ≥0 => sleTrace κ B ω t) ∩ K) := by
  obtain ⟨c, C, -, hC, hone⟩ := ExtBeffara.one_point hκ hκ8
  obtain ⟨η, hηm, -, hηc, hηe⟩ := QuantumZipper.RS.exists_measurable_sleTrace hB hκ hκ8
  set d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hd
  set S : Ω → Set ℂ := fun ω => range (fun t : ℝ≥0 => η ω t) with hS
  set D : Ω × ℂ → ℝ≥0∞ := fun p => ⨅ n, edist p.2 (η p.1 (d n)) with hD
  have hDm : Measurable D := by
    refine Measurable.iInf fun n => Measurable.edist measurable_snd ?_
    exact hηm.comp (measurable_fst.prodMk measurable_const)
  have hDS : ∀ ω z, D (ω, z) = infEDist z (S ω) := by
    intro ω z
    have hcont : Continuous fun t : ℝ≥0 => η ω t := (hηc ω).comp NNReal.continuous_coe
    have h1 : infEDist z (S ω) = infEDist z (range fun n => η ω (d n)) := by
      refine le_antisymm (infEDist_anti ?_) ?_
      · rintro _ ⟨n, rfl⟩
        exact ⟨d n, rfl⟩
      · rw [← infEDist_closure (s := range fun n => η ω (d n))]
        refine infEDist_anti ?_
        have h := hcont.range_subset_closure_image_dense (TopologicalSpace.denseRange_denseSeq ℝ≥0)
        rwa [← range_comp] at h
    rw [h1, infEDist, iInf_range]
  have hθ : (0 : ℝ) < 1 - κ / 8 := by linarith
  set θ : ℝ := 1 - κ / 8 with hθd
  set A : ℕ → ℝ → Ω → ℝ≥0∞ := fun j δ ω => volume {z ∈ box j | D (ω, z) < ENNReal.ofReal δ} with hA
  have hAs : ∀ j δ, MeasurableSet {p : Ω × ℂ | p.2 ∈ box j ∧ D p < ENNReal.ofReal δ} := fun j δ =>
    ((isCompact_box j).measurableSet.preimage measurable_snd).inter (measurableSet_lt hDm measurable_const)
  have hAm : ∀ j δ, Measurable (A j δ) := fun j δ => measurable_measure_prodMk_left (hAs j δ)
  -- the expected area
  have hE : ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → δ < 1 / (2 * (j : ℝ) + 2) →
      ∫⁻ ω, A j δ ω ∂P ≤ ENNReal.ofReal (C * (δ * ((j : ℝ) + 1)) ^ θ) * volume (box j) := by
    intro j δ hδ hδj
    have h1 : ∫⁻ ω, A j δ ω ∂P = (P.prod volume) {p : Ω × ℂ | p.2 ∈ box j ∧ D p < ENNReal.ofReal δ} :=
      (Measure.prod_apply (hAs j δ)).symm
    rw [h1, Measure.prod_apply_symm (hAs j δ), ← lintegral_indicator_const (isCompact_box j).measurableSet]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ box j
    swap
    · have : (fun ω => (ω, z)) ⁻¹' {p : Ω × ℂ | p.2 ∈ box j ∧ D p < ENNReal.ofReal δ} = ∅ :=
        eq_empty_of_forall_notMem fun ω h => hz h.1
      rw [this, measure_empty]
      exact zero_le
    rw [indicator_of_mem hz]
    have hzH : z ∈ H := box_subset_H j hz
    have him : 0 < z.im := hzH
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hδz : δ < z.im / 2 := by
      have e : 1 / (2 * (j : ℝ) + 2) = (1 / ((j : ℝ) + 1)) / 2 := by
        field_simp
      linarith [hz.2]
    have h2 : P ((fun ω => (ω, z)) ⁻¹' {p : Ω × ℂ | p.2 ∈ box j ∧ D p < ENNReal.ofReal δ}) =
        P {ω | infDist z (sleTrace κ B ω '' Ici 0) < δ} := by
      refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [hηe] with ω h
      have hSe : S ω = sleTrace κ B ω '' Ici 0 := by
        rw [hS, ← h.image_eq]
        ext y
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨t, t.coe_nonneg, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨⟨t, ht⟩, rfl⟩
      have hne : (S ω).Nonempty := range_nonempty _
      change (z ∈ box j ∧ D (ω, z) < ENNReal.ofReal δ) ↔ infDist z (sleTrace κ B ω '' Ici 0) < δ
      rw [hDS, ← hSe, infDist, ENNReal.lt_ofReal_iff_toReal_lt (infEDist_ne_top hne)]
      exact and_iff_right hz
    rw [h2]
    refine (hone P B hB z hzH δ hδ hδz).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsin0 : 0 ≤ Real.sin (Complex.arg z) := by
      rw [Complex.sin_arg]
      exact div_nonneg him.le (norm_nonneg _)
    have hsin : Real.sin (Complex.arg z) ^ (8 / κ - 1) ≤ 1 :=
      Real.rpow_le_one hsin0 (Real.sin_le_one _) (by rw [sub_nonneg, le_div_iff₀ hκ]; linarith)
    have hb : δ / z.im ≤ δ * ((j : ℝ) + 1) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      rw [inv_le_comm₀ him hj1, ← one_div]
      exact hz.2
    calc C * (δ / z.im) ^ θ * Real.sin (Complex.arg z) ^ (8 / κ - 1)
        ≤ C * (δ / z.im) ^ θ * 1 := mul_le_mul_of_nonneg_left hsin
          (mul_nonneg hC.le (Real.rpow_nonneg (div_nonneg hδ.le him.le) _))
      _ ≤ C * (δ * ((j : ℝ) + 1)) ^ θ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hδ.le him.le) hb hθ.le) hC.le
  -- the series at the widths `2^-n`
  set r : ℝ := (1 / 2 : ℝ) ^ (θ / 2) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (half_pos hθ)
  have hrr : ∀ n : ℕ, ((1 / 2 : ℝ) ^ n) ^ θ = r ^ n * r ^ n := by
    intro n
    rw [← mul_pow, hr, ← Real.rpow_add (by norm_num), add_halves, ← Real.rpow_natCast, ← Real.rpow_mul
      (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hn0 : ∀ j : ℕ, ∃ n0 : ℕ, ∀ n, n0 ≤ n → (1 / 2 : ℝ) ^ n < 1 / (2 * (j : ℝ) + 2) := by
    intro j
    obtain ⟨n0, h⟩ := exists_pow_lt_of_lt_one (y := (1 / 2 : ℝ))
      (show (0 : ℝ) < 1 / (2 * (j : ℝ) + 2) by positivity) (by norm_num)
    exact ⟨n0, fun n hn => (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_lt h⟩
  choose n0 hn0 using hn0
  have hsum : ∀ᵐ ω ∂P, ∀ j : ℕ,
      ∑' n, A j ((1 / 2 : ℝ) ^ (n + n0 j)) ω * ENNReal.ofReal ((r ^ (n + n0 j))⁻¹) ≠ ⊤ := by
    refine ae_all_iff.2 fun j => ?_
    have hm : ∀ n : ℕ, Measurable fun ω => A j ((1 / 2 : ℝ) ^ (n + n0 j)) ω *
        ENNReal.ofReal ((r ^ (n + n0 j))⁻¹) := fun n => (hAm _ _).mul_const _
    refine (ae_lt_top (Measurable.tsum hm) ?_).mono fun _ h => h.ne
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    set M : ℝ := C * ((j : ℝ) + 1) ^ θ with hM
    have hM0 : 0 ≤ M := mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)
    have hle : ∀ n : ℕ, ∫⁻ ω, A j ((1 / 2 : ℝ) ^ (n + n0 j)) ω * ENNReal.ofReal ((r ^ (n + n0 j))⁻¹) ∂P ≤
        ENNReal.ofReal (M * r ^ n) * volume (box j) := by
      intro n
      rw [lintegral_mul_const _ (hAm _ _)]
      refine (mul_le_mul_left (hE j _ (pow_pos (by norm_num) _) (hn0 j _ (Nat.le_add_left _ _))) _).trans ?_
      rw [mul_right_comm, ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [Real.mul_rpow (pow_nonneg (by norm_num) _) (by positivity), hrr]
      have hrn : r ^ (n + n0 j) ≠ 0 := (pow_pos hr0 _).ne'
      have e : C * (r ^ (n + n0 j) * r ^ (n + n0 j) * ((j : ℝ) + 1) ^ θ) * (r ^ (n + n0 j))⁻¹ =
          M * r ^ (n + n0 j) := by
        rw [hM]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_add_right _ _)) hM0
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ (isCompact_box j).measure_lt_top.ne
    exact ((summable_geometric_of_lt_one hr0.le hr1).mul_left M).tsum_ofReal_ne_top
  filter_upwards [hsum, hηe] with ω hω hηω K hK hKH
  obtain ⟨j, hj⟩ := exists_box hK hKH
  set j' := 2 * j + 1 with hj'
  set T : ℝ≥0∞ := ∑' n, A j' ((1 / 2 : ℝ) ^ (n + n0 j')) ω * ENNReal.ofReal ((r ^ (n + n0 j'))⁻¹) with hT
  have hTt : T ≠ ⊤ := hω j'
  have hAn : ∀ n, n0 j' ≤ n → A j' ((1 / 2 : ℝ) ^ n) ω ≤ ENNReal.ofReal (T.toReal * r ^ n) := by
    intro n hn
    have h1 : A j' ((1 / 2 : ℝ) ^ n) ω * ENNReal.ofReal ((r ^ n)⁻¹) ≤ T := by
      have h := ENNReal.le_tsum
        (f := fun n => A j' ((1 / 2 : ℝ) ^ (n + n0 j')) ω * ENNReal.ofReal ((r ^ (n + n0 j'))⁻¹)) (n - n0 j')
      simpa only [Nat.sub_add_cancel hn] using h
    have h2 := mul_le_mul_left h1 (ENNReal.ofReal (r ^ n))
    rwa [mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hr0.le _)),
      inv_mul_cancel₀ (pow_pos hr0 _).ne', ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_toReal hTt,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h2
  have hrange : range (fun t : ℝ≥0 => sleTrace κ B ω t) = S ω := by
    rw [hS]
    exact congrArg range (funext fun t => (hηω t.coe_nonneg).symm)
  rw [hrange]
  set δ0 : ℝ := min ((1 / 2 : ℝ) ^ n0 j' / 8) (1 / (2 * (j : ℝ) + 2)) with hδ0
  have hδ00 : 0 < δ0 := lt_min (div_pos (pow_pos (by norm_num) _) (by norm_num)) (by positivity)
  refine thinSet_of_eventually (hK.isBounded.subset inter_subset_right) (δ := δ0) (α := θ / 2)
    (C := T.toReal * 4 ^ (θ / 2)) hδ00 (half_pos hθ)
    (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (by norm_num) _)) fun ε hε hε0 => ?_
  have hε8 : ε ≤ (1 / 2 : ℝ) ^ n0 j' / 8 := hε0.trans (min_le_left _ _)
  have hp1 : (1 / 2 : ℝ) ^ n0 j' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := 2 * ε) (y := (1 / 2 : ℝ))
    (by linarith [hε.1]) (by linarith) (by norm_num) (by norm_num)
  have hn4 : (1 / 2 : ℝ) ^ n < 4 * ε := by
    rw [pow_succ] at hn1
    linarith
  have hn : n0 j' ≤ n := by
    by_contra h
    have := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) (le_of_lt (not_le.1 h))
    have hp0 : (0 : ℝ) < (1 / 2 : ℝ) ^ n0 j' := pow_pos (by norm_num) _
    linarith
  have hsub : cthickening ε (S ω ∩ K) ⊆ {z ∈ box j' | D (ω, z) < ENNReal.ofReal ((1 / 2 : ℝ) ^ n)} := by
    intro z hz
    refine ⟨cthickening_box (hε0.trans (min_le_right _ _))
      (cthickening_subset_of_subset ε (inter_subset_right.trans hj) hz), ?_⟩
    rw [hDS]
    have h1 : infEDist z (S ω) ≤ ENNReal.ofReal ε :=
      mem_cthickening_iff.1 (cthickening_subset_of_subset ε inter_subset_left hz)
    refine h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (pow_pos (by norm_num) _)).2 ?_)
    linarith [hε.1]
  refine (measure_mono hsub).trans ((hAn n hn).trans (ENNReal.ofReal_le_ofReal ?_))
  have hrn : r ^ n = ((1 / 2 : ℝ) ^ n) ^ (θ / 2) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) hε.1.le, hrn]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pow_nonneg (by norm_num) _) hn4.le (half_pos hθ).le)
    ENNReal.toReal_nonneg

end IGBlueprint.Lib.N78_1Small
