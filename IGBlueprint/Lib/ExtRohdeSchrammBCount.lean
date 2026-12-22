import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Mean covering numbers of a random planar set from one-point estimates

If `P(dist(z, T) < ε)` is of order `ε^p` near the bounded open set `A`, then the mean number of
closed discs of radius `ε` needed to cover `T ∩ A` is of order `ε^{p-2}`.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtRohdeSchramm.Box

/-- The covering number by closed discs of radius `ε`. -/
def covN (ε : ℝ) (S : Set ℂ) : ℕ :=
  sInf {n : ℕ | ∃ F : Finset ℂ, F.card = n ∧ S ⊆ ⋃ c ∈ F, closedBall c ε}

theorem covN_le {ε : ℝ} {S : Set ℂ} {F : Finset ℂ} (h : S ⊆ ⋃ c ∈ F, closedBall c ε) :
    covN ε S ≤ F.card := Nat.sInf_le ⟨F, rfl, h⟩

theorem exists_cover {ε : ℝ} (hε : 0 < ε) {S : Set ℂ} (hS : Bornology.IsBounded S) :
    ∃ F : Finset ℂ, F.card = covN ε S ∧ S ⊆ ⋃ c ∈ F, closedBall c ε := by
  refine Nat.sInf_mem (s := {n : ℕ | ∃ F : Finset ℂ, F.card = n ∧ S ⊆ ⋃ c ∈ F, closedBall c ε}) ?_
  obtain ⟨F, -, hF, hcov⟩ := hS.isCompact_closure.finite_cover_balls hε
  refine ⟨_, hF.toFinset, rfl, fun x hx => ?_⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov (subset_closure hx))
  exact mem_iUnion₂.2 ⟨c, hF.mem_toFinset.2 hc, ball_subset_closedBall hxc⟩

/-- The lattice point `a + s (k₁ + i k₂)`. -/
def lat (a : ℂ) (s : ℝ) (k : ℤ × ℤ) : ℂ := ⟨a.re + s * k.1, a.im + s * k.2⟩

theorem norm_lt_of_abs {w : ℂ} {ε : ℝ} (hε : 0 < ε) (h1 : |w.re| ≤ ε / 2) (h2 : |w.im| ≤ ε / 2) :
    ‖w‖ < ε := by
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  nlinarith

theorem abs_sub_round_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) : |x - ε * round (x / ε)| ≤ ε / 2 := by
  have h := abs_sub_round (x / ε)
  have e : x - ε * round (x / ε) = ε * (x / ε - round (x / ε)) := by field_simp
  rw [e, abs_mul, abs_of_pos hε]
  nlinarith

/-- The nearest lattice point. -/
theorem norm_sub_lat_lt {ε : ℝ} (hε : 0 < ε) (q : ℂ) :
    ‖q - lat 0 ε (round (q.re / ε), round (q.im / ε))‖ < ε := by
  refine norm_lt_of_abs hε ?_ ?_
  · simpa [lat] using abs_sub_round_le hε q.re
  · simpa [lat] using abs_sub_round_le hε q.im

theorem round_mem {ε R x : ℝ} (hε : 0 < ε) (hx : |x| ≤ R) {M : ℕ} (hM : R / ε + 1 ≤ M) :
    round (x / ε) ∈ Finset.Icc (-(M : ℤ)) M := by
  have h1 := abs_sub_round (x / ε)
  have h2 : |x / ε| ≤ R / ε := by rw [abs_div, abs_of_pos hε]; gcongr
  have h3 : |((round (x / ε) : ℤ) : ℝ)| ≤ M := by
    have := abs_sub_abs_le_abs_sub ((round (x / ε) : ℤ) : ℝ) (x / ε)
    rw [abs_sub_comm] at this
    linarith
  rw [Finset.mem_Icc]
  have h4 := abs_le.1 h3
  exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Set ℂ}

/-- **Upper bound for the mean covering number.** -/
theorem lintegral_covN_le {A : Set ℂ} {h R p C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hAR : ∀ q ∈ A, ‖q‖ ≤ R) (hAh : ∀ q ∈ A, 2 * h ≤ q.im)
    (hP : ∀ z : ℂ, h ≤ z.im → ∀ ε : ℝ, 0 < ε → ε < h / 2 →
      P {ω | infDist z (T ω) < ε} ≤ ENNReal.ofReal (C * ε ^ p))
    {ε : ℝ} (hε : 0 < ε) (hεh : ε < h / 2) (hε1 : ε ≤ 1) :
    ∫⁻ ω, (covN ε (T ω ∩ A) : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((2 * R + 5) ^ 2 * C * ε ^ (p - 2)) := by
  classical
  set M : ℕ := ⌈R / ε⌉₊ + 1 with hM
  have hM1 : R / ε + 1 ≤ M := by rw [hM]; push_cast; linarith [Nat.le_ceil (R / ε)]
  have hM2 : (M : ℝ) ≤ R / ε + 2 := by
    rw [hM]; push_cast; linarith [Nat.ceil_lt_add_one (div_nonneg hR hε.le)]
  set G : Finset (ℤ × ℤ) := ((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)).filter
    fun k => h ≤ (lat 0 ε k).im with hG
  let E : ℤ × ℤ → Set Ω := fun k => {ω | infDist (lat 0 ε k) (T ω) < ε}
  have hcov : ∀ ω, (covN ε (T ω ∩ A) : ℝ≥0∞) ≤
      ∑ k ∈ G, (toMeasurable P (E k)).indicator 1 ω := by
    intro ω
    set F := G.filter fun k => ω ∈ E k with hF
    have h1 : T ω ∩ A ⊆ ⋃ c ∈ F.image (lat 0 ε), closedBall c ε := by
      rintro q ⟨hqT, hqA⟩
      have hq := norm_sub_lat_lt hε q
      set k : ℤ × ℤ := (round (q.re / ε), round (q.im / ε)) with hk
      refine mem_iUnion₂.2 ⟨lat 0 ε k, Finset.mem_image_of_mem _ ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact round_mem hε ((Complex.abs_re_le_norm q).trans (hAR q hqA)) hM1
        · exact round_mem hε ((Complex.abs_im_le_norm q).trans (hAR q hqA)) hM1
        · have h2 := (Complex.abs_im_le_norm (q - lat 0 ε k)).trans_lt hq
          rw [Complex.sub_im] at h2
          linarith [(abs_lt.1 h2).2, hAh q hqA]
        · refine (infDist_le_dist_of_mem hqT).trans_lt ?_
          rw [dist_comm, dist_eq_norm]; exact hq
      · rw [mem_closedBall, dist_eq_norm]; exact hq.le
    calc (covN ε (T ω ∩ A) : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) := by
          exact_mod_cast (covN_le h1).trans Finset.card_image_le
      _ = ∑ k ∈ G, if ω ∈ E k then (1 : ℝ≥0∞) else 0 := by
          rw [hF, Finset.card_filter]; push_cast; rfl
      _ ≤ _ := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs with hω
          · rw [indicator_of_mem (subset_toMeasurable P _ hω)]; exact le_rfl
          · exact bot_le
  have hcard : (G.card : ℝ) ≤ ((2 * R + 5) / ε) ^ 2 := by
    have h1 : G.card ≤ (2 * M + 1) ^ 2 := by
      refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      rw [Finset.card_product, Int.card_Icc, sq]
      congr 1 <;> omega
    have h2 : (2 * (M : ℝ) + 1) ≤ (2 * R + 5) / ε := by
      have h3 : (5 : ℝ) ≤ 5 / ε := by rw [le_div_iff₀ hε]; nlinarith
      have h4 : (2 * R + 5) / ε = 2 * (R / ε) + 5 / ε := by ring
      linarith
    calc (G.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ 2 := by exact_mod_cast h1
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 2
  have hεp : 0 ≤ C * ε ^ p := mul_nonneg hC (Real.rpow_nonneg hε.le _)
  calc ∫⁻ ω, (covN ε (T ω ∩ A) : ℝ≥0∞) ∂P
      ≤ ∫⁻ ω, ∑ k ∈ G, (toMeasurable P (E k)).indicator 1 ω ∂P := lintegral_mono hcov
    _ = ∑ k ∈ G, P (E k) := by
        rw [lintegral_finsetSum _ fun k _ =>
          measurable_one.indicator (measurableSet_toMeasurable P (E k))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_indicator_one (measurableSet_toMeasurable P (E k)), measure_toMeasurable]
    _ ≤ G.card • ENNReal.ofReal (C * ε ^ p) :=
        Finset.sum_le_card_nsmul _ _ _ fun k hk => hP _ (Finset.mem_filter.1 hk).2 ε hε hεh
    _ ≤ _ := by
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard hεp).trans (le_of_eq ?_))
        rw [Real.rpow_sub hε, Real.rpow_two]
        field_simp

/-- **Lower bound for the mean covering number.** -/
theorem le_lintegral_covN {A : Set ℂ} (hAb : Bornology.IsBounded A) {z₀ : ℂ} {ρ p c : ℝ}
    (hc : 0 ≤ c) (hA : ball z₀ (2 * ρ) ⊆ A) {ε : ℝ} (hε : 0 < ε) (hερ : ε < ρ)
    (hm : ∀ z ∈ closedBall z₀ ρ, NullMeasurableSet {ω | infDist z (T ω) < ε} P)
    (hT : ∀ᵐ ω ∂P, (T ω).Nonempty)
    (hP : ∀ z ∈ closedBall z₀ ρ, ENNReal.ofReal (c * ε ^ p) ≤ P {ω | infDist z (T ω) < ε}) :
    ENNReal.ofReal ((ρ / 8) ^ 2 * c * ε ^ (p - 2)) ≤
      ∫⁻ ω, (covN ε (T ω ∩ A) : ℝ≥0∞) ∂P := by
  classical
  have hρ : 0 < ρ := hε.trans hερ
  set M : ℕ := ⌊ρ / (8 * ε)⌋₊ with hM
  have hM1 : (M : ℝ) ≤ ρ / (8 * ε) := Nat.floor_le (by positivity)
  have hM2 : ρ / (8 * ε) ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  set G : Finset (ℤ × ℤ) := (Finset.Icc (0 : ℤ) M) ×ˢ (Finset.Icc (0 : ℤ) M) with hG
  let g : ℤ × ℤ → ℂ := lat z₀ (4 * ε)
  let E : ℤ × ℤ → Set Ω := fun k => {ω | infDist (g k) (T ω) < ε}
  have hgmem : ∀ k ∈ G, g k ∈ closedBall z₀ ρ := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_product.1 hk
    rw [Finset.mem_Icc] at hk1 hk2
    have a1 : (0 : ℝ) ≤ k.1 := by exact_mod_cast hk1.1
    have a2 : (k.1 : ℝ) ≤ M := by exact_mod_cast hk1.2
    have b1 : (0 : ℝ) ≤ k.2 := by exact_mod_cast hk2.1
    have b2 : (k.2 : ℝ) ≤ M := by exact_mod_cast hk2.2
    have h8 : M * (8 * ε) ≤ ρ := (le_div_iff₀ (by positivity)).1 hM1
    rw [mem_closedBall, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (g k - z₀).re = 4 * ε * k.1 := by simp [g, lat]
    have e2 : (g k - z₀).im = 4 * ε * k.2 := by simp [g, lat]
    rw [e1, e2, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    nlinarith
  have hsep : ∀ k k' : ℤ × ℤ, k ≠ k' → 4 * ε ≤ ‖g k - g k'‖ := by
    have hone : ∀ a b : ℤ, a ≠ b → 4 * ε ≤ |4 * ε * (a : ℝ) - 4 * ε * b| := by
      intro a b hab
      have h1 : (1 : ℝ) ≤ |(a : ℝ) - b| := by
        have : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.2 hab)
        exact_mod_cast this
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * ε)]
      nlinarith
    intro k k' hne
    by_cases h1 : k.1 = k'.1
    · have h2 : k.2 ≠ k'.2 := fun h2 => hne (Prod.ext h1 h2)
      refine (hone _ _ h2).trans (le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _))
      congr 1; simp [g, lat]
    · refine (hone _ _ h1).trans (le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _))
      congr 1; simp [g, lat]
  have hcov : ∀ᵐ ω ∂P, ∑ k ∈ G, (E k).indicator (1 : Ω → ℝ≥0∞) ω ≤ (covN ε (T ω ∩ A) : ℝ≥0∞) := by
    filter_upwards [hT] with ω hne
    obtain ⟨F, hFc, hF⟩ := exists_cover hε (hAb.subset (inter_subset_right (s := T ω)))
    have hex : ∀ k ∈ G.filter (fun k => ω ∈ E k), ∃ c' ∈ F, dist (g k) c' < 2 * ε := by
      intro k hk
      obtain ⟨hkG, hkE⟩ := Finset.mem_filter.1 hk
      obtain ⟨q, hq, hqd⟩ := (infDist_lt_iff hne).1 (show infDist (g k) (T ω) < ε from hkE)
      have hqA : q ∈ A := hA (by
        rw [mem_ball]
        have h1 := dist_triangle q (g k) z₀
        have h2 := mem_closedBall.1 (hgmem k hkG)
        rw [dist_comm q (g k)] at h1
        linarith)
      obtain ⟨c', hc', hqc⟩ := mem_iUnion₂.1 (hF ⟨hq, hqA⟩)
      exact ⟨c', hc', by linarith [dist_triangle (g k) q c', mem_closedBall.1 hqc]⟩
    choose! φ hφF hφd using hex
    have hinj : (G.filter fun k => ω ∈ E k).card ≤ F.card := by
      refine Finset.card_le_card_of_injOn φ (fun k hk => hφF k hk) ?_
      intro k hk k' hk' he
      by_contra hne'
      have h1 := hsep k k' hne'
      rw [← dist_eq_norm] at h1
      have h2 := hφd k hk
      have h3 := hφd k' hk'
      rw [← he, dist_comm] at h3
      linarith [dist_triangle (g k) (φ k) (g k')]
    calc ∑ k ∈ G, (E k).indicator (1 : Ω → ℝ≥0∞) ω
        = ∑ k ∈ G, if ω ∈ E k then (1 : ℝ≥0∞) else 0 := rfl
      _ = ((G.filter fun k => ω ∈ E k).card : ℝ≥0∞) := by
          rw [Finset.card_filter]; push_cast; rfl
      _ ≤ _ := by rw [← hFc]; exact_mod_cast hinj
  have hcard : (ρ / (8 * ε)) ^ 2 ≤ (G.card : ℝ) := by
    have h1 : (G.card : ℝ) = ((M : ℝ) + 1) ^ 2 := by
      rw [hG, Finset.card_product, Int.card_Icc, sq]
      have : (((M : ℤ) + 1 - 0).toNat : ℝ) = M + 1 := by
        rw [sub_zero]; exact_mod_cast congrArg (Nat.cast (R := ℝ)) (Int.toNat_natCast (M + 1))
      push_cast
      rw [this]
    rw [h1]; exact pow_le_pow_left₀ (by positivity) hM2 2
  have hεp : 0 ≤ c * ε ^ p := mul_nonneg hc (Real.rpow_nonneg hε.le _)
  calc ENNReal.ofReal ((ρ / 8) ^ 2 * c * ε ^ (p - 2))
      ≤ G.card • ENNReal.ofReal (c * ε ^ p) := by
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_right hcard hεp))
        rw [Real.rpow_sub hε, Real.rpow_two]
        field_simp
    _ ≤ ∑ k ∈ G, P (E k) := Finset.card_nsmul_le_sum _ _ _ fun k hk => hP _ (hgmem k hk)
    _ = ∫⁻ ω, ∑ k ∈ G, (E k).indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
        have hEm : ∀ k ∈ G, AEMeasurable ((E k).indicator (1 : Ω → ℝ≥0∞)) P := fun k hk =>
          aemeasurable_one.indicator₀ (hm _ (hgmem k hk))
        rw [lintegral_finsetSum' _ hEm]
        exact Finset.sum_congr rfl fun k hk => (lintegral_indicator_one₀ (hm _ (hgmem k hk))).symm
    _ ≤ _ := lintegral_mono_ae hcov

/-- **The exponent.** -/
theorem limsup_log_div {f : ℝ → ℝ≥0∞} {c C D : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ENNReal.ofReal (c * ε ^ (-D)) ≤ f ε ∧
      f ε ≤ ENNReal.ofReal (C * ε ^ (-D))) :
    limsup (fun ε : ℝ => ENNReal.log (f ε) / ((|Real.log ε| : ℝ) : EReal)) (𝓝[>] 0) = (D : EReal) := by
  have hlog : Tendsto (fun ε : ℝ => |Real.log ε|) (𝓝[>] 0) atTop :=
    tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hside : ∀ a : ℝ, Tendsto (fun ε : ℝ => (((Real.log a + D * |Real.log ε|) / |Real.log ε| : ℝ) :
      EReal)) (𝓝[>] 0) (𝓝 (D : EReal)) := by
    intro a
    refine (continuous_coe_real_ereal.tendsto D).comp ?_
    have h1 : Tendsto (fun ε : ℝ => Real.log a / |Real.log ε| + D) (𝓝[>] 0) (𝓝 (0 + D)) :=
      (hlog.const_div_atTop _).add_const D
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with ε hε
    field_simp
  have hval : ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.log (ENNReal.ofReal (a * ε ^ (-D))) / ((|Real.log ε| : ℝ) : EReal) =
        (((Real.log a + D * |Real.log ε|) / |Real.log ε| : ℝ) : EReal) := by
    intro a ha ε hε hε1
    rw [ENNReal.log_ofReal_of_pos (by positivity), ← EReal.coe_div,
      Real.log_mul ha.ne' (Real.rpow_pos_of_pos hε _).ne', Real.log_rpow hε,
      abs_of_neg (Real.log_neg hε hε1)]
    congr 2; ring
  refine Tendsto.limsup_eq (tendsto_of_tendsto_of_tendsto_of_le_of_le' (hside c) (hside C) ?_ ?_)
  · filter_upwards [h, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε h1
    rw [← hval c hc ε h1.1 h1.2]
    exact EReal.div_le_div_right_of_nonneg (by exact_mod_cast abs_nonneg _)
      (ENNReal.log_monotone hε.1)
  · filter_upwards [h, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε h1
    rw [← hval C hC ε h1.1 h1.2]
    exact EReal.div_le_div_right_of_nonneg (by exact_mod_cast abs_nonneg _)
      (ENNReal.log_monotone hε.2)

end IGBlueprint.Lib.ExtRohdeSchramm.Box
