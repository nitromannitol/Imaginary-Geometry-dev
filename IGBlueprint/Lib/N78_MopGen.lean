import IGBlueprint.Lib.N78_MotGen

/-!
# Node 78.1, the uniform one-point estimate: only the cumulative weights enter

The drift lemmas of `N78_MotGen` with a function `G` whose weights `ρ` need not be the weights `σ` of the line; it is enough that they dominate the drift of the
driver. `drift_le`: the drift of the driver from one side is at most `M` over the distance to the FIRST force point, when all cumulative weights are at most `M`
in absolute value (summation by parts, written as an integral over levels).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex InteractingSLE InteractingSLE.Ito
open scoped Real

namespace IGBlueprint.Lib.N78_Mop

open IGBlueprint.Lib.N78_Mot

variable {nL nR : ℕ} {κ : ℝ} {p : Coord nL nR × ℝ}

/-- The drift of the angles, the weights of the function being independent of the weights of the line. -/
theorem gen_an' (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (σL : Fin nL → ℝ) (σR : Fin nR → ℝ) (hp : p ∈ obsRegion κ) {aL : Fin nL → ℝ} {aR : Fin nR → ℝ}
    (hQL : ∀ i, p.1.2.1 i = coordF κ p - aL i) (hQR : ∀ i, p.1.2.2.1 i = coordF κ p - aR i) (haL : ∀ i, aL i < 0) (haR : ∀ i, 0 < aR i) :
    itoGen (an ρL ρR) p (coordDensity σL σR aL aR (coordF κ p)) =
      -((∑ i, |ρL i| / |aL i| + ∑ i, |ρR i| / |aR i|) * ((coordF κ p).im / ‖coordF κ p‖ ^ 2)) := by
  rw [(gen_first (cd_an ρL ρR hp) (fun _ _ => rfl) _).1]
  refine partialFst_eq_of_hasDerivAt ((cd_an (n := 1) ρL ρR hp).differentiableAt one_ne_zero) ?_
  have h1 : HasDerivAt (fun t : ℝ => ∑ i, |ρL i| / 2 * arg (p.1.2.1 i + t • (2 / coordF κ p - ((2 / aL i : ℝ) : ℂ))))
      (∑ i, |ρL i| / 2 * (2 / aL i * ((coordF κ p).im / ‖coordF κ p‖ ^ 2))) 0 :=
    HasDerivAt.fun_sum fun i _ => (line_arg (coordF_ne hp) (haL i).ne (hQL i) (hp.2.1 i)).const_mul (|ρL i| / 2)
  have h2 : HasDerivAt (fun t : ℝ => ∑ i, |ρR i| / 2 * arg (p.1.2.2.1 i + t • (2 / coordF κ p - ((2 / aR i : ℝ) : ℂ))))
      (∑ i, |ρR i| / 2 * (2 / aR i * ((coordF κ p).im / ‖coordF κ p‖ ^ 2))) 0 :=
    HasDerivAt.fun_sum fun i _ => (line_arg (coordF_ne hp) (haR i).ne' (hQR i) (hp.2.2 i)).const_mul (|ρR i| / 2)
  have h3 := HasDerivAt.fun_sub h1 h2
  suffices e : (∑ i, |ρL i| / 2 * (2 / aL i * ((coordF κ p).im / ‖coordF κ p‖ ^ 2))) - ∑ i, |ρR i| / 2 * (2 / aR i * ((coordF κ p).im / ‖coordF κ p‖ ^ 2)) =
      -((∑ i, |ρL i| / |aL i| + ∑ i, |ρR i| / |aR i|) * ((coordF κ p).im / ‖coordF κ p‖ ^ 2)) by
    rw [e] at h3; exact h3
  rw [add_mul, Finset.sum_mul, Finset.sum_mul, neg_add, sub_eq_add_neg]
  simp only [← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · have := (haL i).ne
    rw [abs_of_neg (haL i)]; field_simp
  · have := (haR i).ne'
    rw [abs_of_pos (haR i)]; field_simp

/-- **The drift of the bounded function.** -/
theorem gen_G' (h0 : 0 < κ) (h4 : κ < 4) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (σL : Fin nL → ℝ) (σR : Fin nR → ℝ) (hp : p ∈ obsRegion κ) {aL : Fin nL → ℝ} {aR : Fin nR → ℝ}
    (hQL : ∀ i, p.1.2.1 i = coordF κ p - aL i) (hQR : ∀ i, p.1.2.2.1 i = coordF κ p - aR i) (haL : ∀ i, aL i < 0) (haR : ∀ i, 0 < aR i)
    (hμ : |∑ i, σL i / (-aL i) + ∑ i, σR i / (-aR i)| ≤ ∑ i, |ρL i| / |aL i| + ∑ i, |ρR i| / |aR i|) :
    itoGen (G κ ρL ρR) p (coordDensity σL σR aL aR (coordF κ p)) ≤
      -(min (4 - κ) (κ / 2) * ((coordF κ p).im ^ 2 / ‖coordF κ p‖ ^ 4)) := by
  have e : G κ ρL ρR = fun q => (fun _ => base ρR) q + (fun q => sn κ q + an ρL ρR q) q := rfl
  have hc : itoGen (fun _ : Coord nL nR × ℝ => base ρR) p (coordDensity σL σR aL aR (coordF κ p)) = 0 := by
    rw [(gen_first contDiffAt_const (fun _ _ => rfl) _).1]
    exact partialFst_eq_of_hasDerivAt (differentiableAt_const _) (hasDerivAt_const _ _)
  rw [e, itoGen_add contDiffAt_const ((cd_sn hp).add (cd_an ρL ρR hp)), itoGen_add (cd_sn hp) (cd_an ρL ρR hp), hc,
    gen_an' ρL ρR σL σR hp hQL hQR haL haR, gen_sn h0.le hp (μ := ∑ i, σL i / (-aL i) + ∑ i, σR i / (-aR i)) rfl]
  have hr : 0 < ‖coordF κ p‖ := norm_pos_iff.2 (coordF_ne hp)
  have hy : 0 < (coordF κ p).im := hp.1
  have hsq := sq_norm (coordF κ p)
  have hyr := Complex.im_le_norm (coordF κ p)
  have hxr := Complex.abs_re_le_norm (coordF κ p)
  set r := ‖coordF κ p‖
  set x := (coordF κ p).re
  set y := (coordF κ p).im
  set S := ∑ i, |ρL i| / |aL i| + ∑ i, |ρR i| / |aR i|
  set μ := ∑ i, σL i / (-aL i) + ∑ i, σR i / (-aR i)
  have h1 : μ * (x * y / r ^ 3) ≤ S * (y / r ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul hμ ?_ (abs_nonneg _) ((abs_nonneg _).trans hμ)
    rw [abs_div, abs_mul, abs_of_pos hy, abs_of_pos (pow_pos hr 3), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hxr (by positivity : 0 ≤ y * r ^ 2)]
  have hm : 0 < min (4 - κ) (κ / 2) := lt_min (by linarith) (by linarith)
  have h2 : min (4 - κ) (κ / 2) * (y ^ 2 / r ^ 4) ≤ y * ((4 - κ) * x ^ 2 + κ / 2 * y ^ 2) / r ^ 5 := by
    have h3 : min (4 - κ) (κ / 2) * r ^ 2 ≤ (4 - κ) * x ^ 2 + κ / 2 * y ^ 2 := by
      rw [hsq, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    calc _ ≤ y * (min (4 - κ) (κ / 2) * r ^ 2) / r ^ 5 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have := mul_le_mul_of_nonneg_left hyr (by positivity : 0 ≤ min (4 - κ) (κ / 2) * y * r ^ 6)
          nlinarith
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hy.le) (by positivity)
  linarith

/-- **The product has a nonpositive drift.** -/
theorem gen_F' (h0 : 0 < κ) (h4 : κ < 4) {a : ℝ} (ha : 0 ≤ a) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (σL : Fin nL → ℝ) (σR : Fin nR → ℝ) (ha' : 4 * a * top ρL ρR ≤ min (4 - κ) (κ / 2))
    (hp : p ∈ obsRegion κ) {aL : Fin nL → ℝ} {aR : Fin nR → ℝ}
    (hQL : ∀ i, p.1.2.1 i = coordF κ p - aL i) (hQR : ∀ i, p.1.2.2.1 i = coordF κ p - aR i) (haL : ∀ i, aL i < 0) (haR : ∀ i, 0 < aR i)
    (hμ : |∑ i, σL i / (-aL i) + ∑ i, σR i / (-aR i)| ≤ ∑ i, |ρL i| / |aL i| + ∑ i, |ρR i| / |aR i|) :
    itoGen (F κ a ρL ρR) p (coordDensity σL σR aL aR (coordF κ p)) ≤ 0 := by
  have hE := gen_E (κ := κ) a hp (v := coordDensity σL σR aL aR (coordF κ p)) (μ := ∑ i, σL i / (-aL i) + ∑ i, σR i / (-aR i)) rfl rfl
  have hG := gen_G' h0 h4 ρL ρR σL σR hp hQL hQR haL haR hμ
  have hb := (G_mem ρL ρR hp).2
  unfold F
  rw [itoGen_mul (cd_E a hp) (cd_G ρL ρR hp), hE.1, hE.2]
  have hs : 0 ≤ (coordF κ p).im ^ 2 / ‖coordF κ p‖ ^ 4 := by positivity
  set s := (coordF κ p).im ^ 2 / ‖coordF κ p‖ ^ 4
  have hx := Real.exp_pos (-a * lcr κ p)
  have h1 : G κ ρL ρR p * (a * (4 * s)) ≤ min (4 - κ) (κ / 2) * s := by
    calc _ ≤ top ρL ρR * (a * (4 * s)) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 4 * a * top ρL ρR * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha' hs
  have := mul_nonneg hx.le (by linarith : 0 ≤ -(G κ ρL ρR p * (a * (4 * s)) + itoGen (G κ ρL ρR) p (coordDensity σL σR aL aR (coordF κ p))))
  nlinarith

/-- **Summation by parts.** The numbers `f i` depend monotonically on the positions `x i`, and the sums of the weights up to a position are bounded. -/
theorem parts_le {n : ℕ} {ρ f x : Fin n → ℝ} {M c : ℝ} (hM : 0 ≤ M) (hf : ∀ i, 0 ≤ f i) (hc : ∀ i, f i ≤ c) (hc0 : 0 ≤ c)
    (hx : ∀ i j, x i ≤ x j → f j ≤ f i) (hs : ∀ r, |∑ i, if x i ≤ r then ρ i else 0| ≤ M) : |∑ i, ρ i * f i| ≤ M * c := by
  classical
  have h1 : ∀ i, (∫ s in (0 : ℝ)..c, if s < f i then (1 : ℝ) else 0) = f i := fun i => by
    have h2 : (fun s : ℝ => if s < f i then (1 : ℝ) else 0) = (Iio (f i)).indicator fun _ => 1 := by
      funext s; simp [indicator_apply]
    rw [h2, intervalIntegral.integral_of_le hc0, MeasureTheory.setIntegral_indicator measurableSet_Iio, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    have h3 : Ioc 0 c ∩ Iio (f i) = Ioo 0 (f i) := by
      ext s
      constructor
      · rintro ⟨a, b⟩; exact ⟨a.1, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, (b.trans_le (hc i)).le⟩, b⟩
    rw [h3, Real.volume_real_Ioo_of_le (hf i), sub_zero]
  have hint : ∀ i, IntervalIntegrable (fun s : ℝ => ρ i * if s < f i then (1 : ℝ) else 0) MeasureTheory.volume 0 c := fun i => by
    refine (IntervalIntegrable.const_mul ?_ _)
    have h2 : (fun s : ℝ => if s < f i then (1 : ℝ) else 0) = (Iio (f i)).indicator fun _ => 1 := by
      funext s; simp [indicator_apply]
    rw [h2, intervalIntegrable_iff]
    exact (MeasureTheory.integrableOn_const (by simp) (by simp)).indicator measurableSet_Iio
  have h4 : ∑ i, ρ i * f i = ∫ s in (0 : ℝ)..c, ∑ i, ρ i * if s < f i then (1 : ℝ) else 0 := by
    rw [intervalIntegral.integral_finsetSum fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, h1]
  have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := c) (C := M)
    (f := fun s : ℝ => ∑ i, ρ i * if s < f i then (1 : ℝ) else 0) fun s _ => ?_
  · rw [h4, ← Real.norm_eq_abs]; rwa [sub_zero, abs_of_nonneg hc0] at h5
  -- a level set is an initial piece of the positions
  rw [Real.norm_eq_abs]
  set A : Finset (Fin n) := Finset.univ.filter fun i => s < f i
  rcases A.eq_empty_or_nonempty with hA | hA
  · have h6 : ∑ i, ρ i * (if s < f i then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero fun i _ => by
      have h7 : ¬ s < f i := fun h => by
        have : i ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
        rw [hA] at this; exact absurd this (Finset.notMem_empty _)
      simp [h7]
    rw [h6, abs_zero]; exact hM
  · obtain ⟨m, hm, hmax⟩ := A.exists_max_image x hA
    refine le_trans (le_of_eq ?_) (hs (x m))
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : s < f i
    · have h7 : x i ≤ x m := hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      simp [h, h7]
    · have h7 : ¬ x i ≤ x m := fun h7 => h ((Finset.mem_filter.1 hm).2.trans_le (hx i m h7))
      simp [h, h7]

/-- The weight `M` at the first force point, nothing at the others. -/
def fst (M : ℝ) (n : ℕ) (i : Fin n) : ℝ := if i.val = 0 then M else 0

theorem sum_fst {M : ℝ} {n : ℕ} (g : Fin n → ℝ) (h : 0 < n) : ∑ i, |fst M n i| * g i = |M| * g ⟨0, h⟩ := by
  rw [Finset.sum_eq_single (⟨0, h⟩ : Fin n)]
  · simp [fst]
  · intro i _ hi
    have : i.val ≠ 0 := fun h' => hi (Fin.ext h')
    simp [fst, this]
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem sum_fst_le {M : ℝ} (n : ℕ) : ∑ i, |fst M n i| / 2 ≤ |M| / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp; positivity
  · have := sum_fst (M := M) (fun _ : Fin n => (1 / 2 : ℝ)) h
    simp only [mul_one_div] at this
    exact this.le

/-- **The drift of the driver from one side.** -/
theorem drift_le {n : ℕ} {ρ a x : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha : ∀ i, 0 < a i) (hx : ∀ i j, x i ≤ x j → a i ≤ a j)
    (h0 : ∀ i j : Fin n, i ≤ j → x i ≤ x j) (hs : ∀ r, |∑ i, if x i ≤ r then ρ i else 0| ≤ M) :
    |∑ i, ρ i / a i| ≤ ∑ i, |fst M n i| / a i := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  have h1 := parts_le (ρ := ρ) (f := fun i => (a i)⁻¹) (x := x) (c := (a ⟨0, h⟩)⁻¹) hM (fun i => (inv_pos.2 (ha i)).le)
    (fun i => inv_anti₀ (ha _) (hx _ _ (h0 _ _ (Fin.mk_le_of_le_val (Nat.zero_le _))))) (inv_pos.2 (ha _)).le (fun i j hij => inv_anti₀ (ha _) (hx _ _ hij)) hs
  have h2 := sum_fst (M := M) (fun i => (a i)⁻¹) h
  simp only [div_eq_mul_inv]
  rw [h2, abs_of_nonneg hM]
  exact h1

end IGBlueprint.Lib.N78_Mop
