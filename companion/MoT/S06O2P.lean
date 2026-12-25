import MoT.S06O2D
import MoT.S06O2M

/-!
# O2, part P: a Gaussian field on the strip with a rough kernel has good modes
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## Powers -/

/-- `2^{-t}`. -/
def two (t : ℝ) : ℝ := (1 / 2 : ℝ) ^ t

theorem two_pos (t : ℝ) : 0 < two t := Real.rpow_pos_of_pos (by norm_num) _
theorem two_lt_one {t : ℝ} (ht : 0 < t) : two t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ht

theorem two_pow (t : ℝ) (i : ℕ) : two t ^ i = ((1 / 2 : ℝ) ^ i) ^ t := by
  unfold two
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]

theorem two_pow_le_one {t : ℝ} (ht : 0 < t) (i : ℕ) : two t ^ i ≤ 1 := pow_le_one₀ (two_pos t).le (two_lt_one ht).le

theorem sum_geo {r c : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∑' m : ℕ, ENNReal.ofReal (c * r ^ (m + 1) * (m + 8)) ≠ ∞ := by
  refine Summable.tsum_ofReal_ne_top ?_
  have h1 : Summable fun m : ℕ => (m : ℝ) ^ 1 * r ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr])
  have h2 : Summable fun m : ℕ => r ^ m := summable_geometric_of_lt_one hr hr1
  have h3 := ((h1.add (h2.mul_left 8)).mul_left (c * r))
  refine h3.congr fun m => ?_
  rw [pow_one, pow_succ]; ring

theorem abs_le_band {j : ℤ} {x : ℝ} (hx : x ∈ Icc (j : ℝ) (j + 2)) : |x| + 1 ≤ |(j : ℝ)| + 3 := by
  have : |x| ≤ |(j : ℝ)| + 2 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le (j : ℝ), le_abs_self (j : ℝ)]
  linarith

section
variable {K : ℂ → ℂ → ℝ} {C θ : ℝ} {H : Ω → Fld quantumStrip}

theorem ed_rpow (l : ℕ) : ed l ^ (1 / 8 : ℝ) ≤ 2 * (two (1 / 16) ^ l) ^ 2 := by
  have h1 : (two (1 / 16) ^ l) ^ 2 = ((1 / 2 : ℝ) ^ l) ^ (1 / 8 : ℝ) := by
    rw [two_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h2 : ed l ≤ 2 * (1 / 2) ^ l := by
    unfold ed
    cases l with
    | zero => norm_num
    | succ l => rw [Nat.add_sub_cancel, pow_succ]; linarith [show (0 : ℝ) < (1 / 2) ^ l by positivity]
  rw [h1]
  calc ed l ^ (1 / 8 : ℝ) ≤ (2 * (1 / 2 : ℝ) ^ l) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (ed_pos l).le h2 (by norm_num)
    _ = 2 ^ (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ l) ^ (1 / 8 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ (1 : ℝ) * ((1 / 2 : ℝ) ^ l) ^ (1 / 8 : ℝ) := by
        gcongr
        · norm_num
        · norm_num
    _ = _ := by rw [Real.rpow_one]

/-- The size constant of the pieces. -/
def sz (C R : ℝ) : ℝ := √(8 * lam C R)

theorem sz_pos {C R : ℝ} (hC : 1 ≤ C) : 0 < sz C R := Real.sqrt_pos.2 (by linarith [lam_pos (R := R) hC])
theorem sz_sq {C R : ℝ} (hC : 1 ≤ C) : sz C R ^ 2 = 8 * lam C R := Real.sq_sqrt (by linarith [lam_pos (R := R) hC])

theorem CR_le {C R : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) : C * R * (I₀ + 1) ≤ lam C R := by
  have h0 := I₀_nonneg
  unfold lam
  have h1 : R ≤ Real.exp (C * R) := by nlinarith [Real.add_one_le_exp (C * R)]
  gcongr

theorem pow_four (i : ℕ) : (two (θ / 4) ^ i) ^ 4 = ((1 / 2 : ℝ) ^ i) ^ θ := by
  rw [two_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

theorem half_pow_dist (i : ℕ) : |((2 : ℝ) ^ (i + 1))⁻¹ - (2 ^ i)⁻¹| = (1 / 2) ^ (i + 1) := by
  rw [one_div, inv_pow, pow_succ, mul_inv, abs_sub_comm, abs_of_nonneg] <;> 
  · have : (0 : ℝ) < (2 ^ i)⁻¹ := by positivity
    linarith

theorem subG_piece (hK : Rough K C θ) (hH : S03F1.IsGauss quantumStrip K P H) (n i l : ℕ) {x R : ℝ} (hR : 1 ≤ R)
    (hx : |x| + 1 ≤ R) :
    SubG P (fun ω => piece n i l (H ω) x) (sz C R * (two (θ / 4) ^ i) ^ 2 * two (1 / 16) ^ l) := by
  have hl := lam_pos (R := R) hK.one_le
  have h8 := ed_rpow l
  have hκ : 0 < (two (1 / 16) ^ l) ^ 2 := by have := two_pos (1 / 16); positivity
  cases i with
  | zero =>
    simp only [piece_zero]
    refine subG_avg hK hH (ver_dc n l) (ed_pos l) (ed_le_one l) (thin_dc n l) 0 hR hx ?_
    rw [mul_pow, mul_pow, sz_sq hK.one_le, pow_zero, one_pow, one_pow, mul_one]
    have h1 := CR_le hK.one_le hR
    have h2 : 0 ≤ ed l ^ (1 / 8 : ℝ) := Real.rpow_nonneg (ed_pos l).le _
    calc C * R * ed l ^ (1 / 8 : ℝ) * (I₀ + 1) = C * R * (I₀ + 1) * ed l ^ (1 / 8 : ℝ) := by ring
      _ ≤ lam C R * (2 * (two (1 / 16) ^ l) ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos hl hκ]
  | succ i =>
    have e : (fun ω => piece n (i + 1) l (H ω) x) = fun ω => H ω (prodTest (dif (i + 1) i x x) (dc n l)) := by
      funext ω
      have : dr (i + 1) x = dif (i + 1) i x x := by funext t; simp [dr]
      rw [piece, this]
    rw [e]
    refine subG_dif hK hH (ver_dc n l) (ed_pos l) (ed_le_one l) (thin_dc n l) (i + 1) i (τ := (1 / 2) ^ (i + 1)) hR hx hx
      (by rw [sub_self, abs_zero, zero_add, half_pow_dist]) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) ?_
    rw [mul_pow, mul_pow, sz_sq hK.one_le, ← pow_mul, pow_four]
    have h3 : 0 < ((1 / 2 : ℝ) ^ (i + 1)) ^ θ := by positivity
    calc lam C R * ((1 / 2 : ℝ) ^ (i + 1)) ^ θ * ed l ^ (1 / 8 : ℝ)
        ≤ lam C R * ((1 / 2 : ℝ) ^ (i + 1)) ^ θ * (2 * (two (1 / 16) ^ l) ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos (mul_pos hl h3) hκ]

theorem subG_piece_inc (hK : Rough K C θ) (hH : S03F1.IsGauss quantumStrip K P H) (n i l : ℕ) {x y R : ℝ} (hR : 1 ≤ R)
    (hx : |x| + 1 ≤ R) (hy : |y| + 1 ≤ R) (hxy : x < y) :
    SubG P (fun ω => piece n i l (H ω) y - piece n i l (H ω) x)
      (2 * (sz C R * two (θ / 4) ^ i * two (1 / 16) ^ l) * (y - x) ^ (θ / 4)) := by
  have hθ := hK.pos
  have hl := lam_pos (R := R) hK.one_le
  have hs := sz_pos (R := R) hK.one_le
  have h8 := ed_rpow l
  have hκ : 0 < two (1 / 16) ^ l := pow_pos (two_pos _) _
  have hr : 0 < two (θ / 4) ^ i := pow_pos (two_pos _) _
  set δ := y - x
  have hδ : 0 < δ := sub_pos.2 hxy
  have hδp : 0 < δ ^ (θ / 4) := Real.rpow_pos_of_pos hδ _
  rcases le_total δ ((1 / 2) ^ i) with hc | hc
  · have hδ1 : δ ≤ 1 := hc.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hle : δ ^ (θ / 4) ≤ two (θ / 4) ^ i := by rw [two_pow]; exact Real.rpow_le_rpow hδ.le hc (by linarith)
    have h4 : δ ^ θ = (δ ^ (θ / 4)) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; congr 1; push_cast; ring
    have hvar : lam C R * δ ^ θ * ed l ^ (1 / 8 : ℝ) ≤ (sz C R * two (θ / 4) ^ i * two (1 / 16) ^ l * δ ^ (θ / 4)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sz_sq hK.one_le, h4]
      calc lam C R * (δ ^ (θ / 4)) ^ 4 * ed l ^ (1 / 8 : ℝ)
          ≤ lam C R * ((δ ^ (θ / 4)) ^ 2 * (two (θ / 4) ^ i) ^ 2) * (2 * (two (1 / 16) ^ l) ^ 2) := by
            have : (δ ^ (θ / 4)) ^ 4 ≤ (δ ^ (θ / 4)) ^ 2 * (two (θ / 4) ^ i) ^ 2 := by
              rw [show (δ ^ (θ / 4)) ^ 4 = (δ ^ (θ / 4)) ^ 2 * (δ ^ (θ / 4)) ^ 2 by ring]
              gcongr
            have h9 : 0 ≤ ed l ^ (1 / 8 : ℝ) := Real.rpow_nonneg (ed_pos l).le _
            gcongr
        _ ≤ _ := by
            have : 0 < lam C R * (δ ^ (θ / 4)) ^ 2 * (two (θ / 4) ^ i) ^ 2 * (two (1 / 16) ^ l) ^ 2 := by positivity
            nlinarith
    have hd : ∀ a, SubG P (fun ω => H ω (prodTest (dif a a y x) (dc n l)))
        (sz C R * two (θ / 4) ^ i * two (1 / 16) ^ l * δ ^ (θ / 4)) := fun a =>
      subG_dif hK hH (ver_dc n l) (ed_pos l) (ed_le_one l) (thin_dc n l) a a hR hy hx
        (by rw [sub_self, abs_zero, add_zero, abs_of_pos hδ]) hδ hδ1 hvar
    have hv := ver_dc n l
    have hdif : ∀ (a : ℕ) (h : Fld quantumStrip), h (prodTest (dif a a y x) (dc n l)) =
        h (prodTest (fun t => rho a (y - t)) (dc n l)) - h (prodTest (fun t => rho a (x - t)) (dc n l)) := fun a h => by
      rw [show dif a a y x = fun t => rho a (y - t) - rho a (x - t) from rfl,
        prodTest_sub_left ((fam_rho _).hor y) ((fam_rho _).hor x) hv, map_sub]
    cases i with
    | zero =>
      have := hd 0
      simp only [hdif] at this
      simp only [piece_zero]
      exact this.mono (by positivity) (by rw [mul_assoc]; linarith [show 0 < sz C R * two (θ / 4) ^ 0 * two (1 / 16) ^ l * δ ^ (θ / 4) by positivity])
    | succ i =>
      have := subG_sub hH _ _ (hd (i + 1)) (hd i)
      simp only [hdif] at this
      simp only [piece_succ]
      have e2 : 2 * (sz C R * two (θ / 4) ^ (i + 1) * two (1 / 16) ^ l * δ ^ (θ / 4)) =
        2 * (sz C R * two (θ / 4) ^ (i + 1) * two (1 / 16) ^ l) * δ ^ (θ / 4) := by ring
      rw [e2] at this
      convert this using 2
      ring
  · have h1 := subG_sub hH _ _ (subG_piece hK hH n i l hR hy) (subG_piece hK hH n i l hR hx)
    refine h1.mono (by positivity) ?_
    have hle : two (θ / 4) ^ i ≤ δ ^ (θ / 4) := by rw [two_pow]; exact Real.rpow_le_rpow (by positivity) hc (by linarith)
    calc 2 * (sz C R * (two (θ / 4) ^ i) ^ 2 * two (1 / 16) ^ l)
        = 2 * (sz C R * two (θ / 4) ^ i * two (1 / 16) ^ l) * two (θ / 4) ^ i := by ring
      _ ≤ _ := by gcongr

theorem lintegral_piece (hK : Rough K C θ) (hH : S03F1.IsGauss quantumStrip K P H) (n : ℕ) (j : ℤ) :
    ∃ Z : ℝ≥0∞, Z ≠ ∞ ∧ ∀ l i, ∫⁻ ω, bandSup (piece n i l (H ω)) j ∂P ≤
      Z * ENNReal.ofReal (two (θ / 4) ^ i) * ENNReal.ofReal (two (1 / 16) ^ l) := by
  have := hH.prob
  have hθ := hK.pos
  set R := |(j : ℝ)| + 3
  have hR : 1 ≤ R := by have := abs_nonneg (j : ℝ); simp only [R]; linarith
  have hs := sz_pos (R := R) hK.one_le
  set M := sz C R
  refine ⟨ENNReal.ofReal (8 * M) + ∑' m : ℕ, ENNReal.ofReal (2 * M * two (θ / 4) ^ (m + 1) * (m + 8)),
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, sum_geo (two_pos _).le (two_lt_one (by linarith))⟩, fun l i => ?_⟩
  have hκ : 0 < two (1 / 16) ^ l := pow_pos (two_pos _) _
  have hr : 0 < two (θ / 4) ^ i := pow_pos (two_pos _) _
  have h := lintegral_sup_le (P := P) (V := fun ω x => piece n i l (H ω) x) (fun ω => continuous_piece n i l (H ω)) (j : ℝ) 0
    (s := M * two (θ / 4) ^ i * two (1 / 16) ^ l) (σ := 2 * (M * two (θ / 4) ^ i * two (1 / 16) ^ l)) (η := θ / 4)
    (by positivity) (by positivity)
    (fun x hx => (subG_piece hK hH n i l hR (abs_le_band hx)).mono (by positivity) (by
      gcongr
      exact pow_le_of_le_one hr.le (two_pow_le_one (by linarith) i) two_ne_zero))
    (fun x hx y hy hxy => subG_piece_inc hK hH n i l hR (abs_le_band hx) (abs_le_band hy) hxy)
  refine h.trans ?_
  rw [mul_assoc (ENNReal.ofReal (8 * M) + _), ← ENNReal.ofReal_mul hr.le, add_mul, ← ENNReal.tsum_mul_right, ← ENNReal.ofReal_mul (by positivity)]
  refine add_le_add (ENNReal.ofReal_le_ofReal (le_of_eq (by push_cast; ring))) (ENNReal.tsum_le_tsum fun m => ?_)
  rw [← ENNReal.ofReal_mul (by have := two_pos (θ / 4); positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [two_pow (θ / 4) (m + 1), zero_add]; ring

theorem measurable_bandSup {f : Fld quantumStrip → ℝ → ℝ} (hc : ∀ h, Continuous (f h)) (hm : ∀ x, Measurable fun h => f h x)
    (j : ℤ) : Measurable fun h => bandSup (f h) j := by
  simp_rw [fun h => bandSup_eq_rat (hc h) j]
  refine Measurable.iSup fun q => ?_
  by_cases hq : (q : ℝ) ∈ Icc (j : ℝ) (j + 1)
  · simp only [ite_eq_left hq]; exact (hm q).enorm
  · simp only [ite_eq_right hq]; exact measurable_const

theorem ae_tame (hK : Rough K C θ) (hH : S03F1.IsGauss quantumStrip K P H) : ∀ᵐ ω ∂P, ∀ n j, Tame (H ω) n j := by
  have hθ := hK.pos
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
  obtain ⟨Z, hZ, h⟩ := lintegral_piece hK hH n j
  have hm : ∀ l i, AEMeasurable (fun ω => bandSup (piece n i l (H ω)) j) P := fun l i =>
    (measurable_bandSup (continuous_piece n i l) (fun x => S03F1.measurable_eval _) j).comp_aemeasurable hH.meas
  have hsum : ∫⁻ ω, ∑' l : ℕ, ∑' i : ℕ, bandSup (piece n i l (H ω)) j ∂P ≠ ∞ := by
    rw [lintegral_tsum fun l => AEMeasurable.tsum fun i => hm l i]
    simp_rw [lintegral_tsum fun i => hm _ i]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun i => h l i)
    simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    have g : ∀ t : ℝ, 0 < t → ∑' i : ℕ, ENNReal.ofReal (two t ^ i) ≠ ∞ := fun t ht =>
      (summable_geometric_of_lt_one (two_pos t).le (two_lt_one ht)).tsum_ofReal_ne_top
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hZ (g _ (by linarith))) (g _ (by norm_num))
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun l => AEMeasurable.tsum fun i => hm l i) hsum] with ω hω
  exact tame_of_sum hω.ne

end

end MoT.S06O2
