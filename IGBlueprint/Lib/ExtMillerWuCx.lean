import IGBlueprint.Lib.ExtMillerWuWh

/-!
# Miller–Wu, intersection dimension: a set hit by a family of small weight has small image
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS InteractingSLE
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {W : ℝ → ℝ} {T : ℝ} {M : ℕ}

/-- The constant of the covering. -/
def cX : ℝ := 2 * kK ^ 2 + kK ^ 2

/-- The grid point next to a real point. -/
theorem exists_gz {x : ℝ} (hx : |x| < M) (n : ℕ) : ∃ i < gN M n, |x - (gz M n i).re| ≤ (1 / 2 : ℝ) ^ n / 2 := by
  have hy : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have e : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  set v := (x + M) * 2 ^ n with hv
  have hv0 : 0 ≤ v := by have : 0 < x + M := by linarith
                         positivity
  have hv1 : v ≤ 2 * M * 2 ^ n := mul_le_mul_of_nonneg_right (by linarith) h2.le
  set i := ⌊v + 1 / 2⌋₊ with hi
  have h3 := Nat.floor_le (by linarith : 0 ≤ v + 1 / 2)
  have h4 := Nat.lt_floor_add_one (v + 1 / 2)
  rw [← hi] at h3 h4
  refine ⟨i, ?_, ?_⟩
  · have h5 : (i : ℝ) < ((2 * M * 2 ^ n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h5
  · have hre : (gz M n i).re = -M + i * (1 / 2 : ℝ) ^ n := by simp [gz, zp]
    have h6 : x - (gz M n i).re = (v - i) * (1 / 2 : ℝ) ^ n := by
      rw [hre, hv, sub_mul, mul_assoc, mul_comm (2 ^ n : ℝ), e]; ring
    rw [h6, abs_mul, abs_of_pos hy, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hy.le
    rw [abs_le]; constructor <;> linarith

theorem tendsto_zp {x : ℝ} {u : ℕ → ℝ} (hu : ∀ n, |x - u n| ≤ (1 / 2 : ℝ) ^ n / 2) :
    Tendsto (fun n => zp (u n) ((1 / 2 : ℝ) ^ n)) atTop (𝓝[QuantumZipper.H] (x : ℂ)) := by
  have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => show (0:ℝ) < (1 / 2) ^ n by positivity⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h00 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by simpa using h0.const_mul 2
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h00
  have h1 := Complex.norm_le_abs_re_add_abs_im (zp (u n) ((1 / 2 : ℝ) ^ n) - x)
  have e1 : (zp (u n) ((1 / 2 : ℝ) ^ n) - x).re = u n - x := by simp [zp]
  have e2 : (zp (u n) ((1 / 2 : ℝ) ^ n) - x).im = (1 / 2 : ℝ) ^ n := by simp [zp]
  have hy : (0 : ℝ) < (1 / 2) ^ n := by positivity
  rw [e1, e2, abs_sub_comm, abs_of_pos hy] at h1
  linarith [hu n]

/-- **At infinitely many scales the boundary value is close to a grid value.** -/
theorem near_io (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 ≤ T) {x : ℝ} {p : ℂ} (hx : |x| < M)
    (hp : 1 / (M : ℝ) < p.im) (hlim : Tendsto (fwdMapInv W T) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 p)) :
    ∃ᶠ n in atTop, ∃ i < gN M n, |x - (gz M n i).re| ≤ (1 / 2 : ℝ) ^ n / 2 ∧
      ‖p - fwdMapInv W T (gz M n i)‖ ≤ cX * (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n * dV T M W (gz M n i)) := by
  set φ := fwdMapInv W T with hφ
  have hd : DifferentiableOn ℂ φ QuantumZipper.H := differentiableOn_fwdMapInv hW hW0 hT
  have hi : InjOn φ QuantumZipper.H := injOn_fwdMapInv_H hW hW0 hT
  have hk := one_le_kK
  choose i hiN hix using exists_gz hx
  set z : ℕ → ℂ := fun n => zp x ((1 / 2 : ℝ) ^ n) with hz
  have hzH : ∀ n, z n ∈ QuantumZipper.H := fun n => show (0:ℝ) < (1 / 2) ^ n by positivity
  have hzim : ∀ n, (z n).im = (1 / 2 : ℝ) ^ n := fun n => rfl
  have hzl := hlim.comp (tendsto_zp (x := x) (u := fun _ => x) fun n => by rw [sub_self, abs_zero]; positivity)
  have hgl := hlim.comp (tendsto_zp (x := x) (u := fun n => (gz M n (i n)).re) hix)
  have hge : ∀ n, zp ((gz M n (i n)).re) ((1 / 2 : ℝ) ^ n) = gz M n (i n) := fun n =>
    Complex.ext rfl (gz_facts M n (i n) (hiN n)).2.1.symm
  simp only [Function.comp_def, hge] at hgl
  have hstep : ∀ n, ‖p - φ (z n)‖ ≤ ‖p - φ (z (n + 1))‖ + kK * ((1 / 2 : ℝ) ^ n * ‖deriv φ (z n)‖) := fun n => by
    have h1 : dist (z (n + 1)) (z n) ≤ (z n).im / 2 := by
      have e : z (n + 1) - z n = ((-((1 / 2 : ℝ) ^ n / 2) : ℝ) : ℂ) * Complex.I := by
        refine Complex.ext ?_ ?_
        · rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]; exact sub_self x
        · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one, Complex.sub_im, hzim, hzim, pow_succ]; ring
      rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity), hzim]
    have h2 := (half_dist hd hi (hzH n) h1).2
    rw [hzim] at h2
    calc ‖p - φ (z n)‖ = ‖(p - φ (z (n + 1))) + (φ (z (n + 1)) - φ (z n))‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hz0 : Tendsto (fun n => ‖p - φ (z n)‖) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := p)).sub hzl).norm
    rwa [sub_self, norm_zero] at this
  have hio := io_control (e := fun n => ‖p - φ (z n)‖) (s := fun n => (1 / 2 : ℝ) ^ n * ‖deriv φ (z n)‖) (K := kK)
    (by linarith) (fun n => by positivity) hz0 hstep
  have hev : ∀ᶠ n in atTop, 1 / (M : ℝ) ≤ (φ (gz M n (i n))).im :=
    ((Complex.continuous_im.tendsto p).comp hgl).eventually_const_le hp
  refine (hio.and_eventually hev).mono fun n hn => ⟨i n, hiN n, hix n, ?_⟩
  obtain ⟨h1, h2⟩ := hn
  have h3 : dist (gz M n (i n)) (z n) ≤ (z n).im / 2 := by
    have e : gz M n (i n) - z n = (((gz M n (i n)).re - x : ℝ) : ℂ) := by
      refine Complex.ext (by simp [hz, zp]) ?_
      rw [Complex.sub_im, (gz_facts M n (i n) (hiN n)).2.1, hzim]; simp
    rw [dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, hzim]; exact hix n
  obtain ⟨h4, h5⟩ := half_dist hd hi (hzH n) h3
  rw [hzim] at h5
  have h6 : dV T M W (gz M n (i n)) = ‖deriv φ (gz M n (i n))‖ := by unfold dV; exact ite_eq_left h2
  rw [h6]
  have hy : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have h7 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  set y : ℝ := (1 / 2 : ℝ) ^ n
  set D := ‖deriv φ (gz M n (i n))‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have h8 : y * ‖deriv φ (z n)‖ ≤ kK * (y * D) := by
    calc _ ≤ y * (kK * D) := by gcongr
      _ = _ := by ring
  have h9 : (y * D) ≤ ((n : ℝ) + 1) ^ 2 * (y * D) := le_mul_of_one_le_left (by positivity) h7
  calc ‖p - φ (gz M n (i n))‖ = ‖(p - φ (z n)) - (φ (gz M n (i n)) - φ (z n))‖ := by congr 1; ring
    _ ≤ ‖p - φ (z n)‖ + ‖φ (gz M n (i n)) - φ (z n)‖ := norm_sub_le _ _
    _ ≤ 2 * kK * (((n : ℝ) + 1) ^ 2 * (y * ‖deriv φ (z n)‖)) + kK * (y * ‖deriv φ (z n)‖) := add_le_add h1 h5
    _ ≤ 2 * kK * (((n : ℝ) + 1) ^ 2 * (kK * (y * D))) + kK * (kK * (((n : ℝ) + 1) ^ 2 * (y * D))) := by
        have k0 : (0:ℝ) ≤ kK := by linarith
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (h8.trans (mul_le_mul_of_nonneg_left h9 k0)) k0)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (by positivity)) (by positivity)
    _ = cX * (((n : ℝ) + 1) ^ 2 * y * D) := by rw [cX]; ring

/-- The index of the intervals. -/
abbrev GI (M : ℕ) := Σ n : ℕ, Fin (gN M n)

/-- The ends of the intervals. -/
def gL (M : ℕ) (p : GI M) : ℝ := (gz M p.1 p.2).re - (1 / 2 : ℝ) ^ p.1 / 2
def gR (M : ℕ) (p : GI M) : ℝ := (gz M p.1 p.2).re + (1 / 2 : ℝ) ^ p.1 / 2

theorem gRL_sub (p : GI M) : gR M p - gL M p = (1 / 2 : ℝ) ^ p.1 := by unfold gL gR; ring

/-- **The covering property.** -/
theorem cov_dim (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 ≤ T) {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ} {A : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ x ∈ A, |x| < M ∧ 1 / (M : ℝ) < (f x).im ∧ Tendsto (fwdMapInv W T) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (f x)))
    (hsum : ∑' p : GI M, {p : GI M | gR M p - gL M p ≤ δ ∧ (A ∩ Icc (gL M p) (gR M p)).Nonempty}.indicator
      (fun p => ENNReal.ofReal (gw M a T W p.1 p.2)) p ≠ ∞) : dimH (f '' A) ≤ ENNReal.ofReal a := by
  refine dimH_le_io ha (K := cX) (by unfold cX; positivity) _ (fun p : GI M => fwdMapInv W T (gz M p.1 p.2))
    (d := fun p : GI M => ((p.1 : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ p.1 * dV T M W (gz M p.1 p.2))
    (fun p => mul_nonneg (by positivity) (dV_nonneg _ _ _ _)) hsum ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hA x hx
  have hev : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n ≤ δ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).eventually_le_const hδ
  have h4 := (near_io hW hW0 hT h1 h2 h3).and_eventually hev
  intro hfin
  have h5 := (hfin.image Sigma.fst).bddAbove
  obtain ⟨N, hN⟩ := h5
  obtain ⟨n, hn, ⟨i, hi, hix, hc⟩, hnδ⟩ := (frequently_atTop.1 h4) (N + 1)
  have hmem := hN ⟨(⟨n, ⟨i, hi⟩⟩ : GI M), ⟨⟨by rw [gRL_sub]; exact hnδ, x, hx, ?_⟩, hc⟩, rfl⟩
  · simp only at hmem; omega
  · obtain ⟨k1, k2⟩ := abs_le.1 hix
    constructor
    · simp only [gL]; linarith
    · simp only [gR]; linarith

/-- The two forms of the sum. -/
theorem sum_eq (M : ℕ) (a α : ℝ) : ∑' p : GI M, ENNReal.ofReal (gw M a T W p.1 p.2) * ENNReal.ofReal ((gR M p - gL M p) ^ α) =
    ∑' n : ℕ, ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ α) * ∑ i ∈ Finset.range (gN M n), ENNReal.ofReal (gw M a T W n i) := by
  rw [ENNReal.tsum_sigma' (fun p : GI M => ENNReal.ofReal (gw M a T W p.1 p.2) * ENNReal.ofReal ((gR M p - gL M p) ^ α))]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ α) *
    ENNReal.ofReal (gw M a T W n i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gRL_sub, mul_comm]

end IGBlueprint.Lib.ExtMillerWu
