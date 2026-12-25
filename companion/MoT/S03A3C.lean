import MoT.S03A3B

/-!
# A3, part C: the deterministic bound

`sc k = 16⁻ᵏ`. If `sc k ² ∫ |T_k|⁸ ≤ B` for all `k`, where `T_k` is the field smoothed at scale `sc k`,
then `T` satisfies the uniform test estimate (`unif_of_moments`). The proof is a telescoping sum over the
scales below `r`; in each step the smoothness of the test gains the factor `sc k / r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace IGBlueprint
open Metric (closedBall mem_closedBall ball infDist)

namespace MoT.S03A3

variable {U : Window}

def bk (k : ℕ) : ℝ := (1 / 2) ^ k
def sc (k : ℕ) : ℝ := bk k ^ 4

theorem bk_pos (k : ℕ) : 0 < bk k := by unfold bk; positivity
theorem sc_pos (k : ℕ) : 0 < sc k := pow_pos (bk_pos k) 4
theorem bk_succ (k : ℕ) : bk (k + 1) = bk k / 2 := by unfold bk; rw [pow_succ]; ring
theorem sc_succ (k : ℕ) : sc (k + 1) = sc k / 16 := by unfold sc; rw [bk_succ]; ring
theorem sc_le (j : ℕ) {k : ℕ} (h : j ≤ k) : sc k ≤ sc j :=
  pow_le_pow_left₀ (bk_pos k).le (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) 4

theorem abs_le_young {x l : ℝ} (hl : 0 < l) : |x| ≤ l + x ^ 8 / l ^ 7 := by
  have h8 : x ^ 8 = |x| ^ 8 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rcases le_total |x| l with h | h
  · have : 0 ≤ x ^ 8 / l ^ 7 := by positivity
    linarith
  · have h1 : |x| ≤ x ^ 8 / l ^ 7 := by
      rw [le_div_iff₀ (by positivity), h8, pow_succ' |x| 7]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le h 7) (abs_nonneg x)
    linarith

/-- Hölder's inequality on the disk `B̄(z, 2r)`, `r = a⁴`, in additive form. -/
theorem holder (hU : Bornology.IsBounded (points U)) (T : Fld U) {B : ℝ} {k : ℕ}
    (hB : sc k ^ 2 * ∫ y, T (sm hU (sc_pos k) y) ^ 8 ≤ B) {z : ℂ} {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {φ : ℂ → ℝ} (h0 : ∀ y, 2 * a ^ 4 < ‖y - z‖ → φ y = 0) (h1 : ∀ y, |φ y| ≤ M) :
    |∫ y, φ y * T (sm hU (sc_pos k) y)| ≤ M * (4 * Real.pi + B) * a ^ 7 / bk k := by
  set X : ℂ → ℝ := fun y => T (sm hU (sc_pos k) y) with hX
  have hXc : Continuous X := X_cont hU T (sc_pos k)
  have hb := bk_pos k
  set l : ℝ := 1 / (a * bk k) with hl
  have hl0 : 0 < l := by positivity
  have hXs : HasCompactSupport X := HasCompactSupport.intro (KU hU (sc_pos k)).isCompact fun y hy => by
    have h2 : cut U (sc k) y = 0 := by
      by_contra h
      refine hy (?_ : sc k ≤ infDist y (points U)ᶜ)
      linarith [cut_ne (sc_pos k) h, sc_pos k]
    have h3 : sm hU (sc_pos k) y = 0 := TestFunction.ext fun x => by
      rw [sm_apply, h2, zero_mul]; rfl
    rw [hX]
    change T (sm hU (sc_pos k) y) = 0
    rw [h3, map_zero]
  have iX : Integrable fun y => X y ^ 8 :=
    (hXc.pow 8).integrable_of_hasCompactSupport (hXs.mono fun y hy h => hy (by simp [h]))
  have iB : Integrable ((closedBall z (2 * a ^ 4)).indicator fun _ : ℂ => l) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (measure_closedBall_lt_top.ne))
  have h2 : ∀ y, ‖φ y * X y‖ ≤ M * ((closedBall z (2 * a ^ 4)).indicator (fun _ => l) y + X y ^ 8 / l ^ 7) := by
    intro y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hy : y ∈ closedBall z (2 * a ^ 4)
    · rw [indicator_of_mem hy]
      exact mul_le_mul (h1 y) (abs_le_young hl0) (abs_nonneg _) hM
    · rw [h0 y (by simpa [mem_closedBall, dist_eq_norm] using hy), abs_zero, zero_mul,
        indicator_of_notMem hy]
      positivity
  have hvol : (volume : Measure ℂ).real (closedBall z (2 * a ^ 4)) = 4 * Real.pi * a ^ 8 := by
    rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((iB.add (iX.div_const _)).const_mul M)
    (Eventually.of_forall h2)).trans ?_
  have e : ∫ y, M * ((closedBall z (2 * a ^ 4)).indicator (fun _ => l) y + X y ^ 8 / l ^ 7) =
      M * (4 * Real.pi * a ^ 8 * l + (∫ y, X y ^ 8) / l ^ 7) := by
    rw [integral_const_mul, integral_add iB (iX.div_const _),
      integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, hvol, smul_eq_mul,
      integral_div]
  refine e.le.trans ?_
  have h3 : (∫ y, X y ^ 8) / l ^ 7 ≤ B * a ^ 7 / bk k := by
    have h4 : (∫ y, X y ^ 8) / l ^ 7 = (sc k ^ 2 * ∫ y, X y ^ 8) * a ^ 7 / bk k := by
      rw [hl]; unfold sc; field_simp
    rw [h4]
    gcongr
  have h5 : 4 * Real.pi * a ^ 8 * l = 4 * Real.pi * a ^ 7 / bk k := by rw [hl]; field_simp
  rw [h5]
  calc M * (4 * Real.pi * a ^ 7 / bk k + (∫ y, X y ^ 8) / l ^ 7)
      ≤ M * (4 * Real.pi * a ^ 7 / bk k + B * a ^ 7 / bk k) := by gcongr
    _ = _ := by ring

/-- The first scale below `r / 8`. -/
theorem exists_scale {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ∃ J, sc J ≤ r / 8 ∧ r ≤ max 128 R * sc J := by
  have hex : ∃ J, sc J ≤ r / 8 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < r / 8) (by norm_num : (1 / 16 : ℝ) < 1)
    refine ⟨n, le_of_eq_of_le ?_ hn.le⟩
    unfold sc bk
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]
    simpa [sc, bk] using Or.inr hR
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have h1 : r / 8 < sc m := not_le.1 (Nat.find_min hex (by omega))
    rw [hm, Nat.succ_eq_add_one, sc_succ]
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (128 : ℝ) R) (by linarith [sc_pos m] : 0 ≤ sc m / 16)
    linarith

/-- **The deterministic bound.** -/
theorem unif_of_moments (hU : Bornology.IsBounded (points U)) (T : Fld U) {B : ℝ}
    (hB : ∀ k, sc k ^ 2 * ∫ y, T (sm hU (sc_pos k) y) ^ 8 ≤ B) : UnifTest U T := by
  have hB0 : 0 ≤ B := le_trans (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => by positivity)) (hB 0)
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  set c : ℝ := max 128 (2 * R) with hc
  have hc1 : 1 ≤ c := le_trans (by norm_num) (le_max_left _ _)
  set D : ℝ := 4 * Real.pi + B with hD
  have hD0 : 0 < D := by positivity
  refine ⟨(c + 4) * D, by positivity, fun ψ z r A hr hb hψ => ?_⟩
  have hA := hψ.nonneg
  have hψc : Continuous ψ := ψ.continuous
  have hrR : r ≤ 2 * R := by
    have h1 : ‖z‖ ≤ R := by simpa using hR (hb (Metric.mem_ball_self (by linarith)))
    have h2 : ‖z + r‖ ≤ R := by
      have : z + r ∈ ball z (2 * r) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr]; linarith
      simpa using hR (hb this)
    have h3 := norm_sub_le (z + r) z
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h3
    linarith
  obtain ⟨J, hJ1, hJ2⟩ := exists_scale hr hrR
  set a : ℝ := √√r with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (Real.sqrt_pos.2 hr)
  have ha4 : a ^ 4 = r := by
    rw [ha, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hr.le]
  have ha6 : r ^ (3 / 2 : ℝ) = a ^ 6 := by
    rw [← ha4, ← Real.rpow_natCast a 4, ← Real.rpow_mul ha0.le, ← Real.rpow_natCast a 6]; norm_num
  have hbJ := bk_pos J
  have hbJa : bk J ≤ a := le_of_pow_le_pow_left₀ four_ne_zero ha0.le (by
    rw [ha4]; change sc J ≤ r; linarith)
  have hab : a ≤ c * bk J := le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (by
    rw [ha4, mul_pow]
    refine hJ2.trans (mul_le_mul_of_nonneg_right ?_ (sc_pos J).le)
    exact le_self_pow₀ hc1 four_ne_zero)
  -- the numbers `b k = ∫ ψ T_k`
  set b : ℕ → ℝ := fun k => ∫ y, ψ y * T (sm hU (sc_pos k) y) with hbdef
  have hsup : ∀ y, 2 * a ^ 4 < ‖y - z‖ → ψ y = 0 := fun y hy => hψ.supp y (by rw [ha4] at hy; linarith)
  have hbJ' : |b J| ≤ c * D * A * a ^ 6 := by
    refine (holder hU T (hB J) ha0 hA hsup hψ.bdd).trans ?_
    rw [div_le_iff₀ hbJ]
    calc A * (4 * Real.pi + B) * a ^ 7 = A * D * a ^ 6 * a := by ring
      _ ≤ A * D * a ^ 6 * (c * bk J) := by gcongr
      _ = _ := by ring
  have hdiff : ∀ {s : ℝ} (_ : 0 < s), s ≤ r / 8 → ∀ k,
      |∫ y, (ψ y - cv ψ s y) * T (sm hU (sc_pos k) y)| ≤ A * s / r * D * a ^ 7 / bk k := by
    intro s hs hsr k
    refine holder hU T (hB k) (z := z) (φ := fun y => ψ y - cv ψ s y) ha0 (by positivity)
      (fun y hy => ?_) fun y => cv_sub_le hψ hr hψc hs y
    rw [hsup y hy, cv_supp hψ hs, sub_zero]
    rw [ha4] at hy; linarith
  have hstep : ∀ k, J ≤ k → |b (k + 1) - b k| ≤ 3 * A * D * a ^ 3 * bk k ^ 3 := by
    intro k hk
    have h1 := (sc_le J hk).trans hJ1
    have h2 := (sc_le J (hk.trans (Nat.le_succ k))).trans hJ1
    have hbk := bk_pos k
    change |(∫ y, ψ y * T (sm hU (sc_pos (k + 1)) y)) - ∫ y, ψ y * T (sm hU (sc_pos k) y)| ≤ _
    rw [step hU T hr hb hψ hψc (sc_pos k) (sc_pos (k + 1)) h1 h2]
    refine (abs_sub _ _).trans ((add_le_add (hdiff (sc_pos k) h1 (k + 1))
      (hdiff (sc_pos (k + 1)) h2 k)).trans ?_)
    have e : A * sc k / r * D * a ^ 7 / bk (k + 1) + A * sc (k + 1) / r * D * a ^ 7 / bk k =
        (2 + 1 / 16) * (A * D * a ^ 3 * bk k ^ 3) := by
      rw [← ha4, sc_succ, bk_succ]; unfold sc; field_simp
    rw [e]
    have : 0 ≤ A * D * a ^ 3 * bk k ^ 3 := by positivity
    linarith
  have htel : ∀ n, |b (J + n) - b J| ≤ 4 * A * D * a ^ 3 * (bk J ^ 3 - bk (J + n) ^ 3) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hstep (J + n) (Nat.le_add_right _ _)
      have h2 := abs_sub_le (b (J + n + 1)) (b (J + n)) (b J)
      have hbk := bk_pos (J + n)
      have h3 : 0 ≤ A * D * a ^ 3 * bk (J + n) ^ 3 := by positivity
      rw [← add_assoc, bk_succ]
      have e : 4 * A * D * a ^ 3 * (bk J ^ 3 - (bk (J + n) / 2) ^ 3) =
          4 * A * D * a ^ 3 * (bk J ^ 3 - bk (J + n) ^ 3) + 7 / 2 * (A * D * a ^ 3 * bk (J + n) ^ 3) := by
        ring
      rw [e]
      linarith
  have hall : ∀ n, |b (J + n)| ≤ (c + 4) * D * A * a ^ 6 := by
    intro n
    have h1 := htel n
    have h2 : |b (J + n)| ≤ |b (J + n) - b J| + |b J| := by
      simpa using abs_add_le (b (J + n) - b J) (b J)
    have h3 : 4 * A * D * a ^ 3 * (bk J ^ 3 - bk (J + n) ^ 3) ≤ 4 * A * D * a ^ 3 * a ^ 3 := by
      have h4 : bk J ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hbJ.le hbJa 3
      have h5 : 0 < bk (J + n) ^ 3 := pow_pos (bk_pos _) 3
      gcongr
      linarith
    have e : (c + 4) * D * A * a ^ 6 = c * D * A * a ^ 6 + 4 * A * D * a ^ 3 * a ^ 3 := by ring
    rw [e]
    linarith
  rw [ha6]
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨s₀, hs₀, hlim⟩ := sm_lim hU T ψ hη
  obtain ⟨m, hm1, -⟩ := exists_scale (r := 8 * s₀) (by positivity) le_rfl
  have h1 := hlim (sc (J + m)) (sc_pos _) ((sc_le m (Nat.le_add_left _ _)).trans (by linarith))
  have h2 := hall m
  have h3 : |T ψ| ≤ |b (J + m) - T ψ| + |b (J + m)| := by
    have := abs_sub (b (J + m)) (b (J + m) - T ψ)
    rw [sub_sub_cancel] at this
    linarith
  exact h3.trans (by linarith)

end MoT.S03A3
