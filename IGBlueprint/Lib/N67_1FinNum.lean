import IGBlueprint.Lib.N67_1FinLft
import IGBlueprint.Lib.N67_1FinDefs
import IGBlueprint.Lib.N65_2FinRea
import IGBlueprint.Lib.N65_2FinNat
import IGBlueprint.Lib.N43_3FinField
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N25_2Pin

/-!
# Node 67.1: the lap, the shore, the angles

`cover_real`: the points of the cover over real points. `shore_of`: the shore is read off the lap modulo one. `field_rel`: the fields of the two walks, with their angles,
are related by the exchange up to `2πn`, where `n` is given by the turns. `gap_of`: if the turn step holds at one common landing, the translation between the two covers is
`gap u (s.select 0 1)`. `turn_of`: then the turn step holds in numbers at all common real points. `stop_of`: the two sides are equal except in the stop interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (wc ex)
open IGBlueprint.Lib.N57_2Fin (wp wc_wp wp_wc wp_ne wp_inj wp_cont wp_zero)
open IGBlueprint.Lib.N65_4Fin (turnAngle)

variable {u : ℂ} {x : Sph} {y η : ℝ}

theorem cover_half (hu : u ∈ H) (hx : x ∈ half) : coverOut u x ∈ half := by
  obtain ⟨v, hv, rfl⟩ := hx
  have h2 : 0 < v.im := hv
  exact ⟨_, N59_2Fin.cv_mem hu h2, (N59_2Fin.pt_cv hu (N59_2Fin.ne_zero_of_im h2) (N59_2Fin.ne_one_of_norm (N59_2Fin.norm_ec_lt h2))).symm⟩

/-- **The points of the cover over real points** are real. -/
theorem cover_real (hu : u ∈ H) (hx : x ∈ closure half) (h0 : x ≠ pt 0) (h : coverOut u x = realPt y) : ∃ η : ℝ, x = wp η := by
  have hn : x ∉ half := fun h1 => N59_1Fin.real_not_half y (h ▸ cover_half hu h1)
  have h1 := N57_2Fin.real_of hx hn h0
  refine ⟨(wc x).re, ?_⟩
  rw [show (((wc x).re : ℝ) : ℂ) = wc x from Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h1]), wp_wc h0]

theorem zz_zero (hu : u ∈ H) : 2 * π - 2 * u.arg ∈ Ioo 0 (2 * π) ∧ N65_2Fin.zz u (2 * π - 2 * u.arg) = 0 := by
  have him : 0 < u.im := hu
  have h0 : 0 < u.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun e => him.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  have h1 : u.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have hn : 0 < Complex.normSq u := Complex.normSq_pos.2 (h_ne hu)
  have hs : Real.sin u.arg ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hu' : (‖u‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 (h_ne hu)
  unfold N65_2Fin.zz N59_2Fin.kap
  rw [show (2 * π - 2 * u.arg - π) / 2 = π / 2 - u.arg by ring, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div, Complex.neg_re, Complex.inv_re]
  have e1 : u.re = ‖u‖ * Real.cos u.arg := (Complex.norm_mul_cos_arg u).symm
  have e2 : u.im = ‖u‖ * Real.sin u.arg := (Complex.norm_mul_sin_arg u).symm
  have : u.im * (Real.cos u.arg / Real.sin u.arg) = u.re := by rw [e1, e2]; field_simp
  field_simp at this ⊢
  linarith

/-- **The shore is read off the lap modulo one.** -/
theorem shore_of (hu : u ∈ H) (h : coverOut u (wp η) = realPt y) : ∃ n : ℤ, η - 2 * π * n ∈ Ioo 0 (2 * π) ∧
    (y < 0 → η - 2 * π * n < 2 * π - 2 * u.arg) ∧ (0 < y → 2 * π - 2 * u.arg < η - 2 * π * n) ∧ (y = 0 → η - 2 * π * n = 2 * π - 2 * u.arg) := by
  have hp : 0 < 2 * π := by positivity
  set n : ℤ := ⌊η / (2 * π)⌋ with hn
  have h1 := Int.floor_le (η / (2 * π))
  have h2 := Int.lt_floor_add_one (η / (2 * π))
  rw [← hn] at h1 h2
  rw [le_div_iff₀ hp] at h1; rw [div_lt_iff₀ hp] at h2
  have he : ex (wp η) = ex (wp ((η - 2 * π * n : ℝ) : ℂ)) := by
    show Complex.exp (Complex.I * wc _) = Complex.exp (Complex.I * wc _)
    rw [wc_wp, wc_wp]
    have : Complex.I * (η : ℂ) = Complex.I * ((η - 2 * π * n : ℝ) : ℂ) + (n : ℂ) * (2 * π * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h3 := (N59_2Fin.coverOut_eq_iff hu (wp_ne _) (wp_ne _)).2 he
  rw [h] at h3
  have hpos : 0 < η - 2 * π * n := by
    refine lt_of_le_of_ne (by linarith) fun e => ?_
    rw [← e, Complex.ofReal_zero, wp_zero, show pole = wp 0 from wp_zero.symm, N59_2Fin.coverOut_of_eq hu (wp_ne _)
      (by show Complex.exp (Complex.I * wc _) = 1; rw [wc_wp, mul_zero, Complex.exp_zero])] at h3
    exact OnePoint.coe_ne_infty _ h3
  have hI : η - 2 * π * n ∈ Ioo 0 (2 * π) := ⟨hpos, by linarith⟩
  rw [N65_2Fin.real_turn hu hI] at h3
  have h4 : y = N65_2Fin.zz u (η - 2 * π * n) := N7_3Fin.realPt_inj h3
  obtain ⟨h5, h6⟩ := zz_zero hu
  have hm := N65_2Fin.zz_mono hu
  refine ⟨n, hI, fun hy => ?_, fun hy => ?_, fun hy => ?_⟩
  · rw [h4, ← h6] at hy; exact (hm.lt_iff_lt hI h5).1 hy
  · rw [h4, ← h6] at hy; exact (hm.lt_iff_lt h5 hI).1 hy
  · rw [h4, ← h6] at hy; exact hm.injOn hI h5 hy

/-! ### The fields -/

theorem centered_eq (k : ℝ) (g : HField) : centeredOut k g = exchangeField k (-g) := by
  unfold centeredOut exchangeField
  congr 1; funext z; unfold period; ring

theorem exch_signed (K : ℝ) (g : HField) : centeredOut (dual K) g = exchangeField (dual K) (centeredOut (dual K) (exchangeSigned K g)) := by
  rw [centered_eq, centered_eq]
  unfold exchangeSigned
  rw [neg_neg, N43_3Fin.exch_exch]

/-- **The two fields with their angles.** `n` is the number of turns between the two angles. -/
theorem field_rel (K : ℝ) (g : HField) {φ φ' : ℝ} (hy : y ≠ 0) (n : ℤ) (e : φ - φ' = (if 0 < y then π else -π) + 2 * π * n) :
    shift (centeredOut (dual K) g) (φ * chi (dual K)) = shift (coordField hWin (fun ζ => -ζ⁻¹) (fun ζ => -2 * Complex.arg (y * ζ)) (chi (dual K))
      (shift (centeredOut (dual K) (exchangeSigned K g)) (φ' * chi (dual K)))) (2 * π * n * chi (dual K)) := by
  set χ := chi (dual K)
  set E := centeredOut (dual K) (exchangeSigned K g)
  have ha : EqOn (fun ζ : ℂ => -χ * (-2 * Complex.arg (y * ζ))) (fun ζ => (2 * χ * ζ.arg - period (dual K) / 2) - (if 0 < y then -π else π) * χ) (points hWin) := by
    intro ζ hζ
    have hz : ζ ∈ H := hζ
    show -χ * (-2 * Complex.arg (y * ζ)) = (2 * χ * ζ.arg - (2 * π * χ) / 2) - (if 0 < y then -π else π) * χ
    split_ifs with h
    · rw [Complex.arg_real_mul ζ h]; ring
    · have h1 : 0 < -y := neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hy)
      have h2 : (y : ℂ) * ζ = ((-y : ℝ) : ℂ) * -ζ := by push_cast; ring
      rw [h2, Complex.arg_real_mul _ h1, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (show 0 < ζ.im from hz)]; ring
  have hc : ContinuousOn (fun ζ : ℂ => 2 * χ * ζ.arg - period (dual K) / 2) (points hWin) := fun ζ hζ =>
    ((continuousAt_const.mul (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (show 0 < ζ.im from hζ).ne')))).sub continuousAt_const).continuousWithinAt
  have h1 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := fun ζ => -ζ⁻¹) inv_diff inv_inj inv_up hc (φ' * χ) ((if 0 < y then -π else π) * χ) ha E
  have h2 : coordField hWin (fun ζ => -ζ⁻¹) (fun ζ => -2 * Complex.arg (y * ζ)) χ (shift E (φ' * χ)) =
      shift (centeredOut (dual K) g) (φ' * χ - (if 0 < y then -π else π) * χ) := h1.trans (by rw [exch_signed K g]; rfl)
  rw [h2, N25_2Pin.shift_shift]
  congr 1
  have : φ = φ' + (if 0 < y then π else -π) + 2 * π * n := by linarith
  rw [this]
  split_ifs <;> ring

/-! ### The numbers -/

/-- The number of turns between the two angles. `z` is `0` for `y < 0` and `1` for `0 < y`, `i` is `0` for the left colour and `1` for the right colour. -/
def turns (s σ τ : Side) (m m' : ℕ) (y : ℝ) : ℤ :=
  σ.select (-(m : ℤ)) m - τ.select (-(m' : ℤ)) m' + (if 0 < y then 0 else 1) - s.select 0 1

theorem turns_angle (s σ τ : Side) (m m' : ℕ) (y : ℝ) :
    turnAngle s σ m - turnAngle s.opp τ m' = (if 0 < y then π else -π) + 2 * π * (turns s σ τ m m' y : ℤ) := by
  unfold turnAngle turns Side.θ
  cases s <;> cases σ <;> cases τ <;> split_ifs <;> simp [Side.sign, Side.opp, Side.select] <;> ring

/-- The two laps in logarithmic coordinates. -/
structure Laps (u : ℂ) (s σ τ : Side) (m m' : ℕ) (η y : ℝ) (k : ℤ) : Prop where
  one : σ.sign * (η / (2 * π)) ∈ Ioo (-(m + 1 : ℝ)) (-m)
  two : τ.sign * ((η + gap u k) / (2 * π)) ∈ Ioo (-(m' + 1 : ℝ)) (-m')
  shore : ∃ n : ℤ, η - 2 * π * n ∈ Ioo 0 (2 * π) ∧ (y < 0 → η - 2 * π * n < 2 * π - 2 * u.arg) ∧ (0 < y → 2 * π - 2 * u.arg < η - 2 * π * n)
  ne : y ≠ 0

variable {s σ τ : Side} {m m' : ℕ} {k : ℤ}

/-- The laps in integers: `2 (turns) = (τ.sign - σ.sign) + 2 (k - k(s))`. -/
theorem Laps.key (hu : u ∈ H) (h : Laps u s σ τ m m' η y k) :
    2 * turns s σ τ m m' y = (τ.select (-1) 1 - σ.select (-1) 1 : ℤ) + 2 * (k - s.select 0 1) := by
  have hp : 0 < 2 * π := by positivity
  have him : 0 < u.im := hu
  have h0 : 0 < u.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun e => him.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  have h1 : u.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
  obtain ⟨n, h2, h3, h4⟩ := h.shore
  have hpi := Real.pi_pos
  -- everything in units of a turn
  set l := η / (2 * π) with hl
  set β := 1 - u.arg / π with hβ
  have hη : η = 2 * π * l := by rw [hl]; field_simp
  have hu' : 2 * π - 2 * u.arg = 2 * π * β := by rw [hβ]; field_simp
  have hg : (η + gap u k) / (2 * π) = l - β + k := by unfold gap; rw [hl, hβ]; field_simp; ring
  have e2 := h.two
  rw [hg] at e2
  have e1 := h.one
  rw [hu', hη, show 2 * π * l - 2 * π * n = 2 * π * (l - n) by ring] at h3 h4
  rw [hη, show 2 * π * l - 2 * π * n = 2 * π * (l - n) by ring] at h2
  have f1 : 0 < l - n := by have := h2.1; exact (mul_pos_iff_of_pos_left hp).1 this
  have f2 : l - n < 1 := by have := h2.2; exact lt_of_mul_lt_mul_left (this.trans_eq (mul_one _).symm) hp.le
  have β0 : 0 < β := by rw [hβ]; have := (div_lt_one hpi).2 h1; linarith
  have β1 : β < 1 := by rw [hβ]; have := div_pos h0 hpi; linarith
  have floor : ∀ (σ : Side) (m : ℕ) (x : ℝ) (N : ℤ), σ.sign * x ∈ Ioo (-(m + 1 : ℝ)) (-m) → 0 < x - N → x - N < 1 →
      2 * σ.select (-(m : ℤ)) m = -2 * N - 1 - σ.select (-1) 1 := by
    intro σ m x N g1 g2 g3
    cases σ
    · have a1 : (-1 : ℝ) * x ∈ Ioo (-(m + 1 : ℝ)) (-m) := g1
      have a2 : (N : ℝ) < m + 1 := by linarith [a1.1]
      have a3 : (m : ℝ) < N + 1 := by linarith [a1.2]
      have a2' : N < m + 1 := by exact_mod_cast a2
      have a3' : (m : ℤ) < N + 1 := by exact_mod_cast a3
      show 2 * (-(m : ℤ)) = -2 * N - 1 - (-1); omega
    · have a1 : (1 : ℝ) * x ∈ Ioo (-(m + 1 : ℝ)) (-m) := g1
      have a2 : (N : ℝ) < -m := by linarith [a1.2]
      have a3 : (-(m + 1) : ℝ) < N + 1 := by linarith [a1.1]
      have a2' : N < -m := by exact_mod_cast a2
      have a3' : (-(m + 1) : ℤ) < N + 1 := by exact_mod_cast a3
      show 2 * (m : ℤ) = -2 * N - 1 - 1; omega
  have E1 := floor σ m l n e1 f1 f2
  unfold turns
  rcases h.ne.lt_or_gt with hy | hy
  · have g1 := lt_of_mul_lt_mul_left (h3 hy) hp.le
    have E2 := floor τ m' (l - β + k) (n + k - 1) e2 (by push_cast; linarith) (by push_cast; linarith)
    rw [ite_eq_right hy.not_gt]
    omega
  · have g1 := lt_of_mul_lt_mul_left (h4 hy) hp.le
    have E2 := floor τ m' (l - β + k) (n + k) e2 (by push_cast; linarith) (by push_cast; linarith)
    rw [ite_eq_left hy]
    omega

theorem select_sign (σ : Side) : ((σ.select (-1) 1 : ℤ) : ℝ) = σ.sign := by cases σ <;> simp [Side.select, Side.sign]

/-- **The translation between the covers** is determined by one common landing. -/
theorem Laps.gap_of (hu : u ∈ H) (h : Laps u s σ τ m m' η y k) (ht : (2 * (turns s σ τ m m' y : ℤ) : ℝ) = τ.sign - σ.sign) : k = s.select 0 1 := by
  have h1 := h.key hu
  rw [← select_sign, ← select_sign] at ht
  have h2 : 2 * turns s σ τ m m' y = (τ.select (-1) 1 - σ.select (-1) 1 : ℤ) := by exact_mod_cast ht
  omega

/-- **On equal sides there are no turns.** -/
theorem Laps.turn_of (hu : u ∈ H) (h : Laps u s σ σ m m' η y (s.select 0 1)) : turns s σ σ m m' y = 0 := by
  have h1 := h.key hu
  omega

/-- **The sides are equal except in the stop interval.** -/
theorem Laps.stop_of (hu : u ∈ H) (h : Laps u s σ τ m m' η y (s.select 0 1)) (hn : σ ≠ τ) :
    y ∈ s.ray ∧ η / (2 * π) ∈ Ioo ((s.select 0 (-1) : ℤ) : ℝ) ((s.select 0 (-1) : ℤ) + 1) := by
  have hp : 0 < 2 * π := by positivity
  have him : 0 < u.im := hu
  have h0 : 0 < u.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun e => him.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  have h1 : u.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
  obtain ⟨n, h2, h3, h4⟩ := h.shore
  have hpi := Real.pi_pos
  set l := η / (2 * π) with hl
  set β := 1 - u.arg / π with hβ
  have hη : η = 2 * π * l := by rw [hl]; field_simp
  have hu' : 2 * π - 2 * u.arg = 2 * π * β := by rw [hβ]; field_simp
  have hg : (η + gap u (s.select 0 1)) / (2 * π) = l - β + (s.select 0 1 : ℤ) := by unfold gap; rw [hl, hβ]; field_simp; ring
  have e2 := h.two
  rw [hg] at e2
  have e1 := h.one
  have β0 : 0 < β := by rw [hβ]; have := (div_lt_one hpi).2 h1; linarith
  have β1 : β < 1 := by rw [hβ]; have := div_pos h0 hpi; linarith
  rw [hu', hη, show 2 * π * l - 2 * π * n = 2 * π * (l - n) by ring] at h3 h4
  rw [hη, show 2 * π * l - 2 * π * n = 2 * π * (l - n) by ring] at h2
  have f1 : 0 < l - n := by have := h2.1; exact (mul_pos_iff_of_pos_left hp).1 this
  have f2 : l - n < 1 := by have := h2.2; exact lt_of_mul_lt_mul_left (this.trans_eq (mul_one _).symm) hp.le
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hm' : (0 : ℝ) ≤ m' := Nat.cast_nonneg _
  have nz : ∀ {N : ℤ}, (N : ℝ) < 1 → (-1 : ℝ) < N → N = 0 := fun {N} a b => by
    have a' : N < 1 := by exact_mod_cast a
    have b' : -1 < N := by exact_mod_cast b
    omega
  have nm : ∀ {N : ℤ}, (N : ℝ) < 0 → (-2 : ℝ) < N → N = -1 := fun {N} a b => by
    have a' : N < 0 := by exact_mod_cast a
    have b' : -2 < N := by exact_mod_cast b
    omega
  cases s <;> cases σ <;> cases τ <;> first | exact absurd rfl hn | skip
  all_goals
    simp only [Side.sign, Side.select, reduceCtorEq, ite_true, ite_false, Int.cast_zero, Int.cast_one, Int.cast_neg] at e1 e2 ⊢
  · have a1 : 0 < l := by linarith [e1.2]
    have a2 : l < β := by linarith [e2.2]
    have hn0 : n = 0 := nz (by linarith) (by linarith)
    rw [hn0, Int.cast_zero, sub_zero] at h4
    refine ⟨?_, by constructor <;> linarith⟩
    show 0 < (-1 : ℝ) * y
    rcases h.ne.lt_or_gt with hy | hy
    · linarith
    · have := lt_of_mul_lt_mul_left (h4 hy) hp.le; linarith
  · have a1 : l < 0 := by linarith [e1.2]
    have a2 : β < l := by linarith [e2.2]
    linarith
  · have a1 : 0 < l := by linarith [e1.2]
    have a2 : l < β - 1 := by linarith [e2.2]
    linarith
  · have a1 : l < 0 := by linarith [e1.2]
    have a2 : β - 1 < l := by linarith [e2.2]
    have hn0 : n = -1 := nm (by linarith) (by linarith)
    rw [hn0, Int.cast_neg, Int.cast_one] at h3
    refine ⟨?_, by constructor <;> linarith⟩
    show 0 < (1 : ℝ) * y
    rcases h.ne.lt_or_gt with hy | hy
    · have := lt_of_mul_lt_mul_left (h3 hy) hp.le; linarith
    · linarith

end IGBlueprint.Lib.N67_1Fin
