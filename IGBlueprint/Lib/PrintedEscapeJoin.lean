import IGBlueprint.Lib.PrintedEscapeCross
import IGBlueprint.Lib.N29_12FinShift

/-!
# From infinitely many crossing arcs to a loop

A followed path which keeps crossing a small ring has arcs of lines of one sheet field on it,
disjoint in time. They cannot all avoid each other's stretches, and a shared stretch makes the path
run round a loop for ever.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.PrintedEscape

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)

/-- The exponential does not identify two points near each other. -/
theorem eq_of_exp_near {x y o : ℂ} (hx : ‖x - o‖ ≤ 1) (hy : ‖y - o‖ ≤ 1)
    (h : Complex.exp x = Complex.exp y) : x = y := by
  have h1 : Complex.exp (x - y) = 1 := by
    rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have h2 : ‖x - y‖ ≤ 2 := by
    have := norm_sub_le (x - o) (y - o)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have h3 : ‖x - y‖ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [hn, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  have h4 : n = 0 := by
    by_contra h0
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h5 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    linarith [Real.pi_gt_three]
  rw [h4] at hn
  simpa [sub_eq_zero] using hn

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
  {φ : ℝ} {w : ℂ} {U : Window} {h : Fld U}

/-- **The loop, from the crossing arcs.** The arcs are lines of the field `g` at the angle `φ`,
read as lines at the angle `π / 2` of the field turned by the difference. -/
theorem loop_of_arcs {z : ℝ → ℂ} (hz : Continuous z) (hfl : ∀ t > 0, Fl hk hG F φ w p h z t)
    (nl : ∀ r > 0, ¬Tendsto (fun r => Complex.exp (z r)) atTop (𝓝 (Complex.exp (z r))))
    {g : PlaneField} {c : ℝ} (hc : φ + c / (sd p.q).σ = Real.pi / 2) {S : Set ℂ}
    (hS : Dense S) {cr : Contour} {Tm : ℂ → ℝ}
    (W : World p.q (rays F (Real.pi / 2) (shift g (-c))) (rays F (-Real.pi / 2) (shift g (-c))) S)
    (hF : Full (rays F (Real.pi / 2) (shift g (-c))) (rays F (-Real.pi / 2) (shift g (-c))) S cr Tm)
    (v : ℕ → ℂ) (hv : ∀ n, v n ∈ S) {z0 : ℂ} {ρ T0 : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hT0 : 0 ≤ T0) (α β a b : ℕ → ℝ) (hab : ∀ n, T0 < a n ∧ a n < b n)
    (hsep : ∀ m n, m < n → b m < a n) (hαβ : ∀ n, α n < β n)
    (hends : ∀ n, ln F φ (v n) g (α n) = Complex.exp (z (a n)) ∧
      ln F φ (v n) g (β n) = Complex.exp (z (b n)))
    (hdist : ∀ n, ‖z (a n) - z0‖ ≤ ρ ∧ 2 * ρ ≤ ‖z (b n) - z0‖ ∧
      ∀ t ∈ Icc (a n) (b n), ‖z t - z0‖ ≤ 2 * ρ)
    (harc : ∀ n, ∀ s ∈ Icc (α n) (β n), ∃ t ∈ Icc (a n) (b n),
      ln F φ (v n) g s = Complex.exp (z t))
    (htime : ∀ n, ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc (a n) (b n)) ∧ StrictMonoOn τ (Icc (a n) (b n)) ∧
      τ (a n) = α n ∧ τ (b n) = β n ∧
      ∀ t ∈ Icc (a n) (b n), ln F φ (v n) g (τ t) = Complex.exp (z t)) :
    ∃ l : ℝ → ℂ, ∃ τ > 0, ∃ s > 0, ∃ ψ : ℝ → ℝ, Continuous l ∧ Function.Periodic l τ ∧
      Continuous ψ ∧ StrictMono ψ ∧ (∀ r, s ≤ r → l r = z (ψ r)) ∧
      (∀ r, Fl hk hG F φ w p h l r) ∧ (∀ x y, Co l l x y → ∃ n : ℤ, y - x = n * τ) := by
  have hline : ∀ x : ℂ, pth (rays F (Real.pi / 2) (shift g (-c))) x = ln F φ x g := by
    intro x
    have h1 := ln_shift (F := F) hk φ c x g
    rw [hc] at h1
    exact h1
  set o := Complex.exp z0 with ho
  have ho0 : 0 < ‖o‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hexp : ∀ y : ℂ, ‖y - z0‖ ≤ 1 →
      dist (Complex.exp y) o ≤ ‖o‖ * (‖y - z0‖ + ‖y - z0‖ ^ 2) ∧
      ‖o‖ * (‖y - z0‖ - ‖y - z0‖ ^ 2) ≤ dist (Complex.exp y) o := by
    intro y hy
    set x := y - z0 with hx
    have h6 : Complex.exp y - o = o * (Complex.exp x - 1) := by
      rw [mul_sub, mul_one, ho, ← Complex.exp_add, hx, add_sub_cancel]
    have h7 := Complex.norm_exp_sub_one_sub_id_le hy
    have h8 := norm_sub_norm_le (Complex.exp x - 1) x
    have h9 := norm_sub_norm_le x (Complex.exp x - 1)
    rw [norm_sub_rev x] at h9
    rw [dist_eq_norm, h6, norm_mul]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) ho0.le,
      mul_le_mul_of_nonneg_left (by linarith) ho0.le⟩
  have hsq : ρ ^ 2 ≤ ρ * (1 / 16) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hρ1 hρ.le
  -- two of the arcs share a stretch
  obtain ⟨m, n, hmn, x, y, hxy, hsub, hcon⟩ : ∃ m n, m ≠ n ∧ ∃ x y, x < y ∧
      Icc x y ⊆ uIcc (α m) (β m) ∧
      pth (rays F (Real.pi / 2) (shift g (-c))) (v m) '' Icc x y ⊆
        pth (rays F (Real.pi / 2) (shift g (-c))) (v n) '' uIcc (α n) (β n) := by
    by_contra hcon
    refine no_crossing_arcs_loc W hS hF v hv α β o (r1 := ‖o‖ * (9 / 8 * ρ))
      (r2 := ‖o‖ * (7 / 4 * ρ)) (R := ‖o‖ * (9 / 4 * ρ))
      (mul_lt_mul_of_pos_left (by linarith) ho0) (fun n => ?_) (fun n => ?_) (fun n s hs => ?_)
      (fun m n hmn x y hxy hsub h' => hcon ⟨m, n, hmn, x, y, hxy, hsub, h'⟩)
    · rw [hline, (hends n).1]
      have h6 := (hdist n).1
      refine (hexp _ (by linarith)).1.trans (mul_le_mul_of_nonneg_left ?_ ho0.le)
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      linarith
    · rw [hline, (hends n).2]
      have h6 := (hdist n).2.1
      have h7 : ‖z (b n) - z0‖ ≤ 2 * ρ := (hdist n).2.2 _ ⟨(hab n).2.le, le_rfl⟩
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ho0.le) (hexp _ (by linarith)).2
      have h8 : ‖z (b n) - z0‖ = 2 * ρ := le_antisymm h7 h6
      rw [h8]
      have h9 : (2 * ρ) ^ 2 = 4 * ρ ^ 2 := by ring
      linarith
    · rw [uIcc_of_le (hαβ n).le] at hs
      obtain ⟨t, ht, e⟩ := harc n s hs
      rw [hline, e]
      have h6 := (hdist n).2.2 t ht
      refine (hexp _ (by linarith)).1.trans (mul_le_mul_of_nonneg_left ?_ ho0.le)
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      have h9 : (2 * ρ) ^ 2 = 4 * ρ ^ 2 := by ring
      linarith
  rw [uIcc_of_le (hαβ m).le] at hsub
  rw [hline, hline, uIcc_of_le (hαβ n).le] at hcon
  -- the stretch in the times of the path
  obtain ⟨τ, hτc, hτm, hτa, hτb, hτ⟩ := htime m
  have onto : ∀ s ∈ Icc (α m) (β m), ∃ t ∈ Icc (a m) (b m), τ t = s := by
    intro s hs
    rw [← hτa, ← hτb] at hs
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc (hab m).2.le hτc hs
    exact ⟨t, ht, e⟩
  obtain ⟨a', ha', ea⟩ := onto x (hsub ⟨le_rfl, hxy.le⟩)
  obtain ⟨b', hb', eb⟩ := onto y (hsub ⟨hxy.le, le_rfl⟩)
  have hab' : a' < b' := by
    refine (hτm.lt_iff_lt ha' hb').1 ?_
    rw [ea, eb]; exact hxy
  have hsh : z '' Icc a' b' ⊆ z '' Icc (a n) (b n) := by
    rintro _ ⟨t, ht, rfl⟩
    have htm : t ∈ Icc (a m) (b m) := ⟨ha'.1.trans ht.1, ht.2.trans hb'.2⟩
    have h1 : τ t ∈ Icc x y := by
      rw [← ea, ← eb]
      exact ⟨hτm.monotoneOn ha' htm ht.1, hτm.monotoneOn htm hb' ht.2⟩
    obtain ⟨s, hs, es⟩ := hcon (mem_image_of_mem _ h1)
    obtain ⟨t', ht', e'⟩ := harc n s hs
    refine ⟨t', ht', (eq_of_exp_near (o := z0) ?_ ?_ ?_).symm⟩
    · linarith [(hdist m).2.2 t htm]
    · linarith [(hdist n).2.2 t' ht']
    · rw [← hτ t htm, ← es, e']
  have pos : ∀ k, 0 < a k := fun k => lt_of_le_of_lt hT0 (hab k).1
  refine loop_of_shared hz hfl nl ((pos m).trans_le ha'.1) hab' (pos n) ?_ hsh
  rcases lt_or_gt_of_ne hmn with h1 | h1
  · exact Or.inl (lt_of_le_of_lt hb'.2 (hsep m n h1))
  · exact Or.inr (lt_of_lt_of_le (hsep n m h1) ha'.1)

end IGBlueprint.Lib.PrintedEscape
