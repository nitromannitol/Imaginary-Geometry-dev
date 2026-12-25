import Mathlib

/-! # A curve which returns to `0` and leaves again infinitely often crosses one small disc off `0` infinitely often

The disc has centre `c` with `c + z` rational, rational radius `r < |c|`, and `im (c + z) ≥ 0`. -/

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.R4AOff

theorem ring_strands (a : ℝ → ℂ) (ha : Continuous a) (z : ℂ) (δ : ℝ) (hδ : 0 < δ) (hδz : δ < z.im)
    (hlo : ∀ T : ℝ, ∃ t, T ≤ t ∧ ‖a t‖ ≤ δ / 2) (hhi : ∀ T : ℝ, ∃ t, T ≤ t ∧ δ ≤ ‖a t‖) :
    ∃ (c : ℂ) (r : ℚ), (∃ x y : ℚ, c + z = (x : ℂ) + (y : ℂ) * Complex.I) ∧ 0 ≤ (c + z).im ∧ (0:ℝ) < r ∧ (r:ℝ) < ‖c‖ ∧
      ∃ s t : ℕ → ℝ, (∀ n, 0 ≤ s n ∧ s n < t n ∧ t n < s (n + 1)) ∧
        (∀ n, ‖a (s n) - c‖ ≤ r / 2) ∧ (∀ n, (r:ℝ) ≤ ‖a (t n) - c‖) := by
  have hnc : Continuous fun t => ‖a t‖ := ha.norm
  -- a crossing of the circle of radius `3δ/4`, followed by a visit to the inner disc
  have hstep : ∀ T : ℝ, ∃ p : ℝ × ℝ, T < p.1 ∧ p.1 < p.2 ∧ ‖a p.1‖ = 3 * δ / 4 ∧
      ‖a p.2‖ ≤ δ / 2 := by
    intro T
    obtain ⟨t1, h1, h2⟩ := hhi (T + 1)
    obtain ⟨t2, h3, h4⟩ := hlo t1
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' h3 hnc.continuousOn
      (show 3 * δ / 4 ∈ Set.Icc ‖a t2‖ ‖a t1‖ from ⟨by linarith, by linarith⟩)
    have hte' : ‖a t‖ = 3 * δ / 4 := hte
    refine ⟨(t, t2), ?_, ?_, hte', h4⟩
    · show T < t
      linarith [ht.1]
    · show t < t2
      refine lt_of_le_of_ne ht.2 fun e => ?_
      rw [e] at hte'
      linarith
  choose g hg using hstep
  obtain ⟨q, hq0, hqs⟩ : ∃ q : ℕ → ℝ × ℝ, q 0 = g 0 ∧ ∀ n, q (n + 1) = g (q n).2 :=
    ⟨fun n => (fun p : ℝ × ℝ => g p.2)^[n] (g 0), rfl, fun n =>
      Function.iterate_succ_apply' (fun p : ℝ × ℝ => g p.2) n (g 0)⟩
  have hq : ∀ n, (q n).1 < (q n).2 ∧ ‖a (q n).1‖ = 3 * δ / 4 ∧ ‖a (q n).2‖ ≤ δ / 2 := by
    intro n
    cases n with
    | zero => rw [hq0]; exact (hg 0).2
    | succ n => rw [hqs]; exact (hg (q n).2).2
  have hnext : ∀ n, (q n).2 < (q (n + 1)).1 := fun n => by
    rw [hqs]
    exact (hg (q n).2).1
  have hmono : StrictMono fun n => (q n).1 :=
    strictMono_nat_of_lt_succ fun n => (hq n).1.trans (hnext n)
  have hpos : ∀ n, 0 ≤ (q n).1 := by
    intro n
    have h1 : 0 < (q 0).1 := by rw [hq0]; exact (hg 0).1
    have h2 : (q 0).1 ≤ (q n).1 := hmono.monotone (Nat.zero_le n)
    linarith
  -- a limit point of the crossings
  obtain ⟨w, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0:ℂ) δ).tendsto_subseq
    (x := fun n => a (q n).1) fun n => by
      rw [Metric.mem_closedBall, dist_zero_right, (hq n).2.1]
      linarith
  have hlim' : Tendsto (fun k => a (q (φ k)).1) atTop (𝓝 w) := hlim
  have hw : ‖w‖ = 3 * δ / 4 := by
    have h1 : Tendsto (fun k => ‖a (q (φ k)).1‖) atTop (𝓝 (3 * δ / 4)) :=
      tendsto_const_nhds.congr fun k => ((hq (φ k)).2.1).symm
    exact tendsto_nhds_unique hlim'.norm h1
  -- the radius and the centre
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show (0:ℝ) < δ / 8 by linarith)
  have hr0' : (0:ℝ) < r := by exact_mod_cast hr0
  obtain ⟨x, hx⟩ := exists_rat_near (w + z).re (show (0:ℝ) < (r:ℝ) / 8 by linarith)
  obtain ⟨y, hy⟩ := exists_rat_near (w + z).im (show (0:ℝ) < (r:ℝ) / 8 by linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (((x:ℝ)) : ℂ) + (((y:ℝ)) : ℂ) * Complex.I - z := ⟨_, rfl⟩
  have hcz : c + z = (((x:ℝ)) : ℂ) + (((y:ℝ)) : ℂ) * Complex.I := by rw [hc, sub_add_cancel]
  have hczre : (c + z).re = x := by
    rw [hcz, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  have hczim : (c + z).im = y := by
    rw [hcz, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add]
  have hwc : ‖w - c‖ < r / 4 := by
    have e : w - c = (w + z) - (c + z) := by ring
    have h1 := Complex.norm_le_abs_re_add_abs_im (w - c)
    have h2 : (w - c).re = (w + z).re - x := by rw [e, Complex.sub_re, hczre]
    have h3 : (w - c).im = (w + z).im - y := by rw [e, Complex.sub_im, hczim]
    rw [h2, h3] at h1
    linarith
  have hcn : 3 * δ / 4 - r / 4 < ‖c‖ := by
    have h1 := norm_sub_norm_le w c
    rw [hw] at h1
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim' (r / 4) (by linarith)
  refine ⟨c, r, ⟨x, y, ?_⟩, ?_, hr0', by linarith, fun n => (q (φ (n + N))).1,
    fun n => (q (φ (n + N))).2, fun n => ⟨hpos _, (hq _).1, ?_⟩, fun n => ?_, fun n => ?_⟩
  · rw [hcz, Complex.ofReal_ratCast, Complex.ofReal_ratCast]
  · rw [hczim]
    have h1 := (abs_lt.1 hy).2
    have h2 := (abs_le.1 (Complex.abs_im_le_norm w)).1
    rw [Complex.add_im] at h1
    rw [hw] at h2
    linarith
  · show (q (φ (n + N))).2 < (q (φ (n + 1 + N))).1
    have h1 : φ (n + N) < φ (n + 1 + N) := hφ (by omega)
    have h2 : (q (φ (n + N) + 1)).1 ≤ (q (φ (n + 1 + N))).1 :=
      hmono.monotone (Nat.succ_le_of_lt h1)
    exact (hnext _).trans_le h2
  · show ‖a (q (φ (n + N))).1 - c‖ ≤ r / 2
    have h1 := hN (n + N) (Nat.le_add_left N n)
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub (a (q (φ (n + N))).1) w c
    linarith
  · show (r:ℝ) ≤ ‖a (q (φ (n + N))).2 - c‖
    have h1 := norm_sub_norm_le c (a (q (φ (n + N))).2)
    rw [norm_sub_rev] at h1
    have h2 := (hq (φ (n + N))).2.2
    linarith

end IGBlueprint.R4AOff

#print axioms IGBlueprint.R4AOff.ring_strands
