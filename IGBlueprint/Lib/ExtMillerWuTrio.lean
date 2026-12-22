import IGBlueprint.Lib.ExtMillerWuDuo

/-!
# Miller–Wu, interior dimension: the three pathwise bounds for the pair

`Start.close`: the two points came close first. `Start.far`: the first point reached the ratio `K`
first, and its height caught up with the position `A` of the second one. `Start.remote`: it did not
catch up before the final time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS InteractingSLE IGBlueprint.Lib.ExtBeffara

namespace IGBlueprint.Lib.ExtMillerWu

variable {W : ℝ → ℝ} {z w : ℂ} {T s t D c K Λ δ a g q ε : ℝ}

/-- The one-point weight. -/
def MX (a g q : ℝ) (W : ℝ → ℝ) (z : ℂ) (s : ℝ) : ℝ :=
  Real.exp (a * ld W z s) * (revMap W s z).im ^ (-g) * ‖revMap W s z‖ ^ q

/-- The constant of the separation estimate. -/
def cSep (c T : ℝ) : ℝ := (1 + 2 * yU T ^ 2 / c ^ 2) ^ (8 * c ^ 2)

theorem cSep_pos (hc : 0 < c) : 0 < cSep c T := by unfold cSep; positivity

/-- The derivative factor of the second point: Schwarz–Pick turns the height into the derivative. -/
theorem second_factor (hW : Continuous W) (hW0 : W 0 = 0) (hw : w ∈ H) (hs : 0 ≤ s) (hg : 0 ≤ g) :
    Real.exp (a * ld W w s) * (revMap W s w).im ^ (-g) ≤
      Real.exp (ld W w s) ^ (a - g) * w.im ^ (-g) := by
  have h1 := im_ge_exp_ld hW hW0 hw hs
  have hw0 : (0 : ℝ) < w.im := hw
  have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos hw0 (Real.exp_pos _)) h1 (neg_nonpos.2 hg)
  rw [Real.mul_rpow hw0.le (Real.exp_pos _).le] at h2
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [Real.rpow_sub (Real.exp_pos _), Real.rpow_neg (Real.exp_pos (ld W w s)).le,
    show Real.exp (a * ld W w s) = Real.exp (ld W w s) ^ a by rw [mul_comm, Real.exp_mul]]
  ring

/-- **The two points came close first.** -/
theorem Start.close (h : Start K c W z D T) (hf : First K c W z D T t)
    (h2 : c * ddl W z (z + D) t ≤ (revMap W t z).im) (hg : 0 ≤ g) (hag : g < a) (hq : 0 ≤ q)
    (hε : 16 * c ^ 2 * (a - g) ≤ ε) :
    Real.exp (a * ld W z t) * (revMap W t z).im ^ (-a) * MX a g q W (z + D) t ≤
      (1 + 1 / c) ^ q * (cSep c T / c) ^ (a - g) *
        (z.im ^ (-g) * D ^ (-(a - g) - ε)) * MX a g q W z t := by
  have hs := h.sep hf
  have ht : t ∈ Icc (0 : ℝ) t := ⟨hf.mem.1, le_rfl⟩
  have hc := h.hc
  have hD := h.hD
  have hY := le_antisymm (hs.h1 t ht) h2
  have hY0 := im_pos' h.hW h.hz hf.mem.1
  have hd := hs.dl_pos hf.mem.1
  have hN : ‖revMap W t (z + D)‖ ≤ (1 + 1 / c) * ‖revMap W t z‖ := by
    have h3 : ‖revMap W t (z + D)‖ ≤ ‖revMap W t z‖ + ddl W z (z + D) t := by
      have := norm_add_le (revMap W t z) (revMap W t (z + D) - revMap W t z)
      rwa [add_sub_cancel] at this
    have h4 : ddl W z (z + D) t = 1 / c * (revMap W t z).im := by rw [hY]; field_simp
    have h5 := Complex.im_le_norm (revMap W t z)
    have : 1 / c * (revMap W t z).im ≤ 1 / c * ‖revMap W t z‖ := by gcongr
    linarith
  have hE := h.exp_ld_le hf
  have hF := second_factor (a := a) h.hW h.hW0 hs.hw hf.mem.1 hg
  have hzw : (z + (D : ℂ)).im = z.im := by simp
  rw [hzw] at hF
  have hz0 : (0 : ℝ) < z.im := h.hz
  have ha : 0 < a - g := sub_pos.2 hag
  have hS := cSep_pos (T := T) hc
  set Y := (revMap W t z).im
  set N := ‖revMap W t z‖
  set d := ddl W z (z + D) t
  have hN0 : 0 < N := hY0.trans_le (Complex.im_le_norm _)
  -- the derivative against the height
  have hE2 : Real.exp (ld W (z + D) t) ^ (a - g) ≤
      Y ^ (a - g) * ((cSep c T / c) ^ (a - g) * D ^ (-(a - g) - ε)) := by
    have h3 : Real.exp (ld W (z + D) t) ≤ Y * (cSep c T / c * D ^ (-1 - 16 * c ^ 2)) := by
      refine hE.trans (le_of_eq ?_)
      rw [Real.rpow_sub hD, Real.rpow_neg_one, Real.rpow_neg hD.le, hY]
      simp only [cSep]
      field_simp
    refine (Real.rpow_le_rpow (Real.exp_pos _).le h3 ha.le).trans ?_
    rw [Real.mul_rpow hY0.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hD.le]
    gcongr _ * (_ * ?_)
    exact Real.rpow_le_rpow_of_exponent_ge hD h.hD1 (by linarith)
  have hNq := Real.rpow_le_rpow (norm_nonneg _) hN hq
  rw [Real.mul_rpow (by positivity) hN0.le] at hNq
  have e1 : Y ^ (-a) * Y ^ (a - g) = Y ^ (-g) := by rw [← Real.rpow_add hY0]; congr 1; ring
  calc _ ≤ Real.exp (a * ld W z t) * Y ^ (-a) *
        ((Y ^ (a - g) * ((cSep c T / c) ^ (a - g) * D ^ (-(a - g) - ε)) * z.im ^ (-g)) *
          ((1 + 1 / c) ^ q * N ^ q)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hF.trans ?_) hNq (by positivity) (by positivity))
          (by positivity)
        gcongr
    _ = Real.exp (a * ld W z t) * (Y ^ (-a) * Y ^ (a - g)) *
        ((cSep c T / c) ^ (a - g) * D ^ (-(a - g) - ε) * z.im ^ (-g)) *
          ((1 + 1 / c) ^ q * N ^ q) := by ring
    _ = _ := by rw [e1, MX]; ring

/-- The state after the first point has reached the ratio `K`, at a time `s` up to which its height
has not passed the position `A` of the second point. -/
structure Mid (W : ℝ → ℝ) (z : ℂ) (D A t s : ℝ) : Prop where
  ld : ld W (z + D) s ≤ ld W (z + D) t + 1
  nm : ‖revMap W s (z + D)‖ ≤ 4 * A
  gap : (revMap W s z).im / 2 ≤ ddl W z (z + D) s

/-- **The height caught up.** -/
theorem Start.far (h : Start K c W z D T) (hf : First K c W z D T t) {A c₇ : ℝ}
    (hA : A = (revMap W t (z + D)).re) (hts : t ≤ s) (hm : Mid W z D A t s) (h7 : 0 < c₇)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hYA : c₇ * A ≤ (revMap W s z).im ^ (1 - δ))
    (hg : 0 ≤ g) (hag : g < a) (hq : 0 ≤ q)
    (hε : 16 * c ^ 2 * (a - g) + (a + q - g) * δ / (1 - δ) ≤ ε) :
    Real.exp (a * IGBlueprint.Lib.ExtMillerWu.ld W z s) * (revMap W s z).im ^ (-a) *
        MX a g q W (z + D) s ≤
      (c₇ ^ (-((a + q - g) / (1 - δ))) * (6 * cSep c T) ^ (a - g) * 4 ^ q *
        2 ^ ((a + q - g) * δ / (1 - δ))) *
        (z.im ^ (-g) * D ^ (-(a - g) - ε)) * MX a g q W z s := by
  have hs := h.sep hf
  have ht : t ∈ Icc (0 : ℝ) t := ⟨hf.mem.1, le_rfl⟩
  have hs0 : 0 ≤ s := hf.mem.1.trans hts
  have hD := h.hD
  have hY0 := im_pos' h.hW h.hz hs0
  have hd := hs.dl_pos hf.mem.1
  have hS := cSep_pos (T := T) h.hc
  have hz0 : (0 : ℝ) < z.im := h.hz
  have ha : 0 < a - g := sub_pos.2 hag
  have hδ' : 0 < 1 - δ := by linarith
  -- `A` against the distance
  have hAd : ddl W z (z + D) t ≤ 2 * A ∧ D / 2 ≤ A := by
    have h1 := hs.gap_sq ht
    have h2 := hs.gap_pos ht
    have h3 := hs.h3 t ht
    have h4 := hs.dist_ge ht
    rw [← hA] at h1 h2
    constructor
    · refine le_of_sq_le_sq ?_ (by linarith)
      nlinarith
    · refine le_of_sq_le_sq ?_ (by linarith)
      nlinarith
  have hA0 : 0 < A := by linarith [hAd.2]
  have hF := second_factor (a := a) h.hW h.hW0 hs.hw hs0 hg
  have hzw : (z + (D : ℂ)).im = z.im := by simp
  rw [hzw] at hF
  set Y := (revMap W s z).im
  set N := ‖revMap W s z‖
  have hYN : Y ≤ N := Complex.im_le_norm _
  have hN0 : 0 < N := hY0.trans_le hYN
  set P := a + q - g with hP
  have hP0 : 0 < P := by rw [hP]; linarith
  -- the derivative
  have hE : Real.exp (IGBlueprint.Lib.ExtMillerWu.ld W (z + D) s) ^ (a - g) ≤
      A ^ (a - g) * ((6 * cSep c T) ^ (a - g) * D ^ (-(a - g) - 16 * c ^ 2 * (a - g))) := by
    have h3 : Real.exp (IGBlueprint.Lib.ExtMillerWu.ld W (z + D) s) ≤
        A * (6 * cSep c T * D ^ (-1 - 16 * c ^ 2)) := by
      have h4 := Real.exp_le_exp.2 hm.ld
      rw [Real.exp_add] at h4
      have h5 := h.exp_ld_le hf
      have h6 := Real.exp_one_lt_three
      have h7 : ddl W z (z + D) t / D * (cSep c T * D ^ (-(16 * c ^ 2))) ≤
          2 * A / D * (cSep c T * D ^ (-(16 * c ^ 2))) := by gcongr; exact hAd.1
      have e : A * (6 * cSep c T * D ^ (-1 - 16 * c ^ 2)) =
          2 * A / D * (cSep c T * D ^ (-(16 * c ^ 2))) * 3 := by
        rw [Real.rpow_sub hD, Real.rpow_neg_one, Real.rpow_neg hD.le]; field_simp; norm_num
      rw [e]
      exact h4.trans (mul_le_mul (h5.trans h7) h6.le (Real.exp_pos _).le (by positivity))
    refine (Real.rpow_le_rpow (Real.exp_pos _).le h3 ha.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow hA0.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hD.le]
    congr 3; ring
  -- the height
  have hYP : Y ^ (-P) ≤ c₇ ^ (-(P / (1 - δ))) * A ^ (-(P / (1 - δ))) := by
    have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) hYA
      (neg_nonpos.2 (div_nonneg hP0.le hδ'.le))
    rw [Real.mul_rpow h7.le hA0.le, ← Real.rpow_mul hY0.le] at h3
    refine le_of_eq_of_le ?_ h3
    congr 1; field_simp
  have hNq := Real.rpow_le_rpow (norm_nonneg _) hm.nm hq
  rw [Real.mul_rpow (by norm_num) hA0.le] at hNq
  have hAp : A ^ (-(P / (1 - δ))) * A ^ (a - g) * A ^ q ≤
      2 ^ (P * δ / (1 - δ)) * D ^ (-(P * δ / (1 - δ))) := by
    rw [← Real.rpow_add hA0, ← Real.rpow_add hA0]
    have e : -(P / (1 - δ)) + (a - g) + q = -(P * δ / (1 - δ)) := by
      rw [hP]; field_simp; ring
    rw [e]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hAd.2 (neg_nonpos.2 (by positivity))).trans
      (le_of_eq ?_)
    rw [Real.div_rpow hD.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have hDp : D ^ (-(P * δ / (1 - δ))) * D ^ (-(a - g) - 16 * c ^ 2 * (a - g)) ≤ D ^ (-(a - g) - ε) := by
    rw [← Real.rpow_add hD]
    exact Real.rpow_le_rpow_of_exponent_ge hD h.hD1 (by linarith)
  have e1 : Y ^ (-a) = Y ^ (-P) * Y ^ (-g) * Y ^ q := by
    rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]; congr 1; rw [hP]; ring
  have hYq : Y ^ q ≤ N ^ q := Real.rpow_le_rpow hY0.le hYN hq
  set L := Real.exp (a * IGBlueprint.Lib.ExtMillerWu.ld W z s)
  calc _ ≤ L * (Y ^ (-P) * Y ^ (-g) * N ^ q) *
        ((A ^ (a - g) * ((6 * cSep c T) ^ (a - g) * D ^ (-(a - g) - 16 * c ^ 2 * (a - g))) *
          z.im ^ (-g)) * (4 ^ q * A ^ q)) := by
        rw [e1]
        refine mul_le_mul (by gcongr) (mul_le_mul (hF.trans ?_) hNq (by positivity) (by positivity))
          (by unfold MX; have := im_pos' h.hW hs.hw hs0; positivity) (by positivity)
        gcongr
    _ ≤ L * (c₇ ^ (-(P / (1 - δ))) * A ^ (-(P / (1 - δ))) * Y ^ (-g) * N ^ q) *
        ((A ^ (a - g) * ((6 * cSep c T) ^ (a - g) * D ^ (-(a - g) - 16 * c ^ 2 * (a - g))) *
          z.im ^ (-g)) * (4 ^ q * A ^ q)) := by gcongr
    _ = (A ^ (-(P / (1 - δ))) * A ^ (a - g) * A ^ q) * D ^ (-(a - g) - 16 * c ^ 2 * (a - g)) *
        (L * c₇ ^ (-(P / (1 - δ))) * Y ^ (-g) * N ^ q * (6 * cSep c T) ^ (a - g) * z.im ^ (-g) *
          4 ^ q) := by ring
    _ ≤ (2 ^ (P * δ / (1 - δ)) * D ^ (-(P * δ / (1 - δ)))) *
        D ^ (-(a - g) - 16 * c ^ 2 * (a - g)) *
        (L * c₇ ^ (-(P / (1 - δ))) * Y ^ (-g) * N ^ q * (6 * cSep c T) ^ (a - g) * z.im ^ (-g) *
          4 ^ q) := by gcongr
    _ = (D ^ (-(P * δ / (1 - δ))) * D ^ (-(a - g) - 16 * c ^ 2 * (a - g))) *
        (2 ^ (P * δ / (1 - δ)) * (L * c₇ ^ (-(P / (1 - δ))) * Y ^ (-g) * N ^ q *
          (6 * cSep c T) ^ (a - g) * z.im ^ (-g) * 4 ^ q)) := by ring
    _ ≤ D ^ (-(a - g) - ε) *
        (2 ^ (P * δ / (1 - δ)) * (L * c₇ ^ (-(P / (1 - δ))) * Y ^ (-g) * N ^ q *
          (6 * cSep c T) ^ (a - g) * z.im ^ (-g) * 4 ^ q)) := by gcongr
    _ = _ := by rw [MX]; ring

end IGBlueprint.Lib.ExtMillerWu
