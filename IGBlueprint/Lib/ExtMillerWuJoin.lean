import IGBlueprint.Lib.ExtMillerWuTrio

/-!
# Miller–Wu, interior dimension: the pathwise bound for the pair, assembled
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS InteractingSLE IGBlueprint.Lib.ExtBeffara

namespace IGBlueprint.Lib.ExtMillerWu

variable {W : ℝ → ℝ} {z w : ℂ} {T T₁ s t D c K Λ δ a g q ε A Cg : ℝ}

/-- The least height at the final time on the good event. -/
def yL (Λ δ T₁ T : ℝ) : ℝ := (gC Λ δ * (T - T₁)) ^ (1 / (2 - 2 * δ))

theorem yL_pos (hΛ : 0 < Λ) (hδ1 : δ < 1) (hT : T₁ < T) : 0 < yL Λ δ T₁ T :=
  Real.rpow_pos_of_pos (mul_pos (gC_pos hΛ hδ1) (sub_pos.2 hT)) _

theorem GoodA.yL_le {u : ℝ} (h : GoodA W z Λ δ u T) (hu : u ≤ T₁) (hT : T₁ < T) :
    yL Λ δ T₁ T ≤ (revMap W T z).im := by
  have h1 := h.im_ge ⟨h.huT, le_rfl⟩
  have hg := gC_pos h.hΛ h.hδ1
  have hY := im_pos' h.hW h.hz (h.hu.trans h.huT)
  have h2 : 0 < 2 - 2 * δ := by linarith [h.hδ1]
  have h3 : gC Λ δ * (T - T₁) ≤ (revMap W T z).im ^ (2 - 2 * δ) :=
    (mul_le_mul_of_nonneg_left (by linarith) hg.le).trans h1
  refine (Real.rpow_le_rpow (mul_pos hg (sub_pos.2 hT)).le h3 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_mul hY.le, mul_one_div_cancel h2.ne', Real.rpow_one]

/-- The weight dominates the derivative on the good event. -/
theorem GX.mass (h : GX K Λ δ T₁ T W z) (hz1 : z.im ≤ 1) (hT : T₁ < T)
    (hg : 0 ≤ g) (hq : 0 ≤ q) : Real.exp (a * ld W z T) ≤
      yL Λ δ T₁ T ^ (-q) * yU T ^ g * MX a g q W z T := by
  obtain ⟨u, hu, -, -, hG⟩ := h
  have hy := hG.yL_le hu.2 hT
  have hL := yL_pos hG.hΛ hG.hδ1 hT
  have hT0 : 0 ≤ T := hG.hu.trans hG.huT
  have hz0 : (0 : ℝ) < z.im := hG.hz
  have hU : (revMap W T z).im ≤ yU T := by
    refine (SLE8.im_revMap_mem_Icc hG.hW hG.hz hT0).2.trans (Real.sqrt_le_sqrt ?_)
    nlinarith
  have hY0 := hL.trans_le hy
  have h1 : 1 ≤ yL Λ δ T₁ T ^ (-q) * ‖revMap W T z‖ ^ q := by
    rw [Real.rpow_neg hL.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hL _)]
    exact Real.rpow_le_rpow hL.le (hy.trans (Complex.im_le_norm _)) hq
  have h2 : 1 ≤ yU T ^ g * (revMap W T z).im ^ (-g) := by
    rw [Real.rpow_neg hY0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hY0 _)]
    exact Real.rpow_le_rpow hY0.le hU hg
  rw [MX]
  calc _ = Real.exp (a * ld W z T) * (1 * 1) := by ring
    _ ≤ Real.exp (a * ld W z T) * ((yL Λ δ T₁ T ^ (-q) * ‖revMap W T z‖ ^ q) *
        (yU T ^ g * (revMap W T z).im ^ (-g))) := by gcongr
    _ = _ := by ring

/-- At the time `u` of the good event the first stopping time stops. -/
theorem GX.good_at (h : GX K Λ δ T₁ T W z) (hf : First K c W z D T t) (hT : T₁ < T) :
    ((revMap W t z).re ≤ K * (revMap W t z).im ∧ t ≤ T₁ ∧ GoodA W z Λ δ t T) ∨
      c * ddl W z (z + D) t ≤ max (revMap W t z).im (revMap W t (z + D)).im := by
  obtain ⟨u, hu, h1, h2, hG⟩ := h
  have hut : t ≤ u := by
    by_contra hc
    exact absurd (hf.lt u ⟨hu.1, not_le.1 hc⟩).1 (not_lt.2 h2)
  rcases hf.at_ with h3 | h3 | h3
  · have : t = u := by
      refine le_antisymm hut (not_lt.1 fun hc => ?_)
      exact absurd (h1 t ⟨hf.mem.1, hc⟩) (not_lt.2 h3)
    subst this
    exact Or.inl ⟨h3, hu.2, hG⟩
  · exact Or.inr h3
  · linarith [hu.2]

/-- The second stopping time `s ≥ t`: the height of the first point catches up with `A`. -/
structure Catch (W : ℝ → ℝ) (z : ℂ) (δ Cg A T t s : ℝ) : Prop where
  mem : s ∈ Icc t T
  up : A ≤ Cg * (revMap W s z).im ^ (1 - δ) ∨ s = T
  lo : s = t ∨ Cg * (revMap W s z).im ^ (1 - δ) ≤ A

/-- The position of the second point at the first stopping time, or `0` if the points are close. -/
def posA (c : ℝ) (W : ℝ → ℝ) (z : ℂ) (D t : ℝ) : ℝ :=
  if c * ddl W z (z + D) t ≤ (revMap W t z).im then 0 else (revMap W t (z + D)).re

theorem Start.mid (h : Start K c W z D T) (hf : First K c W z D T t)
    (hG : GoodA W z Λ δ t T) (hC1 : 12 * Λ / (1 - δ) ≤ Cg) (hC2 : 32 / gC Λ δ ≤ Cg ^ 2)
    (hC3 : 2 * yU T ≤ Cg) (hA : A = (revMap W t (z + D)).re) (hs : s ∈ Icc t T)
    (hlo : s = t ∨ Cg * (revMap W s z).im ^ (1 - δ) ≤ A) : Mid W z D A t s := by
  have hS := h.sep hf
  have ht : t ∈ Icc (0 : ℝ) t := ⟨hf.mem.1, le_rfl⟩
  have hY0 := im_pos' h.hW h.hz hf.mem.1
  have hw0 := im_pos' h.hW hS.hw hf.mem.1
  have hd := hS.dl_pos hf.mem.1
  have h1 := hS.gap_sq ht
  have h2 := hS.gap_pos ht
  have h3 := hS.h3 t ht
  have h4 := hS.h1 t ht
  have h5 := hS.h2 t ht
  have hc := h.hc
  have hc4 := h.hc4
  have hdA : ddl W z (z + D) t ≤ 2 * A := by
    rw [← hA] at h1 h2
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith
  have hYA : (revMap W t (z + D)).im ≤ A / 2 := by nlinarith
  have hA0 : 0 < A := by linarith
  have hN : ∀ v : ℂ, 0 ≤ v.re → 0 ≤ v.im → ‖v‖ ≤ v.re + v.im := fun v h1 h2 => by
    have := Complex.norm_le_abs_re_add_abs_im v
    rwa [abs_of_nonneg h1, abs_of_nonneg h2] at this
  rcases hlo with rfl | hlo
  · refine ⟨by linarith, ?_, by nlinarith⟩
    have := hN _ (by rw [← hA]; exact hA0.le) hw0.le
    rw [← hA] at this; linarith
  · obtain ⟨r1, r2, r3, r4⟩ := hG.reach hS.hw hs hA hC1 hC2 hlo
    have hs0 : 0 ≤ s := hf.mem.1.trans hs.1
    have hYs := im_pos' h.hW h.hz hs0
    have hδ := hG.hδ1
    refine ⟨r3, ?_, ?_⟩
    · by_cases h6 : 0 ≤ (revMap W s (z + D)).re
      · have := hN _ h6 (im_pos' h.hW hS.hw hs0).le
        linarith
      · exfalso
        have h7 := hG.ang s hs
        have h8 := (Complex.abs_re_le_norm (revMap W s z)).trans h7
        have h9 : Λ ≤ Cg / 12 := by
          have : Λ ≤ Λ / (1 - δ) := by
            rw [le_div_iff₀ (by linarith)]; nlinarith [hG.hδ, hG.hΛ]
          have e : 12 * Λ / (1 - δ) = 12 * (Λ / (1 - δ)) := by ring
          linarith
        have h10 := (abs_le.1 h8).1
        have h11 : Λ * (revMap W s z).im ^ (1 - δ) ≤ A / 12 := by
          refine (mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg hYs.le _)).trans ?_
          linarith
        linarith
    · -- the height is below the distance
      have h6 : (revMap W s (z + D)).re - (revMap W s z).re ≤ ddl W z (z + D) s := by
        have := (le_abs_self _).trans (Complex.abs_re_le_norm (revMap W s (z + D) - revMap W s z))
        simpa [ddl] using this
      have h8 := h.im_le h.hz h.hz1 ⟨hs0, hs.2⟩
      have hU := one_le_yU h.hT
      have h7 : (revMap W s z).im ≤ yU T * (revMap W s z).im ^ (1 - δ) := by
        have e : (revMap W s z).im = (revMap W s z).im ^ δ * (revMap W s z).im ^ (1 - δ) := by
          rw [← Real.rpow_add hYs, add_sub_cancel, Real.rpow_one]
        have h9 : (revMap W s z).im ^ δ ≤ yU T :=
          (Real.rpow_le_rpow hYs.le h8 hG.hδ.le).trans
            ((Real.rpow_le_rpow_of_exponent_le hU hδ.le).trans_eq (Real.rpow_one _))
        exact e.le.trans (mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg hYs.le _))
      have h9 := mul_le_mul_of_nonneg_right hC3 (Real.rpow_nonneg hYs.le (1 - δ))
      nlinarith

/-- The second point is at a macroscopic distance when the first one reaches the ratio `K`. -/
theorem Start.remote (h : Start K c W z D T) (hf : First K c W z D T t)
    (hG : GoodA W z Λ δ t T) (hC1 : 12 * Λ / (1 - δ) ≤ Cg) (hC2 : 32 / gC Λ δ ≤ Cg ^ 2)
    (hA : A = (revMap W t (z + D)).re) (hlo : Cg * (revMap W T z).im ^ (1 - δ) ≤ A)
    (hg : 0 ≤ g) (hag : g < a) (hε : 16 * c ^ 2 * a ≤ ε) :
    Real.exp (a * ld W (z + D) T) * ddl W z (z + D) T ^ (-a) ≤
      (24 * cSep c T) ^ a * (z.im ^ (-g) * D ^ (-(a - g) - ε)) := by
  have hS := h.sep hf
  have ht : t ∈ Icc (0 : ℝ) t := ⟨hf.mem.1, le_rfl⟩
  have hd := hS.dl_pos hf.mem.1
  have h1 := hS.gap_sq ht
  have h2 := hS.gap_pos ht
  have h3 := hS.h3 t ht
  have hc := h.hc
  have hD := h.hD
  have ha : 0 < a := hg.trans_lt hag
  have hz0 : (0 : ℝ) < z.im := h.hz
  have hcS := cSep_pos (T := T) hc
  have hdA : ddl W z (z + D) t ≤ 2 * A := by
    rw [← hA] at h1 h2
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith
  have hA0 : 0 < A := by linarith
  obtain ⟨r1, -, r3, -⟩ := hG.reach hS.hw ⟨hf.mem.2, le_rfl⟩ hA hC1 hC2 hlo
  have h6 : A / 4 ≤ ddl W z (z + D) T := by
    have := (le_abs_self _).trans (Complex.abs_re_le_norm (revMap W T (z + D) - revMap W T z))
    rw [Complex.sub_re] at this
    exact r1.trans this
  have h4 := Real.exp_le_exp.2 r3
  rw [Real.exp_add] at h4
  have h5 := h.exp_ld_le hf
  have h7 : Real.exp (ld W (z + D) T) ≤ (A / 4) * (24 * cSep c T * D ^ (-1 - 16 * c ^ 2)) := by
    have h8 := Real.exp_one_lt_three
    have h9 : ddl W z (z + D) t / D * (cSep c T * D ^ (-(16 * c ^ 2))) ≤
        2 * A / D * (cSep c T * D ^ (-(16 * c ^ 2))) := by gcongr
    have e : (A / 4) * (24 * cSep c T * D ^ (-1 - 16 * c ^ 2)) =
        2 * A / D * (cSep c T * D ^ (-(16 * c ^ 2))) * 3 := by
      rw [Real.rpow_sub hD, Real.rpow_neg_one, Real.rpow_neg hD.le]; field_simp; norm_num
    rw [e]
    exact h4.trans (mul_le_mul (h5.trans h9) h8.le (Real.exp_pos _).le (by positivity))
  have h8 := Real.rpow_le_rpow (Real.exp_pos _).le h7 ha.le
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hD.le] at h8
  have h9 : ddl W z (z + D) T ^ (-a) ≤ (A / 4) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h6 (by linarith)
  have h10 : D ^ (-g) ≤ z.im ^ (-g) :=
    Real.rpow_le_rpow_of_nonpos hz0 (h.hy.trans (by nlinarith [h.hc4])) (by linarith)
  rw [show Real.exp (a * ld W (z + D) T) = Real.exp (ld W (z + D) T) ^ a by rw [mul_comm, Real.exp_mul]]
  calc _ ≤ ((A / 4) ^ a * ((24 * cSep c T) ^ a * D ^ ((-1 - 16 * c ^ 2) * a))) * (A / 4) ^ (-a) :=
        mul_le_mul h8 h9 (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ = ((A / 4) ^ a * (A / 4) ^ (-a)) * ((24 * cSep c T) ^ a * D ^ ((-1 - 16 * c ^ 2) * a)) := by ring
    _ = (24 * cSep c T) ^ a * D ^ ((-1 - 16 * c ^ 2) * a) := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (24 * cSep c T) ^ a * D ^ (-g + (-(a - g) - ε)) := by
        gcongr _ * ?_
        exact Real.rpow_le_rpow_of_exponent_ge hD h.hD1 (by linarith)
    _ ≤ _ := by rw [Real.rpow_add hD]; gcongr

/-- The rate at which the height has caught up. -/
def c7 (Λ δ T₁ T Cg : ℝ) : ℝ := min (1 / Cg) (yL Λ δ T₁ T ^ (1 - δ) / (Cg * yU T))

/-- The constant of the pathwise bound. -/
def cPair (c T a g q Λ δ T₁ Cg : ℝ) : ℝ :=
  (1 + 1 / c) ^ q * (cSep c T / c) ^ (a - g) +
    c7 Λ δ T₁ T Cg ^ (-((a + q - g) / (1 - δ))) * (6 * cSep c T) ^ (a - g) * 4 ^ q *
        2 ^ ((a + q - g) * δ / (1 - δ))

/-- **The pathwise bound.** -/
theorem Start.pair (h : Start K c W z D T) (hf : First K c W z D T t) (hX : GX K Λ δ T₁ T W z)
    (hT : T₁ < T) (hC1 : 12 * Λ / (1 - δ) ≤ Cg) (hC2 : 32 / gC Λ δ ≤ Cg ^ 2)
    (hC3 : 2 * yU T ≤ Cg) (hs : Catch W z δ Cg (posA c W z D t) T t s)
    (hΛ : 0 < Λ) (hδ : 0 < δ) (hδ1 : δ < 1) (hg : 0 ≤ g) (hag : g < a) (hq : 0 ≤ q)
    (hε : 16 * c ^ 2 * a + (a + q - g) * δ / (1 - δ) ≤ ε) :
    (Real.exp (a * ld W z s) * (revMap W s z).im ^ (-a) * MX a g q W (z + D) s ≤
        cPair c T a g q Λ δ T₁ Cg * (z.im ^ (-g) * D ^ (-(a - g) - ε)) * MX a g q W z s ∧
      Real.exp (a * ld W z T) * ddl W z (z + D) T ^ (-a) ≤
        96 ^ a * (Real.exp (a * ld W z s) * (revMap W s z).im ^ (-a))) ∨
    Real.exp (a * ld W (z + D) T) * ddl W z (z + D) T ^ (-a) ≤
        (24 * cSep c T) ^ a * (z.im ^ (-g) * D ^ (-(a - g) - ε)) := by
  have hS := h.sep hf
  have ht : t ∈ Icc (0 : ℝ) t := ⟨hf.mem.1, le_rfl⟩
  have hc := h.hc
  have hD := h.hD
  have hU := one_le_yU h.hT
  have hCg : 0 < Cg := by linarith
  have ha : 0 < a := hg.trans_lt hag
  have hz0 : (0 : ℝ) < z.im := h.hz
  have hcS := cSep_pos (T := T) hc
  have hL := yL_pos hΛ hδ1 hT
  have hδ' : 0 < 1 - δ := by linarith
  have h70 : 0 < c7 Λ δ T₁ T Cg := lt_min (by positivity) (by positivity)
  have hP : 0 ≤ (a + q - g) * δ / (1 - δ) := by
    have : 0 ≤ a + q - g := by linarith
    positivity
  have hs0 : 0 ≤ s := hf.mem.1.trans hs.mem.1
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs0, hs.mem.2⟩
  have hYs := im_pos' h.hW h.hz hs0
  have hMX : 0 ≤ MX a g q W z s := by unfold MX; positivity
  have hdT : 0 < ddl W z (z + D) T := by
    rw [dl_eq h.hW h.hz hS.hw h.hT, add_sub_cancel_left]
    exact mul_pos (norm_pos_iff.2 (by exact_mod_cast hD.ne')) (Real.exp_pos _)
  have hc1 : 0 ≤ (1 + 1 / c) ^ q * (cSep c T / c) ^ (a - g) := by positivity
  have hc2 : 0 ≤ c7 Λ δ T₁ T Cg ^ (-((a + q - g) / (1 - δ))) * (6 * cSep c T) ^ (a - g) * 4 ^ q *
        2 ^ ((a + q - g) * δ / (1 - δ)) := by positivity
  -- Koebe separation gives the second half of the first alternative
  have kb : (revMap W s z).im / 2 ≤ ddl W z (z + D) s → Real.exp (a * ld W z T) *
      ddl W z (z + D) T ^ (-a) ≤ 96 ^ a * (Real.exp (a * ld W z s) * (revMap W s z).im ^ (-a)) := by
    intro h1
    have h2 := koebe_flow h.hW h.hz hS.hw hsT h1
    have h3 := Real.rpow_le_rpow (mul_pos hYs (Real.exp_pos _)).le h2 ha.le
    rw [Real.mul_rpow hYs.le (Real.exp_pos _).le, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by norm_num) hdT.le, ← Real.exp_mul, ← Real.exp_mul, mul_comm (ld W z T),
      mul_comm (ld W z s)] at h3
    rw [Real.rpow_neg hdT.le, Real.rpow_neg hYs.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
      ← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hdT _) (Real.rpow_pos_of_pos hYs _)]
    linarith
  by_cases hn : c * ddl W z (z + D) t ≤ (revMap W t z).im
  · -- the points came close
    have e0 : posA c W z D t = 0 := ite_eq_left hn
    have hst : s = t := by
      refine hs.lo.resolve_right fun h1 => ?_
      rw [e0] at h1
      have : 0 < Cg * (revMap W s z).im ^ (1 - δ) := by positivity
      linarith
    subst hst
    refine Or.inl ⟨?_, kb ?_⟩
    · refine (h.close hf hn hg hag hq (ε := ε) ?_).trans ?_
      · nlinarith [mul_nonneg (sq_nonneg c) hg]
      · unfold cPair
        gcongr
        linarith
    · have h1 := hS.h1 s ht
      have h2 := hS.dl_pos hf.mem.1
      nlinarith [h.hc4]
  · have e0 : posA c W z D t = (revMap W t (z + D)).re := ite_eq_right hn
    rw [e0] at hs
    have hG : GoodA W z Λ δ t T := by
      rcases hX.good_at hf hT with h1 | h1
      · exact h1.2.2
      · rw [max_eq_left (hS.im_le ht)] at h1; exact absurd h1 hn
    have htT : t ≤ T₁ := by
      rcases hX.good_at hf hT with h1 | h1
      · exact h1.2.1
      · rw [max_eq_left (hS.im_le ht)] at h1; exact absurd h1 hn
    have hY1 : ∀ r ∈ Icc (0 : ℝ) T, (revMap W r z).im ^ (1 - δ) ≤ yU T := fun r hr =>
      (Real.rpow_le_rpow (im_pos' h.hW h.hz hr.1).le (h.im_le h.hz h.hz1 hr) hδ'.le).trans
        ((Real.rpow_le_rpow_of_exponent_le hU (by linarith)).trans_eq (Real.rpow_one _))
    have hfar : c7 Λ δ T₁ T Cg * (revMap W t (z + D)).re ≤ (revMap W s z).im ^ (1 - δ) →
        Real.exp (a * ld W z s) * (revMap W s z).im ^ (-a) * MX a g q W (z + D) s ≤
        cPair c T a g q Λ δ T₁ Cg * (z.im ^ (-g) * D ^ (-(a - g) - ε)) * MX a g q W z s ∧
      Real.exp (a * ld W z T) * ddl W z (z + D) T ^ (-a) ≤
        96 ^ a * (Real.exp (a * ld W z s) * (revMap W s z).im ^ (-a)) := fun h1 => by
      have hm := h.mid hf hG hC1 hC2 hC3 rfl hs.mem hs.lo
      refine ⟨(h.far hf rfl hs.mem.1 hm h70 hδ hδ1 h1 hg hag hq (ε := ε) ?_).trans ?_, kb hm.gap⟩
      · nlinarith [mul_nonneg (sq_nonneg c) hg]
      · unfold cPair
        gcongr
        linarith
    have hr0 : 0 < (revMap W t (z + D)).re := by
      have h1 := hS.gap_pos ht
      have h2 := hS.h3 t ht
      linarith
    rcases hs.up with h1 | rfl
    · refine Or.inl (hfar ?_)
      calc _ ≤ 1 / Cg * (revMap W t (z + D)).re := by gcongr; exact min_le_left _ _
        _ ≤ 1 / Cg * (Cg * (revMap W s z).im ^ (1 - δ)) := by gcongr
        _ = _ := by field_simp
    · by_cases h2 : (revMap W t (z + D)).re ≤ Cg * yU s
      · refine Or.inl (hfar ?_)
        calc _ ≤ yL Λ δ T₁ s ^ (1 - δ) / (Cg * yU s) * (Cg * yU s) := by
              gcongr; exact min_le_right _ _
          _ = yL Λ δ T₁ s ^ (1 - δ) := by field_simp
          _ ≤ _ := Real.rpow_le_rpow hL.le (hG.yL_le htT hT) hδ'.le
      · refine Or.inr (h.remote hf hG hC1 hC2 rfl ?_ hg hag ?_)
        · have := hY1 s ⟨h.hT, le_rfl⟩
          have := mul_le_mul_of_nonneg_left this hCg.le
          linarith
        · linarith

end IGBlueprint.Lib.ExtMillerWu
