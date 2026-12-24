import QuantumZipper.Proofs.RS.TraceMain
import QuantumZipper.Proofs.RS.KoebeLoewnerTime
import InteractingSLE.WangWu.BridgeTrace

/-!
# 71.2, tips with a small derivative (deterministic part)

Let `f_t = fwdMapInv W t` (tip at `0`) and `γ = trace W`. If `|f_t'(iy)| ≤ C y^ε` for all small `y`,
uniformly over a set `G` of times, and if `W` is Hölder of an exponent near `1/2`, then `γ` is Hölder on
`G` with exponent `(1 + ε/2)/2 > 1/2`. So `γ(G)` has dimension below 2, and area zero.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N71_2Fin

/-- `|f_t'(iy)| ≤ C y^ε` for `0 < y ≤ 1`. -/
def Flat (W : ℝ → ℝ) (ε C t : ℝ) : Prop :=
  ∀ y ∈ Ioc (0 : ℝ) 1, ‖deriv (fwdMapInv W t) (y * Complex.I)‖ ≤ C * y ^ ε

variable {W : ℝ → ℝ} {ε C t : ℝ}

theorem Flat.tendsto (h : Flat W ε C t) (hε : 0 < ε) (hC : 0 ≤ C) (hW : Continuous W) (hW0 : W 0 = 0)
    (ht : 0 ≤ t) :
    Tendsto (fun y : ℝ => fwdMapInv W t (y * Complex.I)) (𝓝[>] 0) (𝓝 (trace W t)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_fwdMapInv_mul_I (δ := 1 + ε) (by linarith) hC hW hW0 ht
    (fun y hy => by simpa using h y hy)
  have : trace W t = L := hL.limUnder_eq
  rwa [this]

theorem Flat.dist_tip (h : Flat W ε C t) (hε : 0 < ε) (hC : 0 ≤ C) (hW : Continuous W) (hW0 : W 0 = 0)
    (ht : 0 ≤ t) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    ‖fwdMapInv W t (y * Complex.I) - trace W t‖ ≤ C * y ^ (1 + ε) := by
  refine (norm_fwdMapInv_mul_I_sub_trace_le (δ := 1 + ε) (by linarith) hW hW0 ht hy
    (fun y hy => by simpa using h y hy) (h.tendsto hε hC hW hW0 ht)).trans ?_
  have : 0 ≤ y ^ (1 + ε) := Real.rpow_nonneg hy.1.le _
  gcongr
  exact div_le_self hC (by linarith)

/-- The increment of the trace between two flat times. -/
theorem exists_incr : ∃ A : ℝ, 1 ≤ A ∧ ∀ W : ℝ → ℝ, Continuous W → W 0 = 0 →
    ∀ ε C Ch a t s : ℝ, 0 < ε → 0 ≤ C → 0 ≤ Ch → a ≤ 1 / 2 → 1 + ε / 2 ≤ 2 * a + ε + (4 * a - 2) * A →
      0 ≤ t → 0 < s → s ≤ 1 → Flat W ε C t → Flat W ε C (t + s) →
      |W (t + s) - W t| ≤ Ch * s ^ a →
      ‖trace W (t + s) - trace W t‖ ≤
        (2 * C + A * C + Ch * (A * (1 + Ch ^ 2) ^ A * C)) * s ^ ((1 + ε / 2) / 2) := by
  obtain ⟨A₁, hA₁, hstep⟩ := kd_time_step
  obtain ⟨A₂, hA₂, hdist⟩ := kd_distortion
  refine ⟨A₁ + A₂, by linarith, ?_⟩
  intro W hW hW0 ε C Ch a t s hε hC hCh ha2 hexp ht hs hs1 h0 h1 hΔ
  set A := A₁ + A₂ with hA
  set y := √s with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 hs
  have hy1 : y ≤ 1 := Real.sqrt_le_one.2 hs1
  have hys : y ^ 2 = s := Real.sq_sqrt hs.le
  have hyI : y ∈ Ioc (0 : ℝ) 1 := ⟨hy0, hy1⟩
  have hts : 0 ≤ t + s := by linarith
  have him : ((y : ℂ) * Complex.I).im = y := by simp
  have hpow : ∀ b : ℝ, s ^ b = y ^ (2 * b) := fun b => by
    rw [← hys, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have hbd : ∀ b : ℝ, 1 + ε / 2 ≤ b → y ^ b ≤ y ^ (1 + ε / 2) := fun b hb =>
    Real.rpow_le_rpow_of_exponent_ge hy0 hy1 hb
  have hyε : 0 ≤ y ^ ε := Real.rpow_nonneg hy0.le _
  have hY : 0 ≤ y ^ (1 + ε / 2) := Real.rpow_nonneg hy0.le _
  set Δ := W (t + s) - W t with hΔd
  -- the time step
  have e1 : ‖fwdMapInv W (t + s) (y * Complex.I - (Δ : ℂ)) - fwdMapInv W t (y * Complex.I)‖ ≤
      A * C * y ^ (1 + ε / 2) := by
    refine ((hstep W hW hW0 t s ht hs.le (y * Complex.I) (by rw [him]; exact hy0)
      (by rw [him, hys])).2.2).trans ?_
    rw [him]
    calc A₁ * y * ‖deriv (fwdMapInv W t) (y * Complex.I)‖ ≤ A₁ * y * (C * y ^ ε) := by
          gcongr; exact h0 y hyI
      _ = A₁ * C * y ^ (1 + ε) := by rw [Real.rpow_add hy0, Real.rpow_one]; ring
      _ ≤ A * C * y ^ (1 + ε / 2) := by
          have := hbd (1 + ε) (by linarith)
          gcongr
          linarith
  -- the horizontal step
  have hΔ' : |Δ| ≤ Ch * y ^ (2 * a) := by rw [← hpow]; exact hΔ
  have e2 : ‖fwdMapInv W (t + s) (y * Complex.I) - fwdMapInv W (t + s) (y * Complex.I - (Δ : ℂ))‖ ≤
      Ch * (A * (1 + Ch ^ 2) ^ A * C) * y ^ (1 + ε / 2) := by
    set S : Set ℂ := segment ℝ ((y : ℂ) * Complex.I - (Δ : ℂ)) (y * Complex.I)
    have hSm : ∀ z ∈ S, ∃ x : ℝ, |x| ≤ |Δ| ∧ z = (x : ℂ) + y * Complex.I := by
      rintro z ⟨p, q, hp, hq, hpq, rfl⟩
      refine ⟨-(p * Δ), ?_, ?_⟩
      · rw [abs_neg, abs_mul, abs_of_nonneg hp]
        nlinarith [abs_nonneg Δ]
      · have hq' : (q : ℂ) = 1 - p := by rw [eq_sub_iff_add_eq', ← Complex.ofReal_add, hpq, Complex.ofReal_one]
        simp only [Complex.real_smul, hq']
        push_cast; ring
    have hder : ∀ z ∈ S, ‖deriv (fwdMapInv W (t + s)) z‖ ≤
        A * ((1 + Ch ^ 2) ^ A * y ^ ((4 * a - 2) * A)) * (C * y ^ ε) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := hSm z hz
      have hz' : (x : ℂ) + y * Complex.I = (y : ℂ) * (((x / y : ℝ) : ℂ) + Complex.I) := by
        have : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
        push_cast; field_simp
      rw [hz']
      refine ((hdist _ (differentiableOn_fwdMapInv hW hW0 hts) (injOn_fwdMapInv hW hW0 hts) y hy0
        (x / y)).2.1).trans ?_
      have h1x : (1 : ℝ) ≤ 1 + (x / y) ^ 2 := by nlinarith [sq_nonneg (x / y)]
      have hf : (1 + (x / y) ^ 2) ^ A₂ ≤ (1 + Ch ^ 2) ^ A * y ^ ((4 * a - 2) * A) :=
        (Real.rpow_le_rpow_of_exponent_le h1x (by linarith)).trans
          (horiz_factor_le hy0 hy1 ha2 (by linarith) (hx.trans hΔ'))
      have hf0 : (0 : ℝ) ≤ (1 + (x / y) ^ 2) ^ A₂ := by positivity
      have := h1 y hyI
      have hA2A : A₂ ≤ A := by linarith
      have h3 : A₂ * (1 + (x / y) ^ 2) ^ A₂ ≤ A * ((1 + Ch ^ 2) ^ A * y ^ ((4 * a - 2) * A)) :=
        mul_le_mul hA2A hf hf0 (by linarith)
      exact mul_le_mul h3 this (norm_nonneg _) (h3.trans' (by positivity))
    have hmv := (convex_segment ((y : ℂ) * Complex.I - (Δ : ℂ)) (y * Complex.I)).norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℂ) (f := fwdMapInv W (t + s)) (fun z hz => by
        obtain ⟨x, -, rfl⟩ := hSm z hz
        exact differentiableAt_fwdMapInv hW hW0 hts (show 0 < ((x : ℂ) + y * Complex.I).im by simp [hy0]))
      hder (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    refine hmv.trans ?_
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs]
    have hZ : 0 ≤ A * ((1 + Ch ^ 2) ^ A * y ^ ((4 * a - 2) * A)) * (C * y ^ ε) := by positivity
    calc _ ≤ A * ((1 + Ch ^ 2) ^ A * y ^ ((4 * a - 2) * A)) * (C * y ^ ε) * (Ch * y ^ (2 * a)) := by gcongr
      _ = Ch * (A * (1 + Ch ^ 2) ^ A * C) * y ^ (2 * a + ε + (4 * a - 2) * A) := by
          rw [Real.rpow_add hy0, Real.rpow_add hy0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbd _ hexp) (by positivity)
  have e3 := h0.dist_tip hε hC hW hW0 ht hyI
  have e4 := h1.dist_tip hε hC hW hW0 hts hyI
  have e5 : C * y ^ (1 + ε) ≤ C * y ^ (1 + ε / 2) := by
    have := hbd (1 + ε) (by linarith)
    gcongr
  rw [hpow, show 2 * ((1 + ε / 2) / 2) = 1 + ε / 2 by ring]
  have key : trace W (t + s) - trace W t =
      -(fwdMapInv W (t + s) (y * Complex.I) - trace W (t + s)) +
      (fwdMapInv W (t + s) (y * Complex.I) - fwdMapInv W (t + s) (y * Complex.I - (Δ : ℂ))) +
      (fwdMapInv W (t + s) (y * Complex.I - (Δ : ℂ)) - fwdMapInv W t (y * Complex.I)) +
      (fwdMapInv W t (y * Complex.I) - trace W t) := by ring
  rw [key]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
  rw [norm_neg]
  linarith

/-- **Area zero of the tips at uniformly flat times**, for a driver which is Hölder of every exponent
below `1/2` on the window `[0, N]`. -/
theorem volume_flat (hW : Continuous W) (hW0 : W 0 = 0) (hε : 0 < ε) (hC : 0 ≤ C) (N : ℕ)
    (hH : ∀ a < (1 / 2 : ℝ), ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ t s : ℝ, 0 ≤ t → t ≤ N → 0 < s → s ≤ 1 / 2 →
      |W (t + s) - W t| ≤ Ch * s ^ a) :
    volume (trace W '' {t | t ∈ Icc (0 : ℝ) N ∧ Flat W ε C t}) = 0 := by
  obtain ⟨A, hA, hincr⟩ := exists_incr
  set a : ℝ := 1 / 2 - ε / (4 * (1 + 2 * A)) with ha
  have hden : 0 < 4 * (1 + 2 * A) := by linarith
  have ha2 : a < 1 / 2 := by have := div_pos hε hden; linarith
  have hexp : 1 + ε / 2 ≤ 2 * a + ε + (4 * a - 2) * A := by
    have : ε / (4 * (1 + 2 * A)) * (4 * (1 + 2 * A)) = ε := div_mul_cancel₀ _ hden.ne'
    rw [ha]; nlinarith
  obtain ⟨Ch, hCh, hCh'⟩ := hH a ha2
  set K : ℝ := 2 * C + A * C + Ch * (A * (1 + Ch ^ 2) ^ A * C) with hK
  have hK0 : 0 ≤ K := by positivity
  set h : ℝ := (1 + ε / 2) / 2 with hh
  have hh0 : 0 < h := by positivity
  set G : Set ℝ := {t | t ∈ Icc (0 : ℝ) N ∧ Flat W ε C t} with hG
  have hinc : ∀ t ∈ G, ∀ t' ∈ G, t ≤ t' → t' - t ≤ 1 / 2 →
      ‖trace W t' - trace W t‖ ≤ K * (t' - t) ^ h := by
    intro t ht t' ht' hle h2
    rcases hle.eq_or_lt with rfl | hlt
    · simp [Real.zero_rpow hh0.ne']
    have hs : 0 < t' - t := sub_pos.2 hlt
    have e : t + (t' - t) = t' := by ring
    have := hincr W hW hW0 ε C Ch a t (t' - t) hε hC hCh ha2.le hexp ht.1.1 hs (by linarith) ht.2
      (by rw [e]; exact ht'.2) (hCh' t _ ht.1.1 ht.1.2 hs h2)
    rwa [e] at this
  have hcov : trace W '' G ⊆ ⋃ k : ℕ, trace W '' (G ∩ Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2)) := by
    rintro _ ⟨t, ht, rfl⟩
    refine mem_iUnion.2 ⟨⌊2 * t⌋₊, mem_image_of_mem _ ⟨ht, ?_, ?_⟩⟩
    · have := Nat.floor_le (a := 2 * t) (by linarith [ht.1.1]); linarith
    · have := Nat.lt_floor_add_one (2 * t); linarith
  refine measure_mono_null hcov (measure_iUnion_null fun k => ?_)
  apply InteractingSLE.volume_eq_zero_of_dimH_lt_two
  have hHol : HolderOnWith K.toNNReal h.toNNReal (trace W)
      (G ∩ Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2)) := by
    have main : ∀ t ∈ G ∩ Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2),
        ∀ t' ∈ G ∩ Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2),
        dist (trace W t) (trace W t') ≤ K * dist t t' ^ h := by
      intro t ht t' ht'
      rcases le_total t t' with hl | hl
      · rw [dist_comm, dist_comm t, dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hl)]
        exact hinc t ht.1 t' ht'.1 hl (by linarith [ht.2.1, ht'.2.2])
      · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hl)]
        exact hinc t' ht'.1 t ht.1 hl (by linarith [ht'.2.1, ht.2.2])
    intro t ht t' ht'
    rw [edist_dist, edist_dist, Real.coe_toNNReal _ hh0.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hh0.le,
      show (K.toNNReal : ℝ≥0∞) = ENNReal.ofReal K from rfl, ← ENNReal.ofReal_mul hK0]
    exact ENNReal.ofReal_le_ofReal (main t ht t' ht')
  have hd := hHol.dimH_image_le (Real.toNNReal_pos.2 hh0)
  have hd1 : dimH (G ∩ Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2)) ≤ 1 :=
    (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
  refine (hd.trans (ENNReal.div_le_div_right hd1 _)).trans_lt ?_
  rw [show ((h.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal h from rfl]
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hh0).ne') (Or.inl ENNReal.ofReal_ne_top)]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by rw [hh]; linarith)

end IGBlueprint.Lib.N71_2Fin
