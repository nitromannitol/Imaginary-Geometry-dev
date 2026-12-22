import IGBlueprint.Lib.ExtYuFlowDet

/-! # Stability of the driver under a small perturbation of the force system -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.ExtYuFlow

open IGBlueprint.Lib.ExtYuOne
open IGBlueprint.Lib.ExtZhan (one_side sub_int)

/-- Two-sided comparison, for functions that are positive at positive times only. -/
theorem cmp2 {U U0 g : ℝ → ℝ} {c u T : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hU : ∀ t, 0 < t → 0 < U t)
    (hU0 : ∀ t, 0 < t → 0 < U0 t) (i1 : IntervalIntegrable (fun s => 1 / U s) volume 0 T)
    (i2 : IntervalIntegrable (fun s => 1 / U0 s) volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (hd : ∀ t ∈ Icc 0 T, U t - U0 t = u + ∫ s in (0 : ℝ)..t, (c * (1 / U s - 1 / U0 s) + g s)) :
    ∀ t ∈ Icc 0 T, |U t - U0 t| ≤ u + ∫ s in (0 : ℝ)..t, |g s| := by
  have hf := ((i1.sub i2).const_mul c).add hg
  intro t ht
  refine abs_le.2 ⟨?_, ?_⟩
  · have := one_side (d := fun t => -(U t - U0 t)) (f := fun s => -(c * (1 / U s - 1 / U0 s) + g s))
      (u0 := -u) hu (by linarith) hf.neg hg (fun t ht => by
        rw [hd t ht, intervalIntegral.integral_neg]; ring) (ae_of_all _ fun s hsT hpos => by
      have : 1 / U0 s ≤ 1 / U s := one_div_le_one_div_of_le (hU s hsT.1) (by linarith)
      have := mul_nonneg hc (sub_nonneg.2 this)
      have := neg_abs_le (g s)
      linarith) t ht
    linarith
  · exact one_side (d := fun t => U t - U0 t) hu le_rfl hf hg hd (ae_of_all _ fun s hsT hpos => by
      have : 1 / U s ≤ 1 / U0 s := one_div_le_one_div_of_le (hU0 s hsT.1) (by linarith)
      have := mul_nonneg hc (sub_nonneg.2 this)
      have := le_abs_self (g s)
      linarith) t ht

/-- The growth rate and the constant of the stability estimate. -/
def rateK (r₀ r₁ S : ℝ) : ℝ := (1 + r₀) * (|r₁| * S ^ 2) + 2 * S ^ 2
def cW (r₀ r₁ S T : ℝ) : ℝ :=
  (1 + r₀) * (2 + |r₁| * S ^ 2 * ((3 + 2 * r₀) * Real.exp (rateK r₀ r₁ S * T) * T))

theorem cW_nonneg {r₀ r₁ S T : ℝ} (h0 : 0 ≤ r₀) (hT : 0 ≤ T) : 0 ≤ cW r₀ r₁ S T := by
  unfold cW; positivity

/-- **Stability.** Two solutions of the same force system, one of them perturbed by `p`. -/
theorem core {β p W U V W' U' V' : ℝ → ℝ} {r₀ r₁ T S δ x₀ x₁ : ℝ} (h0 : 0 ≤ r₀) (hT : 0 ≤ T)
    (hS : 0 ≤ S) (hW : Pushed β (fun s => r₀ / U s + r₁ / V s + p s) W) (hU : Tk W x₀ U)
    (hV : Tk W x₁ V) (hW' : Pushed β (fun s => r₀ / U' s + r₁ / V' s) W') (hU' : Tk W' 0 U')
    (hV' : Tk W' 1 V') (hp : IntervalIntegrable p volume 0 T) (hpδ : ∫ s in (0 : ℝ)..T, |p s| ≤ δ)
    (hx₀ : 0 ≤ x₀) (hx₀δ : x₀ ≤ δ) (hx₁ : |x₁ - 1| ≤ δ) (hVS : ∀ s ∈ Icc 0 T, 0 < V s ∧ 1 / V s ≤ S)
    (hVS' : ∀ s ∈ Icc 0 T, 0 < V' s ∧ 1 / V' s ≤ S) :
    ∀ t ∈ Icc 0 T, |W t - W' t| ≤ cW r₀ r₁ S T * δ := by
  have hδ : 0 ≤ δ := hx₀.trans hx₀δ
  let g : ℝ → ℝ := fun s => r₁ * (1 / V s - 1 / V' s) + p s
  let φ : ℝ → ℝ := fun s => |V s - V' s|
  have hφ : Continuous φ := (hV.cont.sub hV'.cont).abs
  have hg : IntervalIntegrable g volume 0 T :=
    (((hV.int T hT).sub (hV'.int T hT)).const_mul r₁).add hp
  let Φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, φ s
  have hφ0 : ∀ s, 0 ≤ φ s := fun s => abs_nonneg _
  have hinv : ∀ s ∈ Icc 0 T, |1 / V s - 1 / V' s| ≤ S ^ 2 * φ s := fun s hs => by
    obtain ⟨a1, a2⟩ := hVS s hs
    obtain ⟨b1, b2⟩ := hVS' s hs
    have e : 1 / V s - 1 / V' s = -((V s - V' s) * (1 / V s * (1 / V' s))) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / V s * (1 / V' s)), mul_comm, pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul a2 b2 (by positivity) hS) (abs_nonneg _)
  -- the forcing term
  have hG : ∀ t ∈ Icc 0 T, ∫ s in (0 : ℝ)..t, |g s| ≤ |r₁| * S ^ 2 * Φ t + δ := by
    intro t ht
    have ig := (sub_int hg le_rfl ht.1 ht.2).1
    have ip := (sub_int hp le_rfl ht.1 ht.2).1
    have h1 : ∫ s in (0 : ℝ)..t, |g s| ≤ ∫ s in (0 : ℝ)..t, (|r₁| * S ^ 2 * φ s + |p s|) := by
      refine intervalIntegral.integral_mono_on ht.1 ig.abs
        (((hφ.intervalIntegrable _ _).const_mul _).add ip.abs) fun s hs => ?_
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hinv s ⟨hs.1, hs.2.trans ht.2⟩) (abs_nonneg _)
    rw [intervalIntegral.integral_add ((hφ.intervalIntegrable _ _).const_mul _) ip.abs,
      intervalIntegral.integral_const_mul] at h1
    have h2 : ∫ s in (0 : ℝ)..t, |p s| ≤ ∫ s in (0 : ℝ)..T, |p s| :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun s => abs_nonneg _) hp.abs
    linarith
  -- the driver in terms of the forcing
  have hWt : ∀ t ∈ Icc 0 T, |W t - W' t| ≤ (1 + r₀) * (2 * δ + |r₁| * S ^ 2 * Φ t) := by
    intro t ht
    have ig := (sub_int hg le_rfl ht.1 ht.2).1
    have hd : ∀ r ∈ Icc 0 T, U r - U' r = x₀ +
        ∫ s in (0 : ℝ)..r, ((2 + r₀) * (1 / U s - 1 / U' s) + g s) := by
      intro r hr
      have e : (fun s => (2 + r₀) * (1 / U s - 1 / U' s) + g s) = fun s =>
          2 * (1 / U s - 1 / U' s) + ((r₀ / U s + r₁ / V s + p s) - (r₀ / U' s + r₁ / V' s)) := by
        funext s; simp only [g]; ring
      rw [e, intervalIntegral.integral_add (((hU.int r hr.1).sub (hU'.int r hr.1)).const_mul 2)
          ((hW.int r hr.1).sub (hW'.int r hr.1)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hU.int r hr.1) (hU'.int r hr.1),
        intervalIntegral.integral_sub (hW.int r hr.1) (hW'.int r hr.1), hU.eq r hr.1, hU'.eq r hr.1,
        hW.eq r hr.1, hW'.eq r hr.1]
      ring
    have hWd : W t - W' t = -(r₀ * (∫ s in (0 : ℝ)..t, (1 / U s - 1 / U' s)) +
        ∫ s in (0 : ℝ)..t, g s) := by
      have e : (fun s => (r₀ / U s + r₁ / V s + p s) - (r₀ / U' s + r₁ / V' s)) = fun s =>
          r₀ * (1 / U s - 1 / U' s) + g s := by funext s; simp only [g]; ring
      have h1 := intervalIntegral.integral_sub (hW.int t ht.1) (hW'.int t ht.1)
      rw [e, intervalIntegral.integral_add (((hU.int t ht.1).sub (hU'.int t ht.1)).const_mul _) ig,
        intervalIntegral.integral_const_mul] at h1
      rw [h1, hW.eq t ht.1, hW'.eq t ht.1]; ring
    have hUA := cmp2 (c := 2 + r₀) (u := x₀) (T := T) (by linarith) hx₀ hU.pos hU'.pos
      (hU.int T hT) (hU'.int T hT) hg hd t ht
    have hdt := hd t ht
    rw [intervalIntegral.integral_add (((hU.int t ht.1).sub (hU'.int t ht.1)).const_mul _) ig,
      intervalIntegral.integral_const_mul] at hdt
    have hgA := intervalIntegral.abs_integral_le_integral_abs (f := g) (μ := volume) ht.1
    have hGt := hG t ht
    set Q := ∫ s in (0 : ℝ)..t, (1 / U s - 1 / U' s)
    set J := ∫ s in (0 : ℝ)..t, g s
    set A := x₀ + ∫ s in (0 : ℝ)..t, |g s| with hA
    have hA0 : 0 ≤ A := (abs_nonneg _).trans hUA
    have hQ : |Q| ≤ A := by
      have h1 : |(2 + r₀) * Q| ≤ 2 * A := by
        have h2 : (2 + r₀) * Q = (U t - U' t) - (x₀ + J) := by linarith
        have h3 : |x₀ + J| ≤ A := (abs_add_le _ _).trans (by rw [abs_of_nonneg hx₀]; linarith)
        rw [h2]; exact (abs_sub _ _).trans (by linarith)
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 + r₀)] at h1
      nlinarith [mul_nonneg h0 (abs_nonneg Q)]
    have hAle : A ≤ 2 * δ + |r₁| * S ^ 2 * Φ t := by linarith
    calc |W t - W' t| ≤ r₀ * A + A := by
          rw [hWd, abs_neg]
          refine (abs_add_le _ _).trans (add_le_add ?_ (by linarith))
          rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hQ h0
      _ = (1 + r₀) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAle (by linarith)
  have hK : 0 ≤ rateK r₀ r₁ S := by unfold rateK; positivity
  have hgr := gronwall (T := T) (c := (3 + 2 * r₀) * δ) hφ hK (fun t ht => by
    have e : V t - V' t = (x₁ - 1) - (W t - W' t) + 2 * ∫ s in (0 : ℝ)..t, (1 / V s - 1 / V' s) := by
      rw [intervalIntegral.integral_sub (hV.int t ht.1) (hV'.int t ht.1), hV.eq t ht.1, hV'.eq t ht.1]
      ring
    have h1 : |∫ s in (0 : ℝ)..t, (1 / V s - 1 / V' s)| ≤ S ^ 2 * Φ t := by
      refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht.1 ((hV.int t ht.1).sub (hV'.int t ht.1)).abs
        ((hφ.intervalIntegrable _ _).const_mul _) fun s hs => hinv s ⟨hs.1, hs.2.trans ht.2⟩
    have h2 := hWt t ht
    change |V t - V' t| ≤ _
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 := abs_sub (x₁ - 1) (W t - W' t)
    rw [abs_mul 2, abs_two]
    change _ ≤ (3 + 2 * r₀) * δ + rateK r₀ r₁ S * Φ t
    unfold rateK
    nlinarith)
  intro t ht
  have hb : ∀ s ∈ Icc 0 T, φ s ≤ (3 + 2 * r₀) * δ * Real.exp (rateK r₀ r₁ S * T) := fun s hs =>
    (hgr s hs).trans (by gcongr; exact hs.2)
  have hΦ : Φ t ≤ (3 + 2 * r₀) * δ * Real.exp (rateK r₀ r₁ S * T) * T := by
    have h1 : Φ t ≤ ∫ s in (0 : ℝ)..t, (3 + 2 * r₀) * δ * Real.exp (rateK r₀ r₁ S * T) :=
      intervalIntegral.integral_mono_on ht.1 (hφ.intervalIntegrable _ _) intervalIntegrable_const
        fun s hs => hb s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  refine (hWt t ht).trans ?_
  calc (1 + r₀) * (2 * δ + |r₁| * S ^ 2 * Φ t) ≤ (1 + r₀) * (2 * δ + |r₁| * S ^ 2 *
        ((3 + 2 * r₀) * δ * Real.exp (rateK r₀ r₁ S * T) * T)) := by gcongr
    _ = _ := by unfold cW; ring

end IGBlueprint.Lib.ExtYuFlow
