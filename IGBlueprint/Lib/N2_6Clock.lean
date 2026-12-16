import IGBlueprint.Lib.N2_6Contact

/-!
# Node 2.6: the companion process and the left offset estimate

* Step 1 of the clock bound: every left force process is a companion on an infinite lifetime
  (continuous, nonincreasing, left of the driver), `companion_of_path`, `ae_companion`; with it
  `ClockBound` reduces to the Markov bound alone (`clockBound_of_markov`).
* The left offset terms of the printed proof (IG.tex 1053-1063): the correction
  `p x^{p-1} |l| ε/(D M G)` of an inner left mark is at most half of the main drift
  `(qp/2) x^{p-1} br/(NM)` when the mark is far from the driver (`D ≥ θ N`), and otherwise at most
  `|l|/2 · p ((1-e)/(1+θ))^{p-1} (-e')`, `e = ε/G`, whose time integral is bounded because `e`
  is nonincreasing (`left_offset_split`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_6

open IGBlueprint

/-! ### Step 1: the companion -/

/-- **A left force process is a companion** on an infinite lifetime: continuous, nonincreasing
(its equation has integrand `2/(V - W) ≤ 0`), and left of the driver. -/
theorem companion_of_path {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (hl : a.life = ⊤) (j : Fin w.left.length) :
    Continuous (a.V .left j) ∧ Antitone (a.V .left j) ∧ ∀ t, a.V .left j t ≤ a.W t := by
  obtain ⟨-, -, -, -, hvLc, -, -, hLle, -, -, hintL, -, -, hvLeq, -⟩ := hp
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life := fun t => by rw [hl]; exact ENNReal.coe_lt_top
  have huniv : {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} = univ := eq_univ_of_forall hlt
  rw [huniv] at hvLc
  have hle : ∀ t, a.V .left j t ≤ a.W t := fun t => hLle t (hlt t) j
  refine ⟨continuousOn_univ.1 (hvLc j), fun s t hst => ?_, hle⟩
  set g : ℝ → ℝ := fun u => 2 / (a.V .left j u.toNNReal - a.W u.toNNReal) with hg
  have hgi : ∀ t : ℝ≥0, IntervalIntegrable g volume 0 t := by
    intro t
    have h1 := (hintL t (hlt t) j).const_mul (-2)
    have hfun : g = fun u => -2 * (a.W u.toNNReal - a.V .left j u.toNNReal)⁻¹ := by
      funext u
      simp only [hg]
      rw [div_eq_mul_inv, ← neg_sub, inv_neg]
      ring
    rw [hfun]
    exact h1
  have hsub := intervalIntegral.integral_interval_sub_left (hgi t) (hgi s)
  have hneg : ∫ u in (s : ℝ)..t, g u ≤ 0 := by
    have h0 : 0 ≤ ∫ u in (s : ℝ)..t, -g u :=
      intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hst) (fun u _ => by
        simp only [hg]
        rw [← neg_sub, div_neg, neg_neg]
        exact div_nonneg zero_le_two (sub_nonneg.2 (hle _)))
    rw [intervalIntegral.integral_neg] at h0
    linarith
  have e1 : a.V .left j s = w.xL j + ∫ u in (0 : ℝ)..s, g u := hvLeq s (hlt s) j
  have e2 : a.V .left j t = w.xL j + ∫ u in (0 : ℝ)..t, g u := hvLeq t (hlt t) j
  linarith

/-- The companion property almost surely on a run. -/
theorem ae_companion {q : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
    (hR : Runs q w e.law X) (j : Fin w.left.length) :
    ∀ᵐ ω ∂e.law, (X ω).life = ⊤ →
      Continuous ((X ω).V .left j) ∧ Antitone ((X ω).V .left j) ∧
        ∀ t, (X ω).V .left j t ≤ (X ω).W t := by
  obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
  obtain ⟨-, hevo⟩ := hEv
  filter_upwards [hevo.2.2.2.2] with ω hp hl
  exact companion_of_path (a := (X ω).toDrive) hp hl j

/-- **`ClockBound` from the Markov bound** with the left force process `j` as companion. -/
theorem clockBound_of_markov {q : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
    (hR : Runs q w e.law X) (i : ℕ) (j : Fin w.left.length) (C : ℝ)
    (hC : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ≥0, ∀ M : ℝ, 0 < M →
      e.law {ω | (X ω).life = ⊤ ∧
        clockEvent (X ω).W ((X ω).V .right i) ((X ω).V .left j) ε T M} ≤
          ENNReal.ofReal (C / M)) :
    ClockBound e.law X i :=
  ⟨fun ω => (X ω).V .left j, C, ae_companion hR j, hC⟩

/-! ### The left offset estimate -/

/-- **Left offsets.** An inner left mark of weight `l` at distance `D` from the driver and offset
`ε` from the companion (`M = D + ε`, `G = N + M`, `x = N/G`) adds `p x^{p-1} |l| ε/(D M G)` to the
drift of `x^p`. If `4|l| ≤ θ q m` and `m ≤ br`, this is at most half of the main drift
`(qp/2) x^{p-1} br/(NM)` plus `|l|/2 · p ((1 - e)/(1+θ))^{p-1} (-e')`, where `e = ε/G` and
`-e' = 2ε/(DMG) + e G'/G` (`G' ≥ 0`). -/
theorem left_offset_split {q l m br p θ N D ε M G G' : ℝ} (hq : 0 < q) (hm : 0 < m)
    (hbr : m ≤ br) (hp0 : 0 < p) (hp1 : p ≤ 1) (hθ : 0 < θ) (hθl : 4 * |l| ≤ θ * (q * m))
    (hN : 0 < N) (hD : 0 < D) (hε : 0 ≤ ε) (hG' : 0 ≤ G') (hM : M = D + ε) (hG : G = N + M) :
    p * (N / G) ^ (p - 1) * (|l| * ε / (D * M * G)) ≤
      q * p / 4 * (N / G) ^ (p - 1) * br / (N * M) +
        |l| / 2 * (p * ((1 - ε / G) / (1 + θ)) ^ (p - 1) *
          (2 * ε / (D * M * G) + ε / G * G' / G)) := by
  have hMpos : 0 < M := by rw [hM]; linarith
  have hGpos : 0 < G := by rw [hG]; linarith
  have hbr0 : 0 < br := lt_of_lt_of_le hm hbr
  have hεG : ε ≤ G := by rw [hG, hM]; linarith
  have h1e : 1 - ε / G = (N + D) / G := by
    rw [eq_div_iff hGpos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hGpos.ne', hG, hM]
    ring
  have hbpos : 0 < (1 - ε / G) / (1 + θ) := by rw [h1e]; positivity
  have hT1 : 0 ≤ q * p / 4 * (N / G) ^ (p - 1) * br / (N * M) := by
    have := Real.rpow_nonneg (div_nonneg hN.le hGpos.le) (p - 1)
    positivity
  have hT2 : 0 ≤ |l| / 2 * (p * ((1 - ε / G) / (1 + θ)) ^ (p - 1) *
      (2 * ε / (D * M * G) + ε / G * G' / G)) := by
    have := Real.rpow_nonneg hbpos.le (p - 1)
    positivity
  rcases le_or_gt (θ * N) D with h | h
  · have hA : 4 * |l| ≤ θ * (q * br) :=
      hθl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr hq.le) hθ.le)
    have key : |l| * ε / (D * M * G) ≤ q / 4 * br / (N * M) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have i1 := mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ ε * (N * M))
      have i2 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ q * br * ε * M)
      have i3 := mul_le_mul_of_nonneg_right hεG (by positivity : (0 : ℝ) ≤ q * br * D * M)
      nlinarith [i1, i2, i3]
    have hxp := Real.rpow_nonneg (div_nonneg hN.le hGpos.le) (p - 1)
    calc p * (N / G) ^ (p - 1) * (|l| * ε / (D * M * G))
          ≤ p * (N / G) ^ (p - 1) * (q / 4 * br / (N * M)) :=
            mul_le_mul_of_nonneg_left key (mul_nonneg hp0.le hxp)
      _ = q * p / 4 * (N / G) ^ (p - 1) * br / (N * M) := by ring
      _ ≤ _ := le_add_of_nonneg_right hT2
  · have hx1 : (1 - ε / G) / (1 + θ) ≤ N / G := by
      rw [h1e, div_div, div_le_div_iff₀ (by positivity) hGpos]
      have := mul_le_mul_of_nonneg_right (show N + D ≤ N * (1 + θ) by linarith) hGpos.le
      nlinarith [this]
    have hxle : (N / G) ^ (p - 1) ≤ ((1 - ε / G) / (1 + θ)) ^ (p - 1) :=
      Real.rpow_le_rpow_of_nonpos hbpos hx1 (by linarith)
    have he' : 2 * ε / (D * M * G) ≤ 2 * ε / (D * M * G) + ε / G * G' / G :=
      le_add_of_nonneg_right (by positivity)
    have hb' := Real.rpow_nonneg hbpos.le (p - 1)
    calc p * (N / G) ^ (p - 1) * (|l| * ε / (D * M * G))
          = |l| / 2 * (p * (N / G) ^ (p - 1) * (2 * ε / (D * M * G))) := by ring
      _ ≤ |l| / 2 * (p * ((1 - ε / G) / (1 + θ)) ^ (p - 1) *
            (2 * ε / (D * M * G) + ε / G * G' / G)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hxle hp0.le) he' (by positivity)
            (mul_nonneg hp0.le hb')
      _ ≤ _ := le_add_of_nonneg_left hT1

end IGBlueprint.Lib.N2_6
