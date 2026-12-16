import IGBlueprint.Lib.N2_6Gen

/-!
# Node 2.6: the bounds that turn optional stopping into a clock moment

* `obs_le`: at a configuration with `0 ≤ N ≤ G`, right offsets in `[0, G]` and `η ≤ 1`, the
  observable is at most `1 + Σ|ρ_i| + k log G`.
* `le_obs`: in the region, with the left marks right of the outer left mark, the observable is at
  least `-Σ (|l_j|/2)(1+θ) + k log G`.
* `clock_le_obs`: hence `k (log G - log G₀) ≤ obs - obs₀ + C₀` with
  `C₀ = 1 + Σ|ρ_i| + Σ (|l_j|/2)(1+θ)`, uniform in `η`.
* `clockBound_of_seq`: `ClockBound` from a sequence of measurable variables with a uniform first
  moment that eventually dominate the clock on the clock event (no measurability of the clock at
  the exit time is needed; continuity from below of the outer measure is used).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_6

open IGBlueprint

section Bounds

variable {nL nR : ℕ} (D : ObsData nL nR)

/-- **Upper bound for the observable.** -/
theorem obs_le (hp : 0 < D.p) (hη0 : 0 ≤ D.η) (hη1 : D.η ≤ 1) (hθ : 0 < D.θ)
    {z : Co nL nR × ℝ} (hG : 0 < oG D z) (hN0 : 0 ≤ oN D z) (hN1 : oN D z ≤ oG D z)
    (hR : ∀ i, 0 ≤ oP D z - z.1.2.2 i ∧ oP D z - z.1.2.2 i ≤ oG D z)
    (hL : ∀ j, z.1.2.1 j ≤ oP D z) :
    obs D z ≤ 1 + ∑ i, |D.ρ i| + D.k * Real.log (oG D z) := by
  have hGdef : oG D z = oP D z - oM D z := rfl
  have h1 : (oN D z / oG D z) ^ D.p ≤ 1 :=
    Real.rpow_le_one (div_nonneg hN0 hG.le) ((div_le_one hG).2 hN1) hp.le
  have h2 : ∀ i, |D.ρ i| / 2 * (2 * (((oP D z - z.1.2.2 i) / oG D z + D.η) / 2) ^ D.p) ≤
      |D.ρ i| := by
    intro i
    have hb0 : 0 ≤ ((oP D z - z.1.2.2 i) / oG D z + D.η) / 2 := by
      have := div_nonneg (hR i).1 hG.le
      linarith
    have hb1 : ((oP D z - z.1.2.2 i) / oG D z + D.η) / 2 ≤ 1 := by
      have := (div_le_one hG).2 (hR i).2
      linarith
    have hpow := Real.rpow_le_one hb0 hb1 hp.le
    have ha := abs_nonneg (D.ρ i)
    nlinarith [mul_le_mul_of_nonneg_left hpow ha]
  have h3 : ∀ j, 0 ≤ |D.l j| / 2 * (1 + D.θ) *
      (((1 - (z.1.2.1 j - oM D z) / oG D z) / (1 + D.θ)) ^ D.p) := by
    intro j
    have hle : (z.1.2.1 j - oM D z) / oG D z ≤ 1 := by
      rw [div_le_one hG, hGdef]
      linarith [hL j]
    have hc : 0 ≤ (1 - (z.1.2.1 j - oM D z) / oG D z) / (1 + D.θ) :=
      div_nonneg (by linarith) (by linarith)
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.rpow_nonneg hc _)
  have hs2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  have hs3 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => h3 j
  unfold obs
  linarith

/-- **Lower bound for the observable.** -/
theorem le_obs (hp : 0 < D.p) (hθ : 0 < D.θ) {z : Co nL nR × ℝ} (hz : z ∈ obsRegion D)
    (hL : ∀ j, oM D z ≤ z.1.2.1 j) :
    -(∑ j, |D.l j| / 2 * (1 + D.θ)) + D.k * Real.log (oG D z) ≤ obs D z := by
  obtain ⟨hG, hN, hRz, hLz⟩ := hz
  have hGdef : oG D z = oP D z - oM D z := rfl
  have h1 : 0 ≤ (oN D z / oG D z) ^ D.p := Real.rpow_nonneg (div_nonneg hN.le hG.le) _
  have h2 : ∀ i, 0 ≤ |D.ρ i| / 2 * (2 * (((oP D z - z.1.2.2 i) / oG D z + D.η) / 2) ^ D.p) := by
    intro i
    have hb : 0 ≤ ((oP D z - z.1.2.2 i) / oG D z + D.η) / 2 := by
      have heq : (oP D z - z.1.2.2 i) / oG D z + D.η =
          (oP D z - z.1.2.2 i + D.η * oG D z) / oG D z := by
        rw [add_div, mul_div_cancel_right₀ _ hG.ne']
      rw [heq]
      exact div_nonneg (div_nonneg (hRz i).le hG.le) zero_le_two
    exact mul_nonneg (by positivity) (mul_nonneg zero_le_two (Real.rpow_nonneg hb _))
  have h3 : ∀ j, |D.l j| / 2 * (1 + D.θ) *
      (((1 - (z.1.2.1 j - oM D z) / oG D z) / (1 + D.θ)) ^ D.p) ≤ |D.l j| / 2 * (1 + D.θ) := by
    intro j
    have hε : 0 ≤ (z.1.2.1 j - oM D z) / oG D z := div_nonneg (sub_nonneg.2 (hL j)) hG.le
    have hle : (z.1.2.1 j - oM D z) / oG D z ≤ 1 := by
      rw [div_le_one hG, hGdef]
      linarith [hLz j]
    have hc0 : 0 ≤ (1 - (z.1.2.1 j - oM D z) / oG D z) / (1 + D.θ) :=
      div_nonneg (by linarith) (by linarith)
    have hc1 : (1 - (z.1.2.1 j - oM D z) / oG D z) / (1 + D.θ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hpow := Real.rpow_le_one hc0 hc1 hp.le
    have hA : 0 ≤ |D.l j| / 2 * (1 + D.θ) := mul_nonneg (by positivity) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hpow hA]
  have hs2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h2 i
  have hs3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 j
  unfold obs
  linarith

/-- **The clock is controlled by the increment of the observable**, with a constant uniform in
`η`. -/
theorem clock_le_obs (hp : 0 < D.p) (hη0 : 0 ≤ D.η) (hη1 : D.η ≤ 1) (hθ : 0 < D.θ)
    {z₀ z : Co nL nR × ℝ} (hG0 : 0 < oG D z₀) (hN0 : 0 ≤ oN D z₀) (hN1 : oN D z₀ ≤ oG D z₀)
    (hR0 : ∀ i, 0 ≤ oP D z₀ - z₀.1.2.2 i ∧ oP D z₀ - z₀.1.2.2 i ≤ oG D z₀)
    (hL0 : ∀ j, z₀.1.2.1 j ≤ oP D z₀) (hz : z ∈ obsRegion D) (hL : ∀ j, oM D z ≤ z.1.2.1 j) :
    D.k * (Real.log (oG D z) - Real.log (oG D z₀)) ≤
      obs D z - obs D z₀ + (1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ)) := by
  have h1 := obs_le D hp hη0 hη1 hθ hG0 hN0 hN1 hR0 hL0
  have h2 := le_obs D hp hθ hz hL
  nlinarith

end Bounds

/-- **`ClockBound` from an approximating sequence.** If for each `ε > 0` the variables `f ε n`
are measurable with first moment at most `C`, and on the clock event at level `M` they are
eventually at least `M`, then the clock bound holds with constant `C`. -/
theorem clockBound_of_seq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Stage}
    {i : ℕ} (VM : Ω → ℝ≥0 → ℝ) (C : ℝ)
    (hVM : ∀ᵐ ω ∂P, (X ω).life = ⊤ →
      Continuous (VM ω) ∧ Antitone (VM ω) ∧ ∀ t, VM ω t ≤ (X ω).W t)
    (f : ℝ → ℕ → Ω → ℝ) (hfm : ∀ ε : ℝ, 0 < ε → ∀ n, AEMeasurable (f ε n) P)
    (hmom : ∀ ε : ℝ, 0 < ε → ∀ n, ∫⁻ ω, ENNReal.ofReal (f ε n ω) ∂P ≤ ENNReal.ofReal C)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ (T : ℝ≥0) (M : ℝ), ∀ᵐ ω ∂P, (X ω).life = ⊤ →
      clockEvent (X ω).W ((X ω).V .right i) (VM ω) ε T M → ∀ᶠ n in atTop, M ≤ f ε n ω) :
    ClockBound P X i := by
  refine ⟨VM, C, hVM, fun ε hε T M hM => ?_⟩
  set A : ℕ → Set Ω := fun N => {ω | ∀ n, N ≤ n → M ≤ f ε n ω} with hA
  have hmono : Monotone A := fun N N' hNN' ω hω n hn => hω n (hNN'.trans hn)
  have hsub : P {ω | (X ω).life = ⊤ ∧
      clockEvent (X ω).W ((X ω).V .right i) (VM ω) ε T M} ≤ P (⋃ N, A N) := by
    refine measure_mono_ae ?_
    filter_upwards [hlim ε hε T M] with ω hω
    intro hmem
    obtain ⟨hl, hev⟩ := hmem
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω hl hev)
    exact mem_iUnion.2 ⟨N, hN⟩
  refine hsub.trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun N => ?_
  have hAN : A N ⊆ {ω | M ≤ f ε N ω} := fun ω hω => hω N le_rfl
  exact (measure_mono hAN).trans (tail_of_moment (hfm ε hε N) hM (hmom ε hε N))

end IGBlueprint.Lib.N2_6
