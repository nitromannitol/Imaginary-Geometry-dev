import IGBlueprint.Lib.N25_2Turn

/-!
# Node 25.2, clause two

On the window `W = B(z, Rₙ)` (inside `Uₙ`) with bumps of radius `δ = Rₙ / 2`:

`tv(proper, plane) ≤ √(exp(p² K₀ / N) − 1) + c₁ √propV / ∫ψ + c₁ √planeV / ∫ψ`

(`tv_phase_mix` with a dyadic cut-off of depth `N`, and `side_bound` on both sides against the
phased Dirichlet noise of `W`); the last two terms are `O(δ^{-1/2})` (`tendsto_side`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Real Topology

namespace IGBlueprint.Lib.N25_2

open IGBlueprint LQGMetric LQGMetric.GM InteractingSLE.GFF QuantumZipper QuantumZipper.K3

/-- `c₁ √V(δ) / ∫ψ_δ → 0` when `V(δ) = O(δ³)`. -/
theorem tendsto_side {c₁ A δ₀ : ℝ} (hc₁ : 0 ≤ c₁) (hA : 0 ≤ A) (V : ℝ → ℝ) (hδ₀ : 1 ≤ δ₀)
    (hV : ∀ δ, δ₀ ≤ δ → V δ ≤ A * δ ^ 3) :
    Tendsto (fun δ => c₁ * Real.sqrt (V δ) / (∫ x, prof δ x)) atTop (𝓝 0) := by
  have hI₁ := integral_prof_one_pos
  set I₁ := ∫ x, prof 1 x
  have hg : Tendsto (fun δ : ℝ => c₁ * Real.sqrt A / I₁ * (Real.sqrt δ)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul
      (c₁ * Real.sqrt A / I₁)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun δ => ?_) ?_ hg
  · rcases le_or_gt δ 0 with hδ | hδ
    · have : ∫ x, prof δ x = 0 ∨ 0 ≤ ∫ x, prof δ x := Or.inr (integral_nonneg (prof_nonneg δ))
      exact div_nonneg (mul_nonneg hc₁ (Real.sqrt_nonneg _)) (integral_nonneg (prof_nonneg δ))
    · exact div_nonneg (mul_nonneg hc₁ (Real.sqrt_nonneg _)) (integral_prof_pos hδ).le
  · filter_upwards [eventually_ge_atTop δ₀] with δ hδ
    have hδ0 : 0 < δ := by linarith
    rw [integral_prof hδ0.le]
    have h1 : Real.sqrt (V δ) ≤ Real.sqrt A * (δ * Real.sqrt δ) := by
      refine (Real.sqrt_le_sqrt (hV δ hδ)).trans (le_of_eq ?_)
      rw [show A * δ ^ 3 = A * (δ ^ 2 * δ) by ring, Real.sqrt_mul hA,
        Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ0.le]
    have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ0
    have hss : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ0.le
    calc c₁ * Real.sqrt (V δ) / (δ ^ 2 * I₁)
        ≤ c₁ * (Real.sqrt A * (δ * Real.sqrt δ)) / (δ ^ 2 * I₁) := by gcongr
      _ = c₁ * Real.sqrt A / I₁ * (Real.sqrt δ)⁻¹ := by
          have hδ2 : δ ^ 2 = δ * (Real.sqrt δ * Real.sqrt δ) := by rw [hss]; ring
          rw [hδ2]
          field_simp

theorem logBallConst_nonneg : 0 ≤ logBallConst :=
  setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _

theorem propV_le {r L C J : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hC : 0 ≤ C) (hJ : 0 ≤ J) {δ : ℝ}
    (hδ : max 1 (3 * r + 1) ≤ δ) :
    propV r δ L C J ≤ (18 * π * r ^ 2 * J + (12 * C * L * r * π) ^ 2) * δ ^ 3 := by
  have h1 : 1 ≤ δ := (le_max_left _ _).trans hδ
  have h2 : 3 * r + 1 ≤ δ := (le_max_right _ _).trans hδ
  have hδ0 : 0 < δ := by linarith
  unfold propV
  have ht : 0 ≤ C * (L / δ * (3 * r)) * ((3 * r + 1 + δ) ^ 2 * π) := by positivity
  have ht2 : C * (L / δ * (3 * r)) * ((3 * r + 1 + δ) ^ 2 * π) ≤ 12 * C * L * r * π * δ := by
    have hsq : (3 * r + 1 + δ) ^ 2 ≤ 4 * δ ^ 2 := by nlinarith
    have e : C * (L / δ * (3 * r)) * ((3 * r + 1 + δ) ^ 2 * π) =
        3 * C * L * r * π * (3 * r + 1 + δ) ^ 2 / δ := by field_simp
    rw [e, div_le_iff₀ hδ0]
    have : 0 ≤ 3 * C * L * r * π := by positivity
    nlinarith
  have hsq2 : (C * (L / δ * (3 * r)) * ((3 * r + 1 + δ) ^ 2 * π)) ^ 2 ≤
      (12 * C * L * r * π) ^ 2 * δ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ht ht2 2
  have hd : δ ^ 2 ≤ δ ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have h3 : 2 * π * (3 * r) ^ 2 * (δ ^ 2 * J) ≤ 18 * π * r ^ 2 * J * δ ^ 3 := by
    have : 0 ≤ 18 * π * r ^ 2 * J := by positivity
    nlinarith
  have h4 : (12 * C * L * r * π) ^ 2 * δ ^ 2 ≤ (12 * C * L * r * π) ^ 2 * δ ^ 3 :=
    mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  nlinarith

theorem planeV_le {z : ℂ} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) {δ : ℝ}
    (hδ : max 1 (‖z‖ + 3 * r + 1) ≤ δ) :
    planeV z r δ L ≤ ((3 * r * L) ^ 2 * (4 * π) * (16 * π + logBallConst)) * δ ^ 3 := by
  have h1 : 1 ≤ δ := (le_max_left _ _).trans hδ
  have h2 : ‖z‖ + 3 * r + 1 ≤ δ := (le_max_right _ _).trans hδ
  have hδ0 : 0 < δ := by linarith
  have hlb := logBallConst_nonneg
  unfold planeV
  set Rr := ‖z‖ + 3 * r + 1 + δ
  have hR0 : 0 ≤ Rr := by positivity
  have hR : Rr ≤ 2 * δ := by simp only [Rr]; linarith
  have ha : L / δ * (3 * r) * (L / δ * (3 * r)) = (3 * r * L) ^ 2 / δ ^ 2 := by
    field_simp
  rw [ha]
  have hb : π * Rr ^ 2 ≤ 4 * π * δ ^ 2 := by
    have : Rr ^ 2 ≤ 4 * δ ^ 2 := by nlinarith
    nlinarith [Real.pi_pos]
  have hc : 2 * Rr * (π * Rr ^ 2) + logBallConst ≤ (16 * π + logBallConst) * δ ^ 3 := by
    have h3 : Rr ^ 3 ≤ 8 * δ ^ 3 := by
      have := pow_le_pow_left₀ hR0 hR 3
      nlinarith
    have hd : 1 ≤ δ ^ 3 := one_le_pow₀ h1
    have e : 2 * Rr * (π * Rr ^ 2) = 2 * π * Rr ^ 3 := by ring
    rw [e]
    nlinarith [Real.pi_pos]
  have hpos1 : 0 ≤ (3 * r * L) ^ 2 / δ ^ 2 := by positivity
  have hpos2 : 0 ≤ π * Rr ^ 2 := by positivity
  have hpos3 : 0 ≤ 2 * Rr * (π * Rr ^ 2) + logBallConst := by positivity
  calc (3 * r * L) ^ 2 / δ ^ 2 * (π * Rr ^ 2) * (2 * Rr * (π * Rr ^ 2) + logBallConst)
      ≤ (3 * r * L) ^ 2 / δ ^ 2 * (4 * π * δ ^ 2) * ((16 * π + logBallConst) * δ ^ 3) := by
        gcongr
    _ = _ := by field_simp

/-- **Clause two of node 25.2.** -/
theorem clause_two {g : Gauge} (hg : g.plane) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (U : ℕ → Window) (m : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hU : ∀ n, Greenian (U n) ∧ Harmonic (points (U n)) (m n) ∧ ball z (R n) ⊆ points (U n))
    (hR : Tendsto R atTop atTop) (hC : ∃ C, ∀ n, ∀ w ∈ points (U n), |m n w| ≤ C) :
    Tendsto (fun n => tv (g.properLaw (U n) (m n) (win (ball z r)))
      (g.planeLaw (win (ball z r)))) atTop (𝓝 0) := by
  obtain ⟨C0, hC0⟩ := hC
  set C := max C0 0
  have hCn : 0 ≤ C := le_max_right _ _
  have hCb : ∀ n, ∀ w ∈ points (U n), |m n w| ≤ C := fun n w hw =>
    (hC0 n w hw).trans (le_max_left _ _)
  obtain ⟨L, hL0, hL⟩ := exists_lip
  obtain ⟨c₁, hc₁, hside⟩ := side_bound hr z
  obtain ⟨Kd, hKd0, hdy⟩ := exists_dyadic
  haveI := isProb_unif
  set B := win (ball z r)
  set p := period g
  set J₁ := ∫ x, prof 1 x ^ 2
  have hJ₁ : 0 ≤ J₁ := integral_nonneg fun x => sq_nonneg _
  have hBne : (points B).Nonempty := ⟨z, by rw [points_ballWin]; exact mem_ball_self hr⟩
  have hpin := N25_2Pin.measurable_pin hBne hg
  -- the bound at a fixed depth `N` and a large `n`
  have hbound : ∀ N : ℕ, 0 < N → ∀ n, max (6 * r + 2) (4 ^ N * r) < R n →
      tv (g.properLaw (U n) (m n) B) (g.planeLaw B) ≤
        Real.sqrt (Real.exp (p ^ 2 * (Kd / N)) - 1) +
        c₁ * Real.sqrt (propV r (R n / 2) L C J₁) / (∫ x, prof (R n / 2) x) +
        c₁ * Real.sqrt (planeV z r (R n / 2) L) / (∫ x, prof (R n / 2) x) := by
    intro N hN n hn
    have hn1 : 6 * r + 2 < R n := (le_max_left _ _).trans_lt hn
    have hn2 : 4 ^ N * r < R n := (le_max_right _ _).trans_lt hn
    obtain ⟨hGn, hmn, hballn⟩ := hU n
    set Rn := R n
    set δ := Rn / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    set W : Window := win (ball z Rn)
    have hWpts : points W = ball z Rn := points_ballWin z Rn
    have hWb : Bornology.IsBounded (points W) := by rw [hWpts]; exact isBounded_ball
    have hadm : ZBAdmissible W := zbAdmissible_of_isBounded hWb
    have hWU : W ≤ U n := fun x hx => hballn (by rw [← hWpts]; exact hx)
    have hBW : B ≤ W := fun x hx => by
      show x ∈ points W
      rw [hWpts]
      have : x ∈ points B := hx
      rw [points_ballWin] at this
      exact ball_subset_ball (by linarith) this
    have hK : ((famK z (3 * r) δ : Compacts ℂ) : Set ℂ) ⊆ (W : Set ℂ) := fun x hx => by
      show x ∈ points W
      rw [hWpts]
      have : x ∈ closedBall z (3 * r + 1 + δ) := hx
      exact closedBall_subset_ball (by simp only [δ]; linarith) this
    have hball : ball z (4 * r) ⊆ points W := by
      rw [hWpts]; exact ball_subset_ball (by linarith)
    have hWne : (points W).Nonempty := ⟨z, hball (mem_ball_self (by positivity))⟩
    haveI : IsProbabilityMeasure (gffLaw W fun _ => 0) :=
      isProbabilityMeasure_gffLaw hadm (m := fun _ => 0) locallyIntegrableOn_zero
    have hR : Measurable (restrictDist (D := W) B) := measurable_restrictDist B
    -- the dyadic cut-off
    obtain ⟨F, hF, hF1, hFE⟩ := hdy z r hr N hN
    have hFW : F ∈ zeroSpace (W : Set ℂ) := ⟨hF.1, hF.2.1, hF.2.2.trans (by
      show ball z (4 ^ N * r) ⊆ points W
      rw [hWpts]; exact ball_subset_ball hn2.le)⟩
    have hFE' : dirichletEnergyOn (W : Set ℂ) F ≤ Kd / N := by
      rw [energy_eq_of_tsupport_subset hFW.2.2, ← energy_eq_of_tsupport_subset hF.2.2]
      exact hFE
    have hF1' : ∀ w ∈ points B, F w = 1 := fun w hw => hF1 w (by rwa [points_ballWin] at hw)
    -- the middle law
    set M := ((gffLaw W fun _ => 0).prod unif).map fun q => phased g (restrictDist B q.1) q.2
    -- the proper side
    have hml : LocallyIntegrableOn (m n) (points (U n)) :=
      (continuousOn_of_harmonic hmn).locallyIntegrableOn (U n).isOpen.measurableSet
    haveI := isProbabilityMeasure_gffLaw hGn.2 hml
    obtain ⟨Z, K, hZm, hKm, hZ, hind, hharm, hdec⟩ := proper_markov hGn.2 hmn hWU
    have hpropEq : g.properLaw (U n) (m n) B =
        (gffLaw (U n) (m n)).map fun T => g.pin (restrictDist B (Z T + K T)) := by
      unfold Gauge.properLaw
      congr 1
      funext T
      unfold Gauge.localize
      rw [restrictField_eq (hBW.trans hWU), ← restrictDist_restrictDist hBW hWU,
        ← restrictField_eq hWU, hdec]
    have h1 := tv_phase_mix hBne hadm hWne hg hFW hF1' hBW hZm hKm hZ hind
    have h1' : Real.sqrt (Real.exp (p ^ 2 * dirichletEnergyOn (W : Set ℂ) F) - 1) ≤
        Real.sqrt (Real.exp (p ^ 2 * (Kd / N)) - 1) := by
      refine Real.sqrt_le_sqrt ?_
      have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hFE' (sq_nonneg p))
      linarith
    have h2 := hside W δ hδ hK hball hadm hg hZm hKm hZ hind hharm (propV r δ L C J₁)
      (fun y hy => proper_var hδ hK hGn.2 hmn (hCb n) hWU hL hL0 hr.le hZ hind hdec hy)
    -- the plane side
    obtain ⟨Ω, _, P, _, h, Z', K', hh, hZ'm, hK'm, hZ', hind', hharm', hsplit⟩ :=
      exists_plane_split hWb
    have hplaneEq : g.planeLaw B =
        (P.prod unif).map fun q => phased g (restrictDist B (Z' q.1 + K' q.1)) q.2 := by
      rw [planeLaw_eq hBne hg hh]
      have e1 : (P.map fun ω => restrictDist B (h ω)) =
          P.map fun ω => restrictDist B (Z' ω + K' ω) := by
        congr 1
        funext ω
        rw [← hsplit ω, restrictDist_restrictDist hBW le_top]
      rw [e1]
      have hm1 : Measurable fun ω => restrictDist B (Z' ω + K' ω) := by
        haveI := measurableAdd₂_fld (U := W)
        exact hR.comp (hZ'm.add hK'm)
      have := Measure.map_prod_map P unif hm1 measurable_id
      rw [Measure.map_id] at this
      rw [this, Measure.map_map (g := fun p : Fld B × ℝ => g.pin (shift p.1 (period g * p.2)))
        (measurable_phased hBne hg) (hm1.prodMap measurable_id)]
      rfl
    have h3 := hside W δ hδ hK hball hadm hg hZ'm hK'm hZ' hind' hharm' (planeV z r δ L)
      (fun y hy => plane_var hδ hK hh hZ' hind' hsplit hL hL0 hr.le hy)
    -- assembling
    rw [hpropEq, hplaneEq]
    set A := (gffLaw (U n) (m n) |>.prod unif).map fun q =>
      phased g (restrictDist B (Z q.1 + K q.1)) q.2
    calc _ ≤ tv ((gffLaw (U n) (m n)).map fun T => g.pin (restrictDist B (Z T + K T))) A +
          tv A ((P.prod unif).map fun q => phased g (restrictDist B (Z' q.1 + K' q.1)) q.2) :=
          tv_triangle
      _ ≤ tv ((gffLaw (U n) (m n)).map fun T => g.pin (restrictDist B (Z T + K T))) A +
          (tv A M + tv M ((P.prod unif).map fun q =>
            phased g (restrictDist B (Z' q.1 + K' q.1)) q.2)) := by
          gcongr; exact tv_triangle
      _ ≤ _ := by
          rw [tv_comm M]
          have := h1.trans h1'
          have h2' : tv A M ≤ c₁ * Real.sqrt (propV r δ L C J₁) / (∫ x, prof δ x) := h2
          have h3' : tv ((P.prod unif).map fun q =>
              phased g (restrictDist B (Z' q.1 + K' q.1)) q.2) M ≤
              c₁ * Real.sqrt (planeV z r δ L) / (∫ x, prof δ x) := h3
          calc _ ≤ Real.sqrt (Real.exp (p ^ 2 * (Kd / N)) - 1) +
                (c₁ * Real.sqrt (propV r δ L C J₁) / (∫ x, prof δ x) +
                  c₁ * Real.sqrt (planeV z r δ L) / (∫ x, prof δ x)) :=
                add_le_add this (add_le_add h2' h3')
            _ = _ := by ring
  -- the limit
  have hR2 : Tendsto (fun n => R n / 2) atTop atTop := hR.atTop_div_const two_pos
  have hT1 := (tendsto_side hc₁ (by positivity : (0 : ℝ) ≤ 18 * π * r ^ 2 * J₁ +
      (12 * C * L * r * π) ^ 2) (fun δ => propV r δ L C J₁) (le_max_left 1 (3 * r + 1))
      fun δ hδ => propV_le hr hL0 hCn hJ₁ hδ).comp hR2
  have hT2 := (tendsto_side hc₁ (by
      have := logBallConst_nonneg
      positivity : (0 : ℝ) ≤ (3 * r * L) ^ 2 * (4 * π) * (16 * π + logBallConst))
      (fun δ => planeV z r δ L) (le_max_left 1 (‖z‖ + 3 * r + 1))
      fun δ hδ => planeV_le hr hL0 hδ).comp hR2
  have hT0 : Tendsto (fun N : ℕ => Real.sqrt (Real.exp (p ^ 2 * (Kd / N)) - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => Kd / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat Kd
    have h1' : Tendsto (fun N : ℕ => p ^ 2 * (Kd / (N : ℝ))) atTop (𝓝 0) := by
      simpa using h1.const_mul (p ^ 2)
    have h2 := ((Real.continuous_exp.tendsto 0).comp h1').sub_const 1
    have h3 := (Real.continuous_sqrt.tendsto _).comp h2
    simp only [Real.exp_zero, sub_self, Real.sqrt_zero] at h3
    exact h3
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le tv_nonneg,
    fun a ha => ?_⟩
  obtain ⟨N₀, hN₀⟩ := (tendsto_order.1 hT0).2 (a / 3) (by positivity) |>.exists_forall_of_atTop
  set N := max N₀ 1
  have hN : 0 < N := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hNb := hN₀ N (le_max_left _ _)
  filter_upwards [(tendsto_order.1 hT1).2 (a / 3) (by positivity),
    (tendsto_order.1 hT2).2 (a / 3) (by positivity),
    hR.eventually_gt_atTop (max (6 * r + 2) (4 ^ N * r))] with n hn1 hn2 hn3
  have := hbound N hN n hn3
  simp only [Function.comp_apply] at hn1 hn2
  have hs := add_lt_add (add_lt_add hNb hn1) hn2
  calc _ ≤ _ := this
    _ < a / 3 + a / 3 + a / 3 := hs
    _ = a := by ring

end IGBlueprint.Lib.N25_2
