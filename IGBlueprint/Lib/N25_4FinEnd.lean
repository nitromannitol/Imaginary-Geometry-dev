import IGBlueprint.Lib.N25_4FinScale
import IGBlueprint.Lib.N26_1FinIndex

/-!
# Node 25.4: from the dyadic integrals to the boundary limit

`det_limit` is deterministic: a harmonic function whose bump fields at scale `2^{-(n+m)}`, divided
by `σ n`, have exponential integrals at most `e^{n+b}` near the wall tends to zero at the wall as
soon as `n σ n → 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_4Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm N25_1Fin N25_3Fin N22_1Fin N2_3
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos)

theorem harm_diff {U : Window} {k k' : Fld U} {W W' : Window} (hW : W ≤ W')
    (hk : HarmonicDist k (points W)) (hk' : HarmonicDist k' (points W')) :
    ∃ g, Harmonic (points W) g ∧ Represents (k - k') (points W) g := by
  obtain ⟨g, hg, hgr⟩ := hk
  obtain ⟨g', hg', hgr'⟩ := hk'
  have hg'W : Harmonic (points W) g' := fun z hz => hg' z (hW hz)
  refine ⟨fun z => g z - g' z, hg.sub hg'W, fun φ hφ => ?_⟩
  show k φ - k' φ = _
  have h1 := N26_1Fin.integrable_mul_test φ fun z hz => (hg z (hφ hz)).1.continuousAt
  have h2 := N26_1Fin.integrable_mul_test φ fun z hz => (hg'W z (hφ hz)).1.continuousAt
  rw [hgr φ hφ, hgr' φ (hφ.trans hW), ← integral_sub h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun z => (sub_mul _ _ _).symm)

/-- the additive constant of the logarithmic bound -/
def kap (m : ℕ) (b : ℝ) : ℝ :=
  b + Real.log (expNegInvGlue 1) - 2 * (m + 1) * Real.log (1 / 2) - Real.log bumpMass

theorem log_scale (m n : ℕ) (b : ℝ) :
    ((0 + 1) * n + b) + Real.log (expNegInvGlue 1) - Real.log ((tt m n / 2) ^ 2 * bumpMass) =
      (1 - 2 * Real.log (1 / 2)) * n + kap m b := by
  have h1 : tt m n / 2 = (1 / 2 : ℝ) ^ (n + m + 1) := by unfold tt; rw [pow_succ]; ring
  rw [h1, ← pow_mul, Real.log_mul (by positivity) bumpMass_pos.ne', Real.log_pow]
  unfold kap; push_cast; ring

variable {Ω : Type}

theorem det_limit {A A₂ : Ω → Window} {T : Ω → Fld ⊤} {x : Ω} (hAA : A x ≤ A₂ x) {g : ℂ → ℝ}
    (hg : Harmonic (points (A x)) g) (hrep : Represents (T x) (points (A x)) g) {q : ℂ} {R : ℝ}
    {m : ℕ} {σ : ℕ → ℝ} {b : ℝ} (hm : 7 * (1 / 2 : ℝ) ^ m ≤ 2 * R)
    (hag : A x ⊓ bW q (4 * R) = A₂ x ⊓ bW q (4 * R)) (hσ0 : ∀ n, 0 < σ n)
    (hσ : Tendsto (fun n : ℕ => σ n * ((1 - 2 * Real.log (1 / 2)) * n + kap m b)) atTop (𝓝 0))
    (hI : ∀ᶠ n : ℕ in atTop, ∫⁻ y in closedBall q (2 * R),
      ENNReal.ofReal (Real.exp |FF A₂ T q R m σ n (x, y)|) <
        ENNReal.ofReal (Real.exp ((0 + 1) * n + b)))
    {z : ℂ} (hz : z ∈ (points (A₂ x))ᶜ) (hzq : dist z q < R) :
    Tendsto (hvalue (T x)) (𝓝[points (A x)] z) (𝓝 0) := by
  set F := (points (A₂ x))ᶜ with hF
  have hFc : IsClosed F := (A₂ x).isOpen.isClosed_compl
  have hFne : F.Nonempty := ⟨z, hz⟩
  have hB : ∀ v, v ∈ points (A₂ x) → dist v q < 4 * R → v ∈ points (A x) := fun v hv hvq => by
    have h1 : v ∈ points (A₂ x ⊓ bW q (4 * R)) := ⟨hv, hvq⟩
    rw [← hag] at h1; exact h1.1
  -- the bound on one layer
  have hlayer : ∀ᶠ n : ℕ in atTop, ∀ w ∈ points (A x), dist w q < R → tt m n < infDist w F →
      infDist w F ≤ 2 * tt m n → |g w| ≤ σ n * ((1 - 2 * Real.log (1 / 2)) * n + kap m b) := by
    filter_upwards [hI] with n hn w hw hwq hd1 hd2
    have ht := tt_pos m n
    have htm := tt_le m n
    set t := tt m n with ht'
    have hout : ∀ v, dist v w < t → dist v q < 4 * R → v ∈ points (A x) := fun v hvw hvq => by
      refine hB v ?_ hvq
      by_contra hv
      have h1 : infDist w F ≤ dist w v := infDist_le_dist_of_mem hv
      rw [dist_comm] at h1; linarith
    have hs := hσ0 n
    have hg' : Harmonic (points (A x)) fun y => (σ n)⁻¹ * g y := by
      have h1 : InnerProductSpace.HarmonicOnNhd ((σ n)⁻¹ • g) (points (A x)) :=
        fun y hy => (hg y hy).const_smul
      exact h1
    have h1 := N26_2.abs_le_of_lintegral (A x).isOpen hg' (z := w) (δ := t / 2) (by positivity)
      (S := closedBall q (2 * R)) (F := fun y => FF A₂ T q R m σ n (x, y))
      (fun v hv => by
        rw [mem_closedBall] at hv
        exact hout v (by linarith) (by linarith [dist_triangle v w q]))
      (fun v hv => by
        rw [mem_closedBall] at hv ⊢
        linarith [dist_triangle v w q])
      (fun y hy => by
        rw [mem_closedBall] at hy
        have h2 : infDist w F ≤ infDist y F + dist w y := infDist_le_infDist_add_dist
        have h3 : infDist y F ≤ infDist w F + dist y w := infDist_le_infDist_add_dist
        rw [dist_comm w y] at h2
        have h4 : t / 2 ≤ infDist y F ∧ infDist y F ≤ 3 * t := ⟨by linarith, by linarith⟩
        have h5 : y ∈ closedBall q (2 * R) := by
          rw [mem_closedBall]; linarith [dist_triangle y w q]
        show FF A₂ T q R m σ n (x, y) = _
        unfold FF
        rw [ite_eq_left h4]
        rw [N26_2.bumpField_eq (dd_pos m n) (subset_univ _) (A x).isOpen hg hrep h5 fun v hv => ?_]
        rw [mem_closedBall] at hv
        have h6 := dist_triangle v y w
        have h7 := dist_triangle v w q
        exact hout v (by linarith) (by linarith)) hn.le
    rw [log_scale, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs] at h1
    exact h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlayer.and (hσ.eventually (gt_mem_nhds hε)))
  have hr : 0 < min (tt m N) (R - dist z q) := lt_min (tt_pos _ _) (by linarith)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)]
    with w hw hwz
  rw [mem_ball] at hwz
  have hwq : dist w q < R := by
    linarith [dist_triangle w z q, hwz.trans_le (min_le_right _ _)]
  have hd0 : 0 < infDist w F :=
    (hFc.notMem_iff_infDist_pos hFne).1 fun h => h (hAA hw)
  have hdN : infDist w F < tt m N :=
    (infDist_le_dist_of_mem hz).trans_lt (hwz.trans_le (min_le_left _ _))
  have hd1 : infDist w F ≤ 1 := hdN.le.trans ((tt_le m N).trans (pow_le_one₀ (by norm_num) (by norm_num)))
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hd0 hd1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hkN : N + m < k + 1 := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)).1 (hk1.trans hdN)
  obtain ⟨n, hn⟩ : ∃ n, n + m = k + 1 := ⟨k + 1 - m, by omega⟩
  have htn : tt m n = (1 / 2 : ℝ) ^ (k + 1) := by unfold tt; rw [hn]
  have h2t : (1 / 2 : ℝ) ^ k = 2 * tt m n := by rw [htn, pow_succ]; ring
  obtain ⟨h1, h2⟩ := hN n (by omega)
  have h3 := h1 w hw hwq (by rw [htn]; exact hk1) (by rw [← h2t]; exact hk2)
  rw [dist_zero_right, Real.norm_eq_abs,
    N26_2.hvalue_eq (U := ⊤) (A x).isOpen (subset_univ _) hg hrep hw]
  exact h3.trans_lt h2

/-- The bounds on the conditional standard deviations beat every power of the logarithm. -/
theorem sigma_limit {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ) (hθ1 : θ < 1) (a b : ℝ) :
    Tendsto (fun n : ℕ => √(4 * (C * θ ^ n)) * (a * n + b)) atTop (𝓝 0) := by
  have h0 : 0 ≤ √θ := Real.sqrt_nonneg _
  have h1 : √θ < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have h2 := tendsto_self_mul_const_pow_of_lt_one h0 h1
  have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have h4 := ((h2.const_mul a).add (h3.const_mul b)).const_mul √(4 * C)
  rw [mul_zero, mul_zero, add_zero, mul_zero] at h4
  refine h4.congr fun n => ?_
  have e : √(4 * (C * θ ^ n)) = √(4 * C) * √θ ^ n := by
    have e1 : √(θ ^ n) = √θ ^ n := by
      rw [← Real.sqrt_sq (pow_nonneg h0 n), ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hθ.le]
    rw [← mul_assoc, Real.sqrt_mul (by positivity), e1]
  rw [e]; ring

end IGBlueprint.Lib.N25_4Fin
