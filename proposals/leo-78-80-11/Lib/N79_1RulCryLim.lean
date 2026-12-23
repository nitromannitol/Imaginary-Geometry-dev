import IGBlueprint.Lib.N79_1RulCryScl
import IGBlueprint.Lib.N25_4FinEnd

/-!
# `CarryStep`: from the dyadic integrals to the limit at a boundary point of the component

`limit_of`: deterministic. A harmonic function on `V` whose bump fields at scale `2^{-(n+m)}`, divided by `σ n`, have exponential integrals
at most `e^{n+b}` on the layers tends to zero at the boundary points of `V`, as soon as `n σ n → 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Cry

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_4Fin
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm N25_1Fin N25_3Fin N22_1Fin N2_3
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos)

variable {U : Window}

theorem limit_of {Ω : Type} {V : Ω → Window} {T : Ω → Fld U} {x : Ω} (hVU : V x ≤ U) {g : ℂ → ℝ}
    (hg : Harmonic (points (V x)) g) (hrep : Represents (T x) (points (V x)) g) {q : ℂ} {R : ℝ}
    {m : ℕ} {σ : ℕ → ℝ} {b : ℝ} (hm : 7 * (1 / 2 : ℝ) ^ m ≤ 2 * R) (hσ0 : ∀ n, 0 < σ n)
    (hσ : Tendsto (fun n : ℕ => σ n * ((1 - 2 * Real.log (1 / 2)) * n + kap m b)) atTop (𝓝 0))
    (hI : ∀ᶠ n : ℕ in atTop, ∫⁻ y in closedBall q (2 * R), ENNReal.ofReal (Real.exp |Fs V T q R m σ n (x, y)|) <
        ENNReal.ofReal (Real.exp ((0 + 1) * n + b)))
    {z : ℂ} (hz : z ∈ (points (V x))ᶜ) (hzq : dist z q < R) : Tendsto g (𝓝[points (V x)] z) (𝓝 0) := by
  set F := (points (V x))ᶜ with hF
  have hFc : IsClosed F := (V x).isOpen.isClosed_compl
  have hFne : F.Nonempty := ⟨z, hz⟩
  -- the bound on one layer
  have hlayer : ∀ᶠ n : ℕ in atTop, ∀ w ∈ points (V x), dist w q < R → tt m n < infDist w F →
      infDist w F ≤ 2 * tt m n → |g w| ≤ σ n * ((1 - 2 * Real.log (1 / 2)) * n + kap m b) := by
    filter_upwards [hI] with n hn w hw hwq hd1 hd2
    have ht := tt_pos m n
    have htm := tt_le m n
    set t := tt m n with ht'
    have hout : ∀ v, dist v w < t → v ∈ points (V x) := fun v hvw => by
      by_contra hv
      have h1 : infDist w F ≤ dist w v := infDist_le_dist_of_mem hv
      rw [dist_comm] at h1; linarith
    have hs := hσ0 n
    have hg' : Harmonic (points (V x)) fun y => (σ n)⁻¹ * g y := by
      have h1 : InnerProductSpace.HarmonicOnNhd ((σ n)⁻¹ • g) (points (V x)) := fun y hy => (hg y hy).const_smul
      exact h1
    have h1 := N26_2.abs_le_of_lintegral (V x).isOpen hg' (z := w) (δ := t / 2) (by positivity)
      (S := closedBall q (2 * R)) (F := fun y => Fs V T q R m σ n (x, y))
      (fun v hv => by
        rw [mem_closedBall] at hv
        exact hout v (by linarith))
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
        show Fs V T q R m σ n (x, y) = _
        unfold Fs
        rw [ite_eq_left h4]
        rw [N26_2.bumpField_eq (dd_pos m n) _ (V x).isOpen hg hrep (layer_Qs hVU h5 h4.1) fun v hv => ?_]
        rw [mem_closedBall] at hv
        exact hout v (by linarith [dist_triangle v y w])) hn.le
    rw [log_scale, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs] at h1
    exact h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlayer.and (hσ.eventually (gt_mem_nhds hε)))
  have hr : 0 < min (tt m N) (R - dist z q) := lt_min (tt_pos _ _) (by linarith)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)] with w hw hwz
  rw [mem_ball] at hwz
  have hwq : dist w q < R := by linarith [dist_triangle w z q, hwz.trans_le (min_le_right _ _)]
  have hd0 : 0 < infDist w F := (hFc.notMem_iff_infDist_pos hFne).1 fun h => h hw
  have hdN : infDist w F < tt m N := (infDist_le_dist_of_mem hz).trans_lt (hwz.trans_le (min_le_left _ _))
  have hd1 : infDist w F ≤ 1 := hdN.le.trans ((tt_le m N).trans (pow_le_one₀ (by norm_num) (by norm_num)))
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hd0 hd1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hkN : N + m < k + 1 := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).1 (hk1.trans hdN)
  obtain ⟨n, hn⟩ : ∃ n, n + m = k + 1 := ⟨k + 1 - m, by omega⟩
  have htn : tt m n = (1 / 2 : ℝ) ^ (k + 1) := by unfold tt; rw [hn]
  have h2t : (1 / 2 : ℝ) ^ k = 2 * tt m n := by rw [htn, pow_succ]; ring
  obtain ⟨h1, h2⟩ := hN n (by omega)
  have h3 := h1 w hw hwq (by rw [htn]; exact hk1) (by rw [← h2t]; exact hk2)
  rw [dist_zero_right, Real.norm_eq_abs]
  exact h3.trans_lt h2

theorem harm_mono {k : Fld U} {W V : Window} (h : V ≤ W) (hk : HarmonicDist k (points W)) : HarmonicDist k (points V) := by
  obtain ⟨g, hg, hr⟩ := hk
  exact ⟨g, fun z hz => hg z (h hz), fun φ hφ => hr φ (hφ.trans h)⟩

/-- The difference of two means on a common open set is the difference of their values. -/
theorem diff_rep {k k' : Fld U} {W W' V : Window} (hWU : W ≤ U) (hWU' : W' ≤ U) (hV : V ≤ W) (hV' : V ≤ W') (hk : HarmonicDist k (points W))
    (hk' : HarmonicDist k' (points W')) :
    ∃ g, Harmonic (points V) g ∧ Represents (k - k') (points V) g ∧ ∀ w ∈ points V, g w = hvalue k w - hvalue k' w := by
  obtain ⟨g, hg, hr⟩ := harm_mono hV hk
  obtain ⟨g', hg', hr'⟩ := harm_mono hV' hk'
  refine ⟨fun z => g z - g' z, hg.sub hg', fun φ hφ => ?_, fun w hw => ?_⟩
  · show k φ - k' φ = _
    have h1 := N26_1Fin.integrable_mul_test φ fun z hz => (hg z (hφ hz)).1.continuousAt
    have h2 := N26_1Fin.integrable_mul_test φ fun z hz => (hg' z (hφ hz)).1.continuousAt
    rw [hr φ hφ, hr' φ hφ, ← integral_sub h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun z => (sub_mul _ _ _).symm)
  · show g w - g' w = _
    rw [N26_2.hvalue_eq V.isOpen (hV.trans hWU) hg hr hw, N26_2.hvalue_eq V.isOpen (hV'.trans hWU') hg' hr' hw]

end IGBlueprint.Lib.N79_1Rul.Cry
