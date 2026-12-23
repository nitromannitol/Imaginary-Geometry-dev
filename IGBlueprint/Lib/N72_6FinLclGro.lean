import IGBlueprint.Lib.N29_8FinGro

/-!
# Node 72.6, `LocalStep`: growth of the mean in a bounded window

`grow_closed` is `N26_2.E2a` for a random closed set which may reach the frontier of the window. The projected banks reach the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N72_6Fin.Lcl

open IGBlueprint IGBlueprint.Lib.N26_2
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos)
open QuantumZipper (zeroGFFTestCov)

/-- **Growth in a bounded window**, for a random closed set which may reach the frontier. -/
theorem grow_closed {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {U : Window}
    {P : Measure Ω} {h M : Ω → Fld U} {K : Ω → Set ℂ} {m : ℂ → ℝ} (hU : Greenian U)
    (hm : Harmonic (points U) m) (hP : GFF P h m) (hC : ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsClosed (K x) ∧ HarmonicDist (M x) (points U \ K x)) :
    ∀ᵐ x ∂P, Bornology.IsBounded (points U) → (∃ Bm, ∀ z ∈ points U, |m z| ≤ Bm) →
      logBound (hvalue (M x)) (points U) (K x ∪ frontier (points U)) := by
  by_cases hb : Bornology.IsBounded (points U) ∧ ∃ Bm, ∀ z ∈ points U, |m z| ≤ Bm
  swap
  · exact Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hb
  obtain ⟨hbd, Bm, hBm⟩ := hb
  obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
  set R₀ := max R 1 with hR₀
  have hR₀1 : 1 ≤ R₀ := le_max_right _ _
  have hR₀0 : 0 < R₀ := lt_of_lt_of_le one_pos hR₀1
  have hUR : ∀ y ∈ points U, ‖y‖ ≤ R₀ := fun y hy => by
    have := hR hy
    rw [mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hδ : ∀ n : ℕ, 0 < R₀ * (1 / 2 : ℝ) ^ n := fun n => by positivity
  set Q : ℕ → Set ℂ := fun n =>
    closedBall 0 R₀ \ thickening (2 * (R₀ * (1 / 2) ^ n)) (points U)ᶜ with hQ
  have hQU : ∀ n : ℕ, cthickening (R₀ * (1 / 2) ^ n) (Q n) ⊆ points U := fun n =>
    cthickening_diff_thickening _ _ (hδ n)
  have hvar : ∀ n : ℕ, ∀ y ∈ Q n, ∀ (hδ : 0 < R₀ * (1 / 2) ^ n)
      (hB : closedBall y (R₀ * (1 / 2) ^ n) ⊆ points U),
      zeroGFFTestCov U (bumpTest y hδ hB) (bumpTest y hδ hB) /
        ((R₀ * (1 / 2) ^ n) ^ 2 * bumpMass) ^ 2 ≤
        8 * Real.pi * expNegInvGlue 1 * 8 / bumpMass +
          8 * Real.pi * expNegInvGlue 1 * Real.log 2 / bumpMass * n := by
    intro n y hy hδn hB
    have hyU : y ∈ points U := hQU n (self_subset_cthickening _ hy)
    have hle : R₀ * (1 / 2) ^ n ≤ R₀ :=
      mul_le_of_le_one_right hR₀0.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hv : ‖((4 * R₀ : ℝ) : ℂ)‖ ≤ 4 * R₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hout : ∀ w ∈ closedBall (y + ((4 * R₀ : ℝ) : ℂ)) R₀, w ∉ points U := by
      intro w hw hwU
      have h1 := hUR w hwU
      have h2 := hUR y hyU
      rw [mem_closedBall, dist_eq_norm] at hw
      have h3 : ‖((4 * R₀ : ℝ) : ℂ)‖ ≤ ‖w - (y + ((4 * R₀ : ℝ) : ℂ))‖ + ‖w‖ + ‖y‖ := by
        have e : ((4 * R₀ : ℝ) : ℂ) = -(w - (y + ((4 * R₀ : ℝ) : ℂ))) + w - y := by ring
        calc ‖((4 * R₀ : ℝ) : ℂ)‖ = ‖-(w - (y + ((4 * R₀ : ℝ) : ℂ))) + w - y‖ := by rw [← e]
          _ ≤ ‖-(w - (y + ((4 * R₀ : ℝ) : ℂ))) + w‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ ‖w - (y + ((4 * R₀ : ℝ) : ℂ))‖ + ‖w‖ + ‖y‖ := by
            have := norm_add_le (-(w - (y + ((4 * R₀ : ℝ) : ℂ)))) w
            rw [norm_neg] at this
            linarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h3
      linarith
    have hfar := var_far U hU hδn hle hB hv hout
    have hq : R₀ / (R₀ * (1 / 2) ^ n) = 2 ^ n := by
      rw [div_eq_iff hδn.ne']
      have hp : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-R₀) * hp
    rw [hq, Real.log_pow] at hfar
    refine hfar.trans_eq ?_
    ring
  filter_upwards [N29_8Fin.scale_closed G hm hP hC hK (Q := Q)
    (fun n => (isCompact_closedBall _ _).diff isOpen_thickening)
    (measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := R₀)).ne (a := 0)
    (fun n => (measure_mono sdiff_subset).trans (by simp)) hR₀0 hQU
    (fun n y hy => hBm y (hQU n (self_subset_cthickening _ hy))) hvar, hK]
    with x hx hKx _ _
  obtain ⟨α, β, N, hN⟩ := hx
  refine logBound_of_scale (hKx.1.union isClosed_frontier) (δ₀ := 3 / 2 * R₀)
    (α := α) (β := β) (N := N) (by positivity) fun n hn z hz hcl => ?_
  have hcl' : ∀ w ∈ K x ∪ frontier (points U), 3 * (R₀ * (1 / 2) ^ n) < dist z w := by
    intro w hw
    have := hcl w hw
    have e : 2 * (3 / 2 * R₀ * (1 / 2) ^ n) = 3 * (R₀ * (1 / 2) ^ n) := by ring
    linarith
  have hδn := hδ n
  have hfront : closedBall z (3 * (R₀ * (1 / 2) ^ n)) ⊆ points U :=
    closedBall_subset_of_frontier U.isOpen hz fun w hw => hcl' w (Or.inr hw)
  refine hN n hn z (fun y hy => ⟨hfront (closedBall_subset_closedBall (by linarith) hy),
    fun hyK => ?_⟩) (fun y hy => ⟨?_, fun hyt => ?_⟩)
  · have := hcl' y (Or.inl hyK)
    rw [mem_closedBall, dist_comm] at hy
    linarith
  · have hyU : y ∈ points U := hfront (closedBall_subset_closedBall (by linarith) hy)
    rw [mem_closedBall, dist_zero_right]
    exact hUR y hyU
  · obtain ⟨u, hu, hyu⟩ := mem_thickening_iff.1 hyt
    refine hu (hfront ?_)
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle u y z, dist_comm u y]

end IGBlueprint.Lib.N72_6Fin.Lcl
