import IGBlueprint.Lib.N67_2FinCel
import IGBlueprint.Lib.N49_3FinHlf
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Node 68.3: the winding of a holomorphic function on the circle is not negative

`circle_log`: a function which is continuous on the closed disc, holomorphic inside and without zeros on the circle is `w ^ n * exp L` on the circle, with
`n : ℕ` and `L` continuous there. The zeros are divided out one by one. `zeros_arg` is `N67_2Fin.cell_arg` without injectivity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib

/-- Continuous on the closed disc, holomorphic inside, no zeros on the circle. -/
structure Hol (ψ : ℂ → ℂ) : Prop where
  cont : ContinuousOn ψ (closedBall 0 1)
  diff : DifferentiableOn ℂ ψ (ball 0 1)
  ne : ∀ w ∈ sphere (0 : ℂ) 1, ψ w ≠ 0

/-- The zeros in the closed disc. -/
def Zr (ψ : ℂ → ℂ) : Set ℂ := {w ∈ closedBall (0 : ℂ) 1 | ψ w = 0}

theorem Hol.inner {ψ : ℂ → ℂ} (h : Hol ψ) {w : ℂ} (hw : w ∈ Zr ψ) : w ∈ ball (0 : ℂ) 1 := by
  by_contra hn
  exact h.ne w (mem_sphere.2 (le_antisymm (mem_closedBall.1 hw.1) (not_lt.1 hn))) hw.2

theorem Hol.anal {ψ : ℂ → ℂ} (h : Hol ψ) : AnalyticOnNhd ℂ ψ (ball 0 1) := h.diff.analyticOnNhd isOpen_ball

/-- The function is not zero near a point of the disc. -/
theorem Hol.not_zero {ψ : ℂ → ℂ} (h : Hol ψ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : ¬ ∃ᶠ w in 𝓝[≠] a, ψ w = 0 := fun hf => by
  have h1 := h.anal.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected ha hf
  have h2 : EqOn ψ 0 (closedBall 0 1) :=
    h1.of_subset_closure h.cont continuousOn_const ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
  have h3 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  exact h.ne 1 h3 (h2 (sphere_subset_closedBall h3))

theorem Hol.finite {ψ : ℂ → ℂ} (h : Hol ψ) : (Zr ψ).Finite := by
  by_contra hn
  have hi : (Zr ψ).Infinite := hn
  obtain ⟨a, ha, h1⟩ := hi.exists_accPt_of_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) fun w hw => hw.1
  have hcl : IsClosed (Zr ψ) := h.cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have h2 : ∃ᶠ w in 𝓝[≠] a, w ∈ Zr ψ := accPt_iff_frequently_nhdsNE.1 h1
  have h3 : a ∈ Zr ψ := hcl.closure_eq ▸ mem_closure_iff_frequently.2 (h2.filter_mono nhdsWithin_le_nhds)
  exact h.not_zero (h.inner h3) (h2.mono fun w hw => hw.2)

/-- **Division by one zero.** -/
theorem Hol.divide {ψ : ℂ → ℂ} (h : Hol ψ) {a : ℂ} (ha : a ∈ Zr ψ) : ∃ (m : ℕ) (φ : ℂ → ℂ), Hol φ ∧ Zr φ = Zr ψ \ {a} ∧ ∀ w, ψ w = (w - a) ^ m * φ w := by
  have hab := h.inner ha
  have hA : AnalyticAt ℂ ψ a := h.anal a hab
  have hO : analyticOrderAt ψ a ≠ ⊤ := fun e => h.not_zero hab ((analyticOrderAt_eq_top.1 e).filter_mono nhdsWithin_le_nhds).frequently
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hO
  obtain ⟨g, hg, hg0, hgE⟩ := (hA.analyticOrderAt_eq_natCast).1 hm.symm
  have hm0 : m ≠ 0 := fun e => by
    have h1 := hgE.self_of_nhds
    rw [e, pow_zero, one_smul, ha.2] at h1
    exact hg0 h1.symm
  set φ : ℂ → ℂ := fun w => if w = a then g a else ψ w / (w - a) ^ m with hφ
  have hnear : φ =ᶠ[𝓝 a] g := by
    filter_upwards [hgE] with w hw
    by_cases e : w = a
    · simp only [hφ, e, ite_true]
    · simp only [hφ, e, ite_false]
      rw [hw, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 e))]
  have hoff : ∀ {b : ℂ}, b ≠ a → φ =ᶠ[𝓝 b] fun w => ψ w / (w - a) ^ m := fun {b} hb => by
    filter_upwards [isOpen_ne.mem_nhds hb] with w hw
    exact ite_eq_right hw
  have hval : ∀ {b : ℂ}, b ≠ a → φ b = ψ b / (b - a) ^ m := fun {b} hb => ite_eq_right hb
  have hva : φ a = g a := ite_eq_left rfl
  have hz : ∀ w, φ w = 0 ↔ ψ w = 0 ∧ w ≠ a := fun w => by
    by_cases e : w = a
    · subst e; rw [hva]; exact iff_of_false hg0 fun h' => h'.2 rfl
    · rw [hval e, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (sub_ne_zero.2 e))]; exact ⟨fun h' => ⟨h', e⟩, fun h' => h'.1⟩
  refine ⟨m, φ, ⟨fun b hb => ?_, fun b hb => ?_, fun w hw h0 => h.ne w hw ((hz w).1 h0).1⟩, ?_, fun w => ?_⟩
  · by_cases e : b = a
    · subst e; exact (hg.continuousAt.congr hnear.symm).continuousWithinAt
    · refine ContinuousWithinAt.congr_of_eventuallyEq ?_ ((hoff e).filter_mono nhdsWithin_le_nhds) (hval e)
      exact (h.cont b hb).div ((continuous_id.sub continuous_const).pow m).continuousWithinAt (pow_ne_zero _ (sub_ne_zero.2 e))
  · refine DifferentiableAt.differentiableWithinAt ?_
    by_cases e : b = a
    · subst e; exact hg.differentiableAt.congr_of_eventuallyEq hnear
    · refine DifferentiableAt.congr_of_eventuallyEq ?_ (hoff e)
      exact (h.diff.differentiableAt (isOpen_ball.mem_nhds hb)).div ((differentiableAt_id.sub_const a).pow m) (pow_ne_zero _ (sub_ne_zero.2 e))
  · ext w; constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, ((hz w).1 h2).1⟩, ((hz w).1 h2).2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, (hz w).2 ⟨h2, h3⟩⟩
  · by_cases e : w = a
    · subst e; rw [ha.2, sub_self, zero_pow hm0, zero_mul]
    · rw [hval e, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 e))]

/-- On the circle a linear factor with its zero inside is `w` times an exponential. -/
theorem factor {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : ∃ l : ℂ → ℂ, ContinuousOn l (sphere 0 1) ∧ ∀ w ∈ sphere (0 : ℂ) 1, w - a = w * Complex.exp (l w) := by
  have h1 : ∀ w ∈ sphere (0 : ℂ) 1, 1 - a / w ∈ Complex.slitPlane := fun w hw => by
    refine Or.inl ?_
    have h2 : ‖a / w‖ < 1 := by rw [norm_div, mem_sphere_zero_iff_norm.1 hw, div_one]; exact mem_ball_zero_iff.1 ha
    have h3 := (Complex.re_le_norm (a / w)).trans_lt h2
    rw [Complex.sub_re, Complex.one_re]; linarith
  have h0 : ∀ w ∈ sphere (0 : ℂ) 1, w ≠ 0 := fun w hw e => by rw [e] at hw; simp at hw
  refine ⟨fun w => Complex.log (1 - a / w), ContinuousOn.clog (continuousOn_const.sub (continuousOn_const.div continuousOn_id h0)) h1, fun w hw => ?_⟩
  rw [Complex.exp_log (Complex.slitPlane_ne_zero (h1 w hw)), mul_sub, mul_one, mul_div_cancel₀ _ (h0 w hw)]

/-- **The winding on the circle is a natural number.** -/
theorem circle_log : ∀ (k : ℕ) (ψ : ℂ → ℂ), Hol ψ → (Zr ψ).ncard = k →
    ∃ (n : ℕ) (L : ℂ → ℂ), ContinuousOn L (sphere 0 1) ∧ ∀ w ∈ sphere (0 : ℂ) 1, ψ w = w ^ n * Complex.exp (L w) := by
  intro k
  induction k with
  | zero =>
    intro ψ h hk
    have h1 : Zr ψ = ∅ := (ncard_eq_zero h.finite).1 hk
    obtain ⟨L, hL, hL'⟩ := N41_1Fin.exists_log h.cont fun z hz h0 => (h1 ▸ (⟨hz, h0⟩ : z ∈ Zr ψ) : z ∈ (∅ : Set ℂ))
    exact ⟨0, L, hL.continuousOn, fun w hw => by rw [pow_zero, one_mul, hL' w (sphere_subset_closedBall hw)]⟩
  | succ k ih =>
    intro ψ h hk
    obtain ⟨a, ha⟩ : (Zr ψ).Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨m, φ, hφ, hZ, e⟩ := h.divide ha
    obtain ⟨n, L, hL, hL'⟩ := ih φ hφ (by rw [hZ, ncard_sdiff_singleton_of_mem ha]; omega)
    obtain ⟨l, hl, hl'⟩ := factor (h.inner ha)
    refine ⟨m + n, fun w => m * l w + L w, (continuousOn_const.mul hl).add hL, fun w hw => ?_⟩
    rw [e, hl' w hw, hL' w hw, mul_pow, Complex.exp_add, Complex.exp_nat_mul, pow_add]; ring

open IGBlueprint.Lib.N67_2Fin in
/-- **The arguments along the two shores**, for a map which need not be injective: the difference is a number `n ≥ 0` of full turns. -/
theorem zeros_arg {G : SphereMap} {z : ℂ} (hc : ContinuousOn G (closure half)) (hp : ∀ x ∈ closure half, G x ≠ pole)
    (hd : DifferentiableOn ℂ (localCoord G) H) (hz : ∀ x ∈ frontier half, G x ≠ pt z) :
    ∃ (n : ℕ) (A : Side → Sph → ℝ), (∀ s, ContinuousOn (A s) (closure s.physicalRay)) ∧
      (∀ s, ∀ x ∈ closure s.physicalRay, ArgOf (A s x) (value (G x) - z)) ∧
      A .right pole - A .right (pt 0) - (A .left pole - A .left (pt 0)) = n * fullTurn := by
  have hu : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hψ : Hol (dsk Complex.I G z) := ⟨dsk_cont hu hc hp, dsk_diff hu hd, fun w hw h0 => by
    have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    have h1 : diskToHalf Complex.I (pt w) ∈ closure half := N47_2Fin.dth_mem hu hw'.le
    refine hz _ ?_ (dsk_zero hu hp hw'.le h0)
    rw [N1_1.isOpen_half.frontier_eq]
    refine ⟨h1, fun h2 => ?_⟩
    have h3 := N49_3Fin.toD_mem_D hu h2
    have h4 := N47_2Fin.roundIn_dth hu (N47_2Fin.mem_cdisc.2 hw'.le)
    have h5 : N49_3Fin.toD Complex.I (diskToHalf Complex.I (pt w)) = w := congrArg value h4
    rw [h5] at h3
    exact (mem_ball_zero_iff.1 h3).ne hw'⟩
  obtain ⟨n, L, hL, hL'⟩ := circle_log _ _ hψ rfl
  have hsub : ∀ s : Side, MapsTo (fun x => value (roundIn Complex.I x)) (closure s.physicalRay) (sphere 0 1) := fun s x hx =>
    mem_sphere_zero_iff_norm.2 (rnd_circle hu hx)
  refine ⟨n, fun s x => n * rar Complex.I s x + (L (value (roundIn Complex.I x))).im, fun s => ?_, fun s x hx => ?_, ?_⟩
  · exact (continuousOn_const.mul (rar_cont hu s)).add
      (Complex.continuous_im.comp_continuousOn (hL.comp ((rnd_cont hu).mono (N5_2Fin.ray_closure_half s)) (hsub s)))
  · have hx' := N5_2Fin.ray_closure_half s hx
    have h1 := rar_of hu hx
    have hn : ‖value (roundIn Complex.I x)‖ = 1 := rnd_circle hu hx
    have h2 : value (roundIn Complex.I x) = Complex.exp (rar Complex.I s x * Complex.I) := by
      have := h1.2; rw [hn, Complex.ofReal_one, one_mul] at this; exact this
    rw [← dsk_eq hu hx', hL' _ (hsub s hx)]
    have h3 := N41_1Fin.argOf_exp ((n * rar Complex.I s x : ℝ) * Complex.I + L (value (roundIn Complex.I x)))
    have h4 : ((n * rar Complex.I s x : ℝ) * Complex.I + L (value (roundIn Complex.I x))).im = n * rar Complex.I s x + (L (value (roundIn Complex.I x))).im := by
      rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    rw [h4, Complex.exp_add] at h3
    have h5 : Complex.exp ((n * rar Complex.I s x : ℝ) * Complex.I) = value (roundIn Complex.I x) ^ n := by
      conv_rhs => rw [h2, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rwa [h5] at h3
  · have h0 : pt 0 ≠ pole := OnePoint.coe_ne_infty _
    have h1 : ∀ s, rar Complex.I s pole = s.select (-(2 * π)) 0 := fun s => ite_eq_left rfl
    have h2 : ∀ s, rar Complex.I s (pt 0) = ar (value (roundIn Complex.I (pt 0))) := fun s => ite_eq_right h0
    simp only [h1, h2, Side.select, ite_true, reduceCtorEq, ite_false]
    unfold fullTurn; ring

end IGBlueprint.Lib.N68_3Fin
