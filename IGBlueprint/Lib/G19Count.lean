import IGBlueprint.Lib.G19Half

/-!
# G19: the exceptional boundary set may be closed and countable

`bdd_of_boundary_countable`: a harmonic function on the upper half plane with
`|u w| ≤ C (im w / (1 + |w|^2))^(-p)`, `p < 1`, and with upper limit at most `K` at every real point outside a closed
countable set, is bounded.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.G19
open IGBlueprint InnerProductSpace

local notation "𝕌" => IGBlueprint.H

/-- A nonempty closed countable set of the line has an isolated point. -/
theorem isolated_of_countable {S : Set ℝ} (hS : IsClosed S) (hc : S.Countable) (hne : S.Nonempty) :
    ∃ x ∈ S, ∃ r > 0, ∀ y ∈ S, |y - x| < r → y = x := by
  have : CompleteSpace S := hS.completeSpace_coe
  have : Countable S := hc.to_subtype
  have : Nonempty S := hne.to_subtype
  obtain ⟨⟨x, hx⟩, hi⟩ := nonempty_interior_of_iUnion_of_closed (f := fun i : S => ({i} : Set S))
    (fun _ => isClosed_singleton) (by ext i; simp)
  obtain ⟨⟨z, hz⟩, hzi⟩ := hi
  have h1 : (⟨z, hz⟩ : S) = ⟨x, hx⟩ := interior_subset hzi
  rw [h1] at hzi
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hzi)
  refine ⟨x, hx, r, hr, fun y hy hyr => ?_⟩
  have h3 : (⟨y, hy⟩ : S) ∈ ball (⟨x, hx⟩ : S) r := by
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hyr
  exact congrArg Subtype.val (mem_singleton_iff.1 (h2 h3))

/-- **One boundary point is removable** for a bounded harmonic function. -/
theorem removable {u : ℂ → ℝ} (hu : HarmonicOnNhd u 𝕌) {a ρ B K : ℝ} (hρ : 0 < ρ)
    (hB : ∀ w ∈ 𝕌, ‖w - a‖ < ρ → |u w| ≤ B)
    (hb : ∀ x : ℝ, x ≠ a → |x - a| ≤ ρ → ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (x : ℂ), |u w| ≤ K + η) :
    ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (a : ℂ), |u w| ≤ K + η := by
  set O : Set ℂ := 𝕌 ∩ ball (a : ℂ) ρ with hOdef
  have hO : IsOpen O := isOpen_U.inter isOpen_ball
  have hOb : Bornology.IsBounded O := isBounded_ball.subset inter_subset_right
  set F : ℂ → ℂ := fun z => ((ρ : ℂ) + (z - a)) / ((ρ : ℂ) - (z - a)) with hF
  set ω : ℂ → ℝ := fun z => 2 / π * (Complex.log (F z)).im with hω
  set L : ℂ → ℝ := fun z => Real.log ρ - Real.log ‖z - a‖ with hL
  set M : ℝ := |B| + |K| with hM
  have hpi := Real.pi_pos
  have hden : ∀ z : ℂ, 0 < z.im → (ρ : ℂ) - (z - a) ≠ 0 := by
    intro z hz h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hFre : ∀ z : ℂ, ‖z - a‖ < ρ → 0 < z.im → 0 < (F z).re := by
    intro z hz hz0
    have h1 : 0 < Complex.normSq ((ρ : ℂ) - (z - a)) := Complex.normSq_pos.2 (hden z hz0)
    have h2 : Complex.normSq (z - a) < ρ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (z - a)]
    simp only [hF, Complex.div_re, ← add_div]
    refine div_pos ?_ h1
    simp [Complex.normSq_apply] at h2 ⊢
    nlinarith
  have hFim : ∀ z : ℂ, 0 < z.im → 0 < (F z).im := by
    intro z hz0
    have h1 : 0 < Complex.normSq ((ρ : ℂ) - (z - a)) := Complex.normSq_pos.2 (hden z hz0)
    simp only [hF, Complex.div_im, ← sub_div]
    refine div_pos ?_ h1
    simp
    nlinarith
  have hω0 : ∀ z : ℂ, 0 < z.im → 0 ≤ ω z := by
    intro z hz
    refine mul_nonneg (by positivity) ?_
    rw [Complex.log_im]
    exact Complex.arg_nonneg_iff.2 (hFim z hz).le
  have hL0 : ∀ z : ℂ, 0 < z.im → ‖z - a‖ ≤ ρ → 0 ≤ L z := by
    intro z hz hzr
    have h1 : 0 < ‖z - a‖ := by
      refine norm_pos_iff.2 (fun h => ?_)
      rw [sub_eq_zero.1 h] at hz; simp at hz
    exact sub_nonneg.2 (Real.log_le_log h1 hzr)
  have hFan : ∀ z : ℂ, (ρ : ℂ) - (z - a) ≠ 0 → AnalyticAt ℂ F z := by
    intro z hz
    exact (analyticAt_const.add (analyticAt_id.sub analyticAt_const)).div
      (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)) hz
  have hzO : ∀ z ∈ O, 0 < z.im ∧ ‖z - a‖ < ρ := fun z hz => ⟨hz.1, mem_ball_iff_norm.1 hz.2⟩
  have hza : ∀ z : ℂ, 0 < z.im → z - a ≠ 0 := by
    intro z hz h
    rw [sub_eq_zero.1 h] at hz; simp at hz
  have hωh : HarmonicOnNhd ω O := by
    intro z hz
    obtain ⟨h1, h2⟩ := hzO z hz
    have h3 : AnalyticAt ℂ (fun w => Complex.log (F w)) z :=
      (hFan z (hden z h1)).clog (Or.inl (hFre z h2 h1))
    exact h3.harmonicAt_im.const_smul (c := 2 / π)
  have hLh : HarmonicOnNhd L O := by
    intro z hz
    obtain ⟨h1, -⟩ := hzO z hz
    have h3 : AnalyticAt ℂ (fun w => w - (a : ℂ)) z := analyticAt_id.sub analyticAt_const
    exact (harmonicAt_const (Real.log ρ)).sub (h3.harmonicAt_log_norm (hza z h1))
  have main : ∀ s : ℝ, |s| ≤ 1 → ∀ ε > 0, ∀ z ∈ O, s * u z - K - M * ω z - ε * L z ≤ 0 := by
    intro s hs ε hε
    have hsu : ∀ z, s * u z ≤ |u z| := fun z =>
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs)
    refine N11_1FinMax.harm_max hO hOb (w := fun z => s * u z - K - M * ω z - ε * L z)
      (fun z hz => ?_) (fun q hq η hη => ?_)
    · exact ((((hu z hz.1).const_smul (c := s)).sub (harmonicAt_const _)).sub
        ((hωh z hz).const_smul (c := M))).sub ((hLh z hz).const_smul (c := ε))
    · rw [frontier, hO.interior_eq] at hq
      have hq0 : 0 ≤ q.im := by
        have h1 : closure O ⊆ {z : ℂ | 0 ≤ z.im} :=
          closure_minimal (fun z hz => (hzO z hz).1.le) (isClosed_le continuous_const Complex.continuous_im)
        exact h1 hq.1
      have hqρ : ‖q - a‖ ≤ ρ := by
        have h1 : closure O ⊆ closedBall (a : ℂ) ρ :=
          closure_minimal (fun z hz => ball_subset_closedBall hz.2) isClosed_closedBall
        exact mem_closedBall_iff_norm.1 (h1 hq.1)
      have hM0 : 0 ≤ M := by positivity
      rcases hq0.eq_or_lt with h0 | h0
      · have e : q = (q.re : ℂ) := Complex.ext rfl (by simp [← h0])
        by_cases hqa : q.re = a
        · have hqa' : q = (a : ℂ) := by rw [e, hqa]
          have h1 : Tendsto (fun z : ℂ => ‖z - a‖) (𝓝[O] q) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have h2 : Tendsto (fun z : ℂ => ‖z - a‖) (𝓝 q) (𝓝 ‖q - a‖) :=
                ((continuous_id.sub continuous_const).norm).tendsto q
              rw [hqa', sub_self, norm_zero] at h2
              rw [hqa']
              exact h2.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with z hz
              exact norm_pos_iff.2 (hza z (hzO z hz).1)
          have h2 := (Real.tendsto_log_nhdsGT_zero.comp h1).eventually_le_atBot
            (Real.log ρ - (|B| + |K|) / ε)
          filter_upwards [h2, self_mem_nhdsWithin] with z hz hzm
          obtain ⟨z1, z2⟩ := hzO z hzm
          simp only [Function.comp] at hz
          have h3 : (|B| + |K|) / ε ≤ L z := by simp only [hL]; linarith
          have h4 : |B| + |K| ≤ ε * L z := by
            rw [div_le_iff₀ hε] at h3; linarith [mul_comm ε (L z)]
          have h5 := hB z z1 z2
          have h6 := mul_nonneg hM0 (hω0 z z1)
          have h7 := hsu z
          have h8 := le_abs_self B
          have h9 := neg_le_abs K
          linarith
        · have h1 := hb q.re hqa (by
            have h2 : ‖q - a‖ = |q.re - a| := by
              conv_lhs => rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            rwa [h2] at hqρ) η hη
          rw [← e] at h1
          have h2 := nhdsWithin_mono q (inter_subset_left : O ⊆ 𝕌) h1
          filter_upwards [h2, self_mem_nhdsWithin] with z hz hzm
          obtain ⟨z1, z2⟩ := hzO z hzm
          have h3 := mul_nonneg hM0 (hω0 z z1)
          have h4 := mul_nonneg hε.le (hL0 z z1 z2.le)
          have h5 := hsu z
          linarith
      · rcases hqρ.lt_or_eq with hlt | heq
        · exact absurd ⟨h0, mem_ball_iff_norm.2 hlt⟩ hq.2
        · have hFq : F q = ((2 * ρ * q.im / Complex.normSq ((ρ : ℂ) - (q - a)) : ℝ) : ℂ) * Complex.I := by
            have h1 : Complex.normSq (q - a) = ρ ^ 2 := by rw [Complex.normSq_eq_norm_sq, heq]
            have h2 : Complex.normSq ((ρ : ℂ) - (q - a)) ≠ 0 := (Complex.normSq_pos.2 (hden q h0)).ne'
            simp [Complex.normSq_apply] at h1
            apply Complex.ext
            · simp only [hF, Complex.div_re, ← add_div, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
                mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
              rw [div_eq_zero_iff]
              left
              simp
              linear_combination -h1
            · simp only [hF, Complex.div_im, ← sub_div, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
                mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, add_zero]
              congr 1
              simp
              ring
          have ht : 0 < 2 * ρ * q.im / Complex.normSq ((ρ : ℂ) - (q - a)) :=
            div_pos (by positivity) (Complex.normSq_pos.2 (hden q h0))
          have hωq : ω q = 1 := by
            simp only [hω, hFq, Complex.log_im, Complex.arg_real_mul _ ht, Complex.arg_I]
            field_simp
          have hωc : ContinuousAt ω q := by
            have h1 : F q ∈ Complex.slitPlane := by
              rw [hFq]; exact Or.inr (by simpa using ht.ne')
            exact continuousAt_const.mul
              (Complex.continuous_im.continuousAt.comp ((hFan q (hden q h0)).continuousAt.clog h1))
          have h1 : ∀ᶠ z in 𝓝[O] q, 1 - η / (M + 1) < ω z := by
            refine (hωc.eventually_const_lt ?_).filter_mono nhdsWithin_le_nhds
            rw [hωq]
            have : 0 < η / (M + 1) := by positivity
            linarith
          filter_upwards [h1, self_mem_nhdsWithin] with z hz hzm
          obtain ⟨z1, z2⟩ := hzO z hzm
          have h3 : M * (1 - η / (M + 1)) ≤ M * ω z := mul_le_mul_of_nonneg_left hz.le hM0
          have h4 := mul_nonneg hε.le (hL0 z z1 z2.le)
          have h5 := hsu z
          have h6 := hB z z1 z2
          have h7 := le_abs_self B
          have h8 := neg_le_abs K
          have h9 : M * (η / (M + 1)) ≤ η := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          have h10 : M * (1 - η / (M + 1)) = M - M * (η / (M + 1)) := by ring
          linarith
  -- let the logarithmic barrier tend to zero, then approach `a`
  have two : ∀ z ∈ O, |u z| ≤ K + M * ω z := by
    intro z hz
    have one : ∀ s : ℝ, |s| ≤ 1 → s * u z - K - M * ω z ≤ 0 := by
      intro s hs
      have hlim : Tendsto (fun ε : ℝ => ε * L z) (𝓝[>] 0) (𝓝 0) := by
        have h := ((continuous_id.mul continuous_const).tendsto (0:ℝ) :
          Tendsto (fun ε : ℝ => ε * L z) (𝓝 0) (𝓝 (0 * L z)))
        rw [zero_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have := main s hs ε hε z hz
      linarith
    have h1 := one 1 (by simp)
    have h2 := one (-1) (by simp)
    rw [abs_le]
    constructor <;> linarith
  intro η hη
  have hωa : ContinuousAt ω (a : ℂ) := by
    have h0 : (ρ : ℂ) - ((a : ℂ) - a) ≠ 0 := by
      rw [sub_self, sub_zero]; exact_mod_cast hρ.ne'
    have h1 : F a ∈ Complex.slitPlane := by
      have : F a = 1 := by
        simp only [hF, sub_self, add_zero, sub_zero]
        exact div_self (by exact_mod_cast hρ.ne')
      rw [this]; exact Complex.one_mem_slitPlane
    exact continuousAt_const.mul
      (Complex.continuous_im.continuousAt.comp ((hFan a h0).continuousAt.clog h1))
  have hω00 : ω a = 0 := by
    have : F a = 1 := by
      simp only [hF, sub_self, add_zero, sub_zero]
      exact div_self (by exact_mod_cast hρ.ne')
    simp [hω, this]
  have h1 : ∀ᶠ z in 𝓝 (a : ℂ), M * ω z < η := by
    refine (continuousAt_const.mul hωa).eventually_lt_const ?_
    rw [hω00, mul_zero]; exact hη
  have h2 : ∀ᶠ z in 𝓝[𝕌] (a : ℂ), z ∈ O := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (a : ℂ) hρ)] with z hz hz'
      using ⟨hz, hz'⟩
  filter_upwards [h2, h1.filter_mono nhdsWithin_le_nhds] with z hz hz'
  linarith [two z hz]

/-- **A harmonic function bounded at all boundary points outside a closed countable set is bounded.** -/
theorem bdd_of_boundary_countable {u : ℂ → ℝ} (hu : HarmonicOnNhd u 𝕌) {C p K : ℝ} (hC : 0 ≤ C) (hp0 : 0 ≤ p)
    (hp : p < 1) (hg : ∀ w ∈ 𝕌, |u w| ≤ C * (w.im / (1 + ‖w‖ ^ 2)) ^ (-p)) {E : Set ℝ} (hE : IsClosed E)
    (hEc : E.Countable)
    (hb : ∀ x : ℝ, x ∉ E → ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (x : ℂ), |u w| ≤ K + η) :
    ∃ B : ℝ, ∀ w ∈ 𝕌, |u w| ≤ B := by
  set S : Set ℝ := {x | ¬ ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (x : ℂ), |u w| ≤ K + η} with hS
  have hSE : S ⊆ E := fun x hx => by
    by_contra h
    exact hx (hb x h)
  have hS0 : S = ∅ := by
    by_contra hne
    have hne' : (closure S).Nonempty := (nonempty_iff_ne_empty.2 hne).closure
    obtain ⟨a, ha, r, hr, hiso⟩ := isolated_of_countable isClosed_closure
      (hEc.mono (closure_minimal hSE hE)) hne'
    have haS : a ∈ S := by
      obtain ⟨y, hy, hyr⟩ := Metric.mem_closure_iff.1 ha r hr
      have : y = a := hiso y (subset_closure hy) (by rwa [abs_sub_comm, ← Real.dist_eq])
      exact this ▸ hy
    have good : ∀ x : ℝ, 0 < |x - a| → |x - a| < r → ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (x : ℂ), |u w| ≤ K + η := by
      intro x hx hxr
      by_contra h
      have : x = a := hiso x (subset_closure h) hxr
      rw [this, sub_self, abs_zero] at hx
      exact lt_irrefl _ hx
    have hgr : ∀ w ∈ 𝕌, ‖w - a‖ < r → |u w| ≤ C * (1 + (|a| + r) ^ 2) ^ p * w.im ^ (-p) := by
      intro w hw hwa
      have hwim : 0 < w.im := hw
      have hn : ‖w‖ ≤ |a| + r := by
        have h1 := norm_le_norm_add_norm_sub' w (a : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at h1
        linarith
      refine (hg w hw).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [Real.div_rpow hwim.le (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ 1 + ‖w‖ ^ 2),
        div_inv_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hwim.le _)
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg w, abs_nonneg a]) hp0
    obtain ⟨B, hB⟩ := bdd_near (K := K) hu (a := a) hr hp (C := C * (1 + (|a| + r) ^ 2) ^ p)
      (by positivity) hp0 hgr good
    refine haS (removable hu (ρ := r / 4) (B := B) (by positivity)
      (fun w hw hwa => hB w hw (by linarith)) (fun x hx hxr => ?_))
    exact good x (abs_pos.2 (sub_ne_zero.2 hx)) (by linarith)
  refine bdd_of_boundary hu hC hp0 hp hg (E := ∅) finite_empty (K := K) (fun x _ => ?_)
  by_contra h
  have : x ∈ S := h
  rw [hS0] at this
  exact this

end IGBlueprint.Lib.G19
