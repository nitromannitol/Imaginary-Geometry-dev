import IGBlueprint.Lib.G19Bank
import IGBlueprint.Lib.G19Offset
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N21_2FinKoebe

/-!
# G19: the boundary values of the mean at two boundary points differ by a bounded amount

`bank_close`: `f` maps the half plane into the exterior of the trace at time `s`, and at two boundary points the disc
coordinate of `f - z` continues with values on the unit circle. Then the mean minus `σ arg f'` has boundary values at
both points, and they differ by at most `π (2 + |ρ|) / √q + 4 π |σ|`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.G19
open IGBlueprint IGBlueprint.Lib.N21_3

set_option quotPrecheck false in
local notation "U" => {z : ℂ | 0 < z.im}

/-- The disc coordinate `G` continues across the boundary near `x` as `exp Φ`, with `Φ` imaginary on the line. -/
def Bank (G Φ : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ r > (0:ℝ), DifferentiableOn ℂ Φ (ball (x:ℂ) r) ∧ (∀ w ∈ ball (x:ℂ) r ∩ U, G w = exp (Φ w)) ∧
    (∀ t : ℝ, (t:ℂ) ∈ ball (x:ℂ) r → (Φ t).re = 0) ∧ 0 < (deriv Φ x).im

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
lemma log_diff {g G : ℂ → ℂ} (hg : ContinuousOn g U) (hG : DifferentiableOn ℂ G U)
    (he : ∀ w ∈ U, exp (g w) = G w) :
    DifferentiableOn ℂ g U ∧ ∀ w ∈ U, deriv g w = deriv G w / G w := by
  have key : ∀ w ∈ U, HasDerivAt g (deriv G w / G w) w := by
    intro w hw
    have hG0 : G w ≠ 0 := he w hw ▸ exp_ne_zero _
    have hGd : HasDerivAt G (deriv G w) w :=
      (hG.differentiableAt (isOpen_upper.mem_nhds hw)).hasDerivAt
    have hq : G w / G w ∈ slitPlane := by rw [div_self hG0]; exact one_mem_slitPlane
    have h1 : HasDerivAt (fun y => g w + log (G y / G w)) (deriv G w / G w) w := by
      have h2 := (hGd.div_const (G w)).clog hq
      rw [div_self hG0, div_one] at h2
      exact h2.const_add (g w)
    refine h1.congr_of_eventuallyEq ?_
    have hc : ContinuousAt g w := hg.continuousAt (isOpen_upper.mem_nhds hw)
    have hsmall : ∀ᶠ y in 𝓝 w, ‖g y - g w‖ < π := by
      have h3 : Tendsto (fun y => ‖g y - g w‖) (𝓝 w) (𝓝 0) := by
        have := (hc.sub (continuousAt_const (y := g w))).norm.tendsto
        simpa using this
      exact h3.eventually_lt_const Real.pi_pos
    filter_upwards [hsmall, isOpen_upper.mem_nhds hw] with y hy hyU
    have h4 := abs_lt.1 ((abs_im_le_norm (g y - g w)).trans_lt hy)
    rw [← he y hyU, ← he w hw, ← Complex.exp_sub, log_exp h4.1 h4.2.le]
    ring
  exact ⟨fun w hw => (key w hw).differentiableAt.differentiableWithinAt, fun w hw => (key w hw).deriv⟩

/-- **The boundary values at two boundary points are close.** -/
theorem bank_close {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (p : Seed) (ha : p.a = 2 * p.σ) (hb0 : p.b = 0)
    {z : ℂ} {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U)
    (hm : ∀ w ∈ U, f w - z ∈ e.exterior s)
    {a : ℂ → ℝ} (hac : ContinuousOn a U)
    (had : ∀ w ∈ U, deriv f w = ‖deriv f w‖ * Complex.exp (a w * I))
    {ξ η : ℝ} {Φ Ψ : ℂ → ℂ}
    (hξ : Bank (fun w => e.jCoord s (f w - z)) Φ ξ) (hη : Bank (fun w => e.jCoord s (f w - z)) Ψ η)
    (m1 : exp (Φ ξ) * cis (-(-e.U s)) ≠ 1) (m2 : exp (Φ ξ) * cis (-(-e.V s)) ≠ 1)
    (n1 : exp (Ψ η) * cis (-(-e.U s)) ≠ 1) (n2 : exp (Ψ η) * cis (-(-e.V s)) ≠ 1) :
    ∃ c d : ℝ, |c - d| ≤ π * (2 + |p.ρ|) / Real.sqrt p.q + 4 * π * |p.σ| ∧
      Tendsto (fun w => e.mean p s (f w - z) - p.σ * a w) (𝓝[U] (ξ : ℂ)) (𝓝 c) ∧
      Tendsto (fun w => e.mean p s (f w - z) - p.σ * a w) (𝓝[U] (η : ℂ)) (𝓝 d) := by
  set G : ℂ → ℂ := fun w => e.jCoord s (f w - z) with hGdef
  have hI : (I:ℂ) ∈ U := by simp
  have hpi := Real.pi_pos
  have hGd : DifferentiableOn ℂ G U := by
    intro w hw
    have h1 := (hasDerivAt_jCoord hf (hm w hw)).differentiableAt
    exact (h1.comp w ((hfd.differentiableAt (isOpen_upper.mem_nhds hw)).sub_const z)).differentiableWithinAt
  have hGm : ∀ w ∈ U, G w ∈ (puncDisc : Set ℂ) := fun w hw => jCoord_mem hf (hm w hw)
  have hGn : ∀ w ∈ U, ‖G w‖ < 1 := fun w hw => by
    have := (hGm w hw).1
    simpa [mem_ball_zero_iff] using this
  have hG0 : ∀ w ∈ U, G w ≠ 0 := fun w hw => by
    have := (hGm w hw).2
    simpa using this
  have hGi : InjOn G U := by
    intro x hx y hy h
    have h1 := congrArg (chart (e.inv s)) h
    simp only [hGdef] at h1
    rw [chart_jCoord hf (hm x hx), chart_jCoord hf (hm y hy), sub_left_inj] at h1
    exact hfi hx hy h1
  obtain ⟨g, hgc, hge⟩ := exists_log isOpen_upper convex_upper ⟨I, hI⟩ hGd.continuousOn hG0
  obtain ⟨hgd, hgder⟩ := log_diff hgc hGd hge
  have hg' : ∀ w ∈ U, deriv g w ≠ 0 := fun w hw => by
    rw [hgder w hw]
    exact div_ne_zero (Lib.N79_1Ring.deriv_ne_zero_of_injOn isOpen_upper hGd hGi hw) (hG0 w hw)
  obtain ⟨Lg, hLc, hLe⟩ := exists_log isOpen_upper convex_upper ⟨I, hI⟩
    (hgd.deriv isOpen_upper).continuousOn hg'
  have hre : ∀ w ∈ U, (g w).re < 0 := fun w hw => by
    have h1 := hGn w hw
    rwa [← hge w hw, Complex.norm_exp, Real.exp_lt_one_iff] at h1
  have hinj : InjOn (fun w => exp (g w)) U := by
    intro x hx y hy h
    simp only at h
    rw [hge x hx, hge y hy] at h
    exact hGi hx hy h
  -- the mean is a global formula
  have hQ := extLog_Q_spec hf
  have hL := extLog_L_spec hf
  set Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s) with hQd
  set L := e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) with hLd
  set β : ℂ → ℂ := fun w => (Real.log ‖deriv f w‖ : ℂ) + a w * I with hβ
  have hf0 : ∀ w ∈ U, deriv f w ≠ 0 := fun w hw => Lib.N79_1Ring.deriv_ne_zero_of_injOn isOpen_upper hfd hfi hw
  have hβe : ∀ w ∈ U, Complex.exp (β w) = deriv f w := by
    intro w hw
    have h3 : 0 < ‖deriv f w‖ := norm_pos_iff.2 (hf0 w hw)
    rw [hβ]
    simp only [Complex.exp_add]
    rw [← Complex.ofReal_exp, Real.exp_log h3, ← had w hw]
  have hderivc : ContinuousOn (deriv f) U := (hfd.deriv isOpen_upper).continuousOn
  have hβc : ContinuousOn β U := by
    refine ContinuousOn.add ?_ ((continuous_ofReal.comp_continuousOn hac).mul continuousOn_const)
    exact continuous_ofReal.comp_continuousOn
      (hderivc.norm.log fun w hw => (norm_pos_iff.2 (hf0 w hw)).ne')
  set T : ℂ → ℂ := fun w => 2 * Q (f w - z) - L (f w - z) - g w + Lg w - π / 2 * I - β w with hT
  have hzc : ContinuousOn (fun w => f w - z) U := hfd.continuousOn.sub continuousOn_const
  have hzm : MapsTo (fun w => f w - z) U (e.exterior s) := fun w hw => hm w hw
  have hTc : ContinuousOn T U :=
    ((((((continuousOn_const.mul (hQ.1.continuousOn.comp hzc hzm)).sub (hL.1.continuousOn.comp hzc hzm)).sub
      hgc).add hLc).sub continuousOn_const).sub hβc)
  have hTe : ∀ w ∈ U, Complex.exp (T w) = I / Real.exp s := by
    intro w hw
    have hx := hm w hw
    have hzw : f w - z ≠ 0 := fun h => Lib.N21_2Fin.zero_notMem_exterior e s (h ▸ hx)
    have hD : HasDerivAt G (deriv (e.jCoord s) (f w - z) * deriv f w) w := by
      have h3 := (hasDerivAt_jCoord hf hx).differentiableAt.hasDerivAt
      exact h3.comp w ((hfd.differentiableAt (isOpen_upper.mem_nhds hw)).hasDerivAt.sub_const z)
    have hj : deriv (e.jCoord s) (f w - z) = deriv G w / deriv f w := by
      rw [hD.deriv, mul_div_cancel_right₀ _ (hf0 w hw)]
    have hGd0 : deriv G w ≠ 0 := Lib.N79_1Ring.deriv_ne_zero_of_injOn isOpen_upper hGd hGi hw
    have hes : (Real.exp s : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos s).ne'
    have hf0w := hf0 w hw
    have hGw := hG0 w hw
    have hjw : e.jCoord s (f w - z) = G w := rfl
    have hI2 : Complex.exp (π / 2 * I) = I := exp_pi_div_two_mul_I
    simp only [hT]
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_sub, Complex.exp_sub, two_mul,
      Complex.exp_add, hQ.2.2 _ hx, hL.2.2 _ hx, hge w hw, hLe w hw, hgder w hw, hI2, hβe w hw, hj, hjw]
    field_simp
    rw [I_sq]
  have hTconst : ∀ w ∈ U, T w = T I := by
    obtain ⟨n, hn⟩ := log_unique convex_upper.isPreconnected ⟨I, hI⟩ hTc
      (continuousOn_const (c := T I)) (fun w hw => (hTe w hw).trans (hTe I hI).symm)
    have h0 : (n:ℂ) * (2 * π * I) = 0 := by
      have := hn I hI
      linear_combination -this
    intro w hw
    rw [hn w hw, h0, add_zero]
  set K : ℝ := p.C - (-e.U s + p.ρ * -e.V s / 2) / Real.sqrt p.q + p.σ * (T I).im - π * p.σ / 2 with hK
  set W : ℂ → ℝ := fun v => -(2 / Real.sqrt p.q * (1 - v * cis (-(-e.U s))).arg)
    - p.ρ / Real.sqrt p.q * (1 - v * cis (-(-e.V s))).arg with hW
  have hmean : ∀ w ∈ U, e.mean p s (f w - z) - p.σ * a w
      = K + W (G w) + p.σ * (g w).im - p.σ * (Lg w).im := by
    intro w hw
    have hx := hm w hw
    have hTim : (T I).im = 2 * (Q (f w - z)).im - (L (f w - z)).im - (g w).im + (Lg w).im - π / 2 - a w := by
      rw [← hTconst w hw]
      have i2 : ((π:ℂ) / 2 * I).im = π / 2 := by simp
      have i3 : (β w).im = a w := by simp [hβ]
      have i4 : ((2:ℂ) * Q (f w - z)).im = 2 * (Q (f w - z)).im := by simp [Complex.mul_im]
      simp only [hT, Complex.sub_im, Complex.add_im, i2, i3, i4]
    have h3 : e.mean p s (f w - z) = (e.lifted p.ρ s).harmonic p.q p.C (G w)
        + (p.a * (Q (f w - z)).im - p.σ * (L (f w - z)).im - π * p.σ) := by
      rw [PlaneRay.mean, if_pos hx, PlaneRay.extMean, PlaneRay.chartTerm]
      simp only [hb0, ← hQd, ← hLd, zero_mul, add_zero, hGdef]
    have h4 : (e.lifted p.ρ s).harmonic p.q p.C (G w) = p.C - (-e.U s + p.ρ * -e.V s / 2) / Real.sqrt p.q
        - 2 / Real.sqrt p.q * (1 - G w * cis (-(-e.U s))).arg
        - p.ρ / Real.sqrt p.q * (1 - G w * cis (-(-e.V s))).arg :=
      Lib.N21_2Fin.harmonic_recip _ _ _ _ _ _
    rw [h3, h4, ha, hK, hW]
    simp only [hTim]
    ring
  -- at one boundary point
  have one : ∀ (x : ℝ) (Θ : ℂ → ℂ), Bank G Θ x → exp (Θ x) * cis (-(-e.U s)) ≠ 1 →
      exp (Θ x) * cis (-(-e.V s)) ≠ 1 → ∃ Θ' : ℂ → ℂ, Arc g Θ' x ∧ |W (exp (Θ x))| ≤
        π / 2 * ((2 + |p.ρ|) / Real.sqrt p.q) ∧
        ∀ l, Tendsto Lg (𝓝[U] (x:ℂ)) (𝓝 l) → Tendsto (fun w => e.mean p s (f w - z) - p.σ * a w)
          (𝓝[U] (x : ℂ)) (𝓝 (K + W (exp (Θ x)) + p.σ * (Θ' x).im - p.σ * l.im)) := by
    intro x Θ ⟨r, hr, h1, h2, h3, h4⟩ k1 k2
    have hDc : Convex ℝ (ball (x:ℂ) r ∩ U) := (convex_ball _ _).inter convex_upper
    have hDne : (ball (x:ℂ) r ∩ U).Nonempty := by
      refine ⟨(x:ℂ) + (r/2 : ℝ) * I, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      · show 0 < ((x:ℂ) + (r/2 : ℝ) * I).im
        simpa using hr
    obtain ⟨n, hn⟩ := log_unique hDc.isPreconnected hDne (hgc.mono inter_subset_right)
      (h1.continuousOn.mono inter_subset_left)
      (fun w hw => by rw [hge w hw.2]; exact h2 w hw)
    set Θ' : ℂ → ℂ := fun w => Θ w + n * (2 * π * I) with hΘ'
    have harc : Arc g Θ' x := by
      refine ⟨r, hr, h1.add_const _, fun w hw => hn w hw, fun t ht => ?_, ?_⟩
      · have i1 : ((n:ℂ) * (2 * π * I)).re = 0 := by simp
        rw [hΘ']; simp only [add_re, i1, add_zero]
        exact h3 t ht
      · rw [hΘ', deriv_add_const]; exact h4
    have hex : exp (Θ' x) = exp (Θ x) := by
      rw [hΘ']; simp only [Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    have hnorm : ‖exp (Θ x)‖ = 1 := by
      rw [Complex.norm_exp, h3 x (mem_ball_self hr), Real.exp_zero]
    have hcis : ∀ u : ℝ, ‖cis u‖ = 1 := fun u => by rw [cis, norm_exp_ofReal_mul_I]
    have hslit : ∀ u : ℝ, exp (Θ x) * cis u ≠ 1 → 0 < (1 - exp (Θ x) * cis u).re := by
      intro u h
      have h5 := re_lt_one_of_norm (by rw [norm_mul, hnorm, hcis, one_mul]) h
      rw [sub_re, one_re]; linarith
    have s1 := hslit _ k1
    have s2 := hslit _ k2
    refine ⟨Θ', harc, ?_, fun l hl => ?_⟩
    · have a1 := abs_arg_le_pi_div_two_iff.2 s1.le
      have a2 := abs_arg_le_pi_div_two_iff.2 s2.le
      have hsq := Real.sqrt_nonneg p.q
      simp only [hW]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_div, abs_div, abs_of_nonneg hsq, abs_two]
      have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 / Real.sqrt p.q by positivity)
      have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ |p.ρ| / Real.sqrt p.q by positivity)
      refine (add_le_add b1 b2).trans_eq ?_
      ring
    · have hg1 := harc.tendsto
      rw [← harc.val] at hg1
      have hG1 : Tendsto G (𝓝[U] (x:ℂ)) (𝓝 (exp (Θ x))) := by
        rw [← hex]
        refine hg1.cexp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw using hge w hw
      have word : ∀ u : ℝ, 0 < (1 - exp (Θ x) * cis u).re →
          Tendsto (fun w => (1 - G w * cis u).arg) (𝓝[U] (x:ℂ)) (𝓝 (1 - exp (Θ x) * cis u).arg) := by
        intro u hu
        exact (continuousAt_arg (Or.inl hu)).tendsto.comp ((hG1.mul_const _).const_sub 1)
      have hWt : Tendsto (fun w => W (G w)) (𝓝[U] (x:ℂ)) (𝓝 (W (exp (Θ x)))) :=
        (((word _ s1).const_mul _).neg).sub ((word _ s2).const_mul _)
      have hgi := (continuous_im.tendsto _).comp hg1
      have hli := (continuous_im.tendsto _).comp hl
      refine (((hWt.const_add K).add (hgi.const_mul p.σ)).sub (hli.const_mul p.σ)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (hmean w hw).symm
  obtain ⟨Φ', hA, hWξ, hTξ⟩ := one ξ Φ hξ m1 m2
  obtain ⟨Ψ', hB, hWη, hTη⟩ := one η Ψ hη n1 n2
  have hh := height_close hgd hre hinj hA hB
  obtain ⟨lx, ly, hlx, hly, -, -, hsh⟩ := sheet_close hgd hre hinj hLc hLe hA hB
  refine ⟨_, _, ?_, hTξ lx hlx, hTη ly hly⟩
  have e : ∀ A B C D E F : ℝ, (K + A + p.σ * C - p.σ * E) - (K + B + p.σ * D - p.σ * F)
      = (A - B) + p.σ * (C - D) - p.σ * (E - F) := fun A B C D E F => by ring
  rw [e]
  have h1 := abs_sub (W (exp (Φ ξ))) (W (exp (Ψ η)))
  have h2 : |p.σ * ((Φ' ξ).im - (Ψ' η).im)| ≤ |p.σ| * (2 * π) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hh.le (abs_nonneg _)
  have h3 : |p.σ * (lx.im - ly.im)| ≤ |p.σ| * (2 * π) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsh (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (h1.trans (add_le_add hWξ hWη)) h2)) h3).trans_eq ?_
  ring

end IGBlueprint.Lib.G19
