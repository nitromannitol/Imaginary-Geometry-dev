import IGBlueprint.Lib.PrintedP8dArcChart
import IGBlueprint.Lib.N24_1SurvivorMean

/-!
Boundary values of the mean of a ray in a one-sided chart. Less the three terms which come from
the chart alone, the mean is the real part of a holomorphic function on the half disk, it is bounded
near every point of the diameter, and at a diameter point away from the tip and the force point it
tends to a constant plus two integer staircases.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3

/-- An integer valued continuous function on a preconnected set is constant. -/
theorem int_valued_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {n : X → ℝ} (hn : ContinuousOn n S) (hint : ∀ v ∈ S, ∃ m : ℤ, n v = m)
    {v w : X} (hv : v ∈ S) (hw : w ∈ S) : n v = n w := by
  have key : ∀ a ∈ S, ∀ b ∈ S, ¬ n a < n b := by
    intro a ha b hb hab
    obtain ⟨m, hm⟩ := hint a ha
    obtain ⟨k, hk⟩ := hint b hb
    rw [hm, hk] at hab
    have hmk : m < k := by exact_mod_cast hab
    have h4 : (m:ℝ) + 1 ≤ (k:ℝ) := by exact_mod_cast Int.add_one_le_of_lt hmk
    have h5 : (m:ℝ) + 1/2 ∈ n '' S :=
      (hS.image n hn).ordConnected.out (mem_image_of_mem n ha) (mem_image_of_mem n hb)
        ⟨by rw [hm]; linarith, by rw [hk]; linarith⟩
    obtain ⟨y, hy, hy'⟩ := h5
    obtain ⟨j, hj⟩ := hint y hy
    have h8 : ((2 * j : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h9 : 2 * j = 2 * m + 1 := by exact_mod_cast h8
    omega
  exact le_antisymm (not_lt.1 (key w hw v hv)) (not_lt.1 (key v hv w hw))

/-- The imaginary part of a logarithm of a function which is positive on the diameter has one
limit there. -/
theorem log_im_limit {Q Λ : ℂ → ℂ} (hQ : ContinuousOn Q (halfDisk 1))
    (hΛ : ContinuousOn Λ (halfDisk 1)) (hexp : ∀ w ∈ halfDisk 1, exp (Λ w) = Q w)
    (hlim : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ Tendsto Q (𝓝[halfDisk 1] (x : ℂ)) (𝓝 d)) :
    ∃ j : ℤ, ∀ x ∈ Ioo (-1 : ℝ) 1,
      Tendsto (fun w => (Λ w).im) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (j * (2 * π))) := by
  have hloc : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ m : ℤ, ∀ᶠ y in 𝓝 x, y ∈ Ioo (-1 : ℝ) 1 →
      Tendsto (fun w => (Λ w).im) (𝓝[halfDisk 1] (y : ℂ)) (𝓝 (m * (2 * π))) := by
    intro x hx
    obtain ⟨d, hd0, hd⟩ := hlim x hx
    have hslit : (d:ℂ) ∈ slitPlane := Or.inl (by simpa using hd0)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hd ((isOpen_lt continuous_const
      continuous_re).mem_nhds (show (0:ℝ) < ((d:ℂ)).re by simpa using hd0)))
    set S : Set ℂ := ball (x:ℂ) ε ∩ halfDisk 1 with hS
    have hSc : Convex ℝ S := (convex_ball _ _).inter convex_halfDisk_one
    have hSre : ∀ w ∈ S, Q w ∈ slitPlane := fun w hw => Or.inl (hsub hw)
    set D : ℂ → ℂ := fun w => Λ w - log (Q w) with hD
    have hDc : ContinuousOn D S :=
      (hΛ.mono inter_subset_right).sub ((hQ.mono inter_subset_right).clog hSre)
    have hDe : ∀ w ∈ S, ∃ m : ℤ, D w = m * (2 * π * I) := by
      intro w hw
      have h1 : exp (D w) = 1 := by
        rw [hD]; dsimp only
        rw [exp_sub, hexp w hw.2, exp_log (slitPlane_ne_zero (hSre w hw)),
          div_self (slitPlane_ne_zero (hSre w hw))]
      exact exp_eq_one_iff.1 h1
    set n : ℂ → ℝ := fun w => (D w).im / (2 * π) with hn
    have hnv : ∀ (w : ℂ) (m : ℤ), D w = m * (2 * π * I) → n w = m := by
      intro w m h
      have h3 : (D w).im = m * (2 * π) := by rw [h]; simp
      rw [hn]; dsimp only; rw [h3, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
    have hnc : ContinuousOn n S := (continuous_im.comp_continuousOn hDc).div_const _
    have hni : ∀ v ∈ S, ∃ m : ℤ, n v = m := fun v hv => by
      obtain ⟨m, hm⟩ := hDe v hv; exact ⟨m, hnv v m hm⟩
    have hne : ∀ y : ℝ, y ∈ Ioo (-1 : ℝ) 1 → |y - x| < ε → (𝓝[S] (y:ℂ)) = 𝓝[halfDisk 1] (y:ℂ) ∧
        S.Nonempty := by
      intro y hy hyx
      have hyb : (y:ℂ) ∈ ball (x:ℂ) ε := by
        rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]; exact hyx
      have h1 : 𝓝[S] (y:ℂ) = 𝓝[halfDisk 1] (y:ℂ) := by
        rw [hS, inter_comm]
        exact (nhdsWithin_restrict _ hyb isOpen_ball).symm
      refine ⟨h1, ?_⟩
      have := N27_5.neBot_halfDisk_one hy
      rw [← h1] at this
      exact Filter.nonempty_of_mem (self_mem_nhdsWithin (a := (y:ℂ)) (s := S))
    have hx0 := (hne x hx (by simpa using hε)).2
    obtain ⟨w0, hw0⟩ := hx0
    obtain ⟨m0, hm0⟩ := hDe w0 hw0
    refine ⟨m0, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy hyI
    rw [mem_ball, Real.dist_eq] at hy
    obtain ⟨h1, -⟩ := hne y hyI hy
    obtain ⟨d', hd'0, hd'⟩ := hlim y hyI
    have h2 : Tendsto (fun w => (log (Q w)).im + m0 * (2 * π)) (𝓝[halfDisk 1] (y:ℂ))
        (𝓝 (m0 * (2 * π))) := by
      have h3 := (hd'.clog (Or.inl (by simpa using hd'0) : (d':ℂ) ∈ slitPlane))
      have h4 := ((continuous_im.tendsto _).comp h3).add_const (m0 * (2 * π) : ℝ)
      rw [show (log (d':ℂ)).im = 0 by rw [← ofReal_log hd'0.le, ofReal_im], zero_add] at h4
      exact h4
    refine h2.congr' ?_
    rw [← h1]
    filter_upwards [self_mem_nhdsWithin] with w hw
    have h5 : n w = m0 := by
      rw [int_valued_const hSc.isPreconnected hnc hni hw hw0, hnv w0 m0 hm0]
    have h6 : (D w).im = m0 * (2 * π) := by
      rw [hn] at h5; dsimp only at h5
      rwa [div_eq_iff Real.two_pi_pos.ne'] at h5
    have h7 : (D w).im = (Λ w).im - (log (Q w)).im := by rw [hD]; simp
    linarith
  choose! m hm using hloc
  have hmc : ContinuousOn (fun x => (m x : ℝ)) (Ioo (-1) 1) := by
    intro x hx
    refine (tendsto_const_nhds (x := (m x : ℝ))).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hm x hx), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.2 (hm x hx))] with y h1 h2 h3
    have := N27_5.neBot_halfDisk_one h2
    have h4 := (hm y h2).self_of_nhds h2
    have h5 := tendsto_nhds_unique (h1 h2) h4
    have h6 := mul_right_cancel₀ Real.two_pi_pos.ne' h5
    exact h6
  refine ⟨m 0, fun x hx => ?_⟩
  have h0 : (0:ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (m x : ℝ) = m 0 := int_valued_const isPreconnected_Ioo hmc
    (fun v _ => ⟨m v, rfl⟩) hx h0
  rw [← h1]
  exact (hm x hx).self_of_nhds hx

theorem harmonic_reciprocal (w v ρ q C : ℝ) (z : ℂ) :
    (CircleWord.reciprocal w v ρ).harmonic q C z = C - (w + ρ * v / 2) / Real.sqrt q -
      2 / Real.sqrt q * (1 - z * cis (-w)).arg - ρ / Real.sqrt q * (1 - z * cis (-v)).arg := by
  unfold CircleWord.harmonic
  have h1 : ∀ f : (CircleWord.reciprocal w v ρ).Idx → ℝ, ∑ i, f i = f ⟨0, by
      simp [CircleWord.reciprocal]⟩ := by
    intro f
    exact Fintype.sum_eq_single _ (fun j hj => absurd (Fin.ext (by
      have h := j.isLt
      simp [CircleWord.reciprocal] at h
      simpa using h)) hj)
  rw [h1, h1]
  rfl

/-- The staircase of the mean along the diameter. -/
def stair (pd : Seed) (U V t : ℝ) : ℝ :=
  2 * π / Real.sqrt pd.q * (⌊(t + U) / (2 * π)⌋ : ℝ) +
    π * pd.ρ / Real.sqrt pd.q * (⌊(t + V) / (2 * π)⌋ : ℝ)

/-- The mean less the terms which come from the chart alone. -/
def chartRest (e : PlaneRay) (pd : Seed) (u : ℝ) (f G Φ : ℂ → ℂ) (z0 w : ℂ) : ℝ :=
  e.mean pd u (f w - z0) - pd.A * (G w).im - pd.σ * (Φ w).im - pd.b * (G w).re

theorem chart_bdry (pd : Seed) (hq : 0 < pd.q) {e : PlaneRay} {u : ℝ}
    (hu : reciprocalDisk (e.trace u) u (e.inv u))
    {f : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u)
    {P : ℂ → ℂ} {θ : ℝ → ℝ} (hP : ChartCoord e u f z0 P θ)
    {G Φ : ℂ → ℂ} (hGd : DifferentiableOn ℂ G (halfDisk 1))
    (hG : ∀ w ∈ halfDisk 1, exp (G w) = f w - z0)
    (hΦd : DifferentiableOn ℂ Φ (halfDisk 1)) (hΦ : ∀ w ∈ halfDisk 1, exp (Φ w) = deriv f w) :
    ∃ (Ψ : ℂ → ℂ) (c : ℝ), DifferentiableOn ℂ Ψ (halfDisk 1) ∧
      (∀ w ∈ halfDisk 1, chartRest e pd u f G Φ z0 w = (Ψ w).re) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, ∃ M : ℝ, ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ),
        |chartRest e pd u f G Φ z0 w| ≤ M) ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, cis (θ x + e.U u) ≠ 1 → cis (θ x + e.V u) ≠ 1 →
        Tendsto (chartRest e pd u f G Φ z0) (𝓝[halfDisk 1] (x : ℂ))
          (𝓝 (c + stair pd (e.U u) (e.V u) (θ x))) := by
  have hPd := hP.diff
  have hP'd : DifferentiableOn ℂ (deriv P) (halfDisk 1) := hPd.deriv isOpen_halfDisk_one
  obtain ⟨Λ, hΛd, hΛ⟩ := exists_holo_log hP'd hP.der
  obtain ⟨j, hj⟩ := log_im_limit hP'd.continuousOn hΛd.continuousOn hΛ hP.arg
  set Q := e.extLog u (fun x => x * e.jCoord u x / Real.exp u) with hQdef
  set L := e.extLog u (fun x => -x ^ 2 * deriv (e.jCoord u) x / Real.exp u) with hLdef
  obtain ⟨hQd, -, hQe⟩ := extLog_Q_spec hu
  obtain ⟨hLd, -, hLe⟩ := extLog_L_spec hu
  rw [← hQdef] at hQd hQe
  rw [← hLdef] at hLd hLe
  have hgc : ContinuousOn (fun w => f w - z0) (halfDisk 1) :=
    hfd.continuousOn.sub continuousOn_const
  have hgm : MapsTo (fun w => f w - z0) (halfDisk 1) (e.exterior u) := hfm
  have hexu : ((Real.exp u : ℝ) : ℂ) = exp (u : ℂ) := ofReal_exp u
  -- the two logarithms of the chart term
  obtain ⟨k1, hk1⟩ := eq_const_of_exp (d := fun w => Q (f w - z0) - (G w + I * P w - u))
    ((hQd.continuousOn.comp hgc hgm).sub ((hGd.continuousOn.add
      (continuousOn_const.mul hPd.continuousOn)).sub continuousOn_const)) (c := 0) (by
    intro w hw
    have hco := hP.coord w hw
    rw [exp_zero, exp_sub, hQe _ (hgm hw), exp_sub, exp_add, hG w hw, ← hco, hexu]
    have h1 : f w - z0 ≠ 0 := by rw [← hG w hw]; exact exp_ne_zero _
    have h2 : e.jCoord u (f w - z0) ≠ 0 := by rw [hco]; exact exp_ne_zero _
    exact div_self (div_ne_zero (mul_ne_zero h1 h2) (exp_ne_zero _)))
  have hder : ∀ w ∈ halfDisk 1,
      deriv (e.jCoord u) (f w - z0) * deriv f w = exp (I * P w) * (I * deriv P w) := by
    intro w hw
    have hN := isOpen_halfDisk_one.mem_nhds hw
    have h1 : HasDerivAt (fun w => f w - z0) (deriv f w) w :=
      (hfd.differentiableAt hN).hasDerivAt.sub_const _
    have h2 : HasDerivAt (fun w => e.jCoord u (f w - z0))
        (deriv (e.jCoord u) (f w - z0) * deriv f w) w :=
      (hasDerivAt_jCoord hu (hfm w hw)).differentiableAt.hasDerivAt.comp w h1
    have h3 : HasDerivAt (fun w => exp (I * P w)) (exp (I * P w) * (I * deriv P w)) w :=
      ((hPd.differentiableAt hN).hasDerivAt.const_mul I).cexp
    have h4 : (fun w => e.jCoord u (f w - z0)) =ᶠ[𝓝 w] fun w => exp (I * P w) :=
      (show ∀ᶠ v in 𝓝 w, v ∈ halfDisk 1 from hN).mono fun v hv => hP.coord v hv
    exact h2.unique (h3.congr_of_eventuallyEq h4)
  have hJ'c : ContinuousOn (fun w => L (f w - z0)) (halfDisk 1) := hLd.continuousOn.comp hgc hgm
  obtain ⟨k2, hk2⟩ := eq_const_of_exp
    (d := fun w => L (f w - z0) - (2 * G w + Λ w + I * P w - I * (π / 2) - Φ w - u))
    (hJ'c.sub ((((((continuousOn_const.mul hGd.continuousOn).add hΛd.continuousOn).add
      (continuousOn_const.mul hPd.continuousOn)).sub continuousOn_const).sub
      hΦd.continuousOn).sub continuousOn_const)) (c := 0) (by
    intro w hw
    have hf' : deriv f w ≠ 0 := by rw [← hΦ w hw]; exact exp_ne_zero _
    have hJ' : deriv (e.jCoord u) (f w - z0) = exp (I * P w) * (I * deriv P w) / deriv f w :=
      (eq_div_iff hf').2 (hder w hw)
    have h2 : exp (2 * G w) = (f w - z0) ^ 2 := by
      rw [two_mul, exp_add, hG w hw, sq]
    have h3 : exp (I * (π / 2)) = I := by
      rw [mul_comm, exp_mul_I, ← ofReal_ofNat, ← ofReal_div, ← ofReal_cos, ← ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have h1 : f w - z0 ≠ 0 := by rw [← hG w hw]; exact exp_ne_zero _
    rw [exp_zero, exp_sub, hLe _ (hgm hw), exp_sub, exp_sub, exp_sub, exp_add, exp_add, h2,
      hΛ w hw, h3, hΦ w hw, hJ', hexu]
    have h4 : deriv P w ≠ 0 := hP.der w hw
    have h5 : exp (u : ℂ) ≠ 0 := exp_ne_zero _
    have h6 : exp (I * P w) ≠ 0 := exp_ne_zero _
    field_simp
    rw [I_sq, neg_neg])
  set s := Real.sqrt pd.q with hs
  set U := e.U u with hU
  set V := e.V u with hV
  set K : ℝ := pd.C + (U + pd.ρ * V / 2) / s + pd.a * (2 * π * k1) - pd.σ * (2 * π * k2)
    - π * pd.σ / 2 with hK
  set l1 : ℂ → ℂ := fun w => log (1 - exp (I * (P w + U))) with hl1
  set l2 : ℂ → ℂ := fun w => log (1 - exp (I * (P w + V))) with hl2
  set Ψ : ℂ → ℂ := fun w => (K : ℂ) + ((pd.σ + pd.A : ℝ) : ℂ) * P w + (pd.σ : ℂ) * I * Λ w
    + (pd.b : ℂ) * I * P w + ((2 / s : ℝ) : ℂ) * I * l1 w + ((pd.ρ / s : ℝ) : ℂ) * I * l2 w with hΨ
  have hPH : ∀ w ∈ halfDisk 1, 0 < (P w).im := by
    intro w hw
    have h1 : ‖e.jCoord u (f w - z0)‖ < 1 := by
      have := (jCoord_mem hu (hfm w hw)).1
      simpa using this
    have h2 : ‖e.jCoord u (f w - z0)‖ = Real.exp (-(P w).im) := by
      rw [hP.coord w hw, norm_exp]; congr 1; simp
    rw [h2, Real.exp_lt_one_iff] at h1
    linarith
  have hslit : ∀ (a : ℝ), ∀ w ∈ halfDisk 1, 1 - exp (I * (P w + a)) ∈ slitPlane := by
    intro a w hw
    left
    have h1 : ‖exp (I * (P w + a))‖ < 1 := by
      rw [norm_exp, Real.exp_lt_one_iff]
      simpa using hPH w hw
    have h2 := (re_le_norm (exp (I * (P w + a)))).trans_lt h1
    rw [sub_re, one_re]; linarith
  have hld : ∀ a : ℝ, DifferentiableOn ℂ (fun w => log (1 - exp (I * (P w + a))))
      (halfDisk 1) := fun a =>
    ((differentiableOn_const _).sub ((hPd.add_const _).const_mul I).cexp).clog (hslit a)
  have hΨd : DifferentiableOn ℂ Ψ (halfDisk 1) :=
    ((((((differentiableOn_const _).add (hPd.const_mul _)).add (hΛd.const_mul _)).add
      (hPd.const_mul _)).add ((hld U).const_mul _)).add ((hld V).const_mul _))
  have harg : ∀ (a : ℝ), ∀ w ∈ halfDisk 1,
      (1 - e.jCoord u (f w - z0) * cis a).arg = (log (1 - exp (I * (P w + a)))).im := by
    intro a w hw
    rw [log_im, hP.coord w hw, cis, ← exp_add, mul_add, mul_comm (a:ℂ) I]
  have hrest : ∀ w ∈ halfDisk 1, chartRest e pd u f G Φ z0 w = (Ψ w).re := by
    intro w hw
    have hQv : Q (f w - z0) = G w + I * P w - u + k1 * (2 * π * I) := by
      have := hk1 w hw; rw [zero_add] at this; linear_combination this
    have hLv : L (f w - z0) =
        2 * G w + Λ w + I * P w - I * (π / 2) - Φ w - u + k2 * (2 * π * I) := by
      have := hk2 w hw; rw [zero_add] at this; linear_combination this
    have hQi : (Q (f w - z0)).im = (G w).im + (P w).re + 2 * π * k1 := by
      rw [hQv]; simp; ring
    have hQr : (Q (f w - z0)).re = (G w).re - (P w).im - u := by rw [hQv]; simp; ring
    have hLi : (L (f w - z0)).im =
        2 * (G w).im + (Λ w).im + (P w).re - π / 2 - (Φ w).im + 2 * π * k2 := by
      rw [hLv]; simp; ring
    have hct : e.chartTerm pd u (f w - z0) = pd.a * (Q (f w - z0)).im - pd.σ * (L (f w - z0)).im
        + pd.b * (Q (f w - z0)).re + pd.b * u - π * pd.σ := rfl
    have hme : e.mean pd u (f w - z0) = (e.lifted pd.ρ u).harmonic pd.q pd.C
        (e.jCoord u (f w - z0)) + e.chartTerm pd u (f w - z0) := by
      unfold PlaneRay.mean
      rw [if_pos (hfm w hw)]
      rfl
    have hha : (e.lifted pd.ρ u).harmonic pd.q pd.C (e.jCoord u (f w - z0))
        = pd.C + (U + pd.ρ * V / 2) / s - 2 / s * (l1 w).im - pd.ρ / s * (l2 w).im := by
      unfold PlaneRay.lifted
      rw [harmonic_reciprocal, neg_neg, neg_neg, harg U w hw, harg V w hw, ← hU, ← hV, ← hs]
      ring
    have ha : pd.a = 2 * pd.σ + pd.A := rfl
    have hΨr : (Ψ w).re = K + (pd.σ + pd.A) * (P w).re - pd.σ * (Λ w).im - pd.b * (P w).im
        - 2 / s * (l1 w).im - pd.ρ / s * (l2 w).im := by
      rw [hΨ]; dsimp only
      simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        zero_mul, sub_zero, add_zero, zero_sub, zero_add]
      ring
    unfold chartRest
    rw [hme, hha, hct, hQi, hQr, hLi, hΨr, hK, ha]
    ring
  -- the limit of the part which does not jump
  have hsm : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto
      (fun w => K + (pd.σ + pd.A) * (P w).re - pd.σ * (Λ w).im - pd.b * (P w).im)
      (𝓝[halfDisk 1] (x : ℂ))
      (𝓝 (K + (pd.σ + pd.A) * θ x - pd.σ * (j * (2 * π)))) := by
    intro x hx
    have h1 := (continuous_re.tendsto _).comp (hP.lim x hx)
    have h2 := (continuous_im.tendsto _).comp (hP.lim x hx)
    rw [ofReal_re] at h1
    rw [ofReal_im] at h2
    have := (((h1.const_mul (pd.σ + pd.A)).const_add K).sub ((hj x hx).const_mul pd.σ)).sub
      (h2.const_mul pd.b)
    rw [mul_zero, sub_zero] at this
    exact this
  have hsplit : ∀ w ∈ halfDisk 1, chartRest e pd u f G Φ z0 w =
      (K + (pd.σ + pd.A) * (P w).re - pd.σ * (Λ w).im - pd.b * (P w).im)
        - 2 / s * (l1 w).im - pd.ρ / s * (l2 w).im := by
    intro w hw
    rw [hrest w hw, hΨ]; dsimp only
    simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      zero_mul, sub_zero, add_zero, zero_sub, zero_add]
    ring
  have hσA : pd.σ + pd.A = (pd.ρ + 2) / (2 * s) := by
    show pd.σ + (pd.r / fullTurn - pd.σ) = _
    have h1 : lam pd.q = π / s := rfl
    rw [add_sub_cancel]
    unfold Seed.r fullTurn
    rw [h1]
    have h2 : s ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    have h3 := Real.pi_ne_zero
    field_simp
  set c : ℝ := K - pd.σ * (j * (2 * π)) - 2 / s * (U / 2 - π / 2) - pd.ρ / s * (V / 2 - π / 2)
    with hc
  refine ⟨Ψ, c, hΨd, hrest, fun x hx => ?_, fun x hx h1 h2 => ?_⟩
  · refine ⟨|K + (pd.σ + pd.A) * θ x - pd.σ * (j * (2 * π))| + 1 + |2 / s| * π + |pd.ρ / s| * π,
      ?_⟩
    have h1 := (hsm x hx).abs.eventually (Iio_mem_nhds (lt_add_one _))
    filter_upwards [h1, self_mem_nhdsWithin] with w hw hwm
    rw [hsplit w hwm]
    have b1 : |2 / s * (l1 w).im| ≤ |2 / s| * π := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by rw [hl1]; dsimp only; rw [log_im];
                                          exact abs_arg_le_pi _) (abs_nonneg _)
    have b2 : |pd.ρ / s * (l2 w).im| ≤ |pd.ρ / s| * π := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by rw [hl2]; dsimp only; rw [log_im];
                                          exact abs_arg_le_pi _) (abs_nonneg _)
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hw.le b1)) b2)
  · have hl : ∀ a : ℝ, cis (θ x + a) ≠ 1 → Tendsto
        (fun w => (log (1 - exp (I * (P w + a)))).im) (𝓝[halfDisk 1] (x : ℂ))
        (𝓝 ((θ x + a) / 2 - π / 2 - π * (⌊(θ x + a) / (2 * π)⌋ : ℝ))) := by
      intro a ha
      have h3 : Tendsto (fun w => 1 - exp (I * (P w + a))) (𝓝[halfDisk 1] (x : ℂ))
          (𝓝 (1 - cis (θ x + a))) := by
        have h4 := (continuous_exp.tendsto _).comp
          (((hP.lim x hx).add_const (a : ℂ)).const_mul I)
        rw [show exp (I * ((θ x : ℂ) + a)) = cis (θ x + a) by
          rw [cis, mul_comm]; push_cast; ring_nf] at h4
        exact h4.const_sub 1
      have h5 : 1 - cis (θ x + a) ∈ slitPlane := by
        left
        have h6 : ‖cis (θ x + a)‖ = 1 := by
          rw [cis]; exact norm_exp_ofReal_mul_I _
        have h7 : (cis (θ x + a)).re < 1 := by
          refine lt_of_le_of_ne ((re_le_norm _).trans h6.le) fun h => ha ?_
          have h8 := Complex.sq_norm (cis (θ x + a))
          rw [h6, normSq_apply, h] at h8
          have h9 : (cis (θ x + a)).im = 0 := by
            have : (cis (θ x + a)).im * (cis (θ x + a)).im = 0 := by linarith
            exact mul_self_eq_zero.1 this
          exact Complex.ext (by simpa using h) (by simpa using h9)
        rw [sub_re, one_re]; linarith
      have h10 := (continuous_im.tendsto _).comp (h3.clog h5)
      rw [log_im, N24_1.arg_one_sub_cis_eq ha] at h10
      exact h10
    have h3 := ((hsm x hx).sub ((hl U h1).const_mul (2 / s))).sub ((hl V h2).const_mul (pd.ρ / s))
    have h4 : K + (pd.σ + pd.A) * θ x - pd.σ * (j * (2 * π))
        - 2 / s * ((θ x + U) / 2 - π / 2 - π * (⌊(θ x + U) / (2 * π)⌋ : ℝ))
        - pd.ρ / s * ((θ x + V) / 2 - π / 2 - π * (⌊(θ x + V) / (2 * π)⌋ : ℝ))
        = c + stair pd U V (θ x) := by
      have h5 : s ≠ 0 := (Real.sqrt_pos.2 hq).ne'
      rw [hσA, hc, stair, ← hs]
      field_simp
      ring
    rw [h4] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hsplit w hw).symm

end IGBlueprint.PrintedIV.P8d
