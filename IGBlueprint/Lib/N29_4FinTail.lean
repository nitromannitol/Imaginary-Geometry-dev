import IGBlueprint.ForceMeans
import IGBlueprint.Lib.N29_4
import InteractingSLE.Spec.Sec7.Aux57

/-! # Node 29.4: the derivative argument at infinity

For a hull `A` with mapping-out function `g` the canonical logarithm of `g'` tends to `0` at
infinity in the whole of `H \ A`, also along the real line. Hence the derivative argument `argDeriv`
of a valid path is the imaginary part of the canonical logarithm. -/

set_option autoImplicit false
noncomputable section

open Complex Set Metric Filter Topology
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Sec7
local notation "QH" => QuantumZipper.H

theorem norm_log_le {u : ℂ} (h : ‖u - 1‖ ≤ 1 / 2) : ‖log u‖ ≤ 2 * ‖u - 1‖ := by
  have := Complex.norm_log_one_add_half_le_self h
  rw [add_sub_cancel] at this
  linarith [norm_nonneg (u - 1)]

variable {A : Set ℂ} {g G L : ℂ → ℂ} {x r M : ℝ}

theorem refl_norm_sub_le (hG : IsBdryReflection A g G x r)
    (hM : ∀ z ∈ QH \ A, ‖g z - z‖ ≤ M) {w : ℂ} (hw : w ∈ ball (x : ℂ) r) : ‖G w - w‖ ≤ M := by
  have hup : ∀ v ∈ ball (x : ℂ) r, 0 < v.im → ‖G v - v‖ ≤ M := fun v hv hvi => by
    rw [hG.eqOn ⟨hv, hvi⟩]; exact hM v (hG.subset ⟨hv, hvi⟩)
  rcases lt_trichotomy w.im 0 with h | h | h
  · have hc : conj w ∈ ball (x : ℂ) r := QuantumZipper.CA.conj_mem_ball_ofReal hw
    have h1 := hup _ hc (by simpa using h)
    have h2 := hG.map_conj (conj w) hc
    rw [conj_conj] at h2
    rw [h2, ← Complex.norm_conj, map_sub, conj_conj]
    exact h1
  · have hwr : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [h])
    have : (𝓝[QH] w).NeBot := by rw [← hwr]; exact N29_3R.neBot w.re
    have hcont : ContinuousAt (fun v => ‖G v - v‖) w :=
      (((hG.diff.differentiableAt (isOpen_ball.mem_nhds hw)).continuousAt).sub continuousAt_id).norm
    refine le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) (?_ : ∀ᶠ v in 𝓝[QH] w, _)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw)] with v h1 h2
    exact hup v h2 h1
  · exact hup w hw h

theorem refl_deriv_sub_one_le (hG : IsBdryReflection A g G x r)
    (hM : ∀ z ∈ QH \ A, ‖g z - z‖ ≤ M) {w : ℂ} (hw : w ∈ ball (x : ℂ) (r / 2)) :
    ‖deriv G w - 1‖ ≤ 4 * M / r := by
  have hr := hG.pos
  have hsub : closedBall w (r / 4) ⊆ ball (x : ℂ) r := by
    intro v hv
    have h1 := mem_ball.1 hw
    have h2 := mem_closedBall.1 hv
    exact mem_ball.2 (by linarith [dist_triangle v w x])
  have hd : DifferentiableOn ℂ (fun u => G u - u) (ball (x : ℂ) r) := hG.diff.sub differentiableOn_id
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < r / 4)
    (hd.diffContOnCl_ball hsub)
    (fun u hu => refl_norm_sub_le hG hM (hsub (sphere_subset_closedBall hu)))
  have hw' : w ∈ ball (x : ℂ) r := hsub (mem_closedBall_self (by positivity))
  have hdiff : DifferentiableAt ℂ G w := hG.diff.differentiableAt (isOpen_ball.mem_nhds hw')
  have e : deriv (fun u => G u - u) w = deriv G w - 1 :=
    (hdiff.hasDerivAt.sub (hasDerivAt_id' w)).deriv
  rw [e] at hC
  refine hC.trans (le_of_eq ?_)
  field_simp

/-- On a half ball around a far real point the canonical logarithm is the principal one. -/
theorem canon_eq_log_refl (hA : IsHPHull A) (hg : IsMapOut A g) (hL : IsCanonicalDerivLog A g L)
    (hG : IsBdryReflection A g G x r) (hM : ∀ z ∈ QH \ A, ‖g z - z‖ ≤ M) (hMr : 8 * M ≤ r) {z : ℂ}
    (hz : z ∈ ball (x : ℂ) (r / 2) ∩ QH) : L z = log (deriv G z) := by
  have hr := hG.pos
  have hhalf : ball (x : ℂ) (r / 2) ⊆ ball (x : ℂ) r := ball_subset_ball (by linarith)
  have hq : ∀ w ∈ ball (x : ℂ) (r / 2), ‖deriv G w - 1‖ ≤ 1 / 2 := fun w hw =>
    (refl_deriv_sub_one_le hG hM hw).trans (by rw [div_le_iff₀ hr]; linarith)
  have hslit : ∀ w ∈ ball (x : ℂ) (r / 2), deriv G w ∈ slitPlane := fun w hw =>
    mem_slitPlane_of_norm_sub_one_le (hq w hw)
  have hdc : ContinuousOn (deriv G) (ball (x : ℂ) r) := (hG.diff.deriv isOpen_ball).continuousOn
  have hlog : ContinuousOn (fun w => log (deriv G w)) (ball (x : ℂ) (r / 2)) :=
    (hdc.mono hhalf).clog hslit
  set S := ball (x : ℂ) (r / 2) ∩ QH with hS
  have hSH : S ⊆ QH \ A := fun w hw => hG.subset ⟨hhalf hw.1, hw.2⟩
  have hSc : IsPreconnected S :=
    ((convex_ball _ _).inter (convex_halfSpace_gt (f := fun z : ℂ => z.im)
      Complex.imLm.isLinear 0)).isPreconnected
  obtain ⟨n, hn⟩ := Restart.exists_int_eqOn_of_exp_eq hSc (hL.1.1.continuousOn.mono hSH)
    (hlog.mono inter_subset_left) (fun w hw => by
      rw [hL.1.2 w (hSH hw), Complex.exp_log (slitPlane_ne_zero (hslit w hw.1)),
        hG.deriv_eq ⟨hhalf hw.1, hw.2⟩])
  have hx : (x : ℂ) ∈ ball (x : ℂ) (r / 2) := mem_ball_self (by positivity)
  have h1 := hL.tendsto_log_deriv hA hg hG
  have h2 : Tendsto (fun w => log (deriv G w)) (𝓝[QH] (x : ℂ)) (𝓝 (log (deriv G x))) :=
    ((hlog.continuousAt (isOpen_ball.mem_nhds hx)).tendsto).mono_left nhdsWithin_le_nhds
  have h3 := h1.sub h2
  rw [sub_self] at h3
  have hnb : (𝓝[QH] (x : ℂ)).NeBot := N29_3R.neBot x
  have h4 : Tendsto (fun w => L w - log (deriv G w)) (𝓝[QH] (x : ℂ)) (𝓝 (n * (2 * Real.pi * I))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx)] with w a b
    rw [hn w ⟨b, a⟩]; ring
  have h5 := tendsto_nhds_unique h4 h3
  rw [hn z hz, h5, add_zero]

/-- **The canonical logarithm vanishes at infinity**, in all of `QH \ A`. -/
theorem canon_tendsto_zero (hA : IsHPHull A) (hg : IsMapOut A g) (hL : IsCanonicalDerivLog A g L) :
    Tendsto L (cocompact ℂ ⊓ 𝓟 (QH \ A)) (𝓝 0) := by
  obtain ⟨R, hR, hAR⟩ := hA.exists_subset_ball
  have hARc : A ⊆ closedBall 0 R := hAR.trans ball_subset_closedBall
  obtain ⟨M₀, hM₀⟩ := hg.exists_norm_sub_le hA
  set M := |M₀| + 1 with hMdef
  have hM0 : 0 < M := by positivity
  have hM : ∀ z ∈ QH \ A, ‖g z - z‖ ≤ M := fun z hz => (hM₀ z hz).trans (by linarith [le_abs_self M₀])
  rw [Metric.tendsto_nhds, ← Metric.cobounded_eq_cocompact]
  intro ε hε
  rw [eventually_cobounded_inf_principal_iff]
  set Y := 8 * R + 1 + 8 * R / ε with hY
  have hY0 : 0 < Y := by positivity
  refine ⟨Y + R + 8 * Y + 16 * M + 32 * M / ε + 1, fun z hz hzn => ?_⟩
  rw [dist_zero_right]
  have hpos1 : 0 < 32 * M / ε := by positivity
  have hpos2 : 0 < 8 * R / ε := by positivity
  rcases lt_or_ge Y z.im with h | h
  · have h8 : 8 * R < z.im := by linarith
    rw [hL.eq_log hA hg hR hARc h8]
    have h1 := norm_deriv_sub_one_le_of_isMapOut hA hg hR hARc h8
    have hz0 : 0 < z.im := by linarith
    have h2 := norm_log_le (h1.trans (by rw [div_le_iff₀ hz0]; linarith))
    refine h2.trans_lt ((mul_le_mul_of_nonneg_left h1 zero_le_two).trans_lt ?_)
    have h3 : 8 * R / ε < z.im := by linarith
    rw [div_lt_iff₀ hε] at h3
    rw [← mul_div_assoc, div_lt_iff₀ hz0]
    linarith
  · have hxz : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    have hz0 : 0 < z.im := hz.1
    rw [abs_of_pos hz0] at hxz
    set ρ := |z.re| - R with hρdef
    have hρ : 8 * Y + 16 * M + 32 * M / ε < ρ := by simp only [hρdef]; linarith
    have hρ0 : 0 < ρ := by linarith
    have hd : Disjoint (ball ((z.re : ℝ) : ℂ) ρ) A := by
      rw [Set.disjoint_left]
      intro w hw hwA
      have h1 := mem_ball_zero_iff.1 (hAR hwA)
      have h2 : dist w ((z.re : ℝ) : ℂ) < ρ := hw
      have h3 : ‖((z.re : ℝ) : ℂ)‖ ≤ ‖w‖ + dist w ((z.re : ℝ) : ℂ) := by
        rw [dist_eq_norm]
        calc ‖((z.re : ℝ) : ℂ)‖ = ‖w - (w - ((z.re : ℝ) : ℂ))‖ := by ring_nf
          _ ≤ ‖w‖ + ‖w - ((z.re : ℝ) : ℂ)‖ := norm_sub_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs] at h3
      linarith
    obtain ⟨G, hG⟩ := exists_isBdryReflection hA hg hρ0 hd
    have hzb : z ∈ ball ((z.re : ℝ) : ℂ) (ρ / 2 / 2) := by
      have : z - ((z.re : ℝ) : ℂ) = (z.im : ℂ) * I := Complex.ext (by simp) (by simp)
      rw [mem_ball, dist_eq_norm, this, norm_mul, norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hz0]
      linarith
    rw [canon_eq_log_refl hA hg hL hG hM (by linarith) ⟨hzb, hz0⟩]
    have h1 := refl_deriv_sub_one_le hG hM hzb
    have h2 := norm_log_le (h1.trans (by rw [div_le_iff₀ (by positivity)]; linarith))
    refine h2.trans_lt ((mul_le_mul_of_nonneg_left h1 zero_le_two).trans_lt ?_)
    have h3 : 32 * M / ε < ρ := by linarith
    rw [div_lt_iff₀ hε] at h3
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith

/-! ### Paths -/

/-- The filled track. -/
def Kf (a : HalfPath) (t : NNReal) : Set ℂ := fillH (a.η '' Icc 0 t)

/-- Its mapping-out function. -/
def Gf (a : HalfPath) (t : NNReal) : ℂ → ℂ := ConformalImage.mapOut (Kf a t)

/-- The canonical logarithm of the derivative. -/
def Lf (a : HalfPath) (t : NNReal) : ℂ → ℂ := canonDerivLog (Kf a t)

section
variable {a : HalfPath} (ha : a.valid)
include ha

theorem hull (t : NNReal) : IsHPHull (Kf a t) := N29_3.isHPHull ha.1 ha.2.1 t

theorem mapOut (t : NNReal) : IsMapOut (Kf a t) (Gf a t) := ConformalImage.isMapOut_mapOut (hull ha t)

theorem canon (t : NNReal) : IsCanonicalDerivLog (Kf a t) (Gf a t) (Lf a t) :=
  isCanonicalDerivLog_canonDerivLog (hull ha t)

theorem ext_eq (t : NNReal) : a.exterior t = QH \ Kf a t := by
  unfold HalfPath.exterior HalfPath.track
  exact Hydro.diff_epsilon_isFilling (N29_3.isCompact_image ha.1 t)

theorem hydro (t : NNReal) : Hydro.IsHydro (QH \ Kf a t) (a.cap t) (a.f t) := by
  have := (n29_3 a ha).1 t
  unfold HalfPath.hydro at this
  rwa [ext_eq ha t] at this

theorem g_eq (t : NNReal) {z : ℂ} (hz : z ∈ a.exterior t) : a.g t z = Gf a t z := by
  rw [ext_eq ha] at hz
  exact N29_3M.localCoord_inverseOn_eq_of_isMapOut (hull ha t) (hydro ha t) (mapOut ha t) hz

theorem two_cap (t : NNReal) : 2 * (a.cap t : ℝ) = HPHull.hcap ⟨Kf a t, hull ha t⟩ :=
  (Hydro.isHydro_unique (hull ha t) rfl (hydro ha t)).1

/-- **The derivative argument** is the imaginary part of the canonical logarithm. -/
theorem argDeriv_eq (t : NNReal) {z : ℂ} (hz : z ∈ a.exterior t) : a.argDeriv t z = (Lf a t z).im := by
  have hK := hull ha t
  have hg := mapOut ha t
  have hL := canon ha t
  have hop : IsOpen (a.exterior t) := by rw [ext_eq ha]; exact hK.isOpen
  have hder : ∀ z ∈ a.exterior t, deriv (a.g t) z = deriv (Gf a t) z := fun z hz =>
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hop.mem_nhds hz) fun w hw => g_eq ha t hw)
  have hne : ∀ z ∈ a.exterior t, deriv (Gf a t) z ≠ 0 := fun z hz => by
    rw [← hL.1.2 z (by rwa [ext_eq ha] at hz)]; exact Complex.exp_ne_zero _
  have key : ∀ z ∈ a.exterior t, ArgOf (Lf a t z).im (deriv (a.g t) z) := fun z hz => by
    rw [hder z hz]
    refine ⟨hne z hz, ?_⟩
    have h1 := hL.1.2 z (by rwa [ext_eq ha] at hz)
    have h2 : ‖deriv (Gf a t) z‖ = Real.exp (Lf a t z).re := by rw [← h1, Complex.norm_exp]
    rw [h2]
    conv_lhs => rw [← h1, ← Complex.re_add_im (Lf a t z)]
    rw [Complex.exp_add, Complex.ofReal_exp]
    rfl
  have hex : ∃ h : ℂ → ℝ, Lift (a.exterior t) (a.g t) h ∧
      Tendsto h (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 0) := by
    refine ⟨fun z => (Lf a t z).im, ⟨?_, key⟩, ?_⟩
    · rw [ext_eq ha]; exact Complex.continuous_im.comp_continuousOn hL.1.1.continuousOn
    · rw [ext_eq ha]
      have := (Complex.continuous_im.tendsto _).comp (canon_tendsto_zero hK hg hL)
      simpa [Function.comp_def] using this
  have hsp : Lift (a.exterior t) (a.g t) (a.argDeriv t) ∧
      Tendsto (a.argDeriv t) (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 0) := Classical.epsilon_spec hex
  -- two continuous lifts vanishing at infinity agree
  have hc : IsPreconnected (a.exterior t) := by rw [ext_eq ha]; exact hK.isConnected.isPreconnected
  obtain ⟨n, hn⟩ := Restart.exists_int_eqOn_of_exp_eq (F₁ := fun z => (a.argDeriv t z : ℂ) * I)
    (F₂ := fun z => ((Lf a t z).im : ℂ) * I) hc
    ((Complex.continuous_ofReal.comp_continuousOn hsp.1.1).mul continuousOn_const)
    ((Complex.continuous_ofReal.comp_continuousOn (by
      rw [ext_eq ha]; exact Complex.continuous_im.comp_continuousOn hL.1.1.continuousOn)).mul
        continuousOn_const)
    (fun z hz => by
      have h1 := (hsp.1.2 z hz).2
      have h2 := (key z hz).2
      have h3 : (‖deriv (a.g t) z‖ : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]; exact (hsp.1.2 z hz).1
      exact mul_left_cancel₀ h3 (h1.symm.trans h2))
  have hreal : ∀ z ∈ a.exterior t, a.argDeriv t z = (Lf a t z).im + n * (2 * Real.pi) := fun z hz => by
    have := congrArg Complex.im (hn z hz)
    simpa using this
  have : (cocompact ℂ ⊓ 𝓟 (a.exterior t)).NeBot := by
    rw [ext_eq ha, ← Metric.cobounded_eq_cocompact]; exact hK.neBot
  have h1 := hsp.2.sub ((Complex.continuous_im.tendsto _).comp (canon_tendsto_zero hK hg hL)
    |>.mono_left (by rw [ext_eq ha]))
  have h2 : Tendsto (fun z => a.argDeriv t z - (Complex.im ∘ Lf a t) z)
      (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 (n * (2 * Real.pi))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    rw [hreal w hw, Function.comp_apply]; ring
  have h3 := tendsto_nhds_unique h2 h1
  rw [hreal z hz, h3]; simp

end

end IGBlueprint.Lib.N29_4Fin
