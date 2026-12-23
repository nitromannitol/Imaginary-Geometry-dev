import IGBlueprint.Lib.N27_3_SignedUnique

/-!
# 34.4: the winding of a flattened line enters both walls with the same integer

`pinch_winding`: a map of the closed upper half plane (minus `0`) that tends to `0` at infinity and
whose secant arguments are `Θ`. If the images of large interior points avoid `[0,∞)`, the integers of
the two limits `Θ(ρ, +∞)` and `Θ(-ρ', -∞) + π` coincide.

`signed_transfer`: the gap data of a signed pair read in any other flattening of the same arc.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

/-- Two arguments of one number differ by full turns. -/
lemma argOf_diff {a b : ℝ} {z w : ℂ} (ha : ArgOf a z) (hb : ArgOf b w) (h : z = w) :
    ∃ j : ℤ, a = b + 2 * π * j := by
  subst h
  have hz : (‖z‖ : ℂ) ≠ 0 := by simpa using ha.1
  have e : cis a = cis b := mul_left_cancel₀ hz (ha.2.symm.trans hb.2)
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  refine ⟨j, ?_⟩
  have := congrArg Complex.im hj
  simp at this
  linarith

lemma argOf_times {a b : ℝ} {z w : ℂ} (ha : ArgOf a z) (hb : ArgOf b w) :
    ArgOf (a + b) (z * w) := by
  refine ⟨mul_ne_zero ha.1 hb.1, ?_⟩
  have e : cis (a + b) = cis a * cis b := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc z * w = ((‖z‖ : ℂ) * cis a) * ((‖w‖ : ℂ) * cis b) := by rw [← ha.2, ← hb.2]
    _ = (‖z * w‖ : ℂ) * cis (a + b) := by
        rw [e, norm_mul]
        push_cast
        ring

lemma argOf_arg {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z :=
  ⟨hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

lemma argOf_polar {M ψ : ℝ} (hM : 0 < M) : ArgOf ψ ((M : ℂ) * cis ψ) := by
  have h1 : ‖cis ψ‖ = 1 := Complex.norm_exp_ofReal_mul_I ψ
  refine ⟨mul_ne_zero (by exact_mod_cast hM.ne') (Complex.exp_ne_zero _), ?_⟩
  rw [norm_mul, h1, mul_one, Complex.norm_of_nonneg hM.le]

/-- A continuous function on a convex set with values in full turns is constant. -/
lemma const_turns {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g S)
    (h : ∀ x ∈ S, ∃ j : ℤ, g x = 2 * π * j) {a b : ℝ × ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    g a = g b := by
  have key : ∀ a ∈ S, ∀ b ∈ S, g a ≤ g b → g a = g b := by
    intro a ha b hb hab
    obtain ⟨i, hi⟩ := h a ha
    obtain ⟨j, hj⟩ := h b hb
    refine le_antisymm hab (le_of_not_gt fun hlt => ?_)
    have hij : i < j := by
      rw [hi, hj] at hlt
      exact_mod_cast lt_of_mul_lt_mul_left hlt Real.two_pi_pos.le
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have mid : g a + π ∈ Icc (g a) (g b) := by
      refine ⟨by linarith [Real.pi_pos], ?_⟩
      rw [hi, hj]
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le]
    obtain ⟨x, hx, ex⟩ := hS.isPreconnected.intermediate_value ha hb hg mid
    obtain ⟨n, hn⟩ := h x hx
    rw [hn, hi] at ex
    have e2 : (2 * (n : ℝ)) * π = (2 * (i : ℝ) + 1) * π := by linear_combination ex
    have e3 : 2 * (n : ℝ) = 2 * (i : ℝ) + 1 := mul_right_cancel₀ Real.pi_ne_zero e2
    have e4 : 2 * n = 2 * i + 1 := by exact_mod_cast e3
    omega
  rcases le_total (g a) (g b) with h' | h'
  · exact key a ha b hb h'
  · exact (key b hb a ha h').symm

/-- The winding lemma. -/
theorem pinch_winding {G : ℂ → ℂ} {Θ : ℂ → ℂ → ℝ} {R ρ ρ' : ℝ} {n m : ℤ} {T : Set ℂ}
    (hT : T = {x : ℂ | 0 ≤ x.im ∧ x ≠ 0})
    (hG : ContinuousOn G T) (h0 : ∀ x ∈ T, G x ≠ 0)
    (hlim : Tendsto G (cocompact ℂ ⊓ 𝓟 T) (𝓝 0))
    (hΘ : ContinuousOn (fun p : ℂ × ℂ => Θ p.1 p.2) {p | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2})
    (harg : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ArgOf (Θ x y) ((G y - G x) / (y - x)))
    (hR : 0 < R) (hρ : R < ρ) (hρ' : R < ρ')
    (hslit : ∀ x ∈ T, R < ‖x‖ → 0 < x.im → -G x ∈ slitPlane)
    (h1 : (G ρ).im ≠ 0) (h2 : (G (-(ρ' : ℂ))).im ≠ 0)
    (t1 : Tendsto (fun M : ℝ => Θ ρ M) atTop (𝓝 ((-G ρ).arg + 2 * π * n)))
    (t2 : Tendsto (fun M : ℝ => Θ (-(ρ' : ℂ)) (-(M : ℂ)) + π) atTop
      (𝓝 ((-G (-(ρ' : ℂ))).arg + 2 * π * m))) : n = m := by
  set rad : ℝ → ℝ := fun θ => ρ + (ρ' - ρ) * (θ / π) with hrad
  set γ : ℝ → ℂ := fun θ => (rad θ : ℂ) * cis θ with hγ
  have hπ := Real.pi_pos
  have hradR : ∀ θ ∈ Icc (0 : ℝ) π, R < rad θ ∧ rad θ ≤ max ρ ρ' := by
    intro θ hθ
    have a0 : 0 ≤ θ / π := div_nonneg hθ.1 hπ.le
    have a1 : θ / π ≤ 1 := (div_le_one hπ).2 hθ.2
    have e : rad θ = (1 - θ / π) * ρ + (θ / π) * ρ' := by
      simp only [hrad]
      ring
    constructor
    · rw [e]
      have : R < min ρ ρ' := lt_min hρ hρ'
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left ρ ρ') (sub_nonneg.2 a1),
        mul_le_mul_of_nonneg_left (min_le_right ρ ρ') a0]
    · rw [e]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left ρ ρ') (sub_nonneg.2 a1),
        mul_le_mul_of_nonneg_left (le_max_right ρ ρ') a0]
  have hnorm : ∀ θ ∈ Icc (0 : ℝ) π, ‖γ θ‖ = rad θ := by
    intro θ hθ
    have hc : ‖cis θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    simp only [hγ]
    rw [norm_mul, hc, mul_one, Complex.norm_of_nonneg (hR.trans (hradR θ hθ).1).le]
  have him : ∀ (M θ : ℝ), ((M : ℂ) * cis θ).im = M * Real.sin θ := by
    intro M θ
    rw [Complex.im_ofReal_mul]
    congr 1
    exact Complex.exp_ofReal_mul_I_im θ
  have hγT : ∀ θ ∈ Icc (0 : ℝ) π, γ θ ∈ T := by
    intro θ hθ
    rw [hT]
    refine ⟨?_, fun h => ?_⟩
    · simp only [hγ]
      rw [him]
      exact mul_nonneg (hR.trans (hradR θ hθ).1).le (Real.sin_nonneg_of_mem_Icc hθ)
    · have := hnorm θ hθ
      rw [h, norm_zero] at this
      linarith [(hradR θ hθ).1]
  have hγ0 : γ 0 = ρ := by
    simp [hγ, hrad, cis]
  have hγπ : γ π = -(ρ' : ℂ) := by
    have : rad π = ρ' := by
      simp only [hrad]
      rw [div_self hπ.ne']
      ring
    simp only [hγ, this, cis]
    rw [Complex.exp_pi_mul_I]
    ring
  have hγc : Continuous γ := by
    simp only [hγ, hrad, cis]
    fun_prop
  have hslit' : ∀ θ ∈ Icc (0 : ℝ) π, -G (γ θ) ∈ slitPlane := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with h | h
    · rw [← h, hγ0]
      exact Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using h1))
    rcases eq_or_lt_of_le hθ.2 with h' | h'
    · rw [h', hγπ]
      exact Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using h2))
    refine hslit _ (hγT θ hθ) (by rw [hnorm θ hθ]; exact (hradR θ hθ).1) ?_
    simp only [hγ]
    rw [him]
    exact mul_pos (hR.trans (hradR θ hθ).1) (Real.sin_pos_of_mem_Ioo ⟨h, h'⟩)
  have hGγ : ContinuousOn (fun θ => G (γ θ)) (Icc 0 π) := hG.comp hγc.continuousOn hγT
  have hH : ContinuousOn (fun θ => (-G (γ θ)).arg) (Icc 0 π) := fun θ hθ =>
    (Complex.continuousAt_arg (hslit' θ hθ)).comp_continuousWithinAt (f := fun θ => -G (γ θ))
      ((hGγ θ hθ).neg)
  obtain ⟨θ0, hθ0, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π)).exists_isMinOn
    (nonempty_Icc.2 hπ.le) hGγ.norm
  have hm0 : 0 < ‖G (γ θ0)‖ := norm_pos_iff.2 (h0 _ (hγT θ0 hθ0))
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, ∀ y ∈ T, M0 ≤ ‖y‖ → ‖G y‖ < ‖G (γ θ0)‖ := by
    have h := Metric.tendsto_nhds.1 hlim _ hm0
    rw [eventually_inf_principal, ← Metric.cobounded_eq_cocompact] at h
    obtain ⟨M0, -, hM0⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h
    refine ⟨M0, fun y hy hn => ?_⟩
    have := hM0 (show y ∈ {x : ℂ | M0 ≤ ‖x‖} from hn) hy
    rwa [dist_zero_right] at this
  set M1 : ℝ := max M0 (max ρ ρ' + 1) with hM1
  -- the identity at one large radius
  have key : ∀ M, M1 ≤ M →
      Θ ρ M - (-G ρ).arg - (1 - G M / G ρ).arg =
      Θ (-(ρ' : ℂ)) (-(M : ℂ)) + π - (-G (-(ρ' : ℂ))).arg
        - (1 - G (-(M : ℂ)) / G (-(ρ' : ℂ))).arg := by
    intro M hM
    have hmax : max ρ ρ' < M := by
      have := (le_max_right M0 (max ρ ρ' + 1)).trans hM
      linarith
    have hMpos : 0 < M := by
      have := le_max_left ρ ρ'
      linarith
    set y : ℝ → ℂ := fun ψ => (M : ℂ) * cis ψ with hy
    have hyn : ∀ ψ, ‖y ψ‖ = M := by
      intro ψ
      have hc : ‖cis ψ‖ = 1 := Complex.norm_exp_ofReal_mul_I ψ
      simp only [hy]
      rw [norm_mul, hc, mul_one, Complex.norm_of_nonneg hMpos.le]
    have hy0 : ∀ ψ, y ψ ≠ 0 := fun ψ h => by
      have := hyn ψ
      rw [h, norm_zero] at this
      linarith
    have hyT : ∀ ψ ∈ Icc (0 : ℝ) π, y ψ ∈ T := by
      intro ψ hψ
      rw [hT]
      refine ⟨?_, hy0 ψ⟩
      simp only [hy]
      rw [him]
      exact mul_nonneg hMpos.le (Real.sin_nonneg_of_mem_Icc hψ)
    have hyc : Continuous y := by
      simp only [hy, cis]
      fun_prop
    have hlt : ∀ θ ∈ Icc (0 : ℝ) π, ∀ ψ : ℝ, ‖γ θ‖ < ‖y ψ‖ := by
      intro θ hθ ψ
      rw [hnorm θ hθ, hyn]
      exact (hradR θ hθ).2.trans_lt hmax
    have hne : ∀ θ ∈ Icc (0 : ℝ) π, ∀ ψ : ℝ, γ θ ≠ y ψ := by
      intro θ hθ ψ h
      exact (hlt θ hθ ψ).ne (by rw [h])
    have hGlt : ∀ θ ∈ Icc (0 : ℝ) π, ∀ ψ ∈ Icc (0 : ℝ) π, ‖G (y ψ)‖ < ‖G (γ θ)‖ := by
      intro θ hθ ψ hψ
      refine lt_of_lt_of_le (hM0 _ (hyT ψ hψ) ?_) (hmin hθ)
      rw [hyn]
      exact (le_max_left _ _).trans hM
    have small : ∀ z w : ℂ, ‖z‖ < ‖w‖ → 1 - z / w ∈ slitPlane := by
      intro z w h
      have hw : 0 < ‖w‖ := lt_of_le_of_lt (norm_nonneg _) h
      refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      have h' : ‖z / w‖ < 1 := by
        rw [norm_div]
        exact (div_lt_one hw).2 h
      have := (Complex.re_le_norm (z / w)).trans_lt h'
      rw [Complex.sub_re, Complex.one_re]
      linarith
    set S : Set (ℝ × ℝ) := Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π with hS
    set g : ℝ × ℝ → ℝ := fun p => Θ (γ p.1) (y p.2) + (p.2 + (1 - γ p.1 / y p.2).arg)
      - (-G (γ p.1)).arg - (1 - G (y p.2) / G (γ p.1)).arg with hg
    have m1 : MapsTo (fun p : ℝ × ℝ => p.1) S (Icc 0 π) := fun p hp => hp.1
    have m2 : MapsTo (fun p : ℝ × ℝ => p.2) S (Icc 0 π) := fun p hp => hp.2
    have c1 : ContinuousOn (fun p : ℝ × ℝ => Θ (γ p.1) (y p.2)) S := by
      refine hΘ.comp (f := fun p : ℝ × ℝ => (γ p.1, y p.2)) ?_ ?_
      · exact ((hγc.comp continuous_fst).prodMk (hyc.comp continuous_snd)).continuousOn
      · exact fun p hp => ⟨hγT _ hp.1, hyT _ hp.2, hne _ hp.1 _⟩
    have c2 : ContinuousOn (fun p : ℝ × ℝ => (1 - γ p.1 / y p.2).arg) S := by
      intro p hp
      refine (Complex.continuousAt_arg (small _ _ (hlt _ hp.1 p.2))).comp_continuousWithinAt
        (f := fun p : ℝ × ℝ => 1 - γ p.1 / y p.2) ?_
      exact (continuousAt_const.sub ((hγc.comp continuous_fst).continuousAt.div
        (hyc.comp continuous_snd).continuousAt (hy0 _))).continuousWithinAt
    have c3 : ContinuousOn (fun p : ℝ × ℝ => (-G (γ p.1)).arg) S :=
      hH.comp continuous_fst.continuousOn m1
    have c4 : ContinuousOn (fun p : ℝ × ℝ => (1 - G (y p.2) / G (γ p.1)).arg) S := by
      intro p hp
      refine (Complex.continuousAt_arg (small _ _ (hGlt _ hp.1 _ hp.2))).comp_continuousWithinAt
        (f := fun p : ℝ × ℝ => 1 - G (y p.2) / G (γ p.1)) ?_
      have a : ContinuousOn (fun p : ℝ × ℝ => G (y p.2)) S :=
        hG.comp (hyc.comp continuous_snd).continuousOn fun p hp => hyT _ hp.2
      have b : ContinuousOn (fun p : ℝ × ℝ => G (γ p.1)) S :=
        hGγ.comp continuous_fst.continuousOn m1
      exact continuousWithinAt_const.sub ((a p hp).div (b p hp) (h0 _ (hγT _ hp.1)))
    have gc : ContinuousOn g S :=
      ((c1.add (continuous_snd.continuousOn.add c2)).sub c3).sub c4
    have gv : ∀ p ∈ S, ∃ j : ℤ, g p = 2 * π * j := by
      intro p hp
      set x := γ p.1 with hx
      set z := y p.2 with hz
      have hxT : x ∈ T := hγT _ hp.1
      have hzT : z ∈ T := hyT _ hp.2
      have hxz : x ≠ z := hne _ hp.1 _
      have s1 := small _ _ (hlt _ hp.1 p.2)
      have s2 := small _ _ (hGlt _ hp.1 _ hp.2)
      have A := harg x hxT z hzT hxz
      have B := argOf_times (argOf_polar (ψ := p.2) hMpos)
        (argOf_arg (slitPlane_ne_zero s1))
      have C := argOf_times (argOf_arg (slitPlane_ne_zero (hslit' _ hp.1)))
        (argOf_arg (slitPlane_ne_zero s2))
      have D := argOf_times A B
      have e : (G z - G x) / (z - x) * ((M : ℂ) * cis p.2 * (1 - x / z))
          = -G x * (1 - G z / G x) := by
        have e1 : (M : ℂ) * cis p.2 = z := rfl
        have hz0 : z ≠ 0 := hy0 _
        have hzx : z - x ≠ 0 := sub_ne_zero.2 hxz.symm
        have hGx : G x ≠ 0 := h0 _ hxT
        rw [e1, show z * (1 - x / z) = z - x by rw [mul_sub, mul_one, mul_div_cancel₀ _ hz0],
          div_mul_cancel₀ _ hzx,
          show -G x * (1 - G z / G x) = -(G x * 1 - G x * (G z / G x)) by ring,
          mul_div_cancel₀ _ hGx]
        ring
      obtain ⟨j, hj⟩ := argOf_diff D C e
      refine ⟨j, ?_⟩
      simp only [hg, ← hx, ← hz]
      linarith
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ S := ⟨⟨le_rfl, hπ.le⟩, ⟨le_rfl, hπ.le⟩⟩
    have hpp : (π, π) ∈ S := ⟨⟨hπ.le, le_rfl⟩, ⟨hπ.le, le_rfl⟩⟩
    have eq := const_turns ((convex_Icc 0 π).prod (convex_Icc 0 π)) gc gv h00 hpp
    have y0 : y 0 = M := by
      simp [hy, cis]
    have yπ : y π = -(M : ℂ) := by
      simp only [hy, cis]
      rw [Complex.exp_pi_mul_I]
      ring
    have pos : ∀ r : ℝ, 0 ≤ r → r < M → (1 - (r : ℂ) / (M : ℂ)).arg = 0 := by
      intro r _ hr
      rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      refine Complex.arg_ofReal_of_nonneg ?_
      have := (div_lt_one hMpos).2 hr
      linarith
    have ρ0 : 0 ≤ ρ := (hR.trans hρ).le
    have ρ0' : 0 ≤ ρ' := (hR.trans hρ').le
    have a0 : (1 - (ρ : ℂ) / (M : ℂ)).arg = 0 := pos ρ ρ0 ((le_max_left _ _).trans_lt hmax)
    have aπ : (1 - -(ρ' : ℂ) / -(M : ℂ)).arg = 0 := by
      rw [neg_div_neg_eq]
      exact pos ρ' ρ0' ((le_max_right _ _).trans_lt hmax)
    simp only [hg, hγ0, hγπ, y0, yπ, a0, aπ] at eq
    linarith
  -- let the radius grow
  have hGr : ∀ f : ℝ → ℂ, (∀ M, ‖f M‖ = |M|) → (∀ M : ℝ, 0 < M → f M ∈ T) →
      Tendsto (fun M => G (f M)) atTop (𝓝 0) := by
    intro f hf hfT
    refine hlim.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩)
    · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simp_rw [hf]
      exact tendsto_abs_atTop_atTop
    · filter_upwards [eventually_gt_atTop 0] with M hM using hfT M hM
  have g1 := hGr (fun M => (M : ℂ)) (fun M => Complex.norm_real M) (fun M hM => by
    rw [hT]
    exact ⟨by simp, by exact_mod_cast hM.ne'⟩)
  have g2 := hGr (fun M => -(M : ℂ)) (fun M => by rw [norm_neg]; exact Complex.norm_real M)
    (fun M hM => by
      rw [hT]
      exact ⟨by simp, neg_ne_zero.2 (by exact_mod_cast hM.ne')⟩)
  have lim1 : ∀ (f : ℝ → ℂ), Tendsto f atTop (𝓝 0) → ∀ c : ℂ,
      Tendsto (fun M => (1 - f M / c).arg) atTop (𝓝 0) := by
    intro f hf c
    have h := (tendsto_const_nhds (x := (1 : ℂ))).sub (hf.div_const c)
    rw [zero_div, sub_zero] at h
    have h' := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h
    rwa [Complex.arg_one] at h'
  have L := (t1.sub_const (-G ρ).arg).sub (lim1 _ g1 (G ρ))
  have Rr := (t2.sub_const (-G (-(ρ' : ℂ))).arg).sub (lim1 _ g2 (G (-(ρ' : ℂ))))
  have E := tendsto_nhds_unique (L.congr' (by
    filter_upwards [eventually_ge_atTop M1] with M hM using key M hM)) Rr
  have E' : (2 * π) * (n : ℝ) = (2 * π) * (m : ℝ) := by linarith
  exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' E'

/-- The gap data of a signed pair, read in another flattening of the same arc. -/
theorem signed_transfer {a c : Passage} {k s u d : ℝ} {e : Side}
    (h : a.signed c k s u e d) {F : Flattening} (hF : F.straight a s) :
    F.fromSide e c u ∧ ∃ m n : ℤ, d = c.offset - a.offset + ((n - m : ℤ) : ℝ) * period k ∧
      (∀ᶠ w in 𝓝[>] s, F.angle a s w = 2 * π * m) ∧
      (∀ᶠ w in 𝓝[<] u, (F.F (c.pos w)).im ≠ 0 →
        F.angle c w u = (-F.F (c.pos w)).arg + 2 * π * n) := by
  obtain ⟨⟨ha, hc, hpos⟩, G, hG, hfrom, m, n, ⟨hout, hin⟩, hd⟩ := h
  have hfull : fullTurn = 2 * π := rfl
  obtain ⟨C, hC, hz⟩ := N27_3.same_side ha hG hF
  have hcc : ContinuousAt c.pos u := by
    obtain ⟨δ, hδ, -, hc', -, -⟩ := hc
    exact hc'.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hct : Tendsto c.pos (𝓝[<] u) (𝓝 (a.pos s)) := by
    rw [hpos]
    exact hcc.tendsto.mono_left nhdsWithin_le_nhds
  have hz' := hct.eventually hz
  -- the sides are the same
  have hh : ∀ᶠ w in 𝓝[<] u, (0 ≤ F.height e c w ↔ 0 ≤ G.height e c w) ∧
      (0 < F.height e c w ↔ 0 < G.height e c w) := by
    filter_upwards [hz'] with w h
    obtain ⟨h1, h2, -⟩ := h
    have A : 0 ≤ (F.F (c.pos w)).im ↔ 0 ≤ (G.F (c.pos w)).im := by rw [← not_lt, ← not_lt, h1]
    have B : (F.F (c.pos w)).im ≤ 0 ↔ (G.F (c.pos w)).im ≤ 0 := by rw [← not_lt, ← not_lt, h2]
    cases e
    · simp only [Flattening.height, Side.sign, neg_neg, one_mul]
      exact ⟨A, h2.symm⟩
    · simp only [Flattening.height, Side.sign, neg_mul, one_mul, neg_nonneg, Left.neg_pos_iff]
      exact ⟨B, h1.symm⟩
  have hsideF : F.fromSide e c u := by
    constructor
    · filter_upwards [hfrom.1, hh] with w h1 h2 using h2.1.2 h1
    · exact (hfrom.2.and_eventually hh).mono fun w hw => hw.2.2.2 hw.1
  refine ⟨hsideF, ?_⟩
  -- the constant is a number of turns
  obtain ⟨j, hj⟩ : ∃ j : ℤ, C = 2 * π * j := by
    obtain ⟨δ, hδ, -, -, -, hls⟩ := ha
    obtain ⟨hFP, hF0, N, hN, hmono, hreal⟩ := hF
    have hsN : s ∈ N := mem_of_mem_nhds hN
    have hI : ∀ᶠ w in 𝓝[>] s, w ∈ Icc (s - δ) (s + δ) ∧ w ∈ N ∧ s < w := by
      refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
      · exact nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
      · exact nhdsWithin_le_nhds hN
      · exact self_mem_nhdsWithin
    obtain ⟨w, ⟨hwI, hwN, hsw⟩, hCw, hGw⟩ := (hI.and (hC.and hout)).exists
    have hFw : F.angle a s w = 2 * π * m + C := by
      rw [hfull] at hGw
      simp only [Flattening.angle] at hGw ⊢
      linarith
    have hsI : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
    have A := hls.2 (s, w) ⟨hsI, hwI, hsw⟩
    have hne : a.pos s ≠ a.pos w := fun h => A.1 (by simp [h])
    have B := (hFP.2 (a.pos s) (mem_univ _) (a.pos w) (mem_univ _) hne).1
    have D := argOf_times A B
    have hre : 0 < (F.F (a.pos w)).re := by
      have := hmono hsN hwN hsw
      simpa [hF0] using this
    have him : (F.F (a.pos w)).im = 0 := hreal w hwN
    have e1 : (a.pos w - a.pos s) * ((F.F (a.pos w) - F.F (a.pos s)) / (a.pos w - a.pos s))
        = F.F (a.pos w) := by
      rw [mul_div_cancel₀ _ (sub_ne_zero.2 hne.symm), hF0, sub_zero]
    have e2 : ArgOf 0 (F.F (a.pos w)) := by
      have e3 : F.F (a.pos w) = (((F.F (a.pos w)).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using him)
      refine ⟨fun h => by rw [h] at hre; simp at hre, ?_⟩
      rw [e3, Complex.norm_of_nonneg hre.le]
      simp [cis]
    obtain ⟨i, hi⟩ := argOf_diff D e2 e1
    refine ⟨i - m, ?_⟩
    have : F.angle a s w = 0 + 2 * π * i := hi
    rw [hFw] at this
    push_cast
    linarith
  refine ⟨m + j, n + j, ?_, ?_, ?_⟩
  · rw [hd, show n + j - (m + j) = n - m by ring]
  · filter_upwards [hC, hout] with w h1 h2
    rw [hfull] at h2
    simp only [Flattening.angle] at h2 ⊢
    push_cast
    linarith
  · filter_upwards [hin, hz'] with w h1 h2 hne
    have hGne : (G.F (c.pos w)).im ≠ 0 := by
      intro h0
      rcases lt_or_gt_of_ne hne with p | p
      · have := h2.1.2 p; linarith
      · have := h2.2.1.2 p; linarith
    have h3 := h2.2.2 hGne
    rw [N27_2.halfArg_eq e (show (-G.F (c.pos w)).im ≠ 0 by simpa using hGne), hfull] at h1
    simp only [Flattening.angle] at h1 ⊢
    rw [← hpos] at h1 ⊢
    push_cast
    linarith

end IGBlueprint.Lib.N34_4
