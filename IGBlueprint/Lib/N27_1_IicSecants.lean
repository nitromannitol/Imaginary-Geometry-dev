import IGBlueprint.Lib.N27_1LiveSecants

/-! Node 27.1, helper for items 7.01–02: the continuous secant lift of a simple log-plane
path on a closed half line. The path is frozen after `T`; its secants are lifted on the open
convex set `{p | p.1 < p.2 ∧ p.1 < T}`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- `logSecants` on `Iic T` are continuous lifts with the normalization at `-∞`. -/
theorem logSecants_spec_Iic {T : ℝ} {f : ℝ → ℂ} (hc : ContinuousOn f (Iic T))
    (hinj : InjOn f (Iic T)) (hlo : Tendsto (Complex.re ∘ f) atBot atBot) :
    liftedSecants (Iic T) f (logSecants (Iic T) f) ∧
      ∀ t ∈ Iic T, ∀ᶠ s in atBot, logSecants (Iic T) f s t = (f t - f s).arg := by
  let g : ℝ → ℂ := fun t => f (min t T)
  have hg : Continuous g := hc.comp_continuous (continuous_id.min continuous_const)
    fun t => min_le_right t T
  have hgf : ∀ t ≤ T, g t = f t := fun t ht => by simp only [g, min_eq_left ht]
  let D : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.1 < T}
  let B : ℝ × ℝ → ℂ := fun p => g p.2 - g p.1
  have hDo : IsOpen D :=
    (isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_fst continuous_const)
  have hDc : Convex ℝ D := by
    intro x hx y hy a c ha hc' hac
    have key : ∀ u v u' v' : ℝ, u < v → u' < v' → a * u + c * u' < a * v + c * v' := by
      intro u v u' v' h h'
      rcases eq_or_lt_of_le ha with h0 | h0
      · have hc1 : c = 1 := by linarith
        subst hc1
        rw [← h0]
        linarith
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h h0)
          (mul_le_mul_of_nonneg_left h'.le hc')
    refine ⟨?_, ?_⟩
    · simpa using key _ _ _ _ hx.1 hy.1
    · have := key _ _ _ _ hx.2 hy.2
      have hT : a * T + c * T = T := by rw [← add_mul, hac, one_mul]
      rw [hT] at this
      simpa using this
  have : ContractibleSpace D :=
    hDc.contractibleSpace ⟨(T - 1, T), show T - 1 < T by linarith, show T - 1 < T by linarith⟩
  have hBc : ContinuousOn B D :=
    ((hg.comp continuous_snd).sub (hg.comp continuous_fst)).continuousOn
  have hne : ∀ p ∈ D, B p ≠ 0 := by
    intro p hp
    have h1 : min p.1 T = p.1 := min_eq_left hp.2.le
    have h2 : p.1 < min p.2 T := lt_min hp.1 hp.2
    refine sub_ne_zero.2 fun he => h2.ne' ?_
    have := hinj (mem_Iic.2 (min_le_right p.2 T))
      (mem_Iic.2 (min_le_right p.1 T)) he
    rwa [h1] at this
  obtain ⟨L, hL, hLexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := D) (show SimplyConnectedSpace D from inferInstance) hDo hBc (by
      rintro ⟨p, hp, h⟩
      exact hne p hp h)
  let G : Set (ℝ × ℝ) := {p ∈ D | 0 < (B p).re}
  let d : ℝ × ℝ → ℝ := fun p => (L p).im - (B p).arg
  have hd : ContinuousOn d G :=
    (Complex.continuous_im.comp_continuousOn (hL.mono inter_subset_left)).sub
      (Complex.continuousOn_arg.comp (hBc.mono inter_subset_left) fun p hp =>
        Complex.mem_slitPlane_iff.2 (Or.inl hp.2))
  have hint : ∀ p ∈ G, ∃ j : ℤ, d p = j * fullTurn := by
    intro p hp
    have heq : Complex.exp (L p) = Complex.exp (Complex.log (B p)) :=
      (hLexp hp.1).trans (Complex.exp_log (hne p hp.1)).symm
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
    refine ⟨j, ?_⟩
    have him := congrArg Complex.im hj
    simp [Complex.mul_im, Complex.log_im] at him
    simp only [d, fullTurn]
    linarith
  have low (t : ℝ) (ht : t ≤ T) : ∃ m : ℝ, Iio m ×ˢ uIcc T t ⊆ G := by
    have hK : uIcc T t ⊆ Iic T := (ordConnected_Iic (a := T)).uIcc_subset self_mem_Iic ht
    obtain ⟨v, hv, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
      (Complex.continuous_re.comp_continuousOn (hc.mono hK))
    obtain ⟨m, hm⟩ := eventually_atBot.1 (hlo.eventually (eventually_lt_atBot (f v).re))
    refine ⟨min m t, fun p hp => ?_⟩
    have hpm : p.1 < m := hp.1.trans_le (min_le_left _ _)
    have hp1 : p.1 < t := hp.1.trans_le (min_le_right _ _)
    have hp2 : t ≤ p.2 := by
      rcases Set.mem_uIcc.1 hp.2 with h | h
      · exact le_trans ht h.1
      · exact h.1
    have hp2T : p.2 ≤ T := hK hp.2
    have hp1T : p.1 < T := hp1.trans_le ht
    have hpos : (f p.1).re < (f p.2).re := (hm p.1 hpm.le).trans_le (hmin hp.2)
    refine ⟨⟨hp1.trans_le hp2, hp1T⟩, ?_⟩
    change 0 < (g p.2 - g p.1).re
    rw [hgf _ hp2T, hgf _ hp1T.le, Complex.sub_re]
    exact sub_pos.2 hpos
  obtain ⟨m₀, hm₀⟩ := low T le_rfl
  let p₀ : ℝ × ℝ := (m₀ - 1, T)
  have hp₀ : p₀ ∈ Iio m₀ ×ˢ uIcc T T := ⟨by change m₀ - 1 < m₀; linarith, left_mem_uIcc⟩
  let a : ℝ → ℝ → ℝ := fun s t => (L (s, t)).im - d p₀
  have hsub : secantDomain (Iic T) ⊆ D := fun p hp =>
    ⟨hp.2.2, hp.2.2.trans_le hp.2.1⟩
  have hnormalize : ∀ t ∈ Iic T, ∀ᶠ s in atBot, a s t = (f t - f s).arg := by
    intro t ht
    obtain ⟨m, hm⟩ := low t ht
    filter_upwards [eventually_lt_atBot m, eventually_lt_atBot m₀, eventually_lt_atBot T]
      with s hs hs₀ hsT
    have h1 : d (s, t) = d (s, T) := N29_1.connected_turn_constant
      (isPreconnected_Iio.prod isPreconnected_uIcc) (hd.mono hm)
      (fun p hp => hint p (hm hp)) ⟨hs, right_mem_uIcc⟩ ⟨hs, left_mem_uIcc⟩
    have h2 : d (s, T) = d p₀ := N29_1.connected_turn_constant
      (isPreconnected_Iio.prod isPreconnected_uIcc) (hd.mono hm₀)
      (fun p hp => hint p (hm₀ hp)) ⟨hs₀, left_mem_uIcc⟩ hp₀
    have h := h1.trans h2
    change (L (s, t)).im - (g t - g s).arg = d p₀ at h
    rw [hgf t ht, hgf s hsT.le] at h
    change (L (s, t)).im - d p₀ = (f t - f s).arg
    linarith
  obtain ⟨j, hj⟩ := hint p₀ (hm₀ hp₀)
  have ha : liftedSecants (Iic T) f a := by
    refine ⟨(Complex.continuous_im.comp_continuousOn (hL.mono hsub)).sub continuousOn_const,
      fun p hp => ?_⟩
    have hpD := hsub hp
    have hB : B p = f p.2 - f p.1 := by
      change g p.2 - g p.1 = _
      rw [hgf _ hp.2.1, hgf _ (hp.2.2.le.trans hp.2.1)]
    have hexp : Complex.exp (L p) = B p := hLexp hpD
    have hnorm : ‖B p‖ = Real.exp (L p).re := by rw [← hexp, Complex.norm_exp]
    have harg : ArgOf (L p).im (B p) := by
      refine ⟨hne p hpD, ?_⟩
      rw [hnorm, ← hexp, Complex.exp_eq_exp_re_mul_sin_add_cos, cis, Complex.exp_mul_I]
      simp
    have ha' : a p.1 p.2 = (L p).im + (-j : ℤ) * fullTurn := by
      simp [a, hj, sub_eq_add_neg]
    rw [ha', ← hB]
    exact (N29_1.argOf_add_int_mul (-j)).2 harg
  exact Classical.epsilon_spec (p := fun a => liftedSecants (Iic T) f a ∧
    ∀ t ∈ Iic T, ∀ᶠ s in atBot, a s t = (f t - f s).arg) ⟨a, ha, hnormalize⟩

end IGBlueprint.Lib.N27_1
