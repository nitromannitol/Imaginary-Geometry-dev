import IGBlueprint.Lib.N29_1Secants

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- Normalized secants on an open initial time interval. The actual
proper exit need not be an infinite ray in physical space. -/
theorem logSecants_spec_on_initial {f : ℝ → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hdown : ∀ x ∈ I, Iic x ⊆ I) (hIne : I.Nonempty)
    (hfc : ContinuousOn f I) (hfi : InjOn f I)
    (hlo : Tendsto (Complex.re ∘ f) atBot atBot) :
    liftedSecants I f (logSecants I f) ∧
      ∀ t ∈ I, ∀ᶠ s in atBot, logSecants I f s t = (f t - f s).arg := by
  obtain ⟨t₀,ht₀⟩ := hIne
  have hIconv : Convex ℝ I := by
    apply convex_iff_ordConnected.2
    exact ⟨fun x hx y hy t ht => hdown y hy ht.2⟩
  let D₀ : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let D := (I ×ˢ I) ∩ D₀
  let B : ℝ × ℝ → ℂ := fun p => f p.2 - f p.1
  have hDo : IsOpen D := (hI.prod hI).inter (isOpen_lt continuous_fst continuous_snd)
  have hD₀c : Convex ℝ D₀ := by
    intro x hx y hy a b ha hb _
    change x.1 < x.2 at hx
    change y.1 < y.2 at hy
    change a * x.1 + b * y.1 < a * x.2 + b * y.2
    rcases eq_or_lt_of_le ha with h | h
    · have hb' : 0 < b := by linarith
      simpa [← h] using mul_lt_mul_of_pos_left hy hb'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h) (mul_le_mul_of_nonneg_left hy.le hb)
  have hDc : Convex ℝ D := (hIconv.prod hIconv).inter hD₀c
  have : ContractibleSpace D := hDc.contractibleSpace ⟨(t₀-1,t₀),
    ⟨⟨hdown t₀ ht₀ (by linarith),ht₀⟩,by change t₀-1<t₀; linarith⟩⟩
  have hBc : ContinuousOn B D := (hfc.comp continuous_snd.continuousOn (fun p hp => hp.1.2)).sub
    (hfc.comp continuous_fst.continuousOn (fun p hp => hp.1.1))
  have hne : ∀ p ∈ D, B p ≠ 0 := fun p hp => sub_ne_zero.2 (fun he =>
    hp.2.ne' (hfi hp.1.2 hp.1.1 he))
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
  have low (t : ℝ) (ht : t ∈ I) : ∃ m : ℝ, Iio m ×ˢ uIcc t₀ t ⊆ G := by
    have hJ : uIcc t₀ t ⊆ I := hIconv.ordConnected.uIcc_subset ht₀ ht
    obtain ⟨v, hv, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
      (Complex.continuous_re.comp_continuousOn (hfc.mono hJ))
    obtain ⟨m, hm⟩ := eventually_atBot.1 (hlo.eventually (eventually_lt_atBot (f v).re))
    refine ⟨min m (min t₀ t), fun p hp => ?_⟩
    have hpm : p.1 < m := hp.1.trans_le (min_le_left _ _)
    have hpt : p.1 < p.2 := (hp.1.trans_le (min_le_right _ _)).trans_le hp.2.1
    have hpI : p.2 ∈ I := hJ hp.2
    have hpos : (f p.1).re < (f p.2).re := (hm p.1 hpm.le).trans_le (hmin hp.2)
    exact ⟨⟨⟨hdown p.2 hpI hpt.le,hpI⟩,hpt⟩, by simpa [B, Complex.sub_re] using sub_pos.2 hpos⟩
  obtain ⟨m₀, hm₀⟩ := low t₀ ht₀
  let p₀ : ℝ × ℝ := (m₀ - 1, t₀)
  have hp₀ : p₀ ∈ Iio m₀ ×ˢ uIcc t₀ t₀ :=
    ⟨by change m₀ - 1 < m₀; linarith, left_mem_uIcc⟩
  let a : ℝ → ℝ → ℝ := fun s t => (L (s, t)).im - d p₀
  have hnormalize (t : ℝ) (ht : t ∈ I) : ∀ᶠ s in atBot, a s t = (f t - f s).arg := by
    obtain ⟨m, hm⟩ := low t ht
    filter_upwards [eventually_lt_atBot m, eventually_lt_atBot m₀] with s hs hs₀
    have h1 : d (s, t) = d (s, t₀) := connected_turn_constant
      (isPreconnected_Iio.prod isPreconnected_uIcc) (hd.mono hm)
      (fun p hp => hint p (hm hp)) ⟨hs, right_mem_uIcc⟩ ⟨hs, left_mem_uIcc⟩
    have h2 : d (s, t₀) = d p₀ := connected_turn_constant
      (isPreconnected_Iio.prod isPreconnected_uIcc) (hd.mono hm₀)
      (fun p hp => hint p (hm₀ hp)) ⟨hs₀, left_mem_uIcc⟩ hp₀
    have h := h1.trans h2
    change (L (s, t)).im - (f t - f s).arg = d p₀ at h
    change (L (s, t)).im - d p₀ = (f t - f s).arg
    linarith
  obtain ⟨j, hj⟩ := hint p₀ (hm₀ hp₀)
  have hdomain : secantDomain I = D := by ext p; simp [secantDomain, D,D₀,and_assoc]
  have ha : liftedSecants I f a := by
    unfold liftedSecants
    rw [hdomain]
    refine ⟨(Complex.continuous_im.comp_continuousOn hL).sub continuousOn_const, fun p hp => ?_⟩
    have hexp : Complex.exp (L p) = B p := hLexp hp
    have hnorm : ‖B p‖ = Real.exp (L p).re := by rw [← hexp, Complex.norm_exp]
    have harg : ArgOf (L p).im (B p) := by
      refine ⟨hne p hp, ?_⟩
      rw [hnorm, ← hexp, Complex.exp_eq_exp_re_mul_sin_add_cos, cis,
        Complex.exp_mul_I]
      simp
    have ha' : a p.1 p.2 = (L p).im + (-j : ℤ) * fullTurn := by
      simp [a, hj, sub_eq_add_neg]
    rw [ha']
    exact (argOf_add_int_mul (-j)).2 harg
  have hchoice := Classical.epsilon_spec (p := fun a => liftedSecants I f a ∧
    ∀ t ∈ I, ∀ᶠ s in atBot, a s t = (f t - f s).arg)
    ⟨a, ha, hnormalize⟩
  exact hchoice


end IGBlueprint.Lib.N28_2
