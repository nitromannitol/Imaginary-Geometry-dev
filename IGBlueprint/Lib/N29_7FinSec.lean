import IGBlueprint.Lib.N29_7FinTail

/-! The normalized secant argument of a proper line in diamond coordinates, up to the two ends. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

variable {f : ℝ → ℂ}

/-- The argument of the change of coordinates for one secant. -/
def pkArg (z w : ℂ) : ℝ := ((pk w - pk z) / (w - z)).arg

theorem pkArg_lt {z w : ℂ} (h : z ≠ w) : |pkArg z w| < π := by
  have h1 := pk_slit h
  rw [abs_lt]
  exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 h1).1⟩

theorem pkArg_argOf {z w : ℂ} (h : z ≠ w) {x : ℝ} (hx : ArgOf x (w - z)) :
    ArgOf (x + pkArg z w) (pk w - pk z) := by
  have h1 : w - z ≠ 0 := sub_ne_zero.2 h.symm
  have h2 := N27_3Fin.argOf_mul hx (argOf_principal (div_ne_zero (sub_ne_zero.2 fun h' => h (pk_injective h').symm) h1 :
    (pk w - pk z) / (w - z) ≠ 0))
  rwa [mul_div_cancel₀ _ h1] at h2

theorem pkArg_cont : ContinuousOn (fun p : ℂ × ℂ => pkArg p.1 p.2) {p | p.1 ≠ p.2} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun p : ℂ × ℂ => (pk p.2 - pk p.1) / (p.2 - p.1)) p :=
    ((continuous_pk.comp continuous_snd).sub (continuous_pk.comp continuous_fst)).continuousAt.div
      (continuous_snd.sub continuous_fst).continuousAt (sub_ne_zero.2 (Ne.symm hp))
  exact ContinuousAt.comp (f := fun p : ℂ × ℂ => (pk p.2 - pk p.1) / (p.2 - p.1)) (Complex.continuousAt_arg (pk_slit hp)) h1

/-- The secant argument of the packed line near two separated times. -/
structure Rect (f : ℝ → ℂ) (m M : ℝ) (K : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn K (Icc 0 m ×ˢ Icc M 1)
  arg : ∀ s ∈ Icc 0 m, ∀ t ∈ Icc M 1, ArgOf (K (s, t)) (lineArc f t - lineArc f s)
  left : ∀ t ∈ Icc M 1, K (0, t) = (lineArc f t + 1).arg

section
variable (hf : ProperLine f) {m M : ℝ} (h0 : 0 < m) (hmM : m < M) (h1 : M < 1)
include hf h0 hmM h1

theorem rect_ne {s t : ℝ} (hs : s ∈ Icc 0 m) (ht : t ∈ Icc M 1) : lineArc f s ≠ lineArc f t := fun he => by
  have := lineArc_injOn hf ⟨hs.1, hs.2.trans (hmM.trans h1).le⟩ ⟨(h0.trans hmM).le.trans ht.1, ht.2⟩ he
  linarith [hs.2, ht.1]

omit hf h1 in
theorem rect_re {t : ℝ} (ht : t ∈ Icc M 1) : 0 < (lineArc f t + 1).re := by
  rcases Icc_cases (⟨(h0.trans hmM).le.trans ht.1, ht.2⟩ : t ∈ Icc (0 : ℝ) 1) with h | h | h
  · linarith [ht.1, h0]
  · rw [h, lineArc_one]; norm_num
  · have h2 : lineArc f t ∈ Diam := lineArc_mem h
    have h3 : |(lineArc f t).re| < 1 := by
      have : |(lineArc f t).re| + |(lineArc f t).im| < 1 := h2
      linarith [abs_nonneg (lineArc f t).im]
    rw [Complex.add_re, Complex.one_re]; linarith [(abs_lt.1 h3).1]

theorem exists_rect : ∃ K, Rect f m M K := by
  have huc : ContinuousOn (lineArc f) (Icc 0 1) := lineArc_continuousOn hf
  let A : ℝ → ℝ := fun s => max 0 (min m s)
  let B : ℝ → ℝ := fun t => max M (min 1 t)
  have hAc : Continuous A := by fun_prop
  have hBc : Continuous B := by fun_prop
  have hAm : ∀ s, A s ∈ Icc 0 m := fun s => ⟨le_max_left _ _, max_le h0.le (min_le_left _ _)⟩
  have hBm : ∀ t, B t ∈ Icc M 1 := fun t => ⟨le_max_left _ _, max_le h1.le (min_le_left _ _)⟩
  have hAe : ∀ s ∈ Icc 0 m, A s = s := fun s hs => by
    show max 0 (min m s) = s
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hBe : ∀ t ∈ Icc M 1, B t = t := fun t ht => by
    show max M (min 1 t) = t
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hAI : ∀ {s}, s ∈ Icc 0 m → s ∈ Icc (0 : ℝ) 1 := fun hs => ⟨hs.1, hs.2.trans (hmM.trans h1).le⟩
  have hBI : ∀ {t}, t ∈ Icc M 1 → t ∈ Icc (0 : ℝ) 1 := fun ht => ⟨(h0.trans hmM).le.trans ht.1, ht.2⟩
  have hq : Continuous fun p : ℝ × ℝ => lineArc f (B p.2) - lineArc f (A p.1) :=
    (huc.comp_continuous (hBc.comp continuous_snd) fun p => hBI (hBm p.2)).sub
      (huc.comp_continuous (hAc.comp continuous_fst) fun p => hAI (hAm p.1))
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_log_convex (W := (univ : Set (ℝ × ℝ))) convex_univ isOpen_univ univ_nonempty
    hq.continuousOn (fun p _ => sub_ne_zero.2 (rect_ne hf h0 hmM h1 (hAm _) (hBm _)).symm)
  have m0 : (0 : ℝ) ∈ Icc 0 m := ⟨le_rfl, h0.le⟩
  have m1 : (1 : ℝ) ∈ Icc M 1 := ⟨h1.le, le_rfl⟩
  have harg0 : ∀ s ∈ Icc 0 m, ∀ t ∈ Icc M 1, ArgOf (ℓ (s, t)).im (lineArc f t - lineArc f s) := by
    intro s hs t ht
    have h2 := hexp (s, t) trivial
    simp only [hAe _ hs, hBe _ ht] at h2
    refine ⟨by rw [← h2]; exact Complex.exp_ne_zero _, ?_⟩
    rw [← h2, Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; exact (Complex.re_add_im _).symm
  have h3 : ArgOf (0 : ℝ) (lineArc f 1 - lineArc f 0) := by
    rw [lineArc_one, lineArc_zero, show (1 : ℂ) - -1 = ((2 : ℝ) : ℂ) by norm_num]
    exact N27_3Fin.argOf_of_pos (by norm_num)
  obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff (harg0 0 m0 1 m1) h3
  have harg : ∀ s ∈ Icc 0 m, ∀ t ∈ Icc M 1,
      ArgOf ((ℓ (s, t)).im - (ℓ (0, 1)).im) (lineArc f t - lineArc f s) := by
    intro s hs t ht
    refine ⟨(harg0 s hs t ht).1, ?_⟩
    have h5 : cis ((ℓ (s, t)).im - (ℓ (0, 1)).im) = cis (ℓ (s, t)).im := by
      have h6 := N26_1Fin.cis_add_turns (ℓ (s, t)).im (-j)
      rw [← h6]; congr 1
      rw [sub_zero] at hj
      rw [hj]; push_cast; ring
    rw [h5]; exact (harg0 s hs t ht).2
  have hKc : ContinuousOn (fun p : ℝ × ℝ => (ℓ p).im - (ℓ (0, 1)).im) (Icc 0 m ×ˢ Icc M 1) :=
    (Complex.continuous_im.comp_continuousOn (hℓ.mono (subset_univ _))).sub continuousOn_const
  refine ⟨_, hKc, harg, ?_⟩
  obtain ⟨j, hj⟩ := arg_const (S := Icc M 1) isPreconnected_Icc (x := fun t => (ℓ (0, t)).im - (ℓ (0, 1)).im)
    (y := fun t => (lineArc f t + 1).arg) (z := fun t => lineArc f t - lineArc f 0)
    (hKc.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) fun t ht => ⟨m0, ht⟩) (fun t ht => by
      have h2 : ContinuousWithinAt (fun t => lineArc f t + 1) (Icc M 1) t :=
        ((huc.mono fun x hx => hBI hx) t ht).add continuousWithinAt_const
      exact Filter.Tendsto.comp (Complex.continuousAt_arg (Or.inl (rect_re h0 hmM ht))) h2)
    (fun t ht => harg 0 m0 t ht) (fun t ht => by
      have h2 : lineArc f t - lineArc f 0 = lineArc f t + 1 := by rw [lineArc_zero, sub_neg_eq_add]
      rw [h2]; exact argOf_principal fun h => by
        have := rect_re (f := f) h0 hmM ht; rw [h] at this; simp at this)
  have h2 := hj 1 m1
  have h3 : (lineArc f 1 + 1).arg = 0 := by
    rw [lineArc_one, show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num]
    exact Complex.arg_ofReal_of_nonneg (by norm_num)
  simp only [h3, sub_self, zero_add] at h2
  intro t ht
  have h4 := hj t ht
  rw [← h2, add_zero] at h4
  exact h4

omit hf in
theorem rect_lt {s t : ℝ} (hs : s ∈ Ioc 0 m) (ht : t ∈ Ico M 1) : lt s < lt t :=
  lt_strictMono ⟨hs.1, hs.2.trans_lt (hmM.trans h1)⟩ ⟨(h0.trans hmM).trans_le ht.1, ht.2⟩
    (hs.2.trans_lt (hmM.trans_le ht.1))

theorem Rect.inner_aux {K : ℝ × ℝ → ℝ} (hK : Rect f m M K) {g : ℝ → ℝ → ℝ} (hg : liftedSecants univ f g) :
    ∃ j : ℤ, ∀ s ∈ Ioc 0 m, ∀ t ∈ Ico M 1,
      K (s, t) = g (lt s) (lt t) + pkArg (f (lt s)) (f (lt t)) + j * (2 * π) := by
  have hsI : ∀ {s}, s ∈ Ioc 0 m → s ∈ Ioo (0 : ℝ) 1 := fun hs => ⟨hs.1, hs.2.trans_lt (hmM.trans h1)⟩
  have htI : ∀ {t}, t ∈ Ico M 1 → t ∈ Ioo (0 : ℝ) 1 := fun ht => ⟨(h0.trans hmM).trans_le ht.1, ht.2⟩
  have hlt : ∀ {s t}, s ∈ Ioc 0 m → t ∈ Ico M 1 → lt s < lt t := rect_lt h0 hmM h1
  have hfn : ∀ {s t}, s ∈ Ioc 0 m → t ∈ Ico M 1 → f (lt s) ≠ f (lt t) := fun hs ht h => (hlt hs ht).ne (hf.inj h)
  have hl1 : ContinuousOn (fun p : ℝ × ℝ => (lt p.1, lt p.2)) (Ioc 0 m ×ˢ Ico M 1) :=
    (continuousOn_lt.comp continuousOn_fst fun p hp => hsI hp.1).prodMk
      (continuousOn_lt.comp continuousOn_snd fun p hp => htI hp.2)
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => g (lt p.1) (lt p.2)) (Ioc 0 m ×ˢ Ico M 1) :=
    ContinuousOn.comp (g := Function.uncurry g) (t := secantDomain univ) hg.1 hl1 fun p hp =>
      ⟨mem_univ _, mem_univ _, hlt hp.1 hp.2⟩
  have hl2 : ContinuousOn (fun p : ℝ × ℝ => (f (lt p.1), f (lt p.2))) (Ioc 0 m ×ˢ Ico M 1) :=
    (hf.cont.prodMap hf.cont).comp_continuousOn hl1
  have hmt : MapsTo (fun p : ℝ × ℝ => (f (lt p.1), f (lt p.2))) (Ioc 0 m ×ˢ Ico M 1) {p : ℂ × ℂ | p.1 ≠ p.2} := by
    intro p hp
    exact hfn hp.1 hp.2
  have hc2 := pkArg_cont.comp hl2 hmt
  have ha : ∀ p ∈ Ioc 0 m ×ˢ Ico M 1, ArgOf (g (lt p.1) (lt p.2) + pkArg (f (lt p.1)) (f (lt p.2)))
      (lineArc f p.2 - lineArc f p.1) := by
    intro p hp
    rw [lineArc_mid (hsI hp.1), lineArc_mid (htI hp.2)]
    exact pkArg_argOf (hfn hp.1 hp.2) (hg.2 (lt p.1, lt p.2) ⟨mem_univ _, mem_univ _, hlt hp.1 hp.2⟩)
  obtain ⟨j, hj⟩ := arg_const (S := Ioc 0 m ×ˢ Ico M 1) (isPreconnected_Ioc.prod isPreconnected_Ico)
    (hK.cont.mono (prod_mono Ioc_subset_Icc_self Ico_subset_Icc_self)) (hc1.add hc2)
    (fun p hp => hK.arg p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ico_subset_Icc_self hp.2)) ha
  exact ⟨j, fun s hs t ht => hj (s, t) ⟨hs, ht⟩⟩

/-- At inner times it is the secant argument of the line itself. -/
theorem Rect.inner {K : ℝ × ℝ → ℝ} (hK : Rect f m M K) : ∀ s ∈ Ioc 0 m, ∀ t ∈ Ico M 1,
    K (s, t) = logSecants univ f (lt s) (lt t) + pkArg (f (lt s)) (f (lt t)) := by
  obtain ⟨j, hj⟩ := Rect.inner_aux hf h0 hmM h1 hK (logSecants_spec hf).1
  have hgl := (logSecants_spec hf).2
  have hMI : M ∈ Ico M 1 := ⟨le_rfl, h1⟩
  have hMI' : M ∈ Icc M 1 := Ico_subset_Icc_self hMI
  have m0 : (0 : ℝ) ∈ Icc 0 m := ⟨le_rfl, h0.le⟩
  have e1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |K (s, M)| < π / 2 := by
    have h2 : ContinuousWithinAt (fun s => K (s, M)) (Icc 0 m) 0 :=
      (hK.cont.comp (f := fun s : ℝ => (s, M)) (by fun_prop) fun s hs => ⟨hs, hMI'⟩) 0 m0
    have h3 : |K (0, M)| < π / 2 := by
      rw [hK.left M hMI']; exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (rect_re h0 hmM hMI'))
    have h4 := (h2.abs).eventually (gt_mem_nhds h3)
    refine h4.filter_mono (nhdsWithin_le_of_mem ?_)
    exact mem_of_superset (Ioc_mem_nhdsGT h0) Ioc_subset_Icc_self
  have e2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), logSecants univ f (lt s) (lt M) = (f (lt M) - f (lt s)).arg :=
    tendsto_lt_zero.eventually (hgl (lt M))
  have e3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (f (lt M) - f (lt s)).re := by
    have := (hf.lo.comp tendsto_lt_zero).eventually (eventually_lt_atBot (f (lt M)).re)
    filter_upwards [this] with s hs
    rw [Complex.sub_re]; exact sub_pos.2 hs
  obtain ⟨s, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := (((e1.and e2).and e3).and (Ioc_mem_nhdsGT h0)).exists
  have h6 := hj s h5 M hMI
  have h7 : |(f (lt M) - f (lt s)).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h4)
  have h8 := pkArg_lt fun h => (rect_lt h0 hmM h1 h5 hMI).ne (hf.inj h)
  rw [h3] at h6
  have h9 := eq_of_near_turn h6 (by
    obtain ⟨a1, a2⟩ := abs_lt.1 h2
    obtain ⟨b1, b2⟩ := abs_lt.1 h7
    obtain ⟨c1, c2⟩ := abs_lt.1 h8
    exact abs_lt.2 ⟨by linarith, by linarith⟩)
  have h10 : (j : ℝ) * (2 * π) = 0 := by linarith
  intro s hs t ht
  have := hj s hs t ht
  rw [h10, add_zero] at this
  exact this

/-- It is the principal argument at the left end plus the turn around the later point. -/
theorem Rect.turn {K : ℝ × ℝ → ℝ} (hK : Rect f m M K) {s t : ℝ} (hs : s ∈ Icc 0 m) (ht : t ∈ Icc M 1) :
    K (s, t) = (lineArc f t + 1).arg + (N29_5Fin.turn (lineArc f) 0 s (lineArc f t)).im := by
  have huc : ContinuousOn (lineArc f) (Icc 0 1) := lineArc_continuousOn hf
  have hsub : Icc 0 s ⊆ Icc 0 m := Icc_subset_Icc le_rfl hs.2
  have hsub' : Icc 0 m ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (hmM.trans h1).le
  have hne : ∀ x ∈ Icc 0 s, lineArc f x - lineArc f t ≠ 0 := fun x hx =>
    sub_ne_zero.2 (rect_ne hf h0 hmM h1 (hsub hx) ht)
  have hLL : LiftOn (lineArc f) 0 s (lineArc f t)
      fun x => (Real.log ‖lineArc f x - lineArc f t‖ : ℂ) + ((K (x, t) + π : ℝ) : ℂ) * I := by
    refine ⟨?_, fun x hx => ?_⟩
    · have h2 : ContinuousOn (fun x => lineArc f x - lineArc f t) (Icc 0 s) :=
        (huc.mono (hsub.trans hsub')).sub continuousOn_const
      have h3 : ContinuousOn (fun x => Real.log ‖lineArc f x - lineArc f t‖) (Icc 0 s) :=
        h2.norm.log fun x hx => norm_ne_zero_iff.2 (hne x hx)
      have h4 : ContinuousOn (fun x => K (x, t) + π) (Icc 0 s) :=
        (hK.cont.comp (f := fun s : ℝ => (s, t)) (by fun_prop) fun x hx => ⟨hsub hx, ht⟩).add continuousOn_const
      exact (Complex.continuous_ofReal.comp_continuousOn h3).add
        ((Complex.continuous_ofReal.comp_continuousOn h4).mul continuousOn_const)
    · have h2 := (hK.arg x (hsub hx) t ht).2
      have h3 : 0 < ‖lineArc f x - lineArc f t‖ := norm_pos_iff.2 (hne x hx)
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h3]
      have h4 : cexp (((K (x, t) + π : ℝ) : ℂ) * I) = -cis (K (x, t)) := by
        unfold cis; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [h4, norm_sub_rev, mul_neg, ← h2]; ring
  have h2 := hLL.turn_eq hs.1
  have h3 : (N29_5Fin.turn (lineArc f) 0 s (lineArc f t)).im = K (s, t) - K (0, t) := by
    rw [h2]; simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]; ring
  rw [h3, hK.left t ht]; ring

end

end IGBlueprint.Lib.N29_7Fin
