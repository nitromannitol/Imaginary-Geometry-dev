import IGBlueprint.Lib.N27_1Q5
import IGBlueprint.Lib.N27_1Q13Pos

/-!
# Node 27.1, piece Q13: the secants of a helper ray up to its landing time

`arg_end`: let the helper ray be the image of the model ray under a conformal map, up to the time `τ` at which
the model ray lands. Late secants of the helper ray up to `τ` are the limits of the secants of the model ray,
corrected by the lift of the divided differences (`N27_1Q5.arg_image`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Q13

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (LogArc argOf_im argOf_arg argOf_diff lift_unique)
open IGBlueprint.Lib.N25_6Fin (late_mem)
open IGBlueprint.Lib.N27_1Q5 (arg_image expTurn_cont)

/-- Near one direction a continuous logarithm turns by less than `π`. -/
theorem im_close {S : Set ℝ} (hS : IsPreconnected S) {v : ℝ → ℂ} (hv : ContinuousOn v S) {l : ℂ} (hl : l ≠ 0)
    (h : ∀ t ∈ S, 0 < (Complex.exp (v t) / l).re) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    |(v t - v s).im| < π := by
  have hq : ∀ u ∈ S, Complex.exp (v u) / l ≠ 0 := fun u hu h0 => by
    have := h u hu
    rw [h0] at this; exact lt_irrefl _ this
  have h1 : (fun u => (v u).im - ((Complex.exp (v u) / l).arg + l.arg)) s =
      (fun u => (v u).im - ((Complex.exp (v u) / l).arg + l.arg)) t := by
    refine N29_1.connected_turn_constant (d := fun u => (v u).im - ((Complex.exp (v u) / l).arg + l.arg)) hS
      ?_ (fun u hu => ?_) hs ht
    · refine (Complex.continuous_im.comp_continuousOn hv).sub (ContinuousOn.add (fun u hu => ?_) continuousOn_const)
      have hqc : ContinuousOn (fun u => Complex.exp (v u) / l) S := (Complex.continuous_exp.comp_continuousOn hv).div_const l
      exact ContinuousAt.comp_continuousWithinAt (f := fun u => Complex.exp (v u) / l)
        (Complex.continuousAt_arg (Or.inl (h u hu))) (hqc u hu)
    · have h2 := N27_2.arg_mul (argOf_arg (hq u hu)) (argOf_arg hl)
      rw [div_mul_cancel₀ _ hl] at h2
      exact argOf_diff (argOf_im rfl) h2
  have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (h s hs)))
  have h3 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (h t ht)))
  have h1 : (v s).im - ((Complex.exp (v s) / l).arg + l.arg) =
    (v t).im - ((Complex.exp (v t) / l).arg + l.arg) := h1
  rw [Complex.sub_im, abs_lt]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

variable {I J : Set ℝ} {v w : ℝ → ℂ} {ω : ℝ → ℝ}

/-- The normalized secants do not depend on the clock. -/
theorem secants_clock (hw : LogArc I w) (hv : LogArc J v) (hm : StrictMonoOn ω J) (hc : ContinuousOn ω J)
    (hb : Tendsto ω atBot atBot) (hI : ∀ t ∈ J, ω t ∈ I) (he : ∀ t ∈ J, w (ω t) = v t) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) : logSecants I w (ω s) (ω t) = logSecants J v s t := by
  obtain ⟨⟨a1, a2⟩, a3⟩ := hw.spec
  obtain ⟨⟨b1, b2⟩, b3⟩ := hv.spec
  have hmap : MapsTo (fun p : ℝ × ℝ => (ω p.1, ω p.2)) (secantDomain J) (secantDomain I) := fun p hp =>
    ⟨hI _ hp.1, hI _ hp.2.1, hm hp.1 hp.2.1 hp.2.2⟩
  have hmc : ContinuousOn (fun p : ℝ × ℝ => (ω p.1, ω p.2)) (secantDomain J) :=
    (hc.comp continuousOn_fst fun p hp => hp.1).prodMk (hc.comp continuousOn_snd fun p hp => hp.2.1)
  obtain ⟨p, ⟨hp1, hp2⟩, hp3⟩ := (((hb.eventually (a3 _ (hI t ht))).and (b3 t ht)).and (eventually_lt_atBot t)).exists
  have hpJ : p ∈ J := hv.low t ht hp3.le
  exact lift_unique (S := secantDomain J) (a := fun p => logSecants I w (ω p.1) (ω p.2))
    (b := fun p => logSecants J v p.1 p.2) (w := fun p => v p.2 - v p.1) hv.dom_convex.isPreconnected
    (a1.comp hmc hmap) b1
    (fun q hq => by
      have := a2 _ (hmap hq)
      rwa [he _ hq.1, he _ hq.2.1] at this) b2 (x₀ := (p, t)) ⟨hpJ, ht, hp3⟩
    (by show logSecants I w (ω p) (ω t) = logSecants J v p t
        rw [hp1, hp2, he _ hpJ, he _ ht]) (s, t) ⟨hs, ht, hst⟩

/-- **The secants of the helper ray up to the landing time.** -/
theorem arg_end (hw : LogArc I w) (hv : LogArc J v) (hn : J.Nonempty) (hm : StrictMonoOn ω J)
    (hc : ContinuousOn ω J) (hb : Tendsto ω atBot atBot) {τ : ℝ} (hτ : τ ∈ I) (him : ω '' J = Iio τ)
    (hωτ : Tendsto ω (late J) (𝓝[<] τ)) {l : ℂ} (hl : l ≠ 0)
    (hlim : Tendsto (fun t => Complex.exp (v t)) (late J) (𝓝 l))
    {U : Set ℂ} (hU : IsOpen U) (hUs : IsSimplyConnected U)
    (h0 : (0 : ℂ) ∈ U) {Φ : ℂ → ℂ} (hΦd : DifferentiableOn ℂ Φ U) (hΦi : InjOn Φ U) (hvU : ∀ t ∈ J, Complex.exp (v t) ∈ U)
    {A : ℂ → ℂ → ℝ} (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ U))
    (hA : ∀ z ∈ U, ∀ w ∈ U, ArgOf (A z w) (N4_2.dd Φ z w)) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hge : ∀ z ∈ U, z * Complex.exp (g z) = Φ z) (hg0 : (g 0).im = A 0 0)
    (hwv : ∀ t ∈ J, w (ω t) = v t + g (Complex.exp (v t))) :
    ∀ᶠ s in late J, ∀ a b : ℝ,
      Tendsto (fun t => logSecants J v s t + expTurn (v s) (v t)) (late J) (𝓝 a) →
      Tendsto (fun t => A (Complex.exp (v s)) (Complex.exp (v t))) (late J) (𝓝 b) →
      logSecants I w (ω s) τ + expTurn (w (ω s)) (w τ) = a + b := by
  have hωI : ∀ t ∈ J, ω t < τ := fun t ht => by
    have : ω t ∈ ω '' J := ⟨t, ht, rfl⟩
    rwa [him] at this
  have hIτ : Iic τ ⊆ I := hw.low τ hτ
  have hNB := late_neBot hv.op hn
  obtain ⟨hv', key⟩ := arg_image hv hU hUs h0 hΦd hΦi hvU hAc hA hg hge hg0
  -- late times of the model ray
  have e1 : ∀ᶠ t in late J, 0 < (Complex.exp (v t) / l).re := by
    have h1 : Tendsto (fun t => (Complex.exp (v t) / l).re) (late J) (𝓝 (l / l).re) :=
      (Complex.continuous_re.tendsto _).comp (hlim.div_const l)
    rw [div_self hl, Complex.one_re] at h1
    exact h1.eventually_const_lt one_pos
  -- times of the helper ray near `τ`
  have hl' := Complex.exp_ne_zero (w τ)
  have hwτ : ContinuousAt w τ := hw.cont.continuousAt (hw.op.mem_nhds hτ)
  have e2 : ∀ᶠ y in 𝓝 τ, 0 < (Complex.exp (w y) / Complex.exp (w τ)).re := by
    have h1 : Tendsto (fun y => (Complex.exp (w y) / Complex.exp (w τ)).re) (𝓝 τ)
        (𝓝 (Complex.exp (w τ) / Complex.exp (w τ)).re) :=
      (Complex.continuous_re.tendsto _).comp (((Complex.continuous_exp.tendsto _).comp hwτ).div_const _)
    rw [div_self hl', Complex.one_re] at h1
    exact h1.eventually_const_lt one_pos
  obtain ⟨c, c', hcτ, hc'⟩ := mem_nhds_iff_exists_Ioo_subset.1 e2
  have e3 : ∀ᶠ t in late J, c < ω t :=
    (hωτ.mono_right nhdsWithin_le_nhds).eventually (lt_mem_nhds hcτ.1)
  obtain ⟨u, hu, hu'⟩ := (late_basis hn).mem_iff.1 (e1.and e3)
  obtain ⟨u₀, hu₀, huu⟩ := above hv.op hu
  have hcu : c < ω u₀ := (hu' ⟨hu₀, huu⟩).2
  set S : Set ℝ := J ∩ Ioi u₀ with hS
  set S' : Set ℝ := Ioc (ω u₀) τ with hS'
  have hSc : IsPreconnected S := (hv.ordConnected.inter ordConnected_Ioi).isPreconnected
  have im1 : ∀ s ∈ S, ∀ t ∈ S, |(v t - v s).im| < π := fun s hs t ht =>
    im_close hSc (hv.cont.mono inter_subset_left) hl (fun y hy => (hu' ⟨hy.1, huu.trans hy.2⟩).1) hs ht
  have im2 : ∀ s ∈ S', ∀ t ∈ S', |(w t - w s).im| < π := fun s hs t ht =>
    im_close isPreconnected_Ioc (hw.cont.mono fun y hy => hIτ hy.2) hl'
      (fun y hy => hc' ⟨hcu.trans hy.1, lt_of_le_of_lt hy.2 hcτ.2⟩) hs ht
  have hSS : ∀ s ∈ S, ω s ∈ S' := fun s hs => ⟨hm hu₀ hs.1 hs.2, (hωI s hs.1).le⟩
  filter_upwards [late_mem hu₀] with s hs a b ha hb'
  have hs : s ∈ S := hs
  have hsτ := hωI s hs.1
  -- the relation at late times
  have hrel : ∀ t ∈ J, s < t → logSecants I w (ω s) (ω t) + expTurn (w (ω s)) (w (ω t)) =
      (logSecants J v s t + expTurn (v s) (v t)) + A (Complex.exp (v s)) (Complex.exp (v t)) := fun t ht hst => by
    have ht' : t ∈ S := ⟨ht, lt_trans hs.2 hst⟩
    have h1 := key (v '' S) (hSc.image v (hv.cont.mono inter_subset_left))
      (by rintro _ ⟨y, hy, rfl⟩; exact hvU y hy.1)
      (by
        rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
        refine ⟨im1 y hy y' hy', ?_⟩
        rw [← hwv y hy.1, ← hwv y' hy'.1]
        exact im2 _ (hSS y hy) _ (hSS y' hy')) s hs.1 t ht hst ⟨s, hs, rfl⟩ ⟨t, ht', rfl⟩
    rw [secants_clock hw hv' hm hc hb (fun y hy => hIτ (hωI y hy).le) hwv hs.1 ht hst, hwv s hs.1, hwv t ht]
    exact h1
  -- the two limits
  have L2 := (ha.add hb')
  have L1 : Tendsto (fun t => logSecants I w (ω s) (ω t) + expTurn (w (ω s)) (w (ω t))) (late J)
      (𝓝 (logSecants I w (ω s) τ + expTurn (w (ω s)) (w τ))) := by
    refine Tendsto.add ?_ ?_
    · have h1 : (ω s, τ) ∈ secantDomain I := ⟨hIτ hsτ.le, hτ, hsτ⟩
      have h2 := hw.spec.1.1.continuousAt (hw.dom_open.mem_nhds h1)
      have h3 : Tendsto (fun t => (ω s, ω t)) (late J) (𝓝 (ω s, τ)) :=
        tendsto_const_nhds.prodMk_nhds (hωτ.mono_right nhdsWithin_le_nhds)
      exact h2.tendsto.comp h3
    · have h1 := expTurn_cont (X := ℝ) (S := S') (a := fun _ => w (ω s)) (b := w) continuousOn_const
        (hw.cont.mono fun y hy => hIτ hy.2) (fun y hy => im2 _ (hSS s hs) y hy)
      have h2 := h1 τ ⟨(hSS s hs).1.trans hsτ, le_rfl⟩
      refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hωτ.mono_right nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [late_mem hu₀] with t ht using hSS t ht
  refine tendsto_nhds_unique L1 (L2.congr' ?_)
  filter_upwards [late_mem hs.1] with t ht using (hrel t ht.1 ht.2).symm

end IGBlueprint.Lib.N27_1Q13
