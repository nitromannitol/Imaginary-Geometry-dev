import IGBlueprint.Lib.N28_2PrefixSecants
import IGBlueprint.Lib.N27_2Turn

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- The normalized log-plane secant transport has no extra deck
integer. Its anchor is the infinite past, where both secants have
positive real part and the relative log-chart correction is small.
The time change can be nonlinear and the live endpoints unrelated. -/
theorem log_secants_covariant {I J : Set ℝ} {f g : ℝ→ℂ} {R : ℝ→ℝ}
    (hI : IsOpen I) (hJ : IsOpen J)
    (hId : ∀ t∈I,Iic t⊆I) (hJd : ∀ t∈J,Iic t⊆J)
    (hIne : I.Nonempty) (hfc : ContinuousOn f I) (hgc : ContinuousOn g J)
    (hfi : InjOn f I) (hgi : InjOn g J)
    (hf0 : Tendsto (Complex.re∘f) atBot atBot) (hg0 : Tendsto (Complex.re∘g) atBot atBot)
    (hR : ContinuousOn R I) (hRm : StrictMonoOn R I) (hRJ : MapsTo R I J)
    (hR0 : Tendsto R atBot atBot) (L : ℝ→ℝ→ℝ)
    (hL : ContinuousOn (Function.uncurry L) (secantDomain I))
    (hArg : ∀ s∈I,∀ t∈I,s<t→ ArgOf (L s t) ((g (R t)-g (R s))/(f t-f s)))
    (hL0 : ∀ t∈I,∀ᶠ s in atBot,|L s t|<Real.pi/2)
    {s t : ℝ} (ht : t∈I) (hst : s<t) :
    logSecants J g (R s) (R t)=logSecants I f s t+L s t := by
  obtain ⟨ha,ha0⟩ := logSecants_spec_on_initial hI hId hIne hfc hfi hf0
  have hJn : J.Nonempty := by
    obtain ⟨u,hu⟩ := hIne
    exact ⟨R u,hRJ hu⟩
  obtain ⟨hb,hb0⟩ := logSecants_spec_on_initial hJ hJd hJn hgc hgi hg0
  let A := fun u=>logSecants I f u t+L u t
  let B := fun u=>logSecants J g (R u) (R t)
  have hU : Iio t⊆I := fun u hu=>hId t ht hu.le
  have hA : MapsTo (fun u : ℝ=>(u,t)) (Iio t) (secantDomain I) :=
    fun u hu=>⟨hU hu,ht,hu⟩
  have hB : MapsTo (fun u : ℝ=>(R u,R t)) (Iio t) (secantDomain J) :=
    fun u hu=>⟨hRJ (hU hu),hRJ ht,hRm (hU hu) ht hu⟩
  have hAc : ContinuousOn A (Iio t) :=
    (ha.1.comp (continuous_id.prodMk continuous_const).continuousOn hA).add
      (hL.comp (continuous_id.prodMk continuous_const).continuousOn hA)
  have hBc : ContinuousOn B (Iio t) :=
    hb.1.comp ((hR.mono hU).prodMk continuousOn_const) hB
  have hargs (u : ℝ) (hu : u∈Iio t) :
      ArgOf (A u) (g (R t)-g (R u)) ∧ ArgOf (B u) (g (R t)-g (R u)) := by
    have h := argOf_product (ha.2 _ (hA hu)) (hArg u (hU hu) t ht hu)
    rw [mul_div_cancel_left₀ _ (ha.2 _ (hA hu)).1] at h
    exact ⟨h,hb.2 _ (hB hu)⟩
  have hF : ∀ᶠ u in atBot,0<(f t-f u).re := by
    filter_upwards [hf0.eventually (eventually_lt_atBot (f t).re)] with u hu
    exact sub_pos.2 hu
  have hG : ∀ᶠ u in atBot,0<(g (R t)-g (R u)).re := by
    filter_upwards [(hg0.comp hR0).eventually (eventually_lt_atBot (g (R t)).re)] with u hu
    exact sub_pos.2 hu
  have hPast : ∀ᶠ u in atBot,u<t ∧ |A u-B u|<fullTurn := by
    filter_upwards [eventually_lt_atBot t,ha0 t ht,hR0.eventually (hb0 (R t) (hRJ ht)),
      hF,hG,hL0 t ht] with u hu hfa hgb hfr hgr hsmall
    refine ⟨hu,?_⟩
    have h₁ := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hfr))
    have h₂ := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hgr))
    have h₃ := abs_lt.1 hsmall
    change |logSecants I f u t+L u t-logSecants J g (R u) (R t)|<fullTurn
    rw [hfa,hgb,abs_lt]
    unfold fullTurn
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨u,hu,hclose⟩ := hPast.exists
  have he := arg_lifts_sub_const isPreconnected_Iio hAc hBc hargs hst hu
  have hzero := arg_close_eq (hargs u hu).1 (hargs u hu).2 hclose
  change A s-B s=A u-B u at he
  change B s=A s
  linarith

end IGBlueprint.Lib.N28_2
