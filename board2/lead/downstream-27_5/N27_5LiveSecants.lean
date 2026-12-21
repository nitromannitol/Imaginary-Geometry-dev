import IGBlueprint.Lib.N27_5SecantCalibration

/-! The frozen log secant normalization applies directly on a live
initial interval. No extension to an infinite future proper line is
needed when a proper-domain ray stops at a finite exit. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5LiveSecants
open N27_5SecantCalibration N5_3LiftBase

/-- The actual logarithmic traversal on a convex initial time interval
has the specified real secant lift. The uniform principal calibration
for very early first times follows from a compact interval of possible
second times, even if the traversal has a finite terminal clock. -/
theorem logSecants_spec_on {I : Set ℝ} {f : ℝ→ℂ}
    (hI : Convex ℝ I) (hinit : ∃ a : ℝ,Iic a⊆I)
    (hc : ContinuousOn f I) (hi : InjOn f I)
    (hEarly : Tendsto (fun u=>(f u).re) atBot atBot) :
    liftedSecants I f (logSecants I f) ∧
      ∀ t∈I,∀ᶠ u in atBot,logSecants I f u t=Complex.arg (f t-f u) := by
  obtain ⟨a,ha⟩ := hinit
  have haI : a∈I := ha le_rfl
  obtain ⟨r,hr⟩ := eventually_atBot.1 (hEarly.eventually (eventually_lt_atBot (f a).re))
  let b := min r (a-1)
  have hba : b<a := (min_le_right _ _).trans_lt (by linarith)
  have hbI : b∈I := ha hba.le
  let D := secantDomain I
  let B (p : ℝ×ℝ) := f p.2-f p.1
  have hD := convex_secantDomain hI
  have hBc : ContinuousOn B D :=
    (hc.comp continuous_snd.continuousOn (fun p hp=>hp.2.1)).sub
      (hc.comp continuous_fst.continuousOn (fun p hp=>hp.1))
  have hBne (p : ℝ×ℝ) (hp : p∈D) : B p≠0 := sub_ne_zero.2 (hi.ne hp.2.1 hp.1 hp.2.2.ne')
  have hbase : (b,a)∈D := ⟨hbI,haI,hba⟩
  obtain ⟨A,hAc,hAnchor,hArg⟩ := exists_arg_lift_convex hD hBc hBne hbase (N4_2.argOf_arg (hBne _ hbase))
  let L (u t : ℝ) := A (u,t)
  have hfirst (u : ℝ) (hu : u≤b) : L u a=Complex.arg (f a-f u) := by
    have hmap : MapsTo (fun u=>(u,a)) (Iic b) D :=
      fun u hu=>⟨ha (hu.trans hba.le),haI,hu.trans_lt hba⟩
    have hfc : ContinuousOn (fun u=>f a-f u) (Iic b) := continuousOn_const.sub (hc.mono (fun u hu=>ha (hu.trans hba.le)))
    have hpos (u : ℝ) (hu : u∈Iic b) : 0<(f a-f u).re := by
      rw [Complex.sub_re]
      exact sub_pos.2 (hr u (hu.trans (min_le_left _ _)))
    have hPc := Complex.continuousOn_arg.comp hfc (fun u hu=>Or.inl (hpos u hu))
    have h := arg_lifts_eqOn isPreconnected_Iic
      (hAc.comp (continuous_id.prodMk continuous_const).continuousOn hmap) hPc
      (fun u hu=>hArg _ (hmap hu)) (fun u hu=>N4_2.argOf_arg (hBne _ (hmap hu)))
      (show b∈Iic b from le_rfl) hAnchor
    exact h hu
  have hnorm (t : ℝ) (ht : t∈I) : ∀ᶠ u in atBot,L u t=Complex.arg (f t-f u) := by
    let J := Icc (min a t) (max a t)
    have hJ : J⊆I := by
      rcases le_total a t with hat|hta
      · have he : J=Icc a t := by simp [J,min_eq_left hat,max_eq_right hat]
        rw [he]
        exact hI.ordConnected.out haI ht
      · have he : J=Icc t a := by simp [J,min_eq_right hta,max_eq_left hta]
        rw [he]
        exact hI.ordConnected.out ht haI
    have haJ : a∈J := ⟨min_le_left _ _,le_max_left _ _⟩
    have htJ : t∈J := ⟨min_le_right _ _,le_max_right _ _⟩
    obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,haJ⟩
      (Complex.continuous_re.comp_continuousOn (hc.mono hJ))
    filter_upwards [eventually_le_atBot b,eventually_lt_atBot (min a t),
      hEarly.eventually (eventually_lt_atBot (f v).re)] with u hu hu' hsmall
    have huI : u∈I := ha (hu.trans hba.le)
    have hmap : MapsTo (fun z=>(u,z)) J D := fun z hz=>⟨huI,hJ hz,hu'.trans_le hz.1⟩
    have hfc : ContinuousOn (fun z=>f z-f u) J := (hc.mono hJ).sub_const _
    have hpos (z : ℝ) (hz : z∈J) : 0<(f z-f u).re := by
      rw [Complex.sub_re]
      exact sub_pos.2 (hsmall.trans_le (isMinOn_iff.1 hmin z hz))
    have hPc := Complex.continuousOn_arg.comp hfc (fun z hz=>Or.inl (hpos z hz))
    have hEq := arg_lifts_eqOn isPreconnected_Icc
      (hAc.comp (continuous_const.prodMk continuous_id).continuousOn hmap) hPc
      (fun z hz=>hArg _ (hmap hz)) (fun z hz=>N4_2.argOf_arg (hBne _ (hmap hz)))
      haJ (hfirst u hu)
    exact hEq htJ
  exact Classical.epsilon_spec (p:=fun l : ℝ→ℝ→ℝ=>liftedSecants I f l ∧
    ∀ t∈I,∀ᶠ s in atBot,l s t=Complex.arg (f t-f s)) ⟨L,⟨hAc,fun p hp=>hArg p hp⟩,hnorm⟩

/-- Two genuine, negative-end normalized lifts agree on any common
convex initial interval on which their complex secants agree. -/
theorem live_secants_eq {I : Set ℝ} {f g : ℝ→ℂ} (hI : Convex ℝ I)
    (hinit : ∃ a : ℝ,Iic a⊆I) {a b : ℝ→ℝ→ℝ}
    (ha : liftedSecants I f a) (hb : liftedSecants I g b)
    (han : ∀ t∈I,∀ᶠ u in atBot,a u t=Complex.arg (f t-f u))
    (hbn : ∀ t∈I,∀ᶠ u in atBot,b u t=Complex.arg (g t-g u))
    (hEq : ∀ u∈I,∀ v∈I,f v-f u=g v-g u) :
    ∀ u∈I,∀ v∈I,u<v→a u v=b u v := by
  obtain ⟨t,ht⟩ := hinit
  have htI : t∈I := ht le_rfl
  obtain ⟨u,hu,h1,h2⟩ := ((eventually_lt_atBot t).and ((han t htI).and (hbn t htI))).exists
  have huI : u∈I := ht hu.le
  have hAnchor : a u t=b u t := by rw [h1,h2,hEq u huI t htI]
  have he := arg_lifts_eqOn (convex_secantDomain hI).isPreconnected ha.1 hb.1 ha.2
    (fun p hp=>by rw [hEq _ hp.1 _ hp.2.1];exact hb.2 p hp)
    (show (u,t)∈secantDomain I from ⟨huI,htI,hu⟩) hAnchor
  exact fun u hu v hv huv=>he (show (u,v)∈secantDomain I from ⟨hu,hv,huv⟩)

end IGBlueprint.Lib.N27_5LiveSecants

#print axioms IGBlueprint.Lib.N27_5LiveSecants.logSecants_spec_on
#print axioms IGBlueprint.Lib.N27_5LiveSecants.live_secants_eq
