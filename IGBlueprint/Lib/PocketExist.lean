import IGBlueprint.Lib.ChartChoice
import IGBlueprint.Lib.N4_5H
import IGBlueprint.Lib.N1_1Prefix

/-!
# Pockets of a middle exist

For a simple chord `c` of the closed half-plane from `pt 0` to `pole` whose open trace lies in
`half` (a middle) and a side `s`, some pocket meets the specification of `incident c s.sign`
(`exists_spec`). The component of `H \ c` at `s.sign` is a pocket by `N4_5H.term_pocket`; the
real point `realPt s.sign` lies on its base; a dilation of the chart moves the marked point to
`realPt s.sign`, and `N4_5.exists_calibrated` gives the argument.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.PocketExist

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N17_2Chart IGBlueprint.Lib.ChartChoice

/-! ### A strip chart precomposed with a dilation -/

/-- The chart `f ∘ dilation a` on `closure half`, `pole` elsewhere. -/
def dilChart (f : SphereMap) (a : ℝ) : SphereMap := fun z =>
  if z ∈ closure half then f (dilation a z) else pole

theorem dilChart_of {f : SphereMap} {a : ℝ} {z : Sph} (hz : z ∈ closure half) :
    dilChart f a z = f (dilation a z) := by
  unfold dilChart; rw [if_pos hz]

theorem dilation_pt (a : ℝ) (z : ℂ) : dilation a (pt z) = pt ((a : ℂ) * z) := by
  rw [dilation_eq, aff_pt]; simp

theorem dilation_pole (a : ℝ) : dilation a pole = pole := rfl

theorem mapsTo_dil {a : ℝ} (ha : 0 < a) : MapsTo (dilation a) half half := by
  rw [dilation_eq]; exact mapsTo_aff_half ha 0

theorem mapsTo_dil_closure {a : ℝ} (ha : 0 < a) : MapsTo (dilation a) (closure half) (closure half) := by
  rw [dilation_eq]; exact mapsTo_aff ha 0

theorem dilation_inv {a : ℝ} (ha : 0 < a) (z : Sph) : dilation a (dilation a⁻¹ z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show dilation a (dilation a⁻¹ (pt z)) = pt z
    rw [dilation_pt, dilation_pt, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
      Complex.ofReal_one, one_mul]

theorem injective_dil {a : ℝ} (ha : 0 < a) : Function.Injective (dilation a) := fun z w h => by
  have := congrArg (dilation a⁻¹) h
  have e : ∀ u, dilation a⁻¹ (dilation a u) = u := fun u => by
    have := dilation_inv (inv_pos.2 ha) u
    rwa [inv_inv] at this
  rwa [e, e] at this

theorem image_dil_half {a : ℝ} (ha : 0 < a) : dilation a '' half = half := by
  refine (mapsTo_dil ha).image_subset.antisymm fun z hz => ?_
  exact ⟨dilation a⁻¹ z, mapsTo_dil (inv_pos.2 ha) hz, dilation_inv ha z⟩

theorem image_dil_ray {a : ℝ} (ha : 0 < a) (s : Side) :
    dilation a '' s.physicalRay = s.physicalRay := by
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨a * t, ?_, ?_⟩
    · show 0 < s.sign * (a * t)
      have : 0 < s.sign * t := ht
      nlinarith
    · show pt (((a * t : ℝ)) : ℂ) = dilation a (pt ((t : ℝ) : ℂ))
      rw [dilation_pt]; push_cast; rfl
  · rintro ⟨t, ht, rfl⟩
    refine ⟨realPt (a⁻¹ * t), ⟨a⁻¹ * t, ?_, rfl⟩, ?_⟩
    · show 0 < s.sign * (a⁻¹ * t)
      have : 0 < s.sign * t := ht
      have hi : 0 < a⁻¹ := inv_pos.2 ha
      nlinarith
    · show dilation a (pt (((a⁻¹ * t : ℝ)) : ℂ)) = pt ((t : ℝ) : ℂ)
      rw [dilation_pt]
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne'), one_mul]

theorem bank_dilChart {f : SphereMap} {a : ℝ} (ha : 0 < a) (s : Side) :
    bank (dilChart f a) s = bank f s := by
  unfold bank
  have e : dilChart f a '' s.physicalRay = (f ∘ dilation a) '' s.physicalRay := by
    refine image_congr fun z hz => ?_
    obtain ⟨t, -, rfl⟩ := hz
    exact dilChart_of (N9_8.realPt_mem_closure_half t)
  rw [e, image_comp, image_dil_ray ha s]

theorem stripChart_dil {f : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y)
    {a : ℝ} (ha : 0 < a) : StripChart (dilChart f a) U x y := by
  obtain ⟨⟨⟨⟨hH, hU, hbij, -, hdiff⟩, hcont⟩, hf0, hf1⟩, hinj⟩ := hf
  have hEq : EqOn (dilChart f a) (f ∘ dilation a) (closure half) := fun z hz => dilChart_of hz
  have hEqH : EqOn (dilChart f a) (f ∘ dilation a) half := hEq.mono subset_closure
  have hdc : Continuous (dilation a) := by rw [dilation_eq]; exact continuous_aff ha 0
  have hcont' : ContinuousOn (dilChart f a) (closure half) :=
    (hcont.comp hdc.continuousOn (mapsTo_dil_closure ha)).congr hEq
  have hbijd : BijOn (dilation a) half half :=
    ⟨mapsTo_dil ha, (injective_dil ha).injOn, (image_dil_half ha).symm.subset⟩
  refine ⟨⟨⟨⟨hH, hU, (hbij.comp hbijd).congr hEqH.symm, hcont'.mono subset_closure,
    fun z hz hne => ?_⟩, hcont'⟩, ?_, ?_⟩, ?_⟩
  · -- the local coordinate is `localCoord f (a * ·)` near `z`
    have hzH : z ∈ QuantumZipper.H := N4_5.mem_H_of_pt hz
    have hnear : ∀ᶠ w in 𝓝 z, localCoord (dilChart f a) w = localCoord f ((a : ℂ) * w) := by
      filter_upwards [N4_5.isOpen_QH.mem_nhds hzH] with w hw
      show value (dilChart f a (pt w)) = value (f (pt ((a : ℂ) * w)))
      rw [dilChart_of (subset_closure (N4_5.pt_mem_half hw)), dilation_pt]
    have hz' : pt ((a : ℂ) * z) ∈ half := by
      rw [← dilation_pt]; exact mapsTo_dil ha hz
    have hne' : f (pt ((a : ℂ) * z)) ≠ pole := by
      rw [← dilation_pt, ← dilChart_of (f := f) (subset_closure hz)]; exact hne
    have hd := hdiff _ hz' hne'
    have hc : DifferentiableAt ℂ (fun w : ℂ => (a : ℂ) * w) z :=
      (differentiableAt_id.const_mul _)
    exact (hd.comp z hc).congr_of_eventuallyEq hnear
  · rw [dilChart_of pt_zero_mem, dilation_pt, mul_zero]; exact hf0
  · rw [dilChart_of pole_mem, dilation_pole]; exact hf1
  · exact (hinj.comp (injective_dil ha).injOn (mapsTo_dil_closure ha)).congr hEq.symm

/-! ### The pocket at `s.sign` -/

section Middle

variable {c : Curve} (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
  (hin : c.trace ⊆ closure half) (ho : c.openTrace ⊆ half)

include h0 h1 ho in
theorem realPt_not_trace {y : ℝ} (hy : y ≠ 0) : realPt y ∉ c.trace := by
  rintro ⟨t, ht, he⟩
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, h0] at he
    exact hy (realPt_injective (he.symm.trans (by simp [realPt])))
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · rw [h', h1] at he
    exact OnePoint.coe_ne_infty _ he.symm
  · exact (N4_5B.realPt_mem_frontier y).2 (he ▸ ho ⟨t, ⟨h, h'⟩, rfl⟩)

theorem pt_up (x d : ℝ) : ((x : ℂ) + (d : ℂ) * Complex.I).im = d := by simp

theorem dist_up (x : ℝ) {d : ℝ} (hd : 0 < d) : dist ((x : ℂ) + (d : ℂ) * Complex.I) (x : ℂ) = d := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hd]

/-- The component of `H \ c` touching an off-curve real point. -/
theorem exists_comp_at {x : ℝ} (hx : (x : ℂ) ∉ c.finiteTrace) :
    ∃ A, IsComp (H \ c.finiteTrace) A ∧ ∀ r > 0, ∃ w ∈ ball (x : ℂ) r, 0 < w.im ∧ w ∈ A := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isClosed_finiteTrace c).isOpen_compl _ hx
  have hV : ball (x : ℂ) ε ∩ QuantumZipper.H ⊆ H \ c.finiteTrace :=
    fun z hz => ⟨hz.2, hball hz.1⟩
  have hpc : IsPreconnected (ball (x : ℂ) ε ∩ QuantumZipper.H) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hmem : ∀ d, 0 < d → d < ε → (x : ℂ) + (d : ℂ) * Complex.I ∈ ball (x : ℂ) ε ∩ QuantumZipper.H :=
    fun d hd hdε => ⟨by rw [mem_ball, dist_up x hd]; exact hdε, by
      show 0 < ((x : ℂ) + (d : ℂ) * Complex.I).im
      rw [pt_up]; exact hd⟩
  have hw0 := hmem (ε / 2) (by linarith) (by linarith)
  refine ⟨connectedComponentIn (H \ c.finiteTrace) ((x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I),
    ⟨_, hV hw0, rfl⟩, fun r hr => ?_⟩
  have hm : 0 < min r ε / 2 := by positivity
  have hm' : min r ε / 2 < ε := by linarith [min_le_right r ε]
  have hw := hmem _ hm hm'
  refine ⟨_, ?_, hw.2, hpc.subset_connectedComponentIn hw0 hV hw⟩
  rw [mem_ball, dist_up x hm]
  linarith [min_le_left r ε]

theorem opp_sign (s : Side) : s.opp.sign = -s.sign := by cases s <;> norm_num [Side.opp, Side.sign]

theorem dom_subset_H {p : Pocket} (hp : p.ofChord c) : points p.dom ⊆ QuantumZipper.H := by
  obtain ⟨z0, -, e⟩ := hp.2.2.2.1
  rw [e]
  exact (connectedComponentIn_subset _ _).trans diff_subset

include hs h0 h1 hin ho in
/-- **A pocket of a middle meets the specification of `incident c s.sign`.** -/
theorem exists_spec (s : Side) : ∃ q : Pocket, IncSpec c s.sign q := by
  set x := s.sign with hxdef
  have hx0 : x ≠ 0 := sign_ne_zero s
  have hxK : realPt x ∉ c.trace := realPt_not_trace h0 h1 ho hx0
  have hside : (0 < x ∧ ∀ y, x ≤ y → realPt y ∉ c.trace) ∨
      (x < 0 ∧ ∀ y, y ≤ x → realPt y ∉ c.trace) := by
    cases s
    · refine Or.inr ⟨by norm_num [hxdef, Side.sign], fun y hy => realPt_not_trace h0 h1 ho ?_⟩
      have : x = -1 := by simp [hxdef, Side.sign]
      linarith
    · refine Or.inl ⟨by norm_num [hxdef, Side.sign], fun y hy => realPt_not_trace h0 h1 ho ?_⟩
      have : x = 1 := by simp [hxdef, Side.sign]
      linarith
  obtain ⟨A, hA, hw⟩ := exists_comp_at (c := c) (x := x) hxK
  obtain ⟨p, hp, hAp⟩ := N4_5H.term_pocket hs h0 h1 hin hA hxK hside hw
  obtain ⟨hf0, hf1⟩ := ends_of_ofChord hp ho
  have hsc := hp.2.2.2.2.1
  set f := p.chart with hfdef
  -- `realPt x` is in the closure of the domain
  have hxA : (x : ℂ) ∈ closure A := Metric.mem_closure_iff.2 fun r hr => by
    obtain ⟨w, hwb, -, hwA⟩ := hw r hr
    exact ⟨w, hwA, by rw [dist_comm]; exact hwb⟩
  have hcl : realPt x ∈ closure (onSphere p.dom) := by
    have := mem_closure_image OnePoint.continuous_coe.continuousAt hxA
    rwa [hAp] at this
  have hsub : closure (onSphere p.dom) ⊆ f '' closure half := by
    refine closure_minimal ?_ ((isClosed_closure.isCompact.image_of_continuousOn
      hsc.1.1.2).isClosed)
    rw [← hsc.1.1.1.2.2.1.image_eq]
    exact image_mono subset_closure
  obtain ⟨z, hz, hfz⟩ := hsub hcl
  have hdH := dom_subset_H hp
  -- `realPt x` is on the base
  have hxb : realPt x ∈ p.base := by
    by_cases hzh : z ∈ half
    · exfalso
      obtain ⟨w, hw', hwe⟩ := hsc.1.1.1.2.2.1.mapsTo hzh
      rw [hfz] at hwe
      have := hdH hw'
      have hwx : w = (x : ℂ) := OnePoint.coe_injective hwe
      rw [hwx] at this
      have h' : (0 : ℝ) < ((x : ℝ) : ℂ).im := this
      simp at h'
    by_cases hzp : z = pole
    · exfalso
      rw [hzp, hsc.1.2.2, hf1, h1] at hfz
      exact OnePoint.coe_ne_infty _ hfz.symm
    obtain ⟨t, rfl⟩ := N4_5B.frontier_real ⟨hz, hzh⟩ hzp
    rcases lt_trichotomy (p.side.sign * t) 0 with htn | ht0 | htp
    · exfalso
      have hb : f (realPt t) ∈ bank p.chart p.side.opp :=
        ⟨realPt t, ⟨t, by show 0 < p.side.opp.sign * t; rw [opp_sign]; linarith, rfl⟩, rfl⟩
      rw [hp.2.2.2.2.2.2.2.1, Pocket.arc, hf0, hf1, N1_1.part_zero_one, hfz] at hb
      exact (N4_5B.realPt_mem_frontier x).2 (ho hb)
    · exfalso
      have ht : t = 0 := by
        rcases mul_eq_zero.1 ht0 with h | h
        · exact absurd h (sign_ne_zero _)
        · exact h
      subst ht
      have e : realPt 0 = pt 0 := by simp [realPt]
      rw [e, hsc.1.2.1, hf0, h0] at hfz
      exact hx0 (realPt_injective (hfz.symm.trans e.symm))
    · exact ⟨realPt t, ⟨t, htp, rfl⟩, hfz⟩
  -- the side
  have hside' : p.side = s := by
    obtain ⟨t, ht, he⟩ := hp.2.2.2.2.2.1 hxb
    have h := realPt_injective he
    have ht' : 0 < p.side.sign * x := h ▸ ht
    rw [hxdef] at ht'
    cases hs' : p.side <;> cases s <;> rw [hs'] at ht' <;>
      simp only [Side.sign] at ht' <;> first | rfl | norm_num at ht'
  -- the dilation
  obtain ⟨_, ⟨t, ht, rfl⟩, hft⟩ := hxb
  set a := s.sign * t with hadef
  have ha : 0 < a := by rw [hadef, ← hside']; exact ht
  have hg := stripChart_dil hsc ha
  have hgx : dilChart f a (realPt s.sign) = realPt x := by
    rw [dilChart_of (N9_8.realPt_mem_closure_half _)]
    show f (dilation a (pt ((s.sign : ℝ) : ℂ))) = _
    rw [dilation_pt, ← hft]
    show f (pt ((a : ℂ) * (s.sign : ℂ))) = f (pt ((t : ℝ) : ℂ))
    congr 2
    have e : a * s.sign = t := by
      rw [hadef, mul_comm s.sign t, mul_assoc, sign_sq, mul_one]
    exact_mod_cast e
  have hbank : ∀ side, bank (dilChart f a) side = bank f side := bank_dilChart ha
  have hreal : ∀ t' ∈ p.side.ray, ∃ r : ℝ, dilChart f a (realPt t') = realPt r := by
    intro t' ht'
    have hm : dilChart f a (realPt t') ∈ p.base := by
      show _ ∈ bank p.chart p.side
      rw [← hbank]
      exact ⟨realPt t', ⟨t', ht', rfl⟩, rfl⟩
    obtain ⟨r, -, hr⟩ := hp.2.2.2.2.2.1 hm
    exact ⟨r, hr.symm⟩
  have hU' : onSphere p.dom ⊆ half := by
    rintro _ ⟨w, hw', rfl⟩; exact N4_5.pt_mem_half (hdH hw')
  obtain ⟨α, hα, hlim⟩ := N4_5.exists_calibrated hg hU' hreal
  let α' : ℂ → ℝ := fun z => if z ∈ H then α z else 0
  have hαα : EqOn α' α H := fun z hz => if_pos hz
  let q : Pocket := ⟨p.side, p.first, p.last, p.dom, dilChart f a, α'⟩
  have hqbase : q.base = p.base := hbank p.side
  refine ⟨q, ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hg, ?_, ?_, ?_, hp.2.2.2.2.2.2.2.2.1, ?_, ?_⟩,
    ?_, ?_, fun z hz => ?_, fun z hz => if_neg hz⟩
  · rw [hqbase]; exact hp.2.2.2.2.2.1
  · rw [hqbase]; exact hp.2.2.2.2.2.2.1
  · show bank (dilChart f a) p.side.opp = (p.arc c).openTrace
    rw [hbank]; exact hp.2.2.2.2.2.2.2.1
  · refine ⟨hα.1.congr hαα, fun z hz => ?_⟩
    show ArgOf (α' z) (deriv (localCoord (dilChart f a)) z)
    rw [hαα hz]; exact hα.2 z hz
  · intro t' ht'
    exact (hlim t' ht').congr' (eventually_nhdsWithin_of_forall fun z hz => (hαα hz).symm)
  · rw [hqbase, ← hfdef] at *
    exact ⟨realPt t, ⟨t, ht, rfl⟩, hft⟩
  · show dilChart f a (realPt p.side.sign) = realPt x
    rw [hside']; exact hgx
  · show dilChart f a z = pole
    unfold dilChart; rw [if_neg hz]

end Middle

/-- **`incident M s.sign` meets its specification for every middle `M`.** -/
theorem incident_spec_middle {M : Curve} (hM : Middle M) (s : Side) :
    IncSpec M s.sign (incident M s.sign) :=
  incident_spec (exists_spec hM.2.1 hM.1.1 hM.1.2.1 hM.1.2.2 hM.2.2 s)

end IGBlueprint.Lib.PocketExist
