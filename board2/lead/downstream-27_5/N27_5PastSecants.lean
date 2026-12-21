import IGBlueprint.Lib.N27_5LogPairNormalization
import IGBlueprint.Lib.N21_3Fixed

/-! Normalize the joint secant from every earlier actual log point to
any point of the surviving log exterior. The entire earlier history
is retained. The real normalization is principal at the negative end,
as required by the frozen `logSecants`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5PastSecants
open N27_5LogExterior N27_5LogExteriorBounds N4_1 N21_3

/-- A genuine past log point cannot equal a log point in the surviving
exterior, even if some other earlier arcs have already been swallowed. -/
theorem past_ne_exterior {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {ell : ℝ→ℂ}
    (hPast : ∀ u≤s,Complex.exp (ell u)∈e.trace s)
    {u : ℝ} (hu : u≤s) {w : ℂ} (hw : w∈RightHalf) : Psi e s w-ell u≠0 := by
  intro he
  have h := exp_Psi_mem hf hw
  rw [sub_eq_zero.1 he] at h
  exact (exterior_subset_outside hf h) (hPast u hu)

/-- A common far-right endpoint is strictly to the right of every
past log point, from the bounded real part of the actual past. -/
theorem exists_right_anchor {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {ell : ℝ→ℂ}
    (hB : ∃ B : ℝ,∀ u≤s,(ell u).re≤B) :
    ∃ w∈RightHalf,∀ u≤s,0<(Psi e s w-ell u).re := by
  obtain ⟨B,hB⟩ := hB
  obtain ⟨M,hM,hbound⟩ := Psi_error_bound hf (by norm_num : 0<(1:ℝ))
  let a := max 1 (B+M-s+1)
  let w : ℂ := a
  have hw1 : 1≤w.re := by simp [w,a]
  have hw : w∈RightHalf := lt_of_lt_of_le one_pos hw1
  have h := (abs_re_le_norm (Psi e s w-((s:ℂ)+w))).trans (hbound w hw1)
  rw [Complex.sub_re,Complex.add_re,Complex.ofReal_re,abs_le] at h
  refine ⟨w,hw,fun u hu=>?_⟩
  rw [Complex.sub_re]
  have ha : B+M-s+1≤w.re := by simp [w,a]
  linarith [h.1,hB u hu]

/-- A single jointly continuous real lift of the actual difference
exists on the entire past/exterior product and has the principal
normalization for arbitrarily early starts at every exterior point. -/
theorem exists_past_secant_lift {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {ell : ℝ→ℂ}
    (hPast : ∀ u≤s,Complex.exp (ell u)∈e.trace s)
    (hc : ContinuousOn ell (Iic s))
    (hB : ∃ B : ℝ,∀ u≤s,(ell u).re≤B)
    (hEarly : Tendsto (fun u=>(ell u).re) atBot atBot) :
    ∃ A : ℝ→ℂ→ℝ,
      ContinuousOn (Function.uncurry A) (Iic s×ˢ RightHalf) ∧
      (∀ u≤s,∀ w∈RightHalf,ArgOf (A u w) (Psi e s w-ell u)) ∧
      ∀ w∈RightHalf,∀ᶠ u in atBot,A u w=Complex.arg (Psi e s w-ell u) := by
  obtain ⟨w₀,hw₀,hRight⟩ := exists_right_anchor hf hB
  let D := Iic s×ˢ RightHalf
  let f (p : ℝ×ℂ) := Psi e s p.2-ell p.1
  have hD : Convex ℝ D := (convex_Iic s).prod convex_rightHalf
  have hfC : ContinuousOn f D :=
    ((differentiableOn_Psi hf).continuousOn.comp continuous_snd.continuousOn (fun p hp=>hp.2)).sub
      (hc.comp continuous_fst.continuousOn (fun p hp=>hp.1))
  have hfN : ∀ p∈D,f p≠0 := fun p hp=>past_ne_exterior hf hPast hp.1 hp.2
  have hbase : (s,w₀)∈D := ⟨le_rfl,hw₀⟩
  obtain ⟨a,ha,ha₀,harg⟩ := N5_3LiftBase.exists_arg_lift_convex hD hfC hfN hbase
    (N4_2.argOf_arg (hfN _ hbase))
  let A (u : ℝ) (w : ℂ) := a (u,w)
  have hA0 : ∀ u≤s,A u w₀=Complex.arg (Psi e s w₀-ell u) := by
    have hAc := ha.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu=>⟨hu,hw₀⟩)
    have hfc : ContinuousOn (fun u=>Psi e s w₀-ell u) (Iic s) := continuousOn_const.sub hc
    have hPc := Complex.continuousOn_arg.comp hfc (fun u hu=>Or.inl (hRight u hu))
    intro u hu
    exact (N5_3LiftBase.arg_lifts_eqOn isPreconnected_Iic hAc hPc
      (fun v hv=>harg (v,w₀) ⟨hv,hw₀⟩)
      (fun v hv=>N4_2.argOf_arg (past_ne_exterior hf hPast hv hw₀)) (show s∈Iic s from le_rfl) ha₀) hu
  refine ⟨A,ha,fun u hu w hw=>harg (u,w) ⟨hu,hw⟩,fun w hw=>?_⟩
  let p := along w₀ w
  have hp : Continuous p := by unfold p along;fun_prop
  have hpU : MapsTo p (Icc (0:ℝ) 1) RightHalf := fun t ht=>along_mem convex_rightHalf hw₀ hw ht
  have hPc : ContinuousOn (Psi e s∘p) (Icc (0:ℝ) 1) :=
    (differentiableOn_Psi hf).continuousOn.comp hp.continuousOn hpU
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,⟨le_rfl,zero_le_one⟩⟩
    (Complex.continuous_re.comp_continuousOn hPc)
  have hp0 : p 0=w₀ := by simp [p,along]
  have hp1 : p 1=w := by unfold p along;push_cast;ring
  filter_upwards [eventually_le_atBot s,hEarly.eventually (eventually_lt_atBot ((Psi e s (p v)).re))] with u hu hsmall
  have hpos (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<(Psi e s (p t)-ell u).re := by
    have hmin' := isMinOn_iff.1 hmin t ht
    change (Psi e s (p v)).re≤(Psi e s (p t)).re at hmin'
    rw [Complex.sub_re]
    linarith
  have hau : ContinuousOn (A u∘p) (Icc (0:ℝ) 1) :=
    ha.comp (continuous_const.prodMk hp).continuousOn (fun t ht=>⟨hu,hpU ht⟩)
  have hq : ContinuousOn (fun t=>Psi e s (p t)-ell u) (Icc (0:ℝ) 1) := hPc.sub_const _
  have hargC := Complex.continuousOn_arg.comp hq (fun t ht=>Or.inl (hpos t ht))
  have hAnchor : A u (p 0)=Complex.arg (Psi e s (p 0)-ell u) := by rw [hp0,hA0 u hu]
  have hEq := N5_3LiftBase.arg_lifts_eqOn isPreconnected_Icc hau hargC
    (fun t ht=>harg (u,p t) ⟨hu,hpU ht⟩)
    (fun t ht=>N4_2.argOf_arg (past_ne_exterior hf hPast hu (hpU ht)))
    (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hAnchor 1 ⟨zero_le_one,le_rfl⟩
  simpa only [Function.comp_apply,hp1] using hEq

/-- The joint lift equals the actual frozen (negative-end normalized)
secant to a future visit in this exterior, on every earlier time. -/
theorem past_lift_matches_secants {e : PlaneRay} {s t : ℝ} {ell : ℝ→ℂ}
    {I : Set ℝ} {b : ℝ→ℝ→ℝ} (hst : s<t) (hI : Iic s⊆I) (ht : t∈I)
    (hb : liftedSecants I ell b)
    (hbn : ∀ᶠ u in atBot,b u t=Complex.arg (ell t-ell u))
    {w : ℂ} (hw : w∈RightHalf) (hpos : ell t=Psi e s w)
    {A : ℝ→ℂ→ℝ} (hc : ContinuousOn (Function.uncurry A) (Iic s×ˢ RightHalf))
    (hA : ∀ u≤s,∀ v∈RightHalf,ArgOf (A u v) (Psi e s v-ell u))
    (hn : ∀ᶠ u in atBot,A u w=Complex.arg (Psi e s w-ell u)) :
    ∀ u≤s,A u w=b u t := by
  have hmap : MapsTo (fun u=>(u,t)) (Iic s) (secantDomain I) :=
    fun u hu=>⟨hI hu,ht,hu.trans_lt hst⟩
  have hbC := hb.1.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hAC := hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu=>⟨hu,hw⟩)
  obtain ⟨u,hu,hn1,hn2⟩ := ((eventually_le_atBot s).and (hn.and hbn)).exists
  have he := N5_3LiftBase.arg_lifts_eqOn isPreconnected_Iic hAC hbC
    (fun u hu=>by rw [hpos];exact hA u hu w hw)
    (fun u hu=>hb.2 _ (hmap hu)) (show u∈Iic s from hu) (by rw [hn1,hn2,hpos])
  exact fun v hv=>he hv

end IGBlueprint.Lib.N27_5PastSecants

#print axioms IGBlueprint.Lib.N27_5PastSecants.past_ne_exterior
#print axioms IGBlueprint.Lib.N27_5PastSecants.exists_past_secant_lift
#print axioms IGBlueprint.Lib.N27_5PastSecants.past_lift_matches_secants
