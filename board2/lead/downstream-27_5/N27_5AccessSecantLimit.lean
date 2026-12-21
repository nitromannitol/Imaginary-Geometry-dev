import IGBlueprint.Lib.N27_5PastSecants

/-! Boundary limits of the actual past/exterior secant lift at a genuine
reciprocal access. Only an interior limit of the physical log inverse
is used; no unspecified function value on the trace is assigned. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5AccessSecantLimit
open N27_5LogExterior N27_5PastSecants N29_1 N5_3LiftBase N5_3LiftDivide N4_2

/-- The boundary argument lemma uses the nonzero limit of the complex
function, with no requirement on its arbitrary values outside the open
convex domain. -/
theorem exists_arg_limit_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : Convex ℝ D) {f : E→ℂ} (hf : ContinuousOn f D)
    {a : E→ℝ} (ha : ContinuousOn a D) (harg : ∀ z∈D,ArgOf (a z) (f z))
    {p : E} (hp : p∈closure D) {v : ℂ} (hv : v≠0)
    (ht : Tendsto f (𝓝[D] p) (𝓝 v)) :
    ∃ A : ℝ,ArgOf A v ∧ Tendsto a (𝓝[D] p) (𝓝 A) := by
  have hq : Tendsto (fun z=>f z/v) (𝓝[D] p) (𝓝 1) := by
    have h := ht.div_const v
    rwa [div_self hv] at h
  have hr : ∀ᶠ z in 𝓝[D] p,0<(f z/v).re :=
    ((Complex.continuous_re.tendsto (1:ℂ)).comp hq).eventually (Ioi_mem_nhds (by simp))
  obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hr)
  let U := D∩ball p ε
  have hU : Convex ℝ U := hD.inter (convex_ball _ _)
  have hpos (z : E) (hz : z∈U) : 0<(f z/v).re := hδ hz.2 hz.1
  obtain ⟨x,hx,hxp⟩ := Metric.mem_closure_iff.1 hp ε hε
  have hxU : x∈U := ⟨hx,Metric.mem_ball.2 (by rwa [dist_comm])⟩
  let b (z : E) := Complex.arg (f z/v)
  have hb : ContinuousOn b U := Complex.continuousOn_arg.comp
    ((hf.mono inter_subset_left).div_const _) (fun z hz=>Or.inl (hpos z hz))
  have hb' (z : E) (hz : z∈U) : ArgOf (b z) (f z/v) :=
    argOf_arg (div_ne_zero (harg z hz.1).1 hv)
  have hconst (z : E) (hz : z∈U) : ArgOf (a z-b z) v := by
    have h := argOf_quotient (harg z hz.1) (hb' z hz)
    have he : f z/(f z/v)=v := by field_simp [(harg z hz.1).1,hv]
    rwa [he] at h
  let A := a x-b x
  have he := arg_lifts_eqOn hU.isPreconnected ((ha.mono inter_subset_left).sub hb)
    (continuousOn_const (c:=A)) hconst (fun z hz=>hconst x hxU) hxU rfl
  have hbt := (Complex.continuousAt_arg (show (1:ℂ)∈slitPlane from Or.inl (by norm_num))).tendsto.comp hq
  rw [Complex.arg_one] at hbt
  have hev : a=ᶠ[𝓝[D] p] fun z=>b z+A := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Metric.ball_mem_nhds p hε)] with z hz hzb
    have h := he (show z∈U from ⟨hz,hzb⟩)
    change a z-b z=A at h
    linarith
  refine ⟨A,hconst x hxU,?_⟩
  exact (by simpa using hbt.add_const A : Tendsto (fun z=>b z+A) (𝓝[D] p) (𝓝 A)).congr' hev.symm

theorem right_boundary_mem_closure {w : ℂ} (hw : w.re=0) : w∈closure RightHalf := by
  apply Metric.mem_closure_iff.2
  intro ε hε
  refine ⟨w+(ε/2:ℝ),?_,?_⟩
  · change 0<(w+(ε/2:ℝ)).re
    rw [Complex.add_re,Complex.ofReal_re,hw,zero_add]
    exact half_pos hε
  · rw [dist_eq_norm,show w-(w+(ε/2:ℝ))= -((ε/2:ℝ):ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
    exact half_lt_self hε

/-- At the genuine driver access the actual log exterior converges to
the frozen marked tip logarithm, with its absolute driver winding. -/
theorem Psi_tendsto_tip {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {v : ℂ} (hv : v≠0)
    (hInv : e.inv s (pt (cis (-e.U s)))=pt v)
    (hInvC : ContinuousWithinAt (e.inv s) (closure disc) (pt (cis (-e.U s)))) :
    Tendsto (Psi e s) (𝓝[RightHalf] ((e.U s:ℂ)*Complex.I)) (𝓝 (e.tipLog s)) := by
  let w₀ := (e.U s:ℂ)*Complex.I
  let ξ := cis (-e.U s)
  have hξ : ‖ξ‖=1 := Complex.norm_exp_ofReal_mul_I _
  have hξcl : ξ∈closure D := by
    change ξ∈closure (ball (0:ℂ) 1)
    rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,hξ]
  haveI : NeBot (𝓝[D] ξ) := mem_closure_iff_nhdsWithin_neBot.1 hξcl
  obtain ⟨B,hB,_⟩ := tendsto_logAt_diskB hf (N21_3.zero_mem_trace e s) hξ hv hInv hInvC
  have hVal : Complex.exp (-w₀)=ξ := by unfold w₀ ξ cis;congr 1;push_cast;ring
  have hft : Tendsto (fun w : ℂ=>Complex.exp (-w)) (𝓝[RightHalf] w₀) (𝓝[D] ξ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · rw [←hVal]
      exact (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact self_mem_nhdsWithin.mono (fun w hw=>(exp_neg_mem hw).1)
  have h := ((tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)).add (hB.comp hft))
  change Tendsto (Psi e s) (𝓝[RightHalf] w₀) (𝓝 ((s:ℂ)+w₀+B)) at h
  rw [tipLog_eq,hB.limUnder_eq]
  convert h using 1
  unfold w₀
  ring

/-- The whole exterior secant to the tip has the actual carried real
limit from a future live germ. A selected boundary approach cannot
change the integer of the earlier secant. -/
theorem past_secant_boundary {e : PlaneRay} {s u : ℝ} {ell : ℝ→ℂ}
    {I : Set ℝ} {b : ℝ→ℝ→ℝ} (hu : u<s) (hI : Iic s⊆I) (hIn : I∈𝓝 s)
    (hb : liftedSecants I ell b) (hne : ell s≠ell u)
    (hbn : ∀ t∈I,∀ᶠ v in atBot,b v t=Complex.arg (ell t-ell v))
    {A : ℝ→ℂ→ℝ} (hc : ContinuousOn (Function.uncurry A) (Iic s×ˢ RightHalf))
    (hA : ∀ u≤s,∀ w∈RightHalf,ArgOf (A u w) (Psi e s w-ell u))
    (hn : ∀ w∈RightHalf,∀ᶠ v in atBot,A v w=Complex.arg (Psi e s w-ell v))
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w₀ : ℂ} (hw₀ : w₀∈closure RightHalf)
    (hΨ : Tendsto (Psi e s) (𝓝[RightHalf] w₀) (𝓝 (ell s)))
    (w : ℝ→ℂ) (hw : Tendsto w (𝓝[>] s) (𝓝[RightHalf] w₀))
    (hfuture : ∀ᶠ t in 𝓝[>] s,ell t=Psi e s (w t)) :
    Tendsto (A u) (𝓝[RightHalf] w₀) (𝓝 (b u s)) := by
  have hΨc : ContinuousOn (fun w=>Psi e s w-ell u) RightHalf :=
    (differentiableOn_Psi hf).continuousOn.sub_const _
  have hAc : ContinuousOn (A u) RightHalf :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw=>⟨hu.le,hw⟩)
  obtain ⟨B,hBarg,hB⟩ := exists_arg_limit_of_tendsto convex_rightHalf hΨc hAc (hA u hu.le)
    hw₀ (sub_ne_zero.2 hne) (hΨ.sub_const _)
  have hmaps : MapsTo (fun t=>(u,t)) (I∩Ioi u) (secantDomain I) :=
    fun t ht=>⟨hI hu.le,ht.1,ht.2⟩
  have hbc := hb.1.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
  have hnb : I∩Ioi u∈𝓝 s := inter_mem hIn (Ioi_mem_nhds hu)
  have hbt : Tendsto (b u) (𝓝[>] s) (𝓝 (b u s)) :=
    (hbc.continuousAt hnb).tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun t=>A u (w t))=ᶠ[𝓝[>] s] b u := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi s) (a:=s),nhdsWithin_le_nhds hIn,
      hw.eventually self_mem_nhdsWithin,hfuture] with t ht htI htw he
    exact past_lift_matches_secants ht hI htI hb (hbn t htI) htw he hc hA (hn (w t) htw) u hu.le
  have he := tendsto_nhds_unique (hB.comp hw) (hbt.congr' heq.symm)
  exact he ▸ hB

end IGBlueprint.Lib.N27_5AccessSecantLimit

#print axioms IGBlueprint.Lib.N27_5AccessSecantLimit.exists_arg_limit_of_tendsto
#print axioms IGBlueprint.Lib.N27_5AccessSecantLimit.Psi_tendsto_tip
#print axioms IGBlueprint.Lib.N27_5AccessSecantLimit.past_secant_boundary
