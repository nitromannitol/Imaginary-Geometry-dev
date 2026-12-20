import IGBlueprint.Lib.N5_3LiftBase

/-! Divided differences transport the forward-secant arguments. A continuous lift on a convex
domain extends at a boundary point where the underlying complex function has a nonzero limit.
Consequently divided-difference lifts extend to distinct boundary pairs with distinct images. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N5_3LiftDivide

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftBase

/-- Argument lifts respect division. -/
theorem argOf_quotient {a b : ℝ} {u v : ℂ} (ha : ArgOf a u) (hb : ArgOf b v) :
    ArgOf (a - b) (u / v) := by
  refine ⟨div_ne_zero ha.1 hb.1, ?_⟩
  have h : u / v = ((‖u‖ / ‖v‖ : ℝ) : ℂ) * exp (((a - b : ℝ) : ℂ) * I) := by
    rw [ofReal_sub, sub_mul, exp_sub, ofReal_div]
    conv_lhs => rw [ha.2, hb.2]
    rw [IGBlueprint.cis, IGBlueprint.cis, mul_div_mul_comm]
  rw [norm_div, IGBlueprint.cis]
  exact h

/-- A lift near a boundary point of a convex domain has a finite limit whenever the lifted
complex function has a nonzero continuous boundary value. -/
theorem exists_boundary_arg_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : Convex ℝ D) {f : E → ℂ} (hf : ContinuousOn f D)
    {a : E → ℝ} (ha : ContinuousOn a D) (harg : ∀ z ∈ D, ArgOf (a z) (f z))
    {p : E} (hp : p ∈ closure D) (hfp : ContinuousWithinAt f (closure D) p) (hne : f p ≠ 0) :
    ∃ A : ℝ, ArgOf A (f p) ∧ Tendsto a (𝓝[D] p) (𝓝 A) := by
  have hq : Tendsto (fun z => f z / f p) (𝓝[D] p) (𝓝 1) := by
    have h := (hfp.mono subset_closure).tendsto.div_const (f p)
    rwa [div_self hne] at h
  have hr : ∀ᶠ z in 𝓝[D] p, 0 < (f z / f p).re :=
    ((Complex.continuous_re.tendsto (1 : ℂ)).comp hq).eventually (Ioi_mem_nhds (by simp))
  obtain ⟨ε, hε, hδ⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hr)
  let U := D ∩ ball p ε
  have hU : Convex ℝ U := hD.inter (convex_ball _ _)
  have hpos (z : E) (hz : z ∈ U) : 0 < (f z / f p).re := hδ hz.2 hz.1
  obtain ⟨x, hx, hxp⟩ := Metric.mem_closure_iff.1 hp ε hε
  have hxU : x ∈ U := ⟨hx, Metric.mem_ball.2 (by rwa [dist_comm])⟩
  let b := fun z => arg (f z / f p)
  have hb : ContinuousOn b U := continuousOn_arg.comp
    ((hf.mono inter_subset_left).div_const _) fun z hz => mem_slitPlane_iff.2 (Or.inl (hpos z hz))
  have hb' (z : E) (hz : z ∈ U) : ArgOf (b z) (f z / f p) :=
    argOf_arg (div_ne_zero (harg z hz.1).1 hne)
  have hconst (z : E) (hz : z ∈ U) : ArgOf (a z - b z) (f p) := by
    have h := argOf_quotient (harg z hz.1) (hb' z hz)
    have e : f z / (f z / f p) = f p := by field_simp [(harg z hz.1).1, hne]
    rwa [e] at h
  let A := a x - b x
  have he := arg_lifts_eqOn hU.isPreconnected ((ha.mono inter_subset_left).sub hb)
    (continuousOn_const (c := A)) hconst (fun z hz => hconst x hxU) hxU rfl
  have hbev : Tendsto b (𝓝[D] p) (𝓝 0) := by
    have h := (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (show (0 : ℝ) < (1 : ℂ).re by simp)))).tendsto.comp hq
    rw [arg_one] at h
    exact h.congr (fun z => rfl)
  have hev : a =ᶠ[𝓝[D] p] fun z => b z + A := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds p hε)] with z hz hzb
    have h := he (show z ∈ U from ⟨hz, hzb⟩)
    change a z - b z = A at h
    linarith
  refine ⟨A, hconst x hxU, ?_⟩
  exact (by simpa using hbev.add_const A : Tendsto (fun z => b z + A) (𝓝[D] p) (𝓝 A)).congr' hev.symm

/-- A conformal chart on a convex domain has a continuous argument of its divided difference,
normalized on the diagonal by its derivative lift. -/
theorem exists_dd_lift {D : Set ℂ} (hD : Convex ℝ D) (ho : IsOpen D) {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hi : InjOn f D) (hn : ∀ z ∈ D, deriv f z ≠ 0)
    {a : ℂ → ℝ} (ha : Lift D f a) :
    ∃ b : ℂ × ℂ → ℝ, ContinuousOn b (D ×ˢ D) ∧
      (∀ p ∈ D ×ˢ D, ArgOf (b p) (dd f p.1 p.2)) ∧ ∀ z ∈ D, b (z,z) = a z := by
  have hdd : ∀ p ∈ D ×ˢ D, dd f p.1 p.2 ≠ 0 := by
    intro p hp
    by_cases h : p.1 = p.2
    · simpa only [dd, h, if_true] using hn p.2 hp.2
    · rw [dd, if_neg h]
      exact div_ne_zero (sub_ne_zero.2 fun he => h (hi hp.1 hp.2 he)) (sub_ne_zero.2 h)
  have h0 : ArgOf (a z₀) (dd f z₀ z₀) := by simpa [dd] using ha.2 z₀ hz₀
  obtain ⟨b, hb, hb₀, hb'⟩ := exists_arg_lift_convex (hD.prod hD) (continuousOn_dd ho hf)
    hdd (show (z₀,z₀) ∈ D ×ˢ D from ⟨hz₀,hz₀⟩) h0
  refine ⟨b, hb, hb', ?_⟩
  have hc : ContinuousOn (fun z => b (z,z)) D := hb.comp
    (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hz,hz⟩
  exact arg_lifts_eqOn hD.isPreconnected hc ha.1
    (fun z hz => by simpa [dd] using hb' (z,z) ⟨hz,hz⟩) ha.2 hz₀ hb₀

/-- The divided-difference argument lift extends to every distinct pair of closure points
having distinct images. -/
theorem dd_boundary_limit {D : Set ℂ} (hD : Convex ℝ D) (ho : IsOpen D)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hfc : ContinuousOn f (closure D))
    {b : ℂ × ℂ → ℝ} (hb : ContinuousOn b (D ×ˢ D))
    (hb' : ∀ p ∈ D ×ˢ D, ArgOf (b p) (dd f p.1 p.2))
    {x y : ℂ} (hx : x ∈ closure D) (hy : y ∈ closure D) (hne : x ≠ y) (hfn : f x ≠ f y) :
    ∃ B : ℝ, ArgOf B ((f x - f y) / (x - y)) ∧ Tendsto b (𝓝[D ×ˢ D] (x,y)) (𝓝 B) := by
  have hp : (x,y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  have hdd : ContinuousWithinAt (fun p : ℂ × ℂ => dd f p.1 p.2) (closure (D ×ˢ D)) (x,y) := by
    rw [closure_prod_eq]
    have h1 : ContinuousWithinAt (fun p : ℂ × ℂ => f p.1) (closure D ×ˢ closure D) (x,y) :=
      (hfc x hx).comp continuous_fst.continuousWithinAt fun p hp => hp.1
    have h2 : ContinuousWithinAt (fun p : ℂ × ℂ => f p.2) (closure D ×ˢ closure D) (x,y) :=
      (hfc y hy).comp continuous_snd.continuousWithinAt fun p hp => hp.2
    have hq := (h1.sub h2).div (continuous_fst.sub continuous_snd).continuousWithinAt (sub_ne_zero.2 hne)
    refine hq.congr_of_eventuallyEq ?_ (if_neg hne)
    filter_upwards [nhdsWithin_le_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)] with p hp
    exact if_neg hp
  have h0 : dd f x y ≠ 0 := by rw [dd, if_neg hne]; exact div_ne_zero (sub_ne_zero.2 hfn) (sub_ne_zero.2 hne)
  obtain ⟨B, hB, hlim⟩ := exists_boundary_arg_limit (hD.prod hD) (continuousOn_dd ho hf) hb hb' hp hdd h0
  exact ⟨B, by simpa only [dd, if_neg hne] using hB, hlim⟩

/-- Two lifts of the same nonvanishing function agree if their limits at one point of the
closure agree. -/
theorem arg_lifts_eq_of_boundary_limit {E : Type*} [TopologicalSpace E] {D : Set E}
    (hD : IsPreconnected D) {f : E → ℂ} {a b : E → ℝ} (ha : ContinuousOn a D)
    (hb : ContinuousOn b D) (ha' : ∀ z ∈ D, ArgOf (a z) (f z))
    (hb' : ∀ z ∈ D, ArgOf (b z) (f z)) {p : E} (hp : p ∈ closure D) {A : ℝ}
    (haL : Tendsto a (𝓝[D] p) (𝓝 A)) (hbL : Tendsto b (𝓝[D] p) (𝓝 A)) : EqOn a b D := by
  haveI : (𝓝[D] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  obtain ⟨x, hx⟩ := (closure_nonempty_iff.1 ⟨p,hp⟩)
  have hturn (z : E) (hz : z ∈ D) : ArgOf (a z - b z) (1 : ℂ) := by
    have h := argOf_quotient (ha' z hz) (hb' z hz)
    rwa [div_self (ha' z hz).1] at h
  have he := arg_lifts_eqOn hD (ha.sub hb) (continuousOn_const (c := a x - b x)) hturn
    (fun z hz => hturn x hx) hx rfl
  have hc : Tendsto (fun z => a z - b z) (𝓝[D] p) (𝓝 (a x - b x)) :=
    tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (Filter.mem_of_superset self_mem_nhdsWithin he))
  have h := tendsto_nhds_unique hc (haL.sub hbL)
  intro z hz
  exact sub_eq_zero.1 ((he hz).trans (by simpa using h))

end IGBlueprint.Lib.N5_3LiftDivide
