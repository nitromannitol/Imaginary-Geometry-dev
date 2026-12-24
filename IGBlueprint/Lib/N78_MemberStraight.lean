import IGBlueprint.Lib.N78_MemberRay
import IGBlueprint.Lib.N24_5RayCore
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N5_2

/-!
The straight ray `η s = 4 e^s`, with zero driving and force `π`. It is generated in the sense
of the plane rays, and it is the only generated ray whose path is its own path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N78Ray
open IGBlueprint

def pos (s : ℝ) : ℝ := 4 * Real.exp s
def ray : PlaneRay := ⟨fun _ => 0, fun _ => π, fun s => (pos s : ℂ)⟩
def seg (s : ℝ) : Set ℂ := Complex.ofReal '' Icc 0 (pos s)

open Classical in
/-- The exterior map of the segment. -/
def hm (s : ℝ) : SphereMap := fun x =>
  if ∃ u ∈ closedBall (0:ℂ) 1, u ≠ 0 ∧ x = pt u then
    pt ((Real.exp s : ℂ) * (1 + value x)^2 / value x)
  else pole

theorem pos_pos (s : ℝ) : 0 < pos s := mul_pos (by norm_num) (Real.exp_pos s)

theorem pt_inj {a b : ℂ} : pt a = pt b ↔ a = b := OnePoint.coe_eq_coe

theorem pt_ne_pole (a : ℂ) : pt a ≠ pole := OnePoint.coe_ne_infty a

theorem hm_of {s : ℝ} {u : ℂ} (hu : u ∈ closedBall (0:ℂ) 1) (h0 : u ≠ 0) :
    hm s (pt u) = pt ((Real.exp s : ℂ) * (1+u)^2 / u) := ite_eq_left ⟨u, hu, h0, rfl⟩

theorem hm_zero (s : ℝ) : hm s (pt 0) = pole :=
  ite_eq_right fun ⟨_, _, h0, h⟩ => h0 (pt_inj.1 h).symm

theorem closure_disc : closure disc = pt '' closedBall (0:ℂ) 1 := by
  have hcl : closure D = closedBall (0:ℂ) 1 := closure_ball _ one_ne_zero
  refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) ?_) ?_
  · exact ((isCompact_closedBall (0:ℂ) 1).image OnePoint.continuous_coe).isClosed
  · rw [← hcl]; exact image_closure_subset_closure_image OnePoint.continuous_coe

theorem hm_out (s : ℝ) {x : Sph} (hx : x ∉ closure disc) : hm s x = pole :=
  ite_eq_right fun ⟨u, hu, _, h⟩ => hx (by rw [closure_disc, h]; exact mem_image_of_mem _ hu)

theorem hm_kb {s : ℝ} {u : ℂ} (hu : u ∈ D) (h0 : u ≠ 0) :
    hm s (pt u) = pt ((Real.exp s : ℂ) / kb u) := by
  have h1 := one_add_ne hu
  rw [hm_of (ball_subset_closedBall hu) h0]
  congr 1
  unfold kb; field_simp

theorem kb_ne {u : ℂ} (hu : u ∈ D) (h0 : u ≠ 0) : kb u ≠ 0 :=
  div_ne_zero h0 (pow_ne_zero 2 (one_add_ne hu))

theorem hm_small (s : ℝ) {v : ℂ} (hv : v ∈ D) :
    hm s (pt v) = invert (pt ((Real.exp (-s) : ℂ) * kb v)) := by
  rcases eq_or_ne v 0 with rfl | h0
  · rw [hm_zero]; simp [invert, kb, pt]
  · have hk := kb_ne hv h0
    have he : (Real.exp (-s) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    rw [hm_kb hv h0]
    change _ = (if (Real.exp (-s) : ℂ) * kb v = 0 then pole else pt ((Real.exp (-s) : ℂ) * kb v)⁻¹)
    rw [ite_eq_right (mul_ne_zero he hk), mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg,
      div_eq_mul_inv]

theorem continuousOn_hm (s : ℝ) : ContinuousOn (hm s) (closure disc) := by
  rw [closure_disc]
  rintro _ ⟨u, hu, rfl⟩
  change ContinuousWithinAt (hm s) (pt '' closedBall (0:ℂ) 1) (pt u)
  unfold ContinuousWithinAt pt
  rw [OnePoint.nhdsWithin_coe_image, tendsto_map'_iff]
  change Tendsto (fun v => hm s (pt v)) (𝓝[closedBall (0:ℂ) 1] u) (𝓝 (hm s (pt u)))
  rcases eq_or_ne u 0 with rfl | h0
  · have h : ContinuousAt (fun v => invert (pt ((Real.exp (-s) : ℂ) * kb v))) 0 := by
      refine Lib.SphereTopology.continuous_invert.continuousAt.comp
        (OnePoint.continuous_coe.continuousAt.comp ?_)
      exact continuousAt_const.mul (continuousAt_id.div (by fun_prop) (by norm_num))
    have e : (fun v => invert (pt ((Real.exp (-s) : ℂ) * kb v))) =ᶠ[𝓝 0] fun v => hm s (pt v) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0:ℂ)) one_pos)] with v hv
      exact (hm_small s hv).symm
    exact ((h.congr e).tendsto).mono_left nhdsWithin_le_nhds
  · have h : ContinuousAt (fun v => pt ((Real.exp s : ℂ) * (1+v)^2 / v)) u :=
      OnePoint.continuous_coe.continuousAt.comp
        (ContinuousAt.div (by fun_prop) continuousAt_id h0)
    rw [hm_of hu h0]
    refine (h.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with v hv hv0
    exact (hm_of hv hv0).symm

theorem seg_zero (s : ℝ) : (0:ℂ) ∈ seg s := ⟨0, ⟨le_rfl, (pos_pos s).le⟩, by simp⟩

theorem kb_of_seg {s x : ℝ} {u : ℂ} (hu : u ∈ D) (hx : x ∈ Icc 0 (pos s))
    (h : (x:ℂ) = (Real.exp s : ℂ) / kb u) (h0 : u ≠ 0) : False := by
  have hk := kb_ne hu h0
  have he : (Real.exp s : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hx0 : x ≠ 0 := fun hx0 => by
    rw [hx0, Complex.ofReal_zero] at h
    exact div_ne_zero he hk h.symm
  have hxp : 0 < x := lt_of_le_of_ne hx.1 hx0.symm
  have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx0
  have h1 : kb u = ((Real.exp s / x : ℝ) : ℂ) := by
    rw [eq_div_iff hk] at h
    rw [Complex.ofReal_div, eq_div_iff hxc]
    linear_combination h
  have h2 := slit_kb hu
  rw [h1, Complex.mem_slitPlane_iff] at h2
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_mul, add_zero, ne_eq, not_true_eq_false, or_false] at h2
  have h3 : 1/4 ≤ Real.exp s / x := by
    rw [le_div_iff₀ hxp]
    have := hx.2
    unfold pos at this
    linarith
  linarith

theorem image_hm (s : ℝ) : hm s '' disc = (pt '' seg s)ᶜ := by
  have he : (Real.exp s : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, h⟩
    change pt (x:ℂ) = hm s (pt u) at h
    rcases eq_or_ne u 0 with rfl | h0
    · rw [hm_zero] at h; exact pt_ne_pole _ h
    · rw [hm_kb hu h0, pt_inj] at h
      exact kb_of_seg hu hx h h0
  · induction y using OnePoint.rec with
    | infty => exact ⟨pt 0, mem_image_of_mem _ (mem_ball_self one_pos), hm_zero s⟩
    | coe w =>
      have hw : w ∉ seg s := fun h => hy (mem_image_of_mem _ h)
      have hw0 : w ≠ 0 := fun h => hw (h ▸ seg_zero s)
      set v := (Real.exp s : ℂ) / w with hv
      have hv0 : v ≠ 0 := div_ne_zero he hw0
      have hslit : 1 - 4*v ∈ Complex.slitPlane := by
        by_contra h
        rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
        obtain ⟨hre, him⟩ := h
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
          Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
          sub_zero, add_zero, zero_sub, neg_eq_zero] at hre him
        have hvi : v.im = 0 := by linarith
        have hvr : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [hvi])
        have hvp : 0 < v.re := by linarith
        apply hw
        refine ⟨Real.exp s / v.re, ⟨by positivity, ?_⟩, ?_⟩
        · rw [div_le_iff₀ hvp]
          unfold pos; nlinarith [Real.exp_pos s]
        · rw [Complex.ofReal_div, ← hvr, hv]; field_simp
      have hu := kinv_mem hslit
      have hk := kb_kinv hslit
      have h0 : kinv v ≠ 0 := fun h => by
        rw [h] at hk; exact hv0 (by rw [← hk]; simp [kb])
      refine ⟨pt (kinv v), mem_image_of_mem _ hu, ?_⟩
      rw [hm_kb hu h0, hk]
      change pt _ = pt w
      rw [hv, div_div_cancel₀ he]

theorem injOn_hm (s : ℝ) : InjOn (hm s) disc := by
  have he : (Real.exp s : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
  change hm s (pt u) = hm s (pt v) at h
  change pt u = pt v
  rcases eq_or_ne u 0 with rfl | u0
  · rcases eq_or_ne v 0 with rfl | v0
    · rfl
    · rw [hm_zero, hm_kb hv v0] at h; exact (pt_ne_pole _ h.symm).elim
  · rcases eq_or_ne v 0 with rfl | v0
    · rw [hm_zero, hm_kb hu u0] at h; exact (pt_ne_pole _ h).elim
    · rw [hm_kb hu u0, hm_kb hv v0, pt_inj] at h
      have h1 : kb u = kb v := by
        have := congrArg (fun z => (Real.exp s : ℂ) / z) h
        simpa only [div_div_cancel₀ he] using this
      rw [← kinv_kb hu, h1, kinv_kb hv]

theorem isCompact_seg (s : ℝ) : IsCompact (seg s) := isCompact_Icc.image Complex.continuous_ofReal

theorem comp_seg (s : ℝ) : unboundedComp (seg s) = (pt '' seg s)ᶜ := by
  have hpc : IsPreconnected (hm s '' disc) :=
    ((convex_ball (0:ℂ) 1).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).image _
      ((continuousOn_hm s).mono subset_closure)
  rw [image_hm] at hpc
  have hp : pole ∈ (pt '' seg s)ᶜ := fun ⟨_, _, h⟩ => pt_ne_pole _ h
  exact Subset.antisymm (connectedComponentIn_subset _ _)
    (hpc.subset_connectedComponentIn hp subset_rfl)

theorem recip_hm (s : ℝ) : deriv (localCoord (invert ∘ hm s)) 0 = (Real.exp (-s) : ℂ) := by
  have e : localCoord (invert ∘ hm s) =ᶠ[𝓝 0] fun v => (Real.exp (-s) : ℂ) * kb v := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0:ℂ)) one_pos)] with v hv
    change value (invert (hm s (pt v))) = _
    rw [hm_small s hv, Lib.SphereTopology.invert_invert]
    rfl
  have hk : HasDerivAt kb 1 0 := by
    have h := (hasDerivAt_id (0:ℂ)).div (((hasDerivAt_id (0:ℂ)).const_add 1).pow 2) (by norm_num)
    refine h.congr_deriv ?_
    simp
  rw [e.deriv_eq, (hk.const_mul (Real.exp (-s) : ℂ)).deriv, mul_one]

theorem reciprocal_hm (s : ℝ) : reciprocalDisk (seg s) s (hm s) := by
  have hdisc : IsRegion disc :=
    ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball,
      ⟨⟨pt 0, mem_image_of_mem _ (mem_ball_self one_pos)⟩,
        (convex_ball (0:ℂ) 1).isPreconnected.image _ OnePoint.continuous_coe.continuousOn⟩⟩
  have himg : IsRegion (unboundedComp (seg s)) := by
    refine ⟨?_, ?_⟩
    · rw [comp_seg]
      exact ((isCompact_seg s).image OnePoint.continuous_coe).isClosed.isOpen_compl
    · rw [comp_seg, ← image_hm]
      exact hdisc.2.image _ ((continuousOn_hm s).mono subset_closure)
  refine ⟨⟨⟨hdisc, himg, ?_, (continuousOn_hm s).mono subset_closure, ?_⟩,
    continuousOn_hm s⟩, hm_zero s, recip_hm s⟩
  · rw [comp_seg, ← image_hm]; exact (injOn_hm s).bijOn_image
  · intro z hz hne
    have hzD : z ∈ D := by
      obtain ⟨u, hu, h⟩ := hz; rwa [← pt_inj.1 h]
    have h0 : z ≠ 0 := fun h => hne (by rw [h]; exact hm_zero s)
    have e : localCoord (hm s) =ᶠ[𝓝 z] fun v => (Real.exp s : ℂ) * (1+v)^2 / v := by
      filter_upwards [isOpen_ball.mem_nhds hzD, isOpen_ne.mem_nhds h0] with v hv hv0
      change value (hm s (pt v)) = _
      rw [hm_of (ball_subset_closedBall hv) hv0]; rfl
    exact (DifferentiableAt.div (by fun_prop) differentiableAt_id h0).congr_of_eventuallyEq e

theorem trace_ray (s : ℝ) : ray.trace s = seg s := by
  refine Subset.antisymm (insert_subset (seg_zero s) ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨pos t, ⟨(pos_pos t).le, ?_⟩, rfl⟩
    unfold pos
    have := Real.exp_le_exp.2 (show t ≤ s from ht)
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_lt_of_le hx.1 with h | h
    · exact Or.inl (by rw [← h]; simp)
    · refine Or.inr ⟨Real.log (x/4), ?_, ?_⟩
      · have h4 : x/4 ≤ Real.exp s := by
          have := hx.2; unfold pos at this; linarith
        have := Real.log_le_log (by positivity) h4
        rwa [Real.log_exp] at this
      · change ((pos _ : ℝ) : ℂ) = _
        rw [pos, Real.exp_log (by positivity)]
        push_cast; ring

theorem inv_ray (s : ℝ) : ray.inv s = hm s := by
  unfold PlaneRay.inv
  rw [trace_ray]
  exact N74_1Scale.exteriorInverse_eq (seg_zero s) (reciprocal_hm s) fun x hx => hm_out s hx

/-! ### Generation -/

theorem w_ray (s : ℝ) : ray.w s = 0 := by
  have h : cis (0:ℝ) = 1 := by simp [cis]
  change -(cis (0:ℝ)).arg = 0
  rw [h, Complex.arg_one, neg_zero]

theorem inward_W (s : ℝ) : (ray.inward s).W = fun _ => 0 := by
  funext t
  change ray.w s - ((0:ℝ) - 0) = 0
  rw [w_ray]; ring

theorem tip_inward (s : ℝ) (t : ℝ≥0) : (ray.inward s).tip t = (tp (Real.exp (-t)) : ℂ) := by
  change radialTip (ray.inward s).W t = _
  rw [inward_W]
  have := tip_eq (t := (t:ℝ)) t.2
  rwa [Real.toNNReal_coe] at this

theorem atTip_ray (s : ℝ) : ray.atTip s := by
  refine ⟨?_, ?_⟩
  · rw [trace_ray, inv_ray]; exact reciprocal_hm s
  · have h : cpt 0 = pt 1 := by simp [cpt, cis]
    rw [inv_ray, w_ray, h, hm_of (by simp) one_ne_zero]
    change pt _ = pt ((pos s : ℝ) : ℂ)
    congr 1
    unfold pos; push_cast; ring

theorem hm_step (s : ℝ) (t : ℝ≥0) :
    EqOn (fun z => hm (s+t) (pt z)) (fun z => hm s (pt (fm (Real.exp (-t)) z)))
      (closedBall 0 1) := by
  have h0 := (ea (t := (t:ℝ)) t.2).1
  have h1 := (ea (t := (t:ℝ)) t.2).2
  have hcl : closure D = closedBall (0:ℂ) 1 := closure_ball _ one_ne_zero
  have hf := continuousOn_fm h0 h1
  have hmaps : MapsTo (fm (Real.exp (-t))) (closedBall 0 1) (closedBall (0:ℂ) 1) := by
    intro z hz
    have h := (hf.mono hcl.subset).image_closure
    rw [hcl] at h
    have h2 : fm (Real.exp (-t)) '' D ⊆ D := by
      rintro _ ⟨w, hw, rfl⟩; exact fm_mem h0 h1 hw
    have h3 := closure_mono h2 (h (mem_image_of_mem _ hz))
    rwa [hcl] at h3
  have hpt : ∀ r : ℝ, ContinuousOn (fun z => hm r (pt z)) (closedBall 0 1) := fun r =>
    (continuousOn_hm r).comp OnePoint.continuous_coe.continuousOn
      fun z hz => by rw [closure_disc]; exact mem_image_of_mem _ hz
  have hD : EqOn (fun z => hm (s+t) (pt z)) (fun z => hm s (pt (fm (Real.exp (-t)) z))) D := by
    intro z hz
    change hm (s+t) (pt z) = hm s (pt (fm (Real.exp (-t)) z))
    rcases eq_or_ne z 0 with rfl | z0
    · rw [fm_zero h0 h1, hm_zero, hm_zero]
    have hw := fm_mem h0 h1 hz
    have hk := kb_fm h0 h1 hz
    have w0 : fm (Real.exp (-t)) z ≠ 0 := fun h => by
      rw [h] at hk
      have : (Real.exp (-(t:ℝ)) : ℂ) * kb z = 0 := by rw [← hk]; simp [kb]
      exact mul_ne_zero (by exact_mod_cast h0.ne') (kb_ne hz z0) this
    rw [hm_kb hz z0, hm_kb hw w0, hk, pt_inj, Real.exp_add, Real.exp_neg]
    have := kb_ne hz z0
    have : (Real.exp t : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    push_cast; field_simp
  exact hD.of_subset_closure (hpt _)
    ((hpt s).comp hf hmaps) ball_subset_closedBall (hcl ▸ subset_rfl)

theorem step_ray (s : ℝ) (t : ℝ≥0) : ray.step s t := by
  have h0 := (ea (t := (t:ℝ)) t.2).1
  have h1 := (ea (t := (t:ℝ)) t.2).2
  refine ⟨?_, ?_, ?_⟩
  · rw [inward_W]; exact generated_zero t
  · have hD : (tp (Real.exp (-t)) : ℂ) ∈ closedBall (0:ℂ) 1 := by
      have hs : Real.sqrt (1 - Real.exp (-t)) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (tp_pos h0 h1).le, tp,
        div_le_one (by positivity)]
      linarith [Real.sqrt_nonneg (1 - Real.exp (-(t:ℝ)))]
    have ht0 : (tp (Real.exp (-t)) : ℂ) ≠ 0 := by exact_mod_cast (tp_pos h0 h1).ne'
    have hk := kb_tp h0 h1
    have e : (Real.exp s : ℂ) * (1 + (tp (Real.exp (-t)) : ℂ))^2 / (tp (Real.exp (-t)) : ℂ)
        = (Real.exp s : ℂ) / kb (tp (Real.exp (-t))) := by
      unfold kb; rw [div_div_eq_mul_div]
    rw [inv_ray, tip_inward, hm_of hD ht0]
    change pt _ = pt ((pos (s+t) : ℝ) : ℂ)
    rw [e, hk, pt_inj, pos, Real.exp_add, Real.exp_neg]
    have : (Real.exp t : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    push_cast; field_simp
  · intro z hz
    have hcl : closure D = closedBall (0:ℂ) 1 := closure_ball _ one_ne_zero
    have hinv : (ray.inward s).inv t z = fm (Real.exp (-t)) z := by
      change radialInv (ray.inward s).W t z = _
      rw [inward_W]
      have := (radial_eq (t := (t:ℝ)) t.2).2.2 hz
      rwa [Real.toNNReal_coe] at this
    rw [inv_ray, inv_ray, hinv]
    exact hm_step s t (hcl ▸ hz)

theorem tendsto_pos_atBot : Tendsto (fun s => (pos s : ℂ)) atBot (𝓝 0) := by
  have h := (Real.tendsto_exp_atBot.const_mul 4)
  rw [mul_zero] at h
  exact (Complex.continuous_ofReal.tendsto 0).comp h

theorem continuous_pos : Continuous pos := continuous_const.mul Real.continuous_exp

theorem generated_ray : ray.generated := by
  intro T
  refine ⟨tendsto_pos_atBot, continuousOn_const,
    (Complex.continuous_ofReal.comp continuous_pos).continuousOn, fun s _ => ?_⟩
  refine ⟨⟨Real.pi_pos.le, ?_⟩, atTip_ray s, ?_, fun t _ => step_ray s t⟩
  · unfold fullTurn; change π ≤ 2*π; linarith [Real.pi_pos]
  · have h : Continuous fun t : ℝ≥0 => (tp (Real.exp (-t)) : ℂ) := by
      refine Complex.continuous_ofReal.comp ?_
      unfold tp
      refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
      positivity
    exact h.continuousOn.congr fun t _ => tip_inward s t

theorem cobounded_ray : Tendsto ray.η atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h : Tendsto pos atTop atTop := Real.tendsto_exp_atTop.const_mul_atTop (by norm_num)
  refine h.congr fun s => ?_
  change pos s = ‖((pos s : ℝ) : ℂ)‖
  rw [Complex.norm_real, Real.norm_of_nonneg (pos_pos s).le]

/-! ### The path, and the generated rays with the same path -/

def gp (u : ℝ) : Sph := if u < 1 then pt ((4*u/(1-u) : ℝ) : ℂ) else pole

theorem pathFun_ray : EqOn (N24_5Ray.pathFun ray) gp unitInterval := by
  intro u hu
  unfold N24_5Ray.pathFun gp
  rcases eq_or_lt_of_le hu.1 with h | h
  · subst h; simp
  rw [ite_eq_right (not_le.2 h)]
  split_ifs with h1
  · change pt ((pos _ : ℝ) : ℂ) = _
    have h2 : 0 < u/(1-u) := div_pos h (by linarith)
    rw [pos, Real.exp_log h2, mul_div_assoc]
  · rfl

theorem continuousOn_gp : ContinuousOn gp unitInterval :=
  (N24_5Ray.continuous_pathFun generated_ray cobounded_ray).continuousOn.congr pathFun_ray.symm

theorem injOn_gp : InjOn gp unitInterval := by
  intro u hu v hv h
  unfold gp at h
  split_ifs at h with h1 h2 h2
  · rw [pt_inj, Complex.ofReal_inj] at h
    have a : (1:ℝ) - u ≠ 0 := by linarith
    have b : (1:ℝ) - v ≠ 0 := by linarith
    rw [div_eq_div_iff a b] at h
    linarith
  · exact (pt_ne_pole _ h).elim
  · exact (pt_ne_pole _ h.symm).elim
  · exact le_antisymm (hu.2.trans (not_lt.1 h2)) (hv.2.trans (not_lt.1 h1))

theorem path_ray : ray.path = Curve.ofFun gp := by
  change Curve.ofFun (N24_5Ray.pathFun ray) = _
  exact N5_2.ofFun_congr pathFun_ray

/-- A generated ray with this path has the same points at the same times. -/
theorem eta_of {e : PlaneRay} (he : e.generated)
    (hlim : Tendsto e.η atTop (Bornology.cobounded ℂ)) (hp : e.path = ray.path) :
    e.η = ray.η := by
  have hc := N24_5Ray.continuous_pathFun he hlim
  have htr : N24_5Ray.pathFun e '' unitInterval = gp '' unitInterval := by
    rw [← N5_2.trace_ofFun hc.continuousOn, ← N5_2.trace_ofFun continuousOn_gp, ← path_ray, ← hp]
    rfl
  have hreal : ∀ s, ∃ x : ℝ, 0 ≤ x ∧ e.η s = x := by
    intro s
    set u := Real.exp s / (1 + Real.exp s) with hu
    have hd : (0:ℝ) < 1 + Real.exp s := by positivity
    have u0 : 0 < u := div_pos (Real.exp_pos _) hd
    have u1 : u < 1 := by rw [hu, div_lt_one hd]; linarith
    have hlog : Real.log (u/(1-u)) = s := by
      have : u/(1-u) = Real.exp s := by
        have h1 : 1 - u = 1/(1+Real.exp s) := by rw [hu]; field_simp; ring
        rw [h1, hu]; field_simp
      rw [this, Real.log_exp]
    have h : N24_5Ray.pathFun e u = pt (e.η s) := by
      unfold N24_5Ray.pathFun
      rw [ite_eq_right (not_le.2 u0), ite_eq_left u1, hlog]
    have hm1 := mem_image_of_mem (N24_5Ray.pathFun e) (show u ∈ unitInterval from ⟨u0.le, u1.le⟩)
    rw [htr] at hm1
    obtain ⟨v, hv, hgv⟩ := hm1
    rw [h] at hgv
    unfold gp at hgv
    split_ifs at hgv with h1
    · exact ⟨4*v/(1-v), div_nonneg (by linarith [hv.1]) (by linarith), (pt_inj.1 hgv).symm⟩
    · exact (pt_ne_pole _ hgv.symm).elim
  have hηc : Continuous e.η := by
    rw [continuous_iff_continuousAt]
    exact fun s => (he (s+1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))
  set r : ℝ → ℝ := fun s => (e.η s).re with hr
  have hrc : Continuous r := Complex.continuous_re.comp hηc
  have hη : ∀ s, e.η s = (r s : ℂ) ∧ 0 ≤ r s := fun s => by
    obtain ⟨x, hx, h⟩ := hreal s
    have : r s = x := by simp [hr, h]
    exact ⟨by rw [this, h], this ▸ hx⟩
  have hr0 : Tendsto r atBot (𝓝 0) := (Complex.continuous_re.tendsto 0).comp (he 0).1
  have hat : ∀ s, e.atTip s := fun s => ((he s).2.2.2 s le_rfl).2.1
  have htrace : ∀ t M : ℝ, 0 ≤ M → (∀ s ≤ t, r s ≤ M) → (M = 0 ∨ ∃ s ≤ t, r s = M) →
      e.trace t = Complex.ofReal '' Icc 0 M := by
    intro t M hM hle hex
    refine Subset.antisymm (insert_subset ⟨0, ⟨le_rfl, hM⟩, by simp⟩ ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨r s, ⟨(hη s).2, hle s hs⟩, (hη s).1.symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with h | h
      · exact Or.inl (by rw [← h]; simp)
      rcases hex with h0 | ⟨s₁, hs₁, h1⟩
      · exact absurd (h.trans_le (h0 ▸ hx.2)) (lt_irrefl _)
      obtain ⟨s, hsx, hss⟩ := ((hr0.eventually (gt_mem_nhds h)).and
        (eventually_le_atBot s₁)).exists
      obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc hss hrc.continuousOn
        (show x ∈ Icc (r s) (r s₁) from ⟨hsx.le, h1 ▸ hx.2⟩)
      exact Or.inr ⟨y, hy.2.trans hs₁, by rw [(hη y).1, hyx]⟩
  have hmax : ∀ t : ℝ, ∃ M, 0 ≤ M ∧ (∀ s ≤ t, r s ≤ M) ∧ (M = 0 ∨ ∃ s ≤ t, r s = M) := by
    intro t
    by_cases h : ∀ s ≤ t, r s = 0
    · exact ⟨0, le_rfl, fun s hs => (h s hs).le, Or.inl rfl⟩
    push_neg at h
    obtain ⟨s₀, hs₀, h0⟩ := h
    have h0' : 0 < r s₀ := lt_of_le_of_ne (hη s₀).2 h0.symm
    obtain ⟨N, hN⟩ := eventually_atBot.1 (hr0.eventually (gt_mem_nhds h0'))
    have hs₀I : s₀ ∈ Icc (min N s₀) t := ⟨min_le_right _ _, hs₀⟩
    obtain ⟨s₁, hs₁, hm₁⟩ := isCompact_Icc.exists_isMaxOn ⟨s₀, hs₀I⟩ hrc.continuousOn
    refine ⟨r s₁, (hη s₁).2, fun s hs => ?_, Or.inr ⟨s₁, hs₁.2, rfl⟩⟩
    by_cases h2 : min N s₀ ≤ s
    · exact hm₁ ⟨h2, hs⟩
    · exact (hN s ((le_of_not_ge h2).trans (min_le_left _ _))).le.trans (hm₁ hs₀I)
  have hpos : ∀ t : ℝ, ∀ M, 0 ≤ M → (∀ s ≤ t, r s ≤ M) → (M = 0 ∨ ∃ s ≤ t, r s = M) →
      M = pos t := by
    intro t M hM hle hex
    have hM0 : M ≠ 0 := by
      intro h0
      have e1 := htrace t M hM hle hex
      have e2 := htrace (t-1) M hM (fun s hs => hle s (by linarith)) (Or.inl h0)
      have a1 := (hat t).1
      have a2 := (hat (t-1)).1
      rw [e1] at a1
      rw [e2] at a2
      have := N27_1.capacity_eq_of_reciprocalDisk a1 a2 ⟨0, ⟨le_rfl, hM⟩, by simp⟩
      linarith
    have hMp : 0 < M := lt_of_le_of_ne hM hM0.symm
    have e1 := htrace t M hM hle hex
    have a1 := (hat t).1
    rw [e1] at a1
    have hseg : Complex.ofReal '' Icc 0 M = seg (Real.log (M/4)) := by
      rw [seg, pos, Real.exp_log (by positivity), mul_div_cancel₀ M (by norm_num : (4:ℝ) ≠ 0)]
    have a2 := reciprocal_hm (Real.log (M/4))
    rw [← hseg] at a2
    have h := N27_1.capacity_eq_of_reciprocalDisk a1 a2 ⟨0, ⟨le_rfl, hM⟩, by simp⟩
    rw [pos, h, Real.exp_log (by positivity), mul_div_cancel₀ M (by norm_num : (4:ℝ) ≠ 0)]
  funext t
  obtain ⟨M, hM, hle, hex⟩ := hmax t
  have hMt := hpos t M hM hle hex
  obtain h0 | ⟨s₁, hs₁, h1⟩ := hex
  · exact absurd (hMt.symm.trans h0) (pos_pos t).ne'
  have h2 := hpos s₁ (r s₁) (hη s₁).2
  obtain ⟨M', hM', hle', hex'⟩ := hmax s₁
  have h3 := hpos s₁ M' hM' hle' hex'
  have h4 : pos t ≤ pos s₁ := by
    rw [← hMt, ← h1, ← h3]; exact hle' s₁ le_rfl
  have h5 : t ≤ s₁ := by
    unfold pos at h4
    exact Real.exp_le_exp.1 (by linarith)
  have h6 : s₁ = t := le_antisymm hs₁ h5
  rw [(hη t).1, ← h6, h1, hMt, h6]
  rfl

end IGBlueprint.Lib.N78Ray
