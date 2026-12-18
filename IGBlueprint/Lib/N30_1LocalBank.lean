import IGBlueprint.Lib.N30_1ArcSphereChart
import IGBlueprint.Lib.N30_1ShrinkAccess

/-! At a point where the finite observed union locally consists of one
simple bank, every incident face retains a whole side of a sufficiently
small straightened neighborhood. This is the local preservation step
when the other compact blocks have positive clearance. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1LocalBank

/-- Local preconnectedness of the circular source makes every approach
eventually use one of two disjoint open incident sides. -/
theorem eventually_one_side {O : Set ℂ} {f : ℂ → ℂ} {x : ℂ} {U V : Set ℂ}
    (hO : circularDomain O) (hx : x ∈ frontier O) (hf : ContinuousOn f O)
    (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V)
    (hnear : ∀ᶠ z in 𝓝[O] x, f z ∈ U ∪ V) :
    (∀ᶠ z in 𝓝[O] x, f z ∈ U) ∨ ∀ᶠ z in 𝓝[O] x, f z ∈ V := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 hnear
  obtain ⟨l,a,R,hpos,hdisj,hOeq⟩ := hO
  rw [hOeq] at hx
  obtain ⟨δ,hδ,hδr,hpre⟩ := N30_1Approach.circular_loc a R hpos hdisj hx r hr
  rw [← hOeq] at hpre
  let N := O ∩ ball x δ
  have hNi : IsPreconnected (f '' N) := hpre.image f (hf.mono inter_subset_left)
  have hNsub : f '' N ⊆ U ∪ V := by
    rintro _ ⟨z,hz,rfl⟩
    exact hsub ⟨ball_subset_ball hδr hz.2,hz.1⟩
  have hN : N ∈ 𝓝[O] x := Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds _ hδ))
  by_cases h : (f '' N ∩ U).Nonempty
  · exact Or.inl (mem_of_superset hN fun z hz => hNi.subset_left_of_subset_union hU hV hdis hNsub h (mem_image_of_mem f hz))
  · exact Or.inr (mem_of_superset hN fun z hz => (hNsub (mem_image_of_mem f hz)).resolve_left (fun hzU => h ⟨f z,mem_image_of_mem f hz,hzU⟩))

/-- The closure of the open straightened bank is the entire original arc. -/
theorem image_closed_diameter {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    {F : ℂ ≃ₜ ℂ} (hF : F '' (Complex.ofReal '' Ioo (-1) 1) = arcInt w) :
    F '' (Complex.ofReal '' Icc (-1) 1) = arc w := by
  have hArc : closure (arcInt w) = arc w := by
    refine (closure_minimal arcInt_subset_arc (isCompact_Icc.image_of_continuousOn hwc).isClosed).antisymm ?_
    rintro _ ⟨u,hu,rfl⟩
    have hu' : u ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    exact ((hwc u hu).mono Ioo_subset_Icc_self).mem_closure_image hu'
  have hdiam : closure (Complex.ofReal '' Ioo (-1) 1) = Complex.ofReal '' Icc (-1) 1 := by
    refine (closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image Complex.continuous_ofReal).isClosed).antisymm ?_
    rintro _ ⟨u,hu,rfl⟩
    have hu' : u ∈ closure (Ioo (-1 : ℝ) 1) := by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact hu
    exact Complex.continuous_ofReal.continuousAt.continuousWithinAt.mem_closure_image hu'
  rw [← hdiam,F.image_closure,hF,hArc]

/-- If an open face agrees locally with the complement of one simple
recorded arc, the actual circular-chart approach uses an incident side
which is wholly in that face. -/
theorem exists_isolated_bank {w : ℝ → ℂ} {V K A O : Set ℂ}
    {f : ℂ → ℂ} {x : ℂ} (hA : IsComp (V \ K) A)
    (hO : circularDomain O) (hx : x ∈ frontier O) (hf : ContinuousOn f O)
    (hfx : ContinuousWithinAt f O x) (hfA : MapsTo f O A)
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hp : f x ∈ arcInt w) {N : Set ℂ} (hN : IsOpen N) (hpN : f x ∈ N)
    (hNV : N ⊆ V) (hKloc : ∀ y ∈ N, y ∈ K ↔ y ∈ arc w) :
    ∃ G : ℂ ≃ₜ ℂ, G 0 = f x ∧
      MapsTo (G ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) ∧
      G '' (H ∩ D) ⊆ A ∧ ∀ᶠ z in 𝓝[O] x, f z ∈ G '' (H ∩ D) := by
  obtain ⟨F,hF0,hFarc⟩ := N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi hp
  have hFclosed := image_closed_diameter hwc hFarc
  have hp0 : (0 : ℂ) ∈ F ⁻¹' N := by change F 0 ∈ N; rwa [hF0]
  obtain ⟨ρ,hρ,hρN⟩ := Metric.isOpen_iff.1 (hN.preimage F.continuous) 0 hp0
  let r := min ρ 1 / 2
  have hr : 0 < r := div_pos (lt_min hρ one_pos) (by norm_num)
  have hrρ : r ≤ ρ := by dsimp [r]; linarith [min_le_left ρ (1 : ℝ)]
  have hr1 : r < 1 := by dsimp [r]; linarith [min_le_right ρ (1 : ℝ)]
  let E := (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')).trans F
  let E' := (Homeomorph.mulLeft₀ (-r : ℂ) (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hr.ne'))).trans F
  have hE0 : E 0 = f x := by change F ((r : ℂ)*0) = _; rw [mul_zero,hF0]
  have hE'0 : E' 0 = f x := by change F ((-r : ℂ)*0) = _; rw [mul_zero,hF0]
  have hsmall (z : ℂ) (hz : z ∈ D) : (r : ℂ)*z ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hr).trans_eq (mul_one _)
  have hsmall' (z : ℂ) (hz : z ∈ D) : (-r : ℂ)*z ∈ ball (0 : ℂ) r := by
    simpa only [neg_mul,mem_ball_zero_iff,norm_neg] using hsmall z hz
  have hOff (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) (hzr : z.im ≠ 0) : F z ∈ V \ K := by
    have hzN := hρN (ball_subset_ball hrρ hz)
    refine ⟨hNV hzN,?_⟩
    intro hzK
    have hzA := (hKloc _ hzN).1 hzK
    rw [← hFclosed] at hzA
    obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := hzA
    exact hzr (by rw [← F.injective he,ofReal_im])
  have hEside : E '' (H ∩ D) ⊆ V \ K := by
    rintro _ ⟨z,hz,rfl⟩
    apply hOff _ (hsmall z hz.2)
    have him : ((r : ℂ)*z).im = r*z.im := by simp
    rw [him]
    exact (mul_pos hr hz.1).ne'
  have hE'side : E' '' (H ∩ D) ⊆ V \ K := by
    rintro _ ⟨z,hz,rfl⟩
    apply hOff _ (hsmall' z hz.2)
    have him : ((-r : ℂ)*z).im = -r*z.im := by simp
    rw [him]
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.2 hr) hz.1).ne
  have hEdiam : MapsTo (E ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) := by
    intro t ht
    rw [← hFarc]
    refine ⟨(r*t : ℝ),⟨r*t,?_,rfl⟩,?_⟩
    · have h := (mul_le_mul_of_nonneg_left ht.1 hr.le)
      have h' := mul_le_mul_of_nonneg_left ht.2 hr.le
      constructor <;> linarith
    · change F ((r*t : ℝ) : ℂ) = F ((r : ℂ)*(t : ℂ))
      simp
  have hE'diam : MapsTo (E' ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) := by
    intro t ht
    rw [← hFarc]
    refine ⟨(-r*t : ℝ),⟨-r*t,?_,rfl⟩,?_⟩
    · have h := mul_le_mul_of_nonneg_left ht.1 hr.le
      have h' := mul_le_mul_of_nonneg_left ht.2 hr.le
      constructor <;> linarith
    · change F ((-r*t : ℝ) : ℂ) = F ((-r : ℂ)*(t : ℂ))
      simp
  have hlocal : ∀ᶠ z in 𝓝[O] x, F.symm (f z) ∈ ball (0 : ℂ) r := by
    have ht := F.symm.continuous.continuousAt.tendsto.comp hfx.tendsto
    rw [← hF0,F.symm_apply_apply] at ht
    exact ht.eventually (ball_mem_nhds _ hr)
  obtain ⟨z₀,hz₀,rfl⟩ := hA
  have hnear : ∀ᶠ z in 𝓝[O] x, f z ∈ E '' (H ∩ D) ∪ E' '' (H ∩ D) := by
    filter_upwards [hlocal,self_mem_nhdsWithin] with z hz hzO
    let u := F.symm (f z)
    have hu : ‖u‖ < r := mem_ball_zero_iff.1 hz
    have hFu : F u = f z := F.apply_symm_apply _
    have hfU := connectedComponentIn_subset _ _ (hfA hzO)
    have hur : u.im ≠ 0 := by
      intro he
      have hu' : u = (u.re : ℂ) := Complex.ext rfl (by simp [he])
      have huR : u.re ∈ Ioo (-1) 1 := by
        rw [hu',norm_real,Real.norm_eq_abs,abs_lt] at hu
        exact ⟨by linarith [hu.1],hu.2.trans hr1⟩
      have hFuA : f z ∈ arcInt w := by
        rw [← hFarc,← hFu,hu']
        exact ⟨_,⟨_,huR,rfl⟩,rfl⟩
      have hzN : f z ∈ N := by
        rw [← hFu]
        exact hρN (ball_subset_ball hrρ hz)
      exact hfU.2 ((hKloc _ hzN).2 (arcInt_subset_arc hFuA))
    rcases lt_or_gt_of_ne hur with hneg | hpos
    · refine Or.inr ⟨u/(-r : ℂ),⟨?_,?_⟩,?_⟩
      · change 0 < (u/(-r : ℂ)).im
        rw [div_eq_mul_inv,← ofReal_neg,← ofReal_inv,mul_im,ofReal_im,ofReal_re,mul_zero,zero_add]
        exact mul_pos_of_neg_of_neg hneg (inv_lt_zero'.2 (neg_lt_zero.2 hr))
      · change u/(-r : ℂ) ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff,norm_div,norm_neg,norm_real,Real.norm_of_nonneg hr.le,div_lt_one hr]
        exact hu
      · change F ((-r : ℂ)*(u/(-r : ℂ))) = f z
        rw [mul_div_cancel₀ _ (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hr.ne')),hFu]
    · refine Or.inl ⟨u/(r : ℂ),⟨?_,?_⟩,?_⟩
      · change 0 < (u/(r : ℂ)).im
        rw [div_eq_mul_inv,← ofReal_inv,mul_im,ofReal_im,ofReal_re,mul_zero,zero_add]
        exact mul_pos hpos (inv_pos.2 hr)
      · change u/(r : ℂ) ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff,norm_div,norm_real,Real.norm_of_nonneg hr.le,div_lt_one hr]
        exact hu
      · change F ((r : ℂ)*(u/(r : ℂ))) = f z
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'),hFu]
  have hdis : Disjoint (E '' (H ∩ D)) (E' '' (H ∩ D)) := by
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,he⟩
    have he' := F.injective he
    have him := congrArg Complex.im he'
    change ((-r : ℂ)*u).im = ((r : ℂ)*z).im at him
    simp at him
    linarith [mul_neg_of_neg_of_pos (neg_lt_zero.2 hr) hu.1,mul_pos hr hz.1]
  have hOpen : IsOpen (E '' (H ∩ D)) := E.isOpenMap _ (QuantumZipper.isOpen_H.inter isOpen_ball)
  have hOpen' : IsOpen (E' '' (H ∩ D)) := E'.isOpenMap _ (QuantumZipper.isOpen_H.inter isOpen_ball)
  rcases eventually_one_side hO hx hf hOpen hOpen' hdis hnear with hE | hE'
  all_goals
    haveI : (𝓝[O] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hx)
  · obtain ⟨z,hz,hzO⟩ := (hE.and self_mem_nhdsWithin).exists
    have hcomponent : E '' (H ∩ D) ⊆ connectedComponentIn (V \ K) z₀ := by
      have hp' := hfA hzO
      have hpre : IsPreconnected (E '' (H ∩ D)) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image E E.continuous.continuousOn
      rw [connectedComponentIn_eq hp']
      exact hpre.subset_connectedComponentIn hz hEside
    exact ⟨E,hE0,hEdiam,hcomponent,hE⟩
  · obtain ⟨z,hz,hzO⟩ := (hE'.and self_mem_nhdsWithin).exists
    have hcomponent : E' '' (H ∩ D) ⊆ connectedComponentIn (V \ K) z₀ := by
      have hp' := hfA hzO
      have hpre : IsPreconnected (E' '' (H ∩ D)) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image E' E'.continuous.continuousOn
      rw [connectedComponentIn_eq hp']
      exact hpre.subset_connectedComponentIn hz hE'side
    exact ⟨E',hE'0,hE'diam,hcomponent,hE'⟩


/-- The geometric isolated bank gives an access witnessed by an actual recorded subarc. -/
theorem oneSidedAccess_of_isolated_bank {c : Curve} {w : ℝ → ℂ} {V K A O : Set ℂ}
    {f : ℂ → ℂ} {x : ℂ} (hA : IsComp (V \ K) A)
    (hO : circularDomain O) (hx : x ∈ frontier O) (hf : ContinuousOn f O)
    (hfx : ContinuousWithinAt f O x) (hfA : MapsTo f O A)
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hp : f x ∈ arcInt w) {N : Set ℂ} (hN : IsOpen N) (hpN : f x ∈ N)
    (hNV : N ⊆ V) (hKloc : ∀ y ∈ N, y ∈ K ↔ y ∈ arc w)
    (hrecord : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      (c.part s t).Simple ∧ pt ⁻¹' (c.part s t).openTrace = arcInt (N30_1Disk.sub w s t)) :
    oneSidedAccess c A O f x := by
  obtain ⟨G,hG0,hGdiam,hGside,hGapp⟩ := exists_isolated_bank hA hO hx hf hfx hfA
    hwc hwi hp hN hpN hNV hKloc
  exact N30_1ShrinkAccess.oneSidedAccess_of_restricted_bank hwc hwi one_pos le_rfl
    hG0 hGdiam hGside hfx hGapp hrecord

end IGBlueprint.Lib.N30_1LocalBank
