import IGBlueprint.Lib.N54_1FinCarry

/-!
# Node 54.1: from a shore to every chart of the outer side

`shore_match`: near the contact, a chart of the outer side is the chart of the shore after a conformal map of half-discs which
keeps both sides of the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N54_1Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin

theorem halfDisk_closed (r : ℝ) : closure (halfDisk r) ⊆ closedBall (0 : ℂ) r :=
  closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall

theorem halfDisk_compact (r : ℝ) : IsCompact (closure (halfDisk r)) :=
  (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure (halfDisk_closed r)

theorem zero_mem_halfDisk {r : ℝ} (hr : 0 < r) : (0 : ℂ) ∈ closure (halfDisk r) := by
  refine cdisk_sub hr le_rfl ⟨le_rfl, ?_⟩
  rw [norm_zero]; exact hr.le

theorem real_mem_halfDisk {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ r) : (x : ℂ) ∈ closure (halfDisk r) :=
  cdisk_sub hr le_rfl (real_mem_cdisk.2 hx)

theorem halfDisk_connected (r : ℝ) : IsPreconnected (halfDisk r) :=
  ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

/-- The inverse of an injective continuous map on a compact set is continuous. -/
theorem inverse_cont {X Y : Type*} [TopologicalSpace X] [Nonempty X] [TopologicalSpace Y] [T2Space Y] {g : X → Y} {K : Set X}
    (hK : IsCompact K) (hg : ContinuousOn g K) (hi : InjOn g K) : ContinuousOn (Function.invFunOn g K) (g '' K) := by
  rw [continuousOn_iff_isClosed]
  intro F hF
  refine ⟨g '' (K ∩ F), ((hK.inter_right hF).image_of_continuousOn (hg.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, x, hx, rfl⟩
    have h2 : Function.invFunOn g K (g x) = x := hi.leftInvOn_invFunOn hx
    have h3 : Function.invFunOn g K (g x) ∈ F := h1
    rwa [h2] at h3
  · rintro ⟨⟨x, ⟨hx, hxF⟩, rfl⟩, -⟩
    refine ⟨?_, x, hx, rfl⟩
    show Function.invFunOn g K (g x) ∈ F
    rw [hi.leftInvOn_invFunOn hx]; exact hxF

/-- **Two parametrizations of the beginning of an arc.** -/
theorem arc_times {φ g : ℝ → ℂ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (hφ : ContinuousOn φ (Ico 0 R)) (hg : ContinuousOn g (Icc 0 T))
    (hi : InjOn g (Icc 0 T)) (h0 : φ 0 = g 0) (h : ∀ x ∈ Ioo 0 R, φ x ∈ g '' Ioo 0 T) :
    (∀ r > 0, ∃ δ > 0, ∀ v ∈ Ioo 0 δ, ∃ x ∈ Ioo 0 r, φ x = g v) ∧
      ∀ δ > 0, ∃ r > 0, ∀ x ∈ Ioo 0 r, ∃ v ∈ Ioo 0 δ, φ x = g v := by
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  set p := Function.invFunOn g (Icc 0 T) with hp
  have pg : ∀ v ∈ Icc 0 T, p (g v) = v := fun v hv => hi.leftInvOn_invFunOn hv
  have hmap : MapsTo φ (Ico 0 R) (g '' Icc 0 T) := fun x hx => by
    rcases eq_or_lt_of_le hx.1 with h1 | h1
    · exact ⟨0, m0, by rw [← h1, h0]⟩
    · exact image_mono Ioo_subset_Icc_self (h x ⟨h1, hx.2⟩)
  have hc : ContinuousOn (p ∘ φ) (Ico 0 R) := (inverse_cont isCompact_Icc hg hi).comp hφ hmap
  have hv : ∀ x ∈ Ioo 0 R, 0 < p (φ x) ∧ φ x = g (p (φ x)) := fun x hx => by
    obtain ⟨v, h1, h2⟩ := h x hx
    rw [← h2, pg v (Ioo_subset_Icc_self h1)]
    exact ⟨h1.1, rfl⟩
  have hz : p (φ 0) = 0 := by rw [h0, pg 0 m0]
  constructor
  · intro r hr
    set x₁ := min r R / 2 with hx₁
    have q0 : 0 < x₁ := half_pos (lt_min hr hR)
    have q1 : x₁ < r := (half_lt_self (lt_min hr hR)).trans_le (min_le_left _ _)
    have q2 : x₁ < R := (half_lt_self (lt_min hr hR)).trans_le (min_le_right _ _)
    refine ⟨p (φ x₁), (hv x₁ ⟨q0, q2⟩).1, fun v hv' => ?_⟩
    have h1 := intermediate_value_Ioo q0.le (hc.mono fun x hx => ⟨hx.1, hx.2.trans_lt q2⟩)
    obtain ⟨x, hx, h2⟩ := h1 (show v ∈ Ioo ((p ∘ φ) 0) ((p ∘ φ) x₁) by
      show v ∈ Ioo (p (φ 0)) _
      rw [hz]; exact hv')
    refine ⟨x, ⟨hx.1, hx.2.trans q1⟩, ?_⟩
    rw [(hv x ⟨hx.1, hx.2.trans q2⟩).2]
    exact congrArg g h2
  · intro δ hδ
    have h1 : ∀ᶠ x in 𝓝[Ico 0 R] 0, p (φ x) < δ := (hc 0 ⟨le_rfl, hR⟩).eventually (gt_mem_nhds (by
      show p (φ 0) < δ
      rw [hz]; exact hδ))
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min r R, lt_min hr hR, fun x hx => ?_⟩
    have hx' : x ∈ Ioo 0 R := ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
    refine ⟨p (φ x), ⟨(hv x hx').1, h2 ⟨?_, hx'.1.le, hx'.2⟩⟩, (hv x hx').2⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.trans_le (min_le_left _ _)

theorem side_real_cont {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hF : ContinuousOn F (closure (halfDisk R))) (i : Side) :
    ContinuousOn (fun x : ℝ => F ((i.sign * x : ℝ) : ℂ)) (Ico 0 R) :=
  hF.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn fun x hx =>
    real_mem_halfDisk hR (by rw [side_abs, abs_of_nonneg hx.1]; exact hx.2.le)

/-- What a chart of the outer side does near the contact. -/
structure Outer (e : Side) (a c : ℝ → ℂ) (x₁ x₂ T : ℝ) (f : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  cont : ContinuousOn f (closure (halfDisk R))
  inj : InjOn f (closure (halfDisk R))
  hol : DifferentiableOn ℂ f (halfDisk R)
  zero : f 0 = c x₂
  offa : ∀ u, |u - x₁| < T → a u ∉ f '' halfDisk R
  offc : ∀ u, |u - x₂| < T → c u ∉ f '' halfDisk R
  fwd : ∀ x ∈ Ioo 0 R, f ((e.opp.sign * x : ℝ) : ℂ) ∈ (fun v => c (x₂ + v)) '' Ioo 0 T
  bwd : ∀ x ∈ Ioo 0 R, f ((e.sign * x : ℝ) : ℂ) ∈ (fun v => c (x₂ - v)) '' Ioo 0 T

/-- **A chart of the outer side is the chart of the shore after a conformal map.** -/
theorem shore_match {k b : ℝ} {e : Side} {a c : ℝ → ℂ} {x₁ x₂ T R R' : ℝ} {W f : ℂ → ℂ} (hW : Shore k b e a c x₁ x₂ W R')
    (hT : 0 < T) (hc : ContinuousOn c (Icc (x₂ - T) (x₂ + T))) (hi : InjOn c (Icc (x₂ - T) (x₂ + T))) (hf : Outer e a c x₁ x₂ T f R) :
    ∃ r ∈ Ioo 0 R, ∃ ζ : ℂ → ℂ, ContinuousOn ζ (closure (halfDisk r)) ∧ InjOn ζ (closure (halfDisk r)) ∧
      DifferentiableOn ℂ ζ (halfDisk r) ∧ MapsTo ζ (halfDisk r) H ∧ ζ 0 = 0 ∧
      (∀ i : Side, ∀ x ∈ i.ray, |x| < r → ∃ y ∈ i.ray, ζ x = (y : ℂ)) ∧ ∀ z ∈ closure (halfDisk r), W (ζ z) = f z := by
  have hR := hf.pos
  have hR' := hW.pos
  -- the two halves of the arc
  have gc : ∀ s : ℝ, (s = 1 ∨ s = -1) → ContinuousOn (fun v => c (x₂ + s * v)) (Icc 0 T) ∧ InjOn (fun v => c (x₂ + s * v)) (Icc 0 T) := by
    intro s hs
    have hm : MapsTo (fun v => x₂ + s * v) (Icc 0 T) (Icc (x₂ - T) (x₂ + T)) := fun v hv => by
      rcases hs with rfl | rfl <;> exact ⟨by linarith [hv.1, hv.2], by linarith [hv.1, hv.2]⟩
    refine ⟨hc.comp (by fun_prop) hm, hi.comp (fun u _ v _ h => ?_) hm⟩
    have h : x₂ + s * u = x₂ + s * v := h
    rcases hs with rfl | rfl <;> linarith
  have e1 : (fun v => c (x₂ + 1 * v)) = fun v => c (x₂ + v) := by funext v; rw [one_mul]
  have e2 : (fun v => c (x₂ + -1 * v)) = fun v => c (x₂ - v) := by funext v; congr 1; ring
  obtain ⟨gp, gpi⟩ := gc 1 (Or.inl rfl)
  obtain ⟨gm, gmi⟩ := gc (-1) (Or.inr rfl)
  rw [e1] at gp gpi
  rw [e2] at gm gmi
  have at0 : ∀ {F : ℂ → ℂ} {i : Side}, F 0 = c x₂ → F ((i.sign * (0 : ℝ) : ℝ) : ℂ) = c x₂ := fun h => by
    rw [mul_zero, Complex.ofReal_zero, h]
  obtain ⟨fp1, fp2⟩ := arc_times hR hT (side_real_cont hR hf.cont e.opp) gp gpi (by rw [at0 hf.zero, add_zero]) hf.fwd
  obtain ⟨fm1, fm2⟩ := arc_times hR hT (side_real_cont hR hf.cont e) gm gmi (by rw [at0 hf.zero, sub_zero]) hf.bwd
  -- the same for the shore
  obtain ⟨R₁, hR₁, w1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hW.fwd T hT)
  obtain ⟨R₂, hR₂, w2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hW.bwd T hT)
  have hR₁ : 0 < R₁ := hR₁
  have hR₂ : 0 < R₂ := hR₂
  obtain ⟨wp1, -⟩ := arc_times (R := min R' R₁) (lt_min hR' hR₁) hT
    ((side_real_cont hR' hW.cont e.opp).mono (Ico_subset_Ico_right (min_le_left _ _))) gp gpi (by rw [at0 hW.zero, add_zero])
    fun x hx => by
      obtain ⟨v, hv, h1⟩ := w1 ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
      exact ⟨v - x₂, ⟨by linarith [hv.1], by linarith [hv.2]⟩, by rw [← h1]; show c _ = c v; congr 1; ring⟩
  obtain ⟨wm1, -⟩ := arc_times (R := min R' R₂) (lt_min hR' hR₂) hT
    ((side_real_cont hR' hW.cont e).mono (Ico_subset_Ico_right (min_le_left _ _))) gm gmi (by rw [at0 hW.zero, sub_zero])
    fun x hx => by
      obtain ⟨v, hv, h1⟩ := w2 ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
      exact ⟨x₂ - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, by rw [← h1]; show c _ = c v; congr 1; ring⟩
  -- the image of a small half-disc
  set ρ := R' / 2 with hρ
  have ρ0 : 0 < ρ := half_pos hR'
  have ρR : ρ < R' := half_lt_self hR'
  obtain ⟨ε, hε, htrap⟩ := hW.trap ρ ρ0 T hT
  obtain ⟨r₁, hr₁, hr₁R, hsm⟩ := halfDisk_shrink hR hf.cont isOpen_ball (show f 0 ∈ ball (c x₂) ε by rw [hf.zero]; exact mem_ball_self hε)
  have hcl1 : closure (halfDisk r₁) ⊆ closure (halfDisk R) := closure_mono (halfDisk_mono hr₁R.le)
  have hfc := hf.cont.mono hcl1
  have himg : f '' closure (halfDisk r₁) ⊆ closure (f '' halfDisk r₁) := hfc.image_closure
  have hin : f '' halfDisk r₁ ⊆ W '' halfDisk ρ := by
    refine htrap _ ?_ ((halfDisk_connected r₁).image _ (hfc.mono subset_closure))
      (fun u hu h => hf.offa u hu (image_mono (halfDisk_mono hr₁R.le) h))
      (fun u hu h => hf.offc u hu (image_mono (halfDisk_mono hr₁R.le) h)) ?_
    · rintro _ ⟨z, hz, rfl⟩; exact hsm z (subset_closure hz)
    · obtain ⟨d1, hd1, k1⟩ := fp1 r₁ hr₁
      obtain ⟨d2, hd2, k2⟩ := fm1 r₁ hr₁
      refine Metric.eventually_nhds_iff.2 ⟨min d1 d2, lt_min hd1 hd2, fun u hu => himg ?_⟩
      rw [Real.dist_eq] at hu
      obtain ⟨hu1, hu2⟩ := lt_min_iff.1 hu
      have ab : ∀ {i : Side} {x : ℝ}, x ∈ Ioo 0 r₁ → ((i.sign * x : ℝ) : ℂ) ∈ closure (halfDisk r₁) := fun hx =>
        real_mem_halfDisk hr₁ (by rw [side_abs, abs_of_pos hx.1]; exact hx.2.le)
      rcases lt_trichotomy u x₂ with h | h | h
      · obtain ⟨x, hx, h1⟩ := k2 (x₂ - u) ⟨by linarith, by linarith [(abs_lt.1 hu2).1]⟩
        exact ⟨_, ab hx, h1.trans (congrArg c (by ring))⟩
      · exact ⟨0, zero_mem_halfDisk hr₁, by rw [hf.zero, h]⟩
      · obtain ⟨x, hx, h1⟩ := k1 (u - x₂) ⟨by linarith, by linarith [(abs_lt.1 hu1).2]⟩
        exact ⟨_, ab hx, h1.trans (congrArg c (by ring))⟩
  -- the inverse of the shore
  set K := closure (halfDisk ρ) with hK
  have hKs : K ⊆ closure (halfDisk R') := closure_mono (halfDisk_mono ρR.le)
  have hKc : ContinuousOn W K := hW.cont.mono hKs
  have hKi : InjOn W K := hW.inj.mono hKs
  set q := Function.invFunOn W K with hq
  have qW : ∀ z ∈ K, q (W z) = z := fun z hz => hKi.leftInvOn_invFunOn hz
  have hin' : f '' closure (halfDisk r₁) ⊆ W '' K := himg.trans (closure_minimal (hin.trans (image_mono subset_closure))
    ((halfDisk_compact ρ).image_of_continuousOn hKc).isClosed)
  have hWq : ∀ z ∈ closure (halfDisk r₁), W (q (f z)) = f z ∧ q (f z) ∈ K := fun z hz => by
    obtain ⟨w, hw, h1⟩ := hin' ⟨z, hz, rfl⟩
    rw [← h1, qW w hw]; exact ⟨rfl, hw⟩
  obtain ⟨d1, hd1, k1⟩ := wp1 ρ ρ0
  obtain ⟨d2, hd2, k2⟩ := wm1 ρ ρ0
  obtain ⟨r₂, hr₂, l1⟩ := fp2 d1 hd1
  obtain ⟨r₃, hr₃, l2⟩ := fm2 d2 hd2
  set r := min r₁ (min r₂ r₃) with hr
  have r0 : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have rr₁ : r ≤ r₁ := min_le_left _ _
  have hs : closure (halfDisk r) ⊆ closure (halfDisk r₁) := closure_mono (halfDisk_mono rr₁)
  have ray : ∀ (i : Side) (x : ℝ), x ∈ Ioo 0 r → (∃ y ∈ Ioo 0 ρ, f ((i.sign * x : ℝ) : ℂ) = W ((i.sign * y : ℝ) : ℂ)) →
      ∃ y ∈ i.ray, q (f ((i.sign * x : ℝ) : ℂ)) = (y : ℂ) := by
    rintro i x hx ⟨y, hy, h1⟩
    refine ⟨i.sign * y, ?_, ?_⟩
    · show 0 < i.sign * (i.sign * y)
      rw [← mul_assoc, side_sq, one_mul]; exact hy.1
    · rw [h1, qW _ (real_mem_halfDisk ρ0 (by rw [side_abs, abs_of_pos hy.1]; exact hy.2.le))]
  refine ⟨r, ⟨r0, rr₁.trans_lt hr₁R⟩, q ∘ f, (inverse_cont (halfDisk_compact ρ) hKc hKi).comp (hfc.mono hs)
    fun z hz => hin' ⟨z, hs hz, rfl⟩, fun z hz w hw h => ?_, ?_, fun z hz => ?_, ?_, fun i x hx hxr => ?_, fun z hz => (hWq z (hs hz)).1⟩
  · refine hf.inj (hcl1 (hs hz)) (hcl1 (hs hw)) ?_
    rw [← (hWq z (hs hz)).1, ← (hWq w (hs hw)).1]
    exact congrArg W h
  · have hWd := hW.hol.mono (halfDisk_mono ρR.le)
    have hWi := hKi.mono (subset_closure : halfDisk ρ ⊆ K)
    have h1 := QuantumZipper.CA.differentiableOn_univalentOPH_symm (N26_2.isOpen_halfDisk ρ) hWd hWi
    refine (h1.comp (hf.hol.mono (halfDisk_mono (rr₁.trans hr₁R.le))) fun z hz => hin ⟨z, halfDisk_mono rr₁ hz, rfl⟩).congr
      fun z hz => ?_
    obtain ⟨w, hw, h2⟩ := hin ⟨z, halfDisk_mono rr₁ hz, rfl⟩
    show q (f z) = (QuantumZipper.CA.univalentOPH (N26_2.isOpen_halfDisk ρ) hWd hWi).symm (f z)
    rw [← h2, qW w (subset_closure hw), QuantumZipper.CA.univalentOPH_symm_apply_apply _ hWd hWi hw]
  · obtain ⟨w, hw, h2⟩ := hin ⟨z, halfDisk_mono rr₁ hz, rfl⟩
    show q (f z) ∈ H
    rw [← h2, qW w (subset_closure hw)]; exact hw.1
  · show q (f 0) = 0
    rw [hf.zero, ← hW.zero, qW 0 (zero_mem_halfDisk ρ0)]
  · have h3 : x = i.sign * |x| := by
      have h4 : 0 < i.sign * x := hx
      rw [← side_abs i x, abs_of_pos h4, ← mul_assoc, side_sq, one_mul]
    have h4 : |x| ∈ Ioo 0 r := ⟨abs_pos.2 (ray_ne hx), hxr⟩
    rw [h3]
    refine ray i _ h4 ?_
    rcases N6_5Fin.side_or i e with rfl | rfl
    · obtain ⟨v, hv, h5⟩ := l2 |x| ⟨h4.1, h4.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
      obtain ⟨y, hy, h6⟩ := k2 v hv
      exact ⟨y, hy, h5.trans h6.symm⟩
    · obtain ⟨v, hv, h5⟩ := l1 |x| ⟨h4.1, h4.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      obtain ⟨y, hy, h6⟩ := k1 v hv
      exact ⟨y, hy, h5.trans h6.symm⟩

end IGBlueprint.Lib.N54_1Fin
