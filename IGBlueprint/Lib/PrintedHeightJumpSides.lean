import IGBlueprint.Lib.PrintedHeightJumpCross

/-! The side of a straight piece of the boundary on which the image of a half disk lies, and the
overlap of two images of half disks with a common piece of boundary. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.PrintedHeightJump.Wind
open IGBlueprint

lemma isOpen_image_hd {c r : ℝ} (hr : 0 < r) (F : ℂ ≃ₜ ℂ) {f : ℂ → ℂ} (hi : InjOn f (kd c r))
    (hh : DifferentiableOn ℂ f (hd c r)) : IsOpen ((F ∘ f) '' hd c r) := by
  have han := hh.analyticOnNhd (isOpen_hd c r)
  rcases han.is_constant_or_isOpen (convex_hd c r).isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    have m : ∀ y ∈ Ioo (0:ℝ) r, (c : ℂ) + y * I ∈ hd c r := by
      intro y hy
      refine ⟨by simpa using hy.1, ?_⟩
      rw [add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hy.1.le]
      exact hy.2
    have m1 := m (r/2) ⟨by linarith, by linarith⟩
    have m2 := m (r/3) ⟨by linarith, by linarith⟩
    have := hi (hd_sub c r m1) (hd_sub c r m2) ((hw _ m1).trans (hw _ m2).symm)
    have := congrArg Complex.im this
    simp at this
    linarith
  · rw [image_comp]
    exact F.isOpenMap _ (h _ Subset.rfl (isOpen_hd c r))

/-- If the diameter goes to the closed lower half plane, and its left half runs along the positive
real line into `0`, then near `0` the whole half disk goes below. -/
theorem lower_side {r : ℝ} (hr : 0 < r) (F : Flattening) (hF : PairLift univ F.F F.L) {f : ℂ → ℂ}
    (hc : ContinuousOn f (kd 0 r)) (hi : InjOn f (kd 0 r)) (hh : DifferentiableOn ℂ f (hd 0 r))
    (h0 : F.F (f 0) = 0) (hneg : ∀ x ∈ Icc (-r) 0, (F.F (f x)).im = 0)
    (hpos : ∀ x ∈ Ico (-r) 0, 0 < (F.F (f x)).re) (hlow : ∀ x ∈ Icc 0 r, (F.F (f x)).im ≤ 0) :
    ∃ r' > 0, ∀ w ∈ hd 0 r', (F.F (f w)).im < 0 := by
  set g : ℂ → ℂ := F.F ∘ f with hg
  have gc : ContinuousOn g (kd 0 r) := F.F.continuous.comp_continuousOn hc
  have gi : InjOn g (kd 0 r) := fun x hx y hy e => hi hx hy (F.F.injective e)
  have rk : ∀ x : ℝ, |x| ≤ r → (x:ℂ) ∈ kd 0 r := fun x hx =>
    ⟨by simp, by simpa [Real.norm_eq_abs] using hx⟩
  have zk : (0:ℂ) ∈ kd 0 r := by simpa using rk 0 (by simpa using hr.le)
  -- the half disk of `0` avoids its semicircle
  have S : IsCompact (g ∘ semi 0 r '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn (loop_image hr.le gc).right
  have h0S : (0:ℂ) ∉ g ∘ semi 0 r '' Icc 0 1 := by
    rintro ⟨t, ht, e⟩
    have := gi (semi_mem hr.le ht) zk (show g (semi 0 r t) = g 0 from e.trans h0.symm)
    have := semi_norm (c := 0) hr.le t
    rw [‹semi 0 r t = 0›] at this
    simp at this; linarith
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 S.isClosed.isOpen_compl 0 h0S
  set U : Set ℂ := {z | 0 < z.im} ∩ ball 0 ρ with hU
  have hUD : g '' hd 0 r ∩ U = ∅ := by
    by_contra hne
    have o1 : IsOpen (g '' hd 0 r) := isOpen_image_hd hr F.F hi hh
    have o2 : IsOpen (g '' kd 0 r)ᶜ :=
      ((isCompact_kd 0 r).image_of_continuousOn gc).isClosed.isOpen_compl
    have cover : U ⊆ g '' hd 0 r ∪ (g '' kd 0 r)ᶜ := by
      intro z hz
      by_cases h : z ∈ g '' kd 0 r
      · obtain ⟨w, hw, e⟩ := h
        rcases kd_cases hr hw with h' | ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
        · exact Or.inl ⟨w, h', e⟩
        · exfalso
          have hx : w = ((diam 0 r t).re : ℂ) := by rw [← h']; rfl
          set x := (diam 0 r t).re with hxd
          have hxr : x ∈ Icc (-r) r := by
            have := (diam_mem (c := 0) hr.le ht).2
            rw [h', hx] at this
            simpa [Real.norm_eq_abs, abs_le] using this
          have : (g w).im ≤ 0 := by
            rw [hx]
            rcases le_total x 0 with h'' | h''
            · exact (hneg x ⟨hxr.1, h''⟩).le
            · exact hlow x ⟨h'', hxr.2⟩
          rw [e] at this
          exact absurd hz.1 (not_lt.2 this)
        · exfalso
          exact hρS hz.2 ⟨t, ht, by rw [Function.comp, h', e]⟩
      · exact Or.inr h
    have sub : U ⊆ g '' hd 0 r := by
      refine IsPreconnected.subset_left_of_subset_union o1 o2 ?_ cover ?_
        ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
      · exact disjoint_compl_right.mono_left (image_mono (hd_sub 0 r))
      · rw [inter_comm]; exact nonempty_iff_ne_empty.2 hne
    -- a point of the real piece near `0`
    have gat : Tendsto g (𝓝[kd 0 r] 0) (𝓝 0) := by
      have := gc 0 zk
      rwa [ContinuousWithinAt, show g 0 = 0 from h0] at this
    obtain ⟨η, hη, hηg⟩ := Metric.tendsto_nhdsWithin_nhds.1 gat (ρ/2) (by linarith)
    set a : ℝ := min (r/2) (η/2) with ha
    have a0 : 0 < a := lt_min (by linarith) (by linarith)
    have ar : a ≤ r/2 := min_le_left _ _
    set x : ℝ := -a with hx
    set r1 : ℝ := a/2 with hr1
    have r10 : 0 < r1 := by positivity
    have sub1 : kd x r1 ⊆ kd 0 r := by
      intro w hw
      refine ⟨hw.1, ?_⟩
      have : ‖w - (0:ℝ)‖ ≤ ‖w - x‖ + ‖(x:ℂ)‖ := by
        simpa using norm_le_norm_sub_add w (x:ℂ)
      rw [norm_real, Real.norm_eq_abs, hx, abs_neg, abs_of_pos a0] at this
      have := hw.2
      rw [hx] at this
      linarith
    have subh : hd x r1 ⊆ hd 0 r := by
      intro w hw
      refine ⟨hw.1, ?_⟩
      have : ‖w - (0:ℝ)‖ ≤ ‖w - x‖ + ‖(x:ℂ)‖ := by
        simpa using norm_le_norm_sub_add w (x:ℂ)
      rw [norm_real, Real.norm_eq_abs, hx, abs_neg, abs_of_pos a0] at this
      have := hw.2
      rw [hx] at this
      linarith
    have mx : (x:ℂ) ∈ kd 0 r := rk x (by rw [hx, abs_neg, abs_of_pos a0]; linarith)
    set q : ℝ := (g x).re with hq
    have gq : g x = q := by
      apply Complex.ext
      · simp [hq]
      · rw [ofReal_im]; exact hneg x ⟨by linarith, by linarith⟩
    have qρ : |q| < ρ/2 := by
      have : dist (x:ℂ) 0 < η := by
        rw [dist_zero_right, norm_real, Real.norm_eq_abs, hx, abs_neg, abs_of_pos a0]
        have := min_le_right (r/2) (η/2)
        linarith
      have := hηg mx this
      rwa [dist_zero_right, gq, norm_real, Real.norm_eq_abs] at this
    -- the image is monotone on the left half of the diameter
    have anti : StrictAntiOn (fun y : ℝ => (g y).re) (Icc (-r) 0) := by
      have cont : ContinuousOn (fun y : ℝ => (g y).re) (Icc (-r) 0) := by
        refine continuous_re.comp_continuousOn (gc.comp continuous_ofReal.continuousOn fun y hy => ?_)
        exact rk y (abs_le.2 ⟨hy.1, hy.2.trans hr.le⟩)
      have inj : InjOn (fun y : ℝ => (g y).re) (Icc (-r) 0) := by
        intro y hy z hz e
        have m : ∀ y ∈ Icc (-r) 0, (y:ℂ) ∈ kd 0 r := fun y hy =>
          rk y (abs_le.2 ⟨hy.1, hy.2.trans hr.le⟩)
        refine ofReal_injective (gi (m y hy) (m z hz) (Complex.ext e ?_))
        exact (hneg y hy).trans (hneg z hz).symm
      rcases cont.strictMonoOn_of_injOn_Icc' (by linarith) inj with h | h
      · exfalso
        have := h (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
        have h1 := hpos (-r) ⟨le_refl _, by linarith⟩
        have h2 : (g ((0:ℝ):ℂ)).re = 0 := by
          rw [ofReal_zero, show g 0 = 0 from h0, zero_re]
        simp only at this
        rw [h2] at this
        exact absurd this (not_lt.2 h1.le)
      · exact h
    -- the loop of the small half disk at `x`
    have c1 := hc.mono sub1
    have i1 := hi.mono sub1
    have d1 := hh.mono subh
    obtain ⟨w2π, w0⟩ := wind_image r10 F hF c1 i1 d1
    have L := loop_image (c := x) r10.le (gc.mono sub1)
    have dre : ∀ t : ℝ, diam x r1 t = ((x - r1 + 2*r1*t : ℝ) : ℂ) := fun _ => rfl
    have d0 : diam x r1 0 = ((x - r1 : ℝ) : ℂ) := diam_zero _ _
    have d1' : diam x r1 1 = ((x + r1 : ℝ) : ℂ) := diam_one _ _
    have mem : ∀ y : ℝ, x - r1 ≤ y → y ≤ x + r1 → y ∈ Icc (-r) 0 := fun y h1 h2 =>
      ⟨by rw [hx, hr1] at h1; linarith, by rw [hx, hr1] at h2; linarith⟩
    have xm : x ∈ Icc (-r) 0 := mem x (by linarith) (by linarith)
    have hcr := cross (q := q) L (fun t ht => by
        rw [Function.comp, dre]
        exact hneg _ (mem _ (by nlinarith [ht.1]) (by nlinarith [ht.2])))
      (by
        rw [Function.comp, d1']
        exact anti xm (mem _ (by linarith) le_rfl) (by linarith))
      (by
        rw [Function.comp, d0]
        exact anti (mem _ le_rfl (by linarith)) xm (by linarith))
      (fun t ht e => by
        have msemi := sub1 (semi_mem (c := x) r10.le ht)
        have := gi msemi mx (show g (semi x r1 t) = g x from e.trans gq.symm)
        have n := semi_norm (c := x) r10.le t
        rw [this, sub_self, norm_zero] at n
        linarith)
    -- which points near `q` are taken
    have T : IsCompact (g ∘ semi x r1 '' Icc 0 1) := isCompact_Icc.image_of_continuousOn L.right
    have qT : (q:ℂ) ∉ g ∘ semi x r1 '' Icc 0 1 := by
      rintro ⟨t, ht, e⟩
      have msemi := sub1 (semi_mem (c := x) r10.le ht)
      have := gi msemi mx (show g (semi x r1 t) = g x from e.trans gq.symm)
      have n := semi_norm (c := x) r10.le t
      rw [this, sub_self, norm_zero] at n
      linarith
    have far : ∀ (K : Set ℂ), IsClosed K → (q:ℂ) ∉ K →
        ∀ σ : ℂ, ∀ᶠ δ : ℝ in 𝓝[>] 0, (q:ℂ) + δ * σ ∉ K := by
      intro K hK hq σ
      refine nhdsWithin_le_nhds ?_
      have : Tendsto (fun δ : ℝ => (q:ℂ) + δ * σ) (𝓝 0) (𝓝 q) := by
        have : Continuous (fun δ : ℝ => (q:ℂ) + δ * σ) := by fun_prop
        simpa using this.tendsto 0
      exact this.eventually (hK.isOpen_compl.mem_nhds hq)
    have K1 : IsCompact (g '' (kd 0 r \ ball (x:ℂ) r1)) :=
      ((isCompact_kd 0 r).diff isOpen_ball).image_of_continuousOn (gc.mono diff_subset)
    have qK : (q:ℂ) ∉ g '' (kd 0 r \ ball (x:ℂ) r1) := by
      rintro ⟨w, ⟨hw, hn⟩, e⟩
      have := gi hw mx (e.trans gq.symm)
      exact hn (by rw [this]; exact mem_ball_self r10)
    have values : ∀ z : ℂ, z.im ≠ 0 → z ∉ g ∘ semi x r1 '' Icc 0 1 →
        wind (g ∘ diam x r1) (g ∘ semi x r1) z = 2 * π ∧ z ∈ g '' hd x r1 ∨
        wind (g ∘ diam x r1) (g ∘ semi x r1) z = 0 ∧ z ∉ g '' hd x r1 := by
      intro z hz hzs
      by_cases h : z ∈ g '' kd x r1
      · obtain ⟨w, hw, e⟩ := h
        rcases kd_cases r10 hw with h' | ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
        · refine Or.inl ⟨?_, w, h', e⟩
          rw [← e]; exact w2π w h'
        · exfalso
          apply hz
          rw [← e, ← h', dre]
          exact hneg _ (mem _ (by nlinarith [ht.1]) (by nlinarith [ht.2]))
        · exact absurd ⟨t, ht, by rw [Function.comp, h', e]⟩ hzs
      · exact Or.inr ⟨w0 z h, fun c => h (image_mono (hd_sub x r1) c)⟩
    have ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, False := by
      have i1' := far _ T.isClosed qT I
      have i2' := far _ T.isClosed qT (-I)
      have i3 := far _ K1.isClosed qK I
      filter_upwards [hcr, i1', i2', i3, Ioo_mem_nhdsGT (show (0:ℝ) < ρ/2 by linarith)]
        with δ h1 h2 h3 h4 h5
      have zp : ((q:ℂ) + δ * I).im = δ := by simp
      have zm : ((q:ℂ) - δ * I).im = -δ := by simp
      have h3' : (q:ℂ) - δ * I ∉ g ∘ semi x r1 '' Icc 0 1 := by
        rwa [mul_neg, ← sub_eq_add_neg] at h3
      have vp := values _ (by rw [zp]; exact h5.1.ne') h2
      have vm := values _ (by rw [zm]; linarith [h5.1]) h3'
      have out : (q:ℂ) + δ * I ∉ g '' hd x r1 := by
        rcases vp with ⟨a, _⟩ | ⟨_, b⟩
        · rcases vm with ⟨c, _⟩ | ⟨c, _⟩ <;> rw [a, c] at h1 <;> linarith [Real.pi_pos]
        · exact b
      have inU : (q:ℂ) + δ * I ∈ U := by
        refine ⟨by rw [mem_setOf_eq, zp]; exact h5.1, ?_⟩
        rw [mem_ball_zero_iff]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_real, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg h5.1.le]
        linarith [h5.2]
      obtain ⟨w, hw, e⟩ := sub inU
      have wb : w ∈ ball (x:ℂ) r1 := by
        by_contra c
        exact h4 ⟨w, ⟨hd_sub 0 r hw, c⟩, e⟩
      exact out ⟨w, ⟨hw.1, by rwa [mem_ball, dist_eq_norm] at wb⟩, e⟩
    exact ev.exists.choose_spec
  -- conclusion
  have gat := gc 0 zk
  rw [ContinuousWithinAt, show g 0 = 0 from h0] at gat
  obtain ⟨η, hη, hηg⟩ := Metric.tendsto_nhdsWithin_nhds.1 gat ρ hρ
  refine ⟨min r η, lt_min hr hη, fun w hw => ?_⟩
  have wn : ‖w‖ < min r η := by simpa using hw.2
  have wh : w ∈ hd 0 r := ⟨hw.1, by simpa using wn.trans_le (min_le_left _ _)⟩
  have gw : ‖g w‖ < ρ := by
    have := hηg (hd_sub 0 r wh) (by simpa using wn.trans_le (min_le_right _ _))
    simpa using this
  have notU : g w ∉ U := fun c => by
    have : g w ∈ g '' hd 0 r ∩ U := ⟨⟨w, wh, rfl⟩, c⟩
    rw [hUD] at this; exact this
  have le : (g w).im ≤ 0 := not_lt.1 fun c => notU ⟨c, mem_ball_zero_iff.2 gw⟩
  refine lt_of_le_of_ne le fun e => ?_
  have o1 : IsOpen (g '' hd 0 r ∩ ball 0 ρ) := (isOpen_image_hd hr F.F hi hh).inter isOpen_ball
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 o1 (g w) ⟨⟨w, wh, rfl⟩, mem_ball_zero_iff.2 gw⟩
  have : g w + (ε/2 : ℝ) * I ∈ ball (g w) ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨a, b⟩ := hb this
  have : g w + (ε/2 : ℝ) * I ∈ g '' hd 0 r ∩ U := by
    refine ⟨a, ?_, b⟩
    rw [mem_setOf_eq, add_im, show (g w).im = 0 from e]; simpa using hε
  rw [hUD] at this; exact this

end IGBlueprint.PrintedHeightJump.Wind
