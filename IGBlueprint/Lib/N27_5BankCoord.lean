import IGBlueprint.Lib.N27_5BankFace

/-! A chart whose values lie in one side of an isolated time is that side
composed with a map which extends across the flat side, with positive
derivative there. The direction of travel then names the side. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3

variable {U : Window} {b : PlaneRay} {T s q : ℝ} {e : Side} {c r : ℚ} {g : ℂ → ℂ}
  {p : ℝ → ℝ}

theorem neBot_upper (y : ℝ) : (𝓝[IGBlueprint.H] (y : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h1 : (y : ℂ) ∈ closure {z : ℂ | (0 : ℝ) < z.im} := by
    rw [Complex.closure_setOf_lt_im]; simp
  exact h1

/-- A real function on the real line, positive above with value zero, has a
derivative of that sign. -/
theorem deriv_re_nonneg {G : ℂ → ℂ} {G' : ℂ} {y : ℝ} (hG : HasDerivAt G G' (y : ℂ))
    (h0 : (G y).im = 0) (hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (G (y + t * I)).im) : 0 ≤ G'.re := by
  have h1 : HasDerivAt (fun t : ℝ => G ((y : ℂ) + t * I)) (G' * I) (0 : ℝ) := by
    have h2 : HasDerivAt (fun z : ℂ => G ((y : ℂ) + z * I)) (G' * I) ((0 : ℝ) : ℂ) := by
      have h3 : HasDerivAt (fun z : ℂ => (y : ℂ) + z * I) I ((0 : ℝ) : ℂ) := by
        simpa using ((hasDerivAt_id (((0 : ℝ)) : ℂ)).mul_const I).const_add (y : ℂ)
      have h4 : HasDerivAt G G' ((y : ℂ) + ((0 : ℝ) : ℂ) * I) := by simpa using hG
      exact HasDerivAt.comp (h := fun z : ℂ => (y : ℂ) + z * I) ((0 : ℝ) : ℂ) h4 h3
    exact h2.comp_ofReal
  have h5 : HasDerivAt (fun t : ℝ => (G ((y : ℂ) + t * I)).im) (G' * I).im (0 : ℝ) :=
    imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h6 := (hasDerivAt_iff_tendsto_slope.1 h5).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := {0}ᶜ) (fun t ht => ne_of_gt ht))
  have h7 : (G' * I).im = G'.re := by simp
  rw [h7] at h6
  refine ge_of_tendsto h6 ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field]
  simp only [ofReal_zero, zero_mul, add_zero, h0, sub_zero]
  exact div_nonneg ht.le ht0.le

theorem face_coordinate (he : reciprocalDisk (b.trace q) q (b.inv q))
    (hf : FaceData U b T s q e c r g p) {f : ℂ → ℂ} {z0 : ℂ}
    (hfd : DifferentiableOn ℂ f (halfDisk 1)) {x0 δ0 : ℝ} (hδ0 : 0 < δ0)
    (hsub : ball (x0 : ℂ) δ0 ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hface : ∀ w ∈ ball (x0 : ℂ) δ0 ∩ IGBlueprint.H, f w - z0 ∈ g '' halfDisk r)
    {t : ℝ → ℝ} (htc : ContinuousOn t (Ioo (x0 - δ0) (x0 + δ0))) (hts : t x0 = s)
    (hlim : ∀ y ∈ Ioo (x0 - δ0) (x0 + δ0),
      Tendsto f (𝓝[halfDisk 1] (y : ℂ)) (𝓝 (b.η (t y) + z0))) :
    ∃ δ > 0, δ ≤ δ0 ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x0 : ℂ) δ) ∧
      (∀ w ∈ ball (x0 : ℂ) δ ∩ IGBlueprint.H, G w ∈ halfDisk r ∧ f w = g (G w) + z0) ∧
      (∀ y ∈ Ioo (x0 - δ) (x0 + δ), (G y).im = 0 ∧ (G y).re ∈ Ioo (-(r : ℝ)) r ∧
        p (G y).re = t y ∧ 0 < (deriv G y).re ∧ (deriv G y).im = 0) ∧
      ((e = Side.left ∧ StrictMonoOn t (Ioo (x0 - δ) (x0 + δ))) ∨
        (e = Side.right ∧ StrictAntiOn t (Ioo (x0 - δ) (x0 + δ)))) := by
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hf.2.1
  have hinj := hf.2.2.2.2.1
  have hgc := hf.2.2.2.1
  obtain ⟨x1, hx1, hx1s⟩ := hf.2.2.2.2.2.2.2.1
  set δ' : ℝ := ((r : ℝ) - |x1|) / 2 with hδ'def
  have hx1a : |x1| < (r : ℝ) := abs_lt.2 hx1
  have hδ' : 0 < δ' := by rw [hδ'def]; linarith
  have hKsub : Icc (x1 - δ') (x1 + δ') ⊆ Ioo (-(r : ℝ)) r := fun x hx => by
    refine abs_lt.1 ?_
    have h1 : |x - x1| ≤ δ' := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : |x| ≤ |x1| + |x - x1| := by
      have := abs_add_le x1 (x - x1); simpa using this
    rw [hδ'def] at h1; linarith
  -- the pulled back coordinate
  set φ : ℂ → ℂ := fun w =>
    -I * log (b.jCoord q (f w - z0) * exp (-(I * (c : ℂ)))) with hφ
  have hkey : ∀ w ∈ ball (x0 : ℂ) δ0 ∩ IGBlueprint.H, φ w ∈ halfDisk r ∧ f w - z0 = g (φ w) ∧
      f w - z0 ∈ b.exterior q ∧
      b.jCoord q (f w - z0) * exp (-(I * (c : ℂ))) ∈ slitPlane := by
    intro w hw
    obtain ⟨v, hv, hvw⟩ := hface w hw
    have hm := face_point_mem (c := c) hv
    have h1 : f w - z0 = chart (b.inv q) (exp (I * ((c : ℂ) + v))) := by
      rw [← hvw, face_value hf hv]
    have h2 : b.jCoord q (f w - z0) * exp (-(I * (c : ℂ))) = exp (I * v) := by
      rw [h1, jCoord_chart he hm, ← exp_add]; congr 1; ring
    have hre : |v.re| < 1 :=
      lt_of_le_of_lt (abs_re_le_norm v) (lt_trans (face_im_pos hv).2 hr1)
    have hpi : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
    have him : (I * v).im = v.re := by simp
    have h3 : log (exp (I * v)) = I * v := by
      refine log_exp ?_ ?_
      · rw [him]; linarith [(abs_lt.1 hre).1]
      · rw [him]; linarith [(abs_lt.1 hre).2]
    have h4 : φ w = v := by
      rw [hφ]; dsimp only; rw [h2, h3, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    refine ⟨h4 ▸ hv, h4 ▸ hvw.symm, ?_, ?_⟩
    · rw [h1, ← exterior_eq he]; exact ⟨_, hm, rfl⟩
    · rw [h2]
      refine mem_slitPlane_iff_arg.2 ⟨?_, exp_ne_zero _⟩
      rw [← log_im, h3, him]
      exact fun h => by linarith [(abs_lt.1 hre).2]
  have hφd : DifferentiableOn ℂ φ (ball (x0 : ℂ) δ0 ∩ IGBlueprint.H) := by
    have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const continuous_im
    intro w hw
    have hopen : IsOpen (ball (x0 : ℂ) δ0 ∩ IGBlueprint.H) := isOpen_ball.inter hH
    have h1 : DifferentiableAt ℂ (fun w => f w - z0) w :=
      (hfd.differentiableAt ((isOpen_halfDisk_face 1).mem_nhds (hsub hw))).sub_const _
    have h2 : DifferentiableAt ℂ (fun w => b.jCoord q (f w - z0)) w :=
      (hasDerivAt_jCoord he (hkey w hw).2.2.1).differentiableAt.comp w h1
    exact (((h2.mul_const _).clog (hkey w hw).2.2.2).const_mul _).differentiableWithinAt
  -- the radius
  have hreach : ∀ᶠ y in 𝓝 x0, y ∈ Ioo (x0 - δ0) (x0 + δ0) ∧
      t y ∈ p '' Icc (x1 - δ') (x1 + δ') := by
    have h1 := face_reaches hf hδ' hKsub
    rw [hx1s, ← hts] at h1
    have h2 : Ioo (x0 - δ0) (x0 + δ0) ∈ 𝓝 x0 := Ioo_mem_nhds (by linarith) (by linarith)
    exact (show ∀ᶠ y in 𝓝 x0, y ∈ Ioo (x0 - δ0) (x0 + δ0) from h2).and
      ((htc.continuousAt h2).eventually h1)
  obtain ⟨δ1, hδ1, hδ1sub⟩ := Metric.eventually_nhds_iff.1 hreach
  set δ := min δ1 δ0 with hδdef
  have hδ : 0 < δ := lt_min hδ1 hδ0
  have hballsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ ball (x0 : ℂ) δ0 ∩ IGBlueprint.H :=
    inter_subset_inter_left _ (ball_subset_ball (min_le_right _ _))
  have hmemI : ∀ y : ℝ, (y : ℂ) ∈ ball (x0 : ℂ) δ → dist y x0 < δ := fun y hy => by
    rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real] at hy
    rwa [Real.dist_eq]
  have hbdry : ∀ y : ℝ, dist y x0 < δ → ∃ x ∈ Ioo (-(r : ℝ)) r, p x = t y ∧
      Tendsto φ (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (x : ℂ)) := by
    intro y hy
    obtain ⟨hyI, x, hx, hxy⟩ := hδ1sub (lt_of_lt_of_le hy (min_le_left _ _))
    have hxr := hKsub hx
    refine ⟨x, hxr, hxy, ?_⟩
    have hyb : (y : ℂ) ∈ ball (x0 : ℂ) δ0 := by
      rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, ← dist_eq_norm]
      exact lt_of_lt_of_le hy (min_le_right _ _)
    have hev : ∀ᶠ w in 𝓝[IGBlueprint.H] (y : ℂ), w ∈ ball (x0 : ℂ) δ0 ∩ IGBlueprint.H := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hyb),
        self_mem_nhdsWithin] with w h1 h2 using ⟨h1, h2⟩
    have hle : 𝓝[IGBlueprint.H] (y : ℂ) ≤ 𝓝[halfDisk 1] (y : ℂ) :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.2 (hev.mono fun w hw => hsub hw))
    have hfl : Tendsto (fun w => f w - z0) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (b.η (t y))) := by
      have := ((hlim y hyI).mono_left hle).sub_const z0
      simpa using this
    have hcpt : IsCompact (closure (halfDisk (r : ℝ))) :=
      (isBounded_ball.subset inter_subset_right).isCompact_closure
    refine hcpt.tendsto_nhds_of_unique_mapClusterPt
      (hev.mono fun w hw => subset_closure (hkey w hw).1) fun v hv hcl => ?_
    obtain ⟨u, hu, hut⟩ := mapClusterPt_iff_ultrafilter.1 hcl
    have h1 : Tendsto (fun w => g (φ w)) u (𝓝 (g v)) := by
      refine (hgc v hv).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hut, ?_⟩)
      exact (hev.filter_mono hu).mono fun w hw => subset_closure (hkey w hw).1
    have h2 : Tendsto (fun w => g (φ w)) u (𝓝 (b.η (t y))) :=
      (hfl.mono_left hu).congr' ((hev.filter_mono hu).mono fun w hw => (hkey w hw).2.1)
    have h3 := tendsto_nhds_unique h1 h2
    have hxc : (x : ℂ) ∈ closure (halfDisk (r : ℝ)) :=
      mem_closure_halfDisk (by rw [norm_real, Real.norm_eq_abs]; exact abs_lt.2 hxr)
        (by simp)
    refine hinj hv hxc ?_
    rw [h3, face_real hf hxr, hxy]
  obtain ⟨G, hGd, hGφ, hGr⟩ := N62_4.reflection_of_im_limit hδ
    (hφd.mono hballsub) (fun y hy => by
      obtain ⟨x, -, -, hx⟩ := hbdry y (hmemI y hy)
      have h1 := (continuous_im.tendsto (x : ℂ)).comp hx
      rw [ofReal_im] at h1
      exact h1)
  have hreal : ∀ y ∈ Ioo (x0 - δ) (x0 + δ), (y : ℂ) ∈ ball (x0 : ℂ) δ := fun y hy => by
    rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hGv : ∀ y ∈ Ioo (x0 - δ) (x0 + δ), (G y).im = 0 ∧ (G y).re ∈ Ioo (-(r : ℝ)) r ∧
      p (G y).re = t y := by
    intro y hy
    have hyb := hreal y hy
    obtain ⟨x, hxr, hxy, hx⟩ := hbdry y (hmemI y hyb)
    have h1 : Tendsto G (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (G y)) :=
      ((hGd.differentiableAt (isOpen_ball.mem_nhds hyb)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : φ =ᶠ[𝓝[IGBlueprint.H] (y : ℂ)] G := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hyb),
        self_mem_nhdsWithin] with w h3 h4 using (hGφ ⟨h3, h4⟩).symm
    haveI := neBot_upper y
    have h5 : G y = (x : ℂ) := tendsto_nhds_unique h1 (hx.congr' h2)
    rw [h5]
    exact ⟨ofReal_im _, by rw [ofReal_re]; exact hxr, by rw [ofReal_re]; exact hxy⟩
  have hGup : ∀ w ∈ ball (x0 : ℂ) δ ∩ IGBlueprint.H, G w ∈ halfDisk r ∧ f w = g (G w) + z0 := by
    intro w hw
    have h1 := hkey w (hballsub hw)
    rw [hGφ hw]
    exact ⟨h1.1, by rw [← h1.2.1]; ring⟩
  have hder : ∀ y ∈ Ioo (x0 - δ) (x0 + δ), 0 < (deriv G y).re ∧ (deriv G y).im = 0 := by
    intro y hy
    have hyb := hreal y hy
    have hD : HasDerivAt G (deriv G y) (y : ℂ) :=
      (hGd.differentiableAt (isOpen_ball.mem_nhds hyb)).hasDerivAt
    have hev : ∀ᶠ x : ℝ in 𝓝 y, x ∈ Ioo (x0 - δ) (x0 + δ) := Ioo_mem_nhds hy.1 hy.2
    have him : (deriv G y).im = 0 := by
      have h1 : HasDerivAt (fun x : ℝ => (G x).im) (deriv G y).im y :=
        imCLM.hasFDerivAt.comp_hasDerivAt y hD.comp_ofReal
      have h2 : HasDerivAt (fun x : ℝ => (G x).im) 0 y :=
        (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun x hx => (hGv x hx).1)
      exact h1.unique h2
    set ρ : ℝ := δ - dist (y : ℂ) (x0 : ℂ) with hρdef
    have hρ : 0 < ρ := by rw [hρdef]; have := mem_ball.1 hyb; linarith
    have hsubρ : ∀ z ∈ ball (0 : ℂ) ρ, (y : ℂ) + z ∈ ball (x0 : ℂ) δ := fun z hz => by
      rw [mem_ball_zero_iff] at hz
      rw [mem_ball]
      refine lt_of_le_of_lt (dist_triangle _ (y : ℂ) _) ?_
      rw [dist_self_add_left]
      rw [hρdef] at hz; linarith
    have hup : ∀ z ∈ ball (0 : ℂ) ρ, 0 < z.im → 0 < (G ((y : ℂ) + z)).im := fun z hz h0 => by
      have h1 : (y : ℂ) + z ∈ ball (x0 : ℂ) δ ∩ IGBlueprint.H := by
        refine ⟨hsubρ z hz, ?_⟩
        show 0 < ((y : ℂ) + z).im
        rw [add_im, ofReal_im, zero_add]; exact h0
      exact (face_im_pos (hGup _ h1).1).1
    have hne : deriv G y ≠ 0 := by
      have hK : HasDerivAt (fun z => -G ((y : ℂ) + z)) (-deriv G y) 0 := by
        have h1 : HasDerivAt G (deriv G y) ((y : ℂ) + 0) := by rwa [add_zero]
        exact (h1.comp_const_add (y : ℂ) 0).neg
      have h2 := deriv_ne_zero_of_im_neg (G := fun z => -G ((y : ℂ) + z)) hρ
        (fun z hz => by
          have h3 : DifferentiableAt ℂ G ((y : ℂ) + z) :=
            hGd.differentiableAt (isOpen_ball.mem_nhds (hsubρ z hz))
          exact (h3.comp z (differentiableAt_id.const_add _)).neg.differentiableWithinAt)
        (fun z hz h0 => by
          have h1 : (y : ℂ) + z = ((y + z.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [h0]
          have h2 : y + z.re ∈ Ioo (x0 - δ) (x0 + δ) := by
            have h3 := hmemI (y + z.re) (h1 ▸ hsubρ z hz)
            rw [Real.dist_eq, abs_lt] at h3
            exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
          rw [neg_im, h1, (hGv _ h2).1, neg_zero])
        (fun z hz h0 => by rw [neg_im]; exact neg_neg_of_pos (hup z hz h0))
      rw [hK.deriv] at h2
      exact fun h => h2 (by rw [h, neg_zero])
    have hre : 0 ≤ (deriv G y).re := by
      refine deriv_re_nonneg hD (hGv y hy).1 ?_
      filter_upwards [Ioo_mem_nhdsGT hρ] with x hx
      refine hup _ ?_ ?_
      · rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_of_nonneg hx.1.le]
        exact hx.2
      · rw [mul_I_im, ofReal_re]; exact hx.1
    exact ⟨lt_of_le_of_ne hre fun h => hne (Complex.ext h.symm him), him⟩
  have hmono : StrictMonoOn (fun y : ℝ => (G y).re) (Ioo (x0 - δ) (x0 + δ)) := by
    have hD : ∀ y ∈ Ioo (x0 - δ) (x0 + δ),
        HasDerivAt (fun y : ℝ => (G y).re) (deriv G y).re y := fun y hy => by
      have h1 : HasDerivAt G (deriv G y) (y : ℂ) :=
        (hGd.differentiableAt (isOpen_ball.mem_nhds (hreal y hy))).hasDerivAt
      exact reCLM.hasFDerivAt.comp_hasDerivAt y h1.comp_ofReal
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun y hy => (hD y hy).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioo] at hy
    rw [(hD y hy).deriv]
    exact (hder y hy).1
  refine ⟨δ, hδ, min_le_right _ _, G, hGd, hGup, fun y hy =>
    ⟨(hGv y hy).1, (hGv y hy).2.1, (hGv y hy).2.2, hder y hy⟩, ?_⟩
  rcases face_strict hf with ⟨he', hm⟩ | ⟨he', hm⟩
  · refine Or.inl ⟨he', fun x hx y hy hxy => ?_⟩
    rw [← (hGv x hx).2.2, ← (hGv y hy).2.2]
    exact hm (hGv x hx).2.1 (hGv y hy).2.1 (hmono hx hy hxy)
  · refine Or.inr ⟨he', fun x hx y hy hxy => ?_⟩
    rw [← (hGv x hx).2.2, ← (hGv y hy).2.2]
    exact hm (hGv x hx).2.1 (hGv y hy).2.1 (hmono hx hy hxy)

/-- A chart which misses the past and ends at an isolated point lies on one of
the two sides near its end. -/
theorem confine (he : reciprocalDisk (b.trace q) q (b.inv q)) (hqT : q ≤ T)
    {cL rL cR rR : ℚ} {gL gR : ℂ → ℂ} {pL pR : ℝ → ℝ}
    (hL : FaceData U b T s q Side.left cL rL gL pL)
    (hR : FaceData U b T s q Side.right cR rR gR pR)
    {f : ℂ → ℂ} {z0 : ℂ} (hfc : ContinuousOn f (halfDisk 1))
    (hout : ∀ w ∈ halfDisk 1, f w - z0 ∉ b.trace T) {x0 : ℝ} (hx0 : x0 ∈ Ioo (-1 : ℝ) 1)
    (hlim : Tendsto f (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 (b.η s + z0))) :
    ∃ δ > 0, ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1 ∧
      ((∀ w ∈ ball (x0 : ℂ) δ ∩ IGBlueprint.H, f w - z0 ∈ gL '' halfDisk rL) ∨
        (∀ w ∈ ball (x0 : ℂ) δ ∩ IGBlueprint.H, f w - z0 ∈ gR '' halfDisk rR)) := by
  obtain ⟨ε, hε, hcov⟩ := faces_cover he hqT hL hR
  have h1 : Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 (b.η s)) := by
    simpa using hlim.sub_const z0
  have h2 : ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), f w - z0 ∈ ball (b.η s) ε :=
    h1.eventually (ball_mem_nhds _ hε)
  obtain ⟨δ1, hδ1, hsub1⟩ := Metric.mem_nhdsWithin_iff.1 h2
  have hx0a : |x0| < 1 := abs_lt.2 hx0
  set δ := min δ1 (1 - |x0|) with hδdef
  have hδ : 0 < δ := lt_min hδ1 (by linarith)
  have hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1 := fun w hw => by
    refine ⟨hw.2, mem_ball_zero_iff.2 ?_⟩
    have h3 : ‖w - (x0 : ℂ)‖ < 1 - |x0| := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le (mem_ball.1 hw.1) (min_le_right _ _)
    have h4 : ‖w‖ ≤ ‖w - (x0 : ℂ)‖ + |x0| := by
      have := norm_add_le (w - (x0 : ℂ)) (x0 : ℂ)
      rwa [sub_add_cancel, norm_real, Real.norm_eq_abs] at this
    linarith
  refine ⟨δ, hδ, hsub, ?_⟩
  set S := ball (x0 : ℂ) δ ∩ IGBlueprint.H with hS
  have hSpre : IsPreconnected ((fun w => f w - z0) '' S) :=
    (((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected).image _
      ((hfc.mono hsub).sub continuousOn_const)
  have hScov : (fun w => f w - z0) '' S ⊆ gL '' halfDisk rL ∪ gR '' halfDisk rR := by
    rintro _ ⟨w, hw, rfl⟩
    refine hcov ⟨hsub1 ⟨ball_subset_ball (min_le_left _ _) hw.1, hsub hw⟩, hout w (hsub hw)⟩
  rcases hSpre.subset_or_subset (face_isOpen_image he hL) (face_isOpen_image he hR)
    (faces_disjoint he hL hR) hScov with h | h
  · exact Or.inl fun w hw => h ⟨w, hw, rfl⟩
  · exact Or.inr fun w hw => h ⟨w, hw, rfl⟩

end IGBlueprint.Lib.N27_5
